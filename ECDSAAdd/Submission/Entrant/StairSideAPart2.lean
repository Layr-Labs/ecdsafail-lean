import ECDSAAdd.Submission.Entrant.StairSideAPart1
-- stack-split continuation: reopened scopes of the original module at line 17641
set_option linter.constructorNameAsVariable false
section
section
section
section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror PortalAnd RailPair PortalValues LeaveReadoutFrame LeaveCompanion
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.scanPairs
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.scan_emitted
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.scan_layout
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.scan_ports
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.scanPairs_getD
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.inputScan_result
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.companionInput_decode
end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror PortalAnd RailPair PortalValues LeaveReadoutFrame LeaveCompanion
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000
attribute [local irreducible] run SkywalkNat.step leaveFix1 latch
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.eraseActual_result
end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

-- ---- w4 step 5: ParC1/Fam4.lean ----

/-! par-c1: generic leave families, batch 4: the entry block `fix0 ++ fix1 ++ fix2` (dadon's `Leave{s}Front`,
`Leave{s}FrontReady`, `Leave{s}EntryAction`). -/

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror PortalAnd RailPair PortalValues LeaveReadoutFrame LeaveCompanion LeaveSelector
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 3000000

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.entryOps
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.history
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.watched
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.fix1_forward
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.history_nodup
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.scratchWire_band
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.longTemp_band
/-! Arithmetic that `entry_core` needs, proved here so `omega` never sees `onRails` or `rail_win`. -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.sb_lo
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.sb_hi
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.a0_le
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.b0_ge
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.b0_le
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.aCol_above
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.bCol_above
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.flag_ge
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.flag_above
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.aCol_le
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.aCol_out
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.flag_out
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.scan_lt
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.scratch_away
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.watched_lo
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.watched_side
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.run_forward_append
attribute [local irreducible] run SkywalkNat.step leaveFix1 latch
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.flip_dest
/-! EntryAction (dadon's `Leave{s}EntryAction`). -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.oddRead
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.history_untouched
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.entry_parity
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.upperBits
/-- dadon's `Leave{s}Selector.ports`. -/
def ports (j : Fin 26) : Ports := ⟨start j + 16, a0P (start j), e0P (start j) + 6, e0P (start j) + 7⟩
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.watched
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.fix1_forward
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.history_nodup
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.scratchWire_band
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.longTemp_band
/-! Arithmetic that `entry_core` needs, proved here so `omega` never sees `onRails` or `rail_win`. -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.sb_lo
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.sb_hi
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.a0_le
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.b0_ge
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.b0_le
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.aCol_above
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.bCol_above
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.flag_ge
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.flag_above
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.aCol_le
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.aCol_out
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.flag_out
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.scan_lt
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.scratch_away
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.watched_lo
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.watched_side
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.run_forward_append

end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

-- ---- w4 step 5b: proof-q1542 win/src/ParC1/Fam5.lean (par-c1 Fam5 definitions + K1 as LeaveJ.SelRen + selector semantics) ----

/-! par-c1: generic leave families, batch 5: the first-hit layout and the selector (dadon's `Leave{s}Hit`,
`Leave{s}Selector`, the prepared/retired selector words). The selector op lists are functions of the block.
The symbolic certificates (`controlCert`, `cleanCert`, `tagCertificate`, `foot_ok`) are decided once, at block 10
(dadon's 225), and carried to every block by a wire renaming that the symbolic simulator commutes with
(design-w4 K1, namespace `LeaveJ.SelRen`). -/

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror RecordedQuantum HighBankFirstHit LeaveSelector
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000



-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.swaps_inj
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.hit_sites
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.swaps_apart
/-! The selector words. -/


end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

/-! The symbolic simulator commutes with a wire renaming that is injective on the selector wires. -/
section
namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen
open Arithmetic RecordedQuantum
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.SE
abbrev SOp := LeaveSelector.Op

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.rE
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.rOp
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.EIn
def OpIn (P : Nat → Prop) : SOp → Prop
  | .xor a t => P a ∧ P t
  | .mix a b t => P a ∧ P b ∧ P t
  | .save a b t => P a ∧ P b ∧ P t

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.InjOn
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.Rel
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.Good
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.rE_inj
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.rE_conj
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.EIn_conj
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.rE_xor
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.EIn_xor
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.dst_mem
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.rOp_dst
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.symbolic_rel
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.symbolic_good
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.sim_rel
/-! Exits: `erase`, `checkExit`, `validExit`, `erased`. -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.erase_rel
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.erase_good
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.checkExit_rel
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.exits_rel
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.all_congr_mem
end ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen
end

/-! Block 10 to block j. -/
section
namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen
open Arithmetic RecordedQuantum Partial GateMirror HighBankFirstHit
open ECDSAAdd.Entrant.StairPacket.LeaveJ
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option maxHeartbeats 1000000


-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.ren
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.geo
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.ren_inj
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.ren_const
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.ren_g
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.ren_u
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.ren_cross
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.ren_near
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.s10
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.a10
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.e10
/-! `prepare` and `retire` of block j are block 10's, renamed. -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.farOps_ren
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.zeroOps_ren
instance (P : Nat → Prop) [DecidablePred P] (o : SOp) : Decidable (OpIn P o) := by
  cases o <;> unfold OpIn <;> infer_instance

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.map_const
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.signOps_ren
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.suffixOps_ren
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.selectOps_ren
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.tags_range
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.crossOps_ren
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.productOps_ren
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.prepare_ren
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.retire_ren
/-! Facts at block 10, by `decide` on small closed data. -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.ops10_in
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.prep10_in
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.retire10_in
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.affected10_in
/-! Initial and final symbols. -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.start_good
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.start_rel
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.key_le
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.crossing_ren
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.suffix_ren_aux
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.suffix_ren
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.suffix_good_aux
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.suffix_good
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.signExpr_ren
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.signExpr_good
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.cross_eq
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.near_eq
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.cn_iff
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.post_good
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.post_rel
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.restored_good
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.restored_rel
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.affected_ren
end ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen
end

/-! The seven selector theorems for every block. -/
section
namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen
open Arithmetic RecordedQuantum Partial GateMirror HighBankFirstHit LeaveSelector
open ECDSAAdd.Entrant.StairPacket.LeaveJ
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000



/-! The four symbolic certificates at block 10. -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.cert10_control
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.cert10_clean
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.cert10_tag
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen.cert10_foot
/-! Every block. -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.controlCert
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.cleanCert
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.tagCertificate
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.foot_ok
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.witnessCert
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.prefix_parts
end ECDSAAdd.Entrant.StairPacket.LeaveJ.SelRen
end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror RecordedQuantum HighBankFirstHit LeaveSelector
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-! Selector semantics (dadon's `preparedState`, `selected`, `complete`, `clear`, `retiredFull`). -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.fullPrefix
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.far_ne
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.preparedState
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.selected
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.clear
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.retiredFull
end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

-- ---- w4 step 5: ParC1/Fam6.lean ----

/-! par-c1: generic leave families, batch 6: the true middle (dadon's `Leave{s}NearMiddle`, `Leave{s}OutputPorts`,
`Leave{s}TrueMiddle`). -/

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror HighBankJoin HighBankReassemble SkywalkNat IntegerHigh Shadow HighBankSum LeaveSelector
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.nearMiddle_result
/-! OutputPorts. -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.live
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.live_row
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.activeBits
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.inactiveBits
/-! TrueMiddle (dadon's `Leave{s}TrueMiddle`): the actual word-update values. -/

namespace TrueMiddle
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.TrueMiddle.r
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.TrueMiddle.key
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.TrueMiddle.X
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.TrueMiddle.F
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.TrueMiddle.d
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.TrueMiddle.neg
end TrueMiddle

/-! Loaded (dadon's `Leave{s}Loaded`) and SignClose (dadon's `Leave{s}SignClose`). -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.prior
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.tags_inj
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.physicalTags
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.loaded_tags
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.controlsAt
theorem dest_forward (gs : List Gate) : (GateMirror.forward gs).map LeaveReadoutFrame.destination = gs.map target := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [GateMirror.forward, List.map_cons] at ih ⊢
    rw [ih]; cases g <;> rfl

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.join_targets
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.signClose_result
end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

-- ---- w4 step 5b: proof-q1542 win/src/ParC1/Fam7.lean (K5) ----

/-! par-c1: generic leave families, batch 7: retiring the selector and the core of the leave (dadon's
`Leave{s}RetireActual`, `Leave{s}Core`). The core program is `middleOps ++ fix10 ++ fix11 ++ fix12 ++ lowSign`
(dadon's `work`, cuts 8..27). -/

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror HighBankJoin SkywalkNat IntegerHigh Shadow HighBankSum LeaveSelector RecordedQuantum
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] run SkywalkNat.step

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.paritySites
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.prepare_dst
/-! The selector word after `prepare` reads only the history letters: an invariant of the symbolic
simulator, proved from the shape of the op list (no simulation, no decide over the modes). -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.InBits
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.InBand
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.IsHist
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.ArgOK
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.OpGood
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.SelClean
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.start_bit_refs
theorem refs_conj_sub {a b : Expr} {q : Wire} (hq : q ∈ refs (conj a b)) : q ∈ refs a ∨ q ∈ refs b := by
  rcases a with (_ | _) | w | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases b with (_ | _) | v | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
    first | exact Or.inr hq | exact Or.inl hq | exact List.mem_append.mp hq

theorem refs_xor_sub {a b : Expr} {q : Wire} (hq : q ∈ refs (LeaveSelector.xor a b)) : q ∈ refs a ∨ q ∈ refs b := by
  unfold LeaveSelector.xor at hq
  split at hq
  · exact absurd hq List.not_mem_nil
  · rcases a with (_ | _) | w | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases b with (_ | _) | v | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
      first | exact Or.inr hq | exact Or.inl hq | exact List.mem_append.mp hq

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.refs_foldl_aux
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.refs_foldr
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.arg_refs
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.symbolic_clean
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.sim_selClean
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.start_clean
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.prepare_good
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.retireCerts
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.postfix_parts
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.retireActual_result
/-! Core (dadon's `Leave{s}Core.result`). -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.workOps
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.live_out
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.swaps_cases
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.free_out
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.core_untouched
/-! Routed (dadon's `Leave{s}Routed.result`): `body` = `fullPrefix ++ work` (cuts 5..27). -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.prefix_dest
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.prefix_keep
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.bodyOps
/-! Restored / RoutedRestore (dadon's `Leave{s}Restored`, `Leave{s}RoutedRestore`). -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.smallM_length
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.outputSmall
/-! Target footprint of the body (for the families that read wires the body never writes). -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.workT
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.midT
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.bank_workT
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.middle_targets
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.tail_dest
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.work_dest
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.body_dest
end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

-- ==== end PrizeTail10d9efffc.a ====

-- ==== part Window2 ====
-- Window2 = PrizeTail10d9efffc.b ++ PrizeTail752d1574c ++ PrizeTail2024ba497
-- ==== begin PrizeTail10d9efffc.b ====
section

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Routed
open Arithmetic Partial IntegerHigh LeaveSelector Leave240Selector Leave240RetireActual Leave240Barrel Leave240High Leave240Word Leave240Join
open LeaveReadoutFrame Leave240OutputPorts HighBankBarrel
set_option maxRecDepth 50000
set_option maxHeartbeats 2500000

end ECDSAAdd.Entrant.StairPacket.Leave240Routed

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Front
open Arithmetic Partial PortalValues LeaveCompanion LeaveCompanion255 Leave255InputScan LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

end ECDSAAdd.Entrant.StairPacket.Leave255Front

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Mirror
open GateMirror
set_option maxRecDepth 45000
set_option maxHeartbeats 9000000
end ECDSAAdd.Entrant.StairPacket.Leave255Mirror

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Routed
open Arithmetic Partial IntegerHigh LeaveSelector Leave255Selector Leave255RetireActual Leave255Barrel Leave255High Leave255Word Leave255Join
open LeaveReadoutFrame Leave255OutputPorts HighBankBarrel
set_option maxRecDepth 50000
set_option maxHeartbeats 2500000

end ECDSAAdd.Entrant.StairPacket.Leave255Routed

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket ArchivePortAction
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.native_carry
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack270
open Arithmetic IntegerPacket MappedCompressed SkywalkRails StairArchiveRaw StairArchiveTrace ArchiveBoundary270 ArchivePortAction
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
attribute [local irreducible] run

end ECDSAAdd.Entrant.StairPacket.NativePack270

end

section

namespace ECDSAAdd.Entrant.StairPacket.WideReference
open Arithmetic MappedCompressed SkywalkRails
set_option maxHeartbeats 2300000
set_option maxRecDepth 18000
attribute [local irreducible] run
theorem fixed_step (lo i:Nat) (hlo:lo ≤ i) (hi:i<512) {a b:State} (same:Coherent lo a b) (m:List Bool) :
    Coherent lo (run (W.compactSkywalkTick base i) m a) (run (W.compactSkywalkTick base i) m b):=by
  let P:=W.compactSkywalkTick base i
  have sub:=W.compactSkywalkTick_support base i hi base_pool_nodup
  have eq:=run_measured_locality P (wires P) (Finset.Subset.refl _) a b m same.1 (fun q mem=>
    same.2 q (fun old=>away hi (earlier_mono hlo old) (List.mem_toFinset.mp (sub mem))))
  refine ⟨eq.1,?_⟩
  intro q fresh
  by_cases used:q∈wires P
  · exact eq.2 q used
  · exact (run_preserves_outside _ _ _ _ used).trans ((same.2 _ fresh).trans (run_preserves_outside _ _ _ _ used).symm)
theorem fixed_span (lo i n:Nat) (hlo:lo ≤ i) (lim:i+n≤512) (a b:State) (m:List Bool) (same:Coherent lo a b) :
    Coherent lo (run (span i n) m a) (run (span i n) m b):=by
  induction n generalizing i a b m with
  | zero=>simpa [span,run] using same
  | succ n ih=>
    simp only [span,run_append,run_take]
    exact ih (i+1) (by omega) (by (clear * - lim; omega)) _ _ _ (fixed_step lo i hlo (by (clear * - lim; omega)) same m)
theorem trace_sites (i n x p:Nat) (lim:i+n≤512) (good:Bounds x p) (raw:State) (m:List Bool) (domain:Domain i x p raw)
    (r:Nat) (first:i≤r) (last:r < i+n) :
    let out:=run (span i n) m raw
    let cell:=SkywalkTrace.code (canonical r x p)
    out.basis (base r)=cell.1 ∧ out.basis (base (1028+r))=cell.2:=by
  obtain ⟨ref,match',stage⟩:=domain
  have final:=full_span i n x p lim good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime ref m stage
  have bits:=(W.compactSkywalkStage_fields_iff base _ (i+n) lim base_pool_nodup _).mp final
  have hist:=bits.2.2.2.1 r last
  have link:=fixed_span i i n (Nat.le_refl _) lim raw ref m match'
  have unmarked:∀q∈[base r,base (1028+r)],¬Earlier i q:=by
    intro q h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> rintro ⟨t,ht,h|h⟩ <;> simp only [base,Wire] at h <;> omega
  exact ⟨(link.2 _ (unmarked _ (by simp))).trans hist.1,(link.2 _ (unmarked _ (by simp))).trans hist.2⟩

end ECDSAAdd.Entrant.StairPacket.WideReference

end



section

namespace ECDSAAdd.Entrant.StairPacket.Leave225EntryAction
open Arithmetic Partial LeaveSelector Leave225Selector Leave225Close Leave225InputScan Leave225Front LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave225EntryAction

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225FrontReady
open Arithmetic Partial PortalValues LeaveCompanion LeaveCompanion225 Leave225InputScan LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

open Leave225Front LeaveSelector Leave225Selector

end ECDSAAdd.Entrant.StairPacket.Leave225FrontReady

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225RoutedRestore
open Arithmetic Partial PortalValues LeaveCompanion LeaveCompanion225 Leave225OutputPorts LeaveReadoutFrame
open Leave225Routed SkywalkNat
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave225RoutedRestore

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240EntryAction
open Arithmetic Partial LeaveSelector Leave240Selector Leave240Close Leave240InputScan Leave240Front LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave240EntryAction

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240FrontReady
open Arithmetic Partial PortalValues LeaveCompanion LeaveCompanion240 Leave240InputScan LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

open Leave240Front LeaveSelector Leave240Selector

end ECDSAAdd.Entrant.StairPacket.Leave240FrontReady

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240RoutedRestore
open Arithmetic Partial PortalValues LeaveCompanion LeaveCompanion240 Leave240OutputPorts LeaveReadoutFrame
open Leave240Routed SkywalkNat
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave240RoutedRestore

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255EntryAction
open Arithmetic Partial LeaveSelector Leave255Selector Leave255Close Leave255InputScan Leave255Front LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave255EntryAction

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255FrontReady
open Arithmetic Partial PortalValues LeaveCompanion LeaveCompanion255 Leave255InputScan LeaveReadoutFrame
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

open Leave255Front LeaveSelector Leave255Selector

end ECDSAAdd.Entrant.StairPacket.Leave255FrontReady

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255RoutedRestore
open Arithmetic Partial PortalValues LeaveCompanion LeaveCompanion255 Leave255OutputPorts LeaveReadoutFrame
open Leave255Routed SkywalkNat
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave255RoutedRestore

end

section

namespace ECDSAAdd.Entrant.StairPacket.WideReference
open Arithmetic MappedCompressed
attribute [local irreducible] run

theorem span_phase (i n x p:Nat) (bounds:i+n≤512) (good:Bounds x p) (s:State) (m:List Bool)
    (stage:W.CompactSkywalkStage base (SkywalkRails.encode false false (x:Int) (p:Int)) i s.basis) :
    (run (span i n) m s).phase=s.phase := by
  induction n generalizing i s m with
  | zero => simp [span,run]
  | succ n ih =>
    have first:=W.compactSkywalkStageStep base base_pool_nodup x p i good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime (by omega) s m stage
    rw [span,run_append,run_take]
    exact (ih (i+1) (by omega) _ _ first.2).trans first.1

theorem origin_phase (i x p:Nat) (bounds:i+15≤512) (good:Bounds x p) (raw history:State)
    (dom:Domain i x p raw) : (origin i raw history).phase=raw.phase := by
  obtain ⟨ref,same,stage⟩:=dom
  have match':=fixed_span i i 15 (Nat.le_refl _) bounds raw ref [] same
  exact match'.1.trans ((span_phase _ _ _ _ bounds good ref [] stage).trans same.1.symm)
theorem endRaw_phase (i x p:Nat) (bounds:i+15≤512) (good:Bounds x p) (raw history:State)
    (dom:Domain i x p raw) : (endRaw i raw history).phase=raw.phase :=
  origin_phase i x p bounds good raw history dom
end ECDSAAdd.Entrant.StairPacket.WideReference

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket EnterProof PortalValues
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
attribute [local irreducible] run
namespace NativePack225
end NativePack225
namespace NativePack255
end NativePack255

end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack270
open Arithmetic MappedCompressed Secp256k1 IntegerPacket ArchivePortAction ArchiveBoundary270
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.NativePack270

end

section

namespace ECDSAAdd.Entrant.StairPacket.WideReference
open Arithmetic MappedCompressed IntegerPacket SkywalkRails StairArchiveRaw
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000
attribute [local irreducible] run
theorem read_trace (n r:Nat) (h:r<n) (s:SkywalkRails.State) :
    read (SkywalkTrace.trace n s) r=SkywalkTrace.code (SkywalkTrace.next^[r] s):=by
  induction n generalizing r s with
  | zero=>omega
  | succ n ih=>
    cases r with
    | zero=>rfl
    | succ r=>
      simpa only [SkywalkTrace.trace,StairArchiveRaw.read,List.getElem?_cons_succ,Function.iterate_succ_apply] using ih r (by omega) (SkywalkTrace.next s)
def Geometry (i:Nat) (j:Fin 26) := ∀r:Fin 15,
  let q:=windowNet j (ports (shape j) r).a0
  let w:=windowNet j (ports (shape j) r).history
  q∉sites i ∧ w∉sites i ∧ OB5.sig (i+14) q=base (i+r.val) ∧ OB5.sig (i+14) w=base (1028+(i+r.val))
/-- Every block's narrow ports avoid its physical old cells and land on its own stock cells. -/
theorem places (j:Fin 26) : Geometry (StairPacket.start j) j:=by
  have hj:=j.isLt
  have lo:15≤StairPacket.start j:=by change 15≤45+15*(j:Nat);omega
  have lim:StairPacket.start j+14≤511:=by change 45+15*(j:Nat)+14≤511;omega
  have w:=old_window lo
  have back (q:Wire):OB5.sig (StairPacket.start j+14) (windowNet j q)=q:=OB5.sig_invol _ lim q
  unfold Geometry
  intro r
  have hr:=r.isLt
  dsimp only
  refine ⟨?_,?_,(back _).trans rfl,(back _).trans ?_⟩
  · rw [mem_sites lim,back]
    intro hit
    obtain ⟨t,a,b,h|h⟩:=old_cell hit <;> change StairPacket.start j+r.val+16=_ at h <;> (clear * - lo lim w hr b h; omega)
  · rw [mem_sites lim,back]
    intro hit
    obtain ⟨t,a,b,h|h⟩:=old_cell hit <;> change StairPacket.start j+r.val+16+1028=_ at h <;> omega
  · change StairPacket.start j+r.val+16+1028=1028+(StairPacket.start j+r.val)+16
    (clear * -; omega)
theorem reference_cells (i:Nat) (j:Fin 26) (x p:Nat) (lim:i+15≤512) (place:Geometry i j) (good:Bounds x p)
    (raw history:State) (r:Fin 15) (domain:Domain i x p raw):
    cell (shape j) r (mappedBasis j (origin i raw history).basis)=SkywalkTrace.code (canonical (i+r.val) x p):=by
  have hist:=trace_sites i 15 x p lim good raw [] domain (i+r.val) (by omega) (by have hr:=r.isLt;omega)
  obtain ⟨noA,noB,a,b⟩:=place r
  unfold cell mappedBasis
  rw [outside i raw history _ noA,outside i raw history _ noB,a,b]
  exact Prod.ext hist.1 hist.2
theorem recorded_equal (i:Nat) (j:Fin 26) (x p:Nat) (lim:i+15≤512) (place:Geometry i j) (good:Bounds x p)
    (raw history:State) (domain:Domain i x p raw) (G S:Bool)
    (input:InputAt i (encode G S (unsigned i x p).u (unsigned i x p).v) raw)
    (trace:physicalCells j history=SkywalkTrace.trace 15 (encode G S (unsigned i x p).u (unsigned i x p).v)) (r:Fin 15) :
    cell (shape j) r (mappedBasis j history.basis)=cell (shape j) r (mappedBasis j (origin i raw history).basis):=by
  have eq:=unique_input input (fixed_input _ _ _ (by (clear * - lim; omega)) good raw domain)
  rw [eq] at trace
  have seen:=congrArg (fun xs=>read xs r) trace
  change read (readCells (shape j) 0 15 (mappedBasis j history.basis)) r=read (SkywalkTrace.trace 15 (canonical i x p)) r at seen
  rw [read_cells _ _ _ _ _ r.isLt,Nat.zero_add,read_trace _ _ r.isLt] at seen
  rw [reference_cells i j x p lim place good raw history r domain]
  have reorder:canonical (i+r.val) x p=SkywalkTrace.next^[r.val] (canonical i x p):=by
    rw [Nat.add_comm];exact Function.iterate_add_apply _ _ _ _
  exact seen.trans (congrArg _ reorder.symm)

end ECDSAAdd.Entrant.StairPacket.WideReference

end


section

namespace ECDSAAdd.Entrant.StairPacket.WideReference
open Arithmetic MappedCompressed
set_option maxRecDepth 16000
set_option maxHeartbeats 2300000
attribute [local irreducible] run
def RawRead (k q:Nat) :=
  let n:=W.compactSkywalkTickPreWidth k
  (k+16≤q ∧ q≤k+16+n) ∨ (786≤q ∧ q<786+n) ∨ q=1044+k ∨ q=base (skywalkPoolPreviousId k) ∨
  (1556≤q ∧ q+1<1556+n)
instance (k q:Nat) : Decidable (RawRead k q):=by unfold RawRead;infer_instance
theorem member_block (a n q:Nat) (m:q∈wireBlock base a n) : a+16≤q ∧ q<a+n+16:=by
  obtain ⟨r,hit,rfl⟩:=List.mem_map.mp m
  have b:=List.mem_range'_1.mp hit
  change a+16≤r+16 ∧ r+16<a+n+16;omega
theorem layout_choices (L:SkywalkIntegerLayout) (q:Wire) (h:q∈L.wires) :
    q=L.previous ∨ q=L.ext ∨ q=L.history ∨ q∈L.a ∨ q∈L.b ∨ q∈L.carry := by
  simp only [SkywalkIntegerLayout.wires,SkywalkIntegerLayout.a,SkywalkIntegerLayout.b,List.mem_cons,List.mem_append] at h ⊢
  tauto
theorem contained (k q:Nat) (lim:k<512) (used:q∈wires (W.compactSkywalkTick base k)) : RawRead k q:=by
  have h:=List.mem_toFinset.mp (W.compactSkywalkTick_support base k lim base_pool_nodup used)
  have cases':=layout_choices _ q h
  rw [W.compactSkywalkTick_a base k lim,W.compactSkywalkTick_b base k lim] at cases'
  let n:=W.compactSkywalkTickPreWidth k
  have positive:3≤n:=(W.compactSkywalkTick_width_bounds k lim).1
  change (k+16≤q ∧ q≤k+16+n) ∨ (786≤q ∧ q<786+n) ∨ q=1044+k ∨ q=base (skywalkPoolPreviousId k) ∨ (1556≤q ∧ q+1<1556+n)
  rcases cases' with prev|ext|hist|ha|hb|hc
  · exact Or.inr (Or.inr (Or.inr (Or.inl prev)))
  · apply Or.inl;change q=k+n+16 at ext;omega
  · apply Or.inr <| Or.inr <| Or.inl ?_;change q=1028+k+16 at hist;(clear * - hist; omega)
  · apply Or.inl;have lim:=member_block k n q ha;(clear * - lim; omega)
  · apply Or.inr <| Or.inl ?_;have lim:=member_block 770 n q hb;(clear * - lim; omega)
  · apply Or.inr <| Or.inr <| Or.inr <| Or.inr ?_;have lim:=member_block 1540 (n-1) q hc;omega
theorem span_unchanged (i n q:Nat) (bound:i+n≤512) (clear:∀a<n,¬RawRead (i+a) q) (s:State) (m:List Bool) :
    (run (span i n) m s).basis q=s.basis q:=by
  induction n generalizing i s m with
  | zero=>simp [span,run]
  | succ n ih=>
    simp only [span,run_append,run_take]
    have tail:∀a<n,¬RawRead (i+1+a) q:=by intro a h;simpa only [Nat.add_assoc,Nat.add_comm 1 a] using clear (a+1) (by (clear * - h; omega))
    rw [ih (i+1) (by omega) tail]
    exact run_preserves_outside _ _ _ _ (fun used=>clear 0 (by (clear * -; omega)) (by simpa only [Nat.add_zero] using contained i q (by omega) used))

end ECDSAAdd.Entrant.StairPacket.WideReference

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack270
open Arithmetic MappedCompressed Secp256k1 IntegerPacket ArchivePortAction ArchiveBoundary270 ParkEndpoint Portal270Flag StairArchiveTrace SkywalkRails
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.NativePack270

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225FrontPrepare
open Arithmetic Partial RecordedQuantum PortalValues LeaveCompanion LeaveCompanion225
open Leave225Front Leave225FrontReady LeaveSelector Leave225Selector Leave225Hit
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave225FrontPrepare

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225FullArithmetic
open Arithmetic Partial LeaveCompanion LeaveCompanion225 PortalValues Leave225Barrel Leave225High HighBankBarrel
open Leave225Front LeaveSelector Leave225Selector Leave225OutputPorts LeaveReadoutFrame IntegerHigh
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave225FullArithmetic

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225RecordedParity
open Arithmetic IntegerPacket IntegerHigh SkywalkRails
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave225RecordedParity

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240FrontPrepare
open Arithmetic Partial RecordedQuantum PortalValues LeaveCompanion LeaveCompanion240
open Leave240Front Leave240FrontReady LeaveSelector Leave240Selector Leave240Hit
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave240FrontPrepare

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240FullArithmetic
open Arithmetic Partial LeaveCompanion LeaveCompanion240 PortalValues Leave240Barrel Leave240High HighBankBarrel
open Leave240Front LeaveSelector Leave240Selector Leave240OutputPorts LeaveReadoutFrame IntegerHigh
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave240FullArithmetic

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240RecordedParity
open Arithmetic IntegerPacket IntegerHigh SkywalkRails
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave240RecordedParity

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255FrontPrepare
open Arithmetic Partial RecordedQuantum PortalValues LeaveCompanion LeaveCompanion255
open Leave255Front Leave255FrontReady LeaveSelector Leave255Selector Leave255Hit
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave255FrontPrepare

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255FullArithmetic
open Arithmetic Partial LeaveCompanion LeaveCompanion255 PortalValues Leave255Barrel Leave255High HighBankBarrel
open Leave255Front LeaveSelector Leave255Selector Leave255OutputPorts LeaveReadoutFrame IntegerHigh
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave255FullArithmetic

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255RecordedParity
open Arithmetic IntegerPacket IntegerHigh SkywalkRails
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave255RecordedParity

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic IntegerPacket ArchivePortAction
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000
attribute [local irreducible] run measurementCount
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.after_encoded
namespace NativePack240
open ArchiveBoundary240
end NativePack240
namespace NativePack255
open ArchiveBoundary255
end NativePack255

end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket SkywalkRails ArchivePortAction
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
attribute [local irreducible] run measurementCount
theorem from_append {P Q:Program} {s:State} {t:List Bool} {prop:State→Prop}
    (after:prop (run Q (t.drop (measurementCount P)) (run P t s))) : prop (run (P++Q) t s):=by
  rwa [run_append,run_take]
namespace NativePack240
open ArchiveBoundary240
end NativePack240
namespace NativePack255
open ArchiveBoundary255
end NativePack255

end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225CoreCheckpoint
open Arithmetic Partial LeaveCompanion LeaveCompanion225 PortalValues Leave225Barrel Leave225High HighBankBarrel
open Leave225Front LeaveSelector Leave225Selector Leave225OutputPorts LeaveReadoutFrame IntegerHigh
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

open Leave225FullArithmetic Leave225Join Leave225Word

end ECDSAAdd.Entrant.StairPacket.Leave225CoreCheckpoint

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225FlagScratch
open Arithmetic Partial LeaveCompanion LeaveCompanion225 PortalValues Leave225Barrel Leave225High HighBankBarrel
open Leave225Front LeaveSelector Leave225Selector Leave225OutputPorts LeaveReadoutFrame IntegerHigh
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

open Leave225FullArithmetic Leave225Join
end ECDSAAdd.Entrant.StairPacket.Leave225FlagScratch

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225MaskCut
open Arithmetic Partial PortalValues LeaveCompanion LeaveCompanion225 Leave225InputScan Leave225Front
open LeaveReadoutFrame Leave225MaskThrough
set_option maxRecDepth 50000
set_option maxHeartbeats 2500000

end ECDSAAdd.Entrant.StairPacket.Leave225MaskCut

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225RecordedEvents
open Arithmetic IntegerPacket IntegerHigh SkywalkRails LeaveSelector
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave225RecordedEvents

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240CoreCheckpoint
open Arithmetic Partial LeaveCompanion LeaveCompanion240 PortalValues Leave240Barrel Leave240High HighBankBarrel
open Leave240Front LeaveSelector Leave240Selector Leave240OutputPorts LeaveReadoutFrame IntegerHigh
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

open Leave240FullArithmetic Leave240Join Leave240Word

end ECDSAAdd.Entrant.StairPacket.Leave240CoreCheckpoint

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240FlagScratch
open Arithmetic Partial LeaveCompanion LeaveCompanion240 PortalValues Leave240Barrel Leave240High HighBankBarrel
open Leave240Front LeaveSelector Leave240Selector Leave240OutputPorts LeaveReadoutFrame IntegerHigh
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

open Leave240FullArithmetic Leave240Join
end ECDSAAdd.Entrant.StairPacket.Leave240FlagScratch

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240MaskCut
open Arithmetic Partial PortalValues LeaveCompanion LeaveCompanion240 Leave240InputScan Leave240Front
open LeaveReadoutFrame Leave240MaskThrough
set_option maxRecDepth 50000
set_option maxHeartbeats 2500000

end ECDSAAdd.Entrant.StairPacket.Leave240MaskCut

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240RecordedEvents
open Arithmetic IntegerPacket IntegerHigh SkywalkRails LeaveSelector
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave240RecordedEvents

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255CoreCheckpoint
open Arithmetic Partial LeaveCompanion LeaveCompanion255 PortalValues Leave255Barrel Leave255High HighBankBarrel
open Leave255Front LeaveSelector Leave255Selector Leave255OutputPorts LeaveReadoutFrame IntegerHigh
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

open Leave255FullArithmetic Leave255Join Leave255Word

end ECDSAAdd.Entrant.StairPacket.Leave255CoreCheckpoint

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255FlagScratch
open Arithmetic Partial LeaveCompanion LeaveCompanion255 PortalValues Leave255Barrel Leave255High HighBankBarrel
open Leave255Front LeaveSelector Leave255Selector Leave255OutputPorts LeaveReadoutFrame IntegerHigh
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

open Leave255FullArithmetic Leave255Join
end ECDSAAdd.Entrant.StairPacket.Leave255FlagScratch

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255MaskCut
open Arithmetic Partial PortalValues LeaveCompanion LeaveCompanion255 Leave255InputScan Leave255Front
open LeaveReadoutFrame Leave255MaskThrough
set_option maxRecDepth 50000
set_option maxHeartbeats 2500000

end ECDSAAdd.Entrant.StairPacket.Leave255MaskCut

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255RecordedEvents
open Arithmetic IntegerPacket IntegerHigh SkywalkRails LeaveSelector
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave255RecordedEvents

end

section

namespace ECDSAAdd.Entrant.StairPacket.WideReference
open Arithmetic MappedCompressed Secp256k1
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
theorem outside_between {i q:Nat} (lo:i+16<q) (hi:q<1044) : ¬ Earlier i q:=by
  rintro ⟨t,ht,h|h⟩
  · change q=t+16 at h;(clear * - lo ht h; omega)
  · change q=1028+t+16 at h;omega
theorem outside_above {i q:Nat} (hi:1044+i≤q) : ¬ Earlier i q:=by
  rintro ⟨t,ht,h|h⟩
  · change q=t+16 at h;omega
  · change q=1028+t+16 at h;omega
/-- window390: the released wires of the stock B rail (`bTop(i)+1 .. 1043`) are clean in every domain state. The
archive scratch beyond the stock carry is hosted there (`Partial.scratchS`, loaders at 375 and 390). -/
theorem released_clear {i x p:Nat} (lo:257 ≤ i) (hi:i ≤ 509) {s:State} (dom:Domain i x p s) (q:Nat)
    (ql:1299-i≤q) (qh:q≤1043) : s.basis q=false:=by
  obtain ⟨ref,stage,link⟩:=leaves_reference i x p (by (clear * - lo hi; omega)) true s dom
  exact (link.2 _ (outside_between (by omega) (by (clear * - qh; omega)))).trans
    (ParkEndpoint.clear_above i lo hi true x p ref stage q ql qh)
theorem future_history {i j x p:Nat} (h:i≤j) (hj:j<512) {s:State} (dom:Domain i x p s) :
    s.basis (base (1028+j))=false:=by
  obtain ⟨ref,stage,link⟩:=leaves_reference i x p (by omega) true s dom
  have lim:1044+i≤base (1028+j):=by change 1044+i≤1028+j+16;omega
  exact (link.2 _ (outside_above lim)).trans (stock_history true x p i ref stage j h hj)
end ECDSAAdd.Entrant.StairPacket.WideReference

end

section

namespace ECDSAAdd.Entrant.StairPacket.WideReference
open Arithmetic MappedCompressed
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
/-- The carry and mirror bank `[1556,1812]` is clean in every domain state. -/
theorem domain_carry {i x p:Nat} (hi:i≤512) {raw:State} (dom:Domain i x p raw) (q:Nat) (low:1556≤q) (high:q≤1812) :
    raw.basis q=false:=by
  obtain ⟨ref,same,stage⟩:=dom
  have fields:=(W.compactSkywalkStage_fields_iff base _ i hi base_pool_nodup _).mp stage
  apply (same.2 q (outside_above (by omega))).trans
  apply (regValue_zero _ _).mp fields.2.2.2.2.2.1
  exact List.mem_map.mpr ⟨q-16,List.mem_range'_1.mpr (by omega),by change (q-16)+16=q;(clear * - low high; omega)⟩
/-- Block `j`'s history ports, pulled back to the frame before the block, are clean: before tick 257 they are the
stock history cells, from 257 on the placement sends them into the clean carry top `2069-t`. -/
theorem pulled_history {i x p:Nat} (j:Fin 26) (hs:i=StairPacket.start j) {raw:State} (dom:Domain i x p raw) :
    ∀r:Fin 15,raw.basis (OB5.sig (i-1) (windowNet j (IntegerPacket.ports (shape j) r).history))=false:=by
  intro r
  subst hs
  have hj:=j.isLt
  have hr:=r.isLt
  have st:StairPacket.start j=45+15*(j:Nat):=rfl
  have w:OB5.sig (StairPacket.start j-1) (windowNet j (IntegerPacket.ports (shape j) r).history)=
      (if StairPacket.start j+r.val<257 then 1044+(StairPacket.start j+r.val) else 2069-(StairPacket.start j+r.val):Nat):=by
    change OB5.sigNat (StairPacket.start j-1) (OB5.sigNat (StairPacket.start j+14) (StairPacket.start j+r.val+16+1028))=_
    unfold OB5.sigNat
    split_ifs <;> omega
  rw [w]
  split_ifs
  · have old:=future_history (j:=StairPacket.start j+r.val) (Nat.le_add_right _ _) (by omega) dom
    change raw.basis (1028+(StairPacket.start j+r.val)+16)=false at old
    rwa [show 1028+(StairPacket.start j+r.val)+16=1044+(StairPacket.start j+r.val) by (clear * -; omega)] at old
  · exact domain_carry (by (clear * - hj st; omega)) dom _ (by omega) (by omega)
end ECDSAAdd.Entrant.StairPacket.WideReference


end

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
open Arithmetic MappedCompressed IntegerPacket
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
attribute [local irreducible] run unrouted renameProgram archiveLoad240 archiveRestore240
end ECDSAAdd.Entrant.StairPacket.Partial

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket SkywalkRails ArchivePortAction
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
attribute [local irreducible] run measurementCount
namespace NativePack240
open ArchiveBoundary240
end NativePack240
namespace NativePack255
open ArchiveBoundary255
end NativePack255

end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225BeforeStore
open Arithmetic Partial LeaveCompanion LeaveCompanion225 PortalValues Leave225Barrel Leave225High HighBankBarrel
open Leave225Front LeaveSelector Leave225Selector Leave225OutputPorts LeaveReadoutFrame IntegerHigh
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave225BeforeStore

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240BeforeStore
open Arithmetic Partial LeaveCompanion LeaveCompanion240 PortalValues Leave240Barrel Leave240High HighBankBarrel
open Leave240Front LeaveSelector Leave240Selector Leave240OutputPorts LeaveReadoutFrame IntegerHigh
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave240BeforeStore

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255BeforeStore
open Arithmetic Partial LeaveCompanion LeaveCompanion255 PortalValues Leave255Barrel Leave255High HighBankBarrel
open Leave255Front LeaveSelector Leave255Selector Leave255OutputPorts LeaveReadoutFrame IntegerHigh
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave255BeforeStore

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack270
open Arithmetic MappedCompressed Secp256k1 IntegerPacket ArchivePortAction ArchiveBoundary270 ParkEndpoint Portal270Flag StairArchiveTrace SkywalkRails
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1024
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.NativePack270

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket SkywalkRails ArchivePortAction StairArchiveTrace StairArchiveRaw CodecBitSliceVerify
attribute [local irreducible] run measurementCount
def RowTruth (past:SkywalkNat.State) (g sg:Bool) (row:Nat) : Prop :=
  ∀q:Fin 20,(rawCol q).testBit row=letterBit (read ((SkywalkTrace.trace 15 (encode g sg past.u past.v)).drop 5) (q.val/2)) q

theorem row_truth (j:Fin 26) (ps:Ports) (chron:∀i:Fin 20,ps ⟨i,by omega⟩=nativeRawPort j i)
    (row:Nat) (past:SkywalkNat.State) (g sg:Bool) (before out:State)
    (rec:physicalCells j before=SkywalkTrace.trace 15 (encode g sg past.u past.v))
    (bk:∀i:Fin 23,out.basis (ps ⟨i,by (clear * -; omega)⟩)=before.basis (ps ⟨i,by omega⟩))
    (frame:Frame ps raw row out):RowTruth past g sg row:=by
  intro q
  let i:Fin 157:=⟨q,by omega⟩
  have eq:(rawCol q).testBit row=out.basis (ps i):=
    (congrArg (fun n:Nat=>n.testBit row) (io true true i).1).trans (frame i).symm
  have h:=native_raw_read j before q q.isLt
  change before.basis (nativeRawPort j q)=letterBit (read ((physicalCells j before).drop 5) (q.val/2)) q at h
  rw [rec] at h
  exact eq.trans ((bk ⟨q,by omega⟩).trans ((congrArg before.basis (chron q)).trans h))
namespace NativePack240
open ArchiveBoundary240
end NativePack240
namespace NativePack255
open ArchiveBoundary255
end NativePack255
end ECDSAAdd.Entrant.StairPacket

end

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativeJ
open Arithmetic MappedCompressed IntegerPacket ArchivePortAction CodecBitSliceVerify EnterProof PortalValues SkywalkRails Partial
set_option maxRecDepth 30000
set_option maxHeartbeats 4500000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-! NativeJ, part 3 (Tail10d9): what block `j`'s window keeps (`2 ≤ j ≤ 19`). -/

end ECDSAAdd.Entrant.StairPacket.NativeJ

end

-- ==== w4: build-w4b B2-b cleared_holes (b2b/Window_ClearedHoles.lean) ====
-- BEGIN build-w4b NativeJ.cleared_holes (B2-b part 4)
-- Window (w4r): after the NativeJ section holding `real_receipt` (par-c2, Window ~32538), before its `end`.
section

namespace ECDSAAdd.Entrant.StairPacket.NativeJ
open Arithmetic MappedCompressed IntegerPacket SkywalkRails EnterProof Partial ArchivePortAction
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] run measurementCount
end ECDSAAdd.Entrant.StairPacket.NativeJ

end
-- END build-w4b NativeJ.cleared_holes
-- ==== w4: end cleared_holes ====

section

namespace ECDSAAdd.Entrant.StairPacket.NativeJ
open Arithmetic Partial
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-! The leave of block `j` writes only inside par-c1's box (dadon's `NativePack{s}.writes/exterior`, which
decided 37 leave parts per block); generic from `Partial.leaveOps_box`. -/
end ECDSAAdd.Entrant.StairPacket.NativeJ


section

namespace ECDSAAdd.Entrant.StairPacket.WideReference
open Arithmetic MappedCompressed IntegerPacket Partial
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
attribute [local irreducible] run
/-- `OB5.sig i` fixes `q` when `q` is outside both moved intervals. Not an identity on `[1301,1556]`. -/
theorem sig_fixed {i : Nat} {q : Wire}
    (band : ¬(1301 ≤ (q : Nat) ∧ (q : Nat) ≤ 1044 + i))
    (mirror : ¬(2069 ≤ (q : Nat) + i ∧ (q : Nat) ≤ 1812)) : OB5.sig i q = q := by
  rw [OB5.sig_nat]
  unfold OB5.sigNat
  rw [if_neg]
  · intro h
    rcases h with h | h
    · exact band (by simpa only [Wire] using h)
    · exact mirror (by simpa only [Wire] using h)
/-- A-rail wires at or below 529 are never moved (`q ≤ 529`, tick `≤ start+14`). -/
theorem sig_rail (j : Fin 26) (q : Wire) (top : (q : Nat) ≤ 529) (i : Nat) (hi : i ≤ start j + 14) :
    OB5.sig i q = q := by
  have f := EnterJ.frame j
  refine sig_fixed ?_ ?_
  · intro h; simp only [Wire] at *; omega
  · intro h; simp only [Wire] at *; omega
end ECDSAAdd.Entrant.StairPacket.WideReference

end

section

namespace ECDSAAdd.Entrant.StairPacket.WideReference
open Arithmetic MappedCompressed
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
theorem incoming_free_A (i x p:Nat) (lim:i≤512) (raw:State) (domain:Domain i x p raw)
    (q:Nat) (lower:i+16<q) (upper:q<1044)
    (free:q∈(W.compactSkywalkSignPoolA base i).released ∨ (i+274≤q ∧ q<786)) :
    raw.basis q=false:=by
  obtain ⟨ref,match',stage⟩:=domain
  apply (match'.2 _ (outside_between lower upper)).trans
  rcases free with sign|later
  · exact stage.2.1 q sign
  · let j:=q-274
    have hj:i≤j ∧ j<512:=by dsimp [j];omega
    have eq:q=base (j+258):=by change q=j+258+16;dsimp [j];(clear * - lim upper later; omega)
    rw [eq]
    exact ((W.compactSkywalkStage_fields_iff base _ i lim base_pool_nodup _).mp stage).2.2.2.2.1 j hj.1 hj.2 |>.1
end ECDSAAdd.Entrant.StairPacket.WideReference

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativeJ
open Arithmetic MappedCompressed IntegerPacket ArchivePortAction Partial
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-! `NativePack{s}.tailTemps/tail_clean`, generic: after the window head, the wires above the anchored block
(`e0+9 ..`) are clean. From `s ≥ 270` the wires `2055-s..1812` hold the block's own history cells (windowNet
mirror), so the tail stops below them (dadon's 255: `1712..1799`). Late blocks' archive scratch reaches into the
tail; those wires are clean as unused code ports (`after_encoded`). -/
end ECDSAAdd.Entrant.StairPacket.NativeJ

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativeJ
open Arithmetic MappedCompressed IntegerPacket ArchivePortAction Partial
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-! `NativePack{s}.upperA/upper_clear`, generic: the A rail above the block's own ticks (`s+h+50 .. top`,
`top = min (s+30+R(s+14)) 529`, par-a's exact span top) is clean after the window head: the parked bank's A side is zeroed by the cut, the
wires above the bank (`s+R+16 ..`) are free in the stock domain. -/
end ECDSAAdd.Entrant.StairPacket.NativeJ

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativeFirstJ
open Arithmetic MappedCompressed IntegerPacket ArchivePortAction CodecBitSliceVerify EnterProof PortalValues SkywalkRails Partial
set_option maxRecDepth 30000
set_option maxHeartbeats 4500000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-! First-form window head (par-c2): what the first block's window keeps (pack only, no archive). -/
end ECDSAAdd.Entrant.StairPacket.NativeFirstJ

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativeFirstJ
open Arithmetic MappedCompressed IntegerPacket ArchivePortAction Partial
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-! First-form tail and upper rail (par-c2): as `NativeJ.tail_clean/upper_clear` without archive and pending
(the first block's `e0+6..8` are spare, so its tail starts at `e0+6`, dadon's 225: `1724..1812`). -/
end ECDSAAdd.Entrant.StairPacket.NativeFirstJ

end


section

namespace ECDSAAdd.Entrant.StairPacket.Leave225StoreCoordinates
open Arithmetic Partial LeaveCompanion LeaveCompanion225 PortalValues Leave225Barrel Leave225High HighBankBarrel
open Leave225Front LeaveSelector Leave225Selector Leave225OutputPorts LeaveReadoutFrame IntegerHigh Leave225Close
set_option maxRecDepth 50000
set_option maxHeartbeats 2500000

end ECDSAAdd.Entrant.StairPacket.Leave225StoreCoordinates

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240StoreCoordinates
open Arithmetic Partial LeaveCompanion LeaveCompanion240 PortalValues Leave240Barrel Leave240High HighBankBarrel
open Leave240Front LeaveSelector Leave240Selector Leave240OutputPorts LeaveReadoutFrame IntegerHigh Leave240Close
set_option maxRecDepth 50000
set_option maxHeartbeats 2500000

end ECDSAAdd.Entrant.StairPacket.Leave240StoreCoordinates

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255StoreCoordinates
open Arithmetic Partial LeaveCompanion LeaveCompanion255 PortalValues Leave255Barrel Leave255High HighBankBarrel
open Leave255Front LeaveSelector Leave255Selector Leave255OutputPorts LeaveReadoutFrame IntegerHigh Leave255Close
set_option maxRecDepth 50000
set_option maxHeartbeats 2500000

end ECDSAAdd.Entrant.StairPacket.Leave255StoreCoordinates

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack225
open Arithmetic MappedCompressed IntegerPacket EnterProof WideReference
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.NativePack225

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack240
open Arithmetic MappedCompressed IntegerPacket EnterProof WideReference
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.NativePack240

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack255
open Arithmetic MappedCompressed IntegerPacket EnterProof WideReference
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.NativePack255

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225StoreMapped
open Arithmetic Partial LeaveCompanion LeaveCompanion225 PortalValues Leave225Barrel Leave225High HighBankBarrel
open Leave225Front LeaveSelector Leave225Selector Leave225OutputPorts LeaveReadoutFrame IntegerHigh Leave225Close
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave225StoreMapped

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240StoreMapped
open Arithmetic Partial LeaveCompanion LeaveCompanion240 PortalValues Leave240Barrel Leave240High HighBankBarrel
open Leave240Front LeaveSelector Leave240Selector Leave240OutputPorts LeaveReadoutFrame IntegerHigh Leave240Close
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave240StoreMapped

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255StoreMapped
open Arithmetic Partial LeaveCompanion LeaveCompanion255 PortalValues Leave255Barrel Leave255High HighBankBarrel
open Leave255Front LeaveSelector Leave255Selector Leave255OutputPorts LeaveReadoutFrame IntegerHigh Leave255Close
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave255StoreMapped

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack270
open Arithmetic MappedCompressed Secp256k1 IntegerPacket ArchivePortAction ArchiveBoundary270
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
attribute [local irreducible] run
open ArchiveBoundary270 ParkEndpoint Portal270Flag Secp256k1 SkywalkRails StairArchiveTrace
end ECDSAAdd.Entrant.StairPacket.NativePack270

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack225
open Partial WideReference CodecBitSliceVerify
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
end ECDSAAdd.Entrant.StairPacket.NativePack225

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack240
open Partial WideReference CodecBitSliceVerify
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
end ECDSAAdd.Entrant.StairPacket.NativePack240

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack255
open Partial WideReference CodecBitSliceVerify
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
end ECDSAAdd.Entrant.StairPacket.NativePack255

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225HighZero
open Arithmetic Partial LeaveCompanion LeaveCompanion225 PortalValues Leave225Barrel Leave225High HighBankBarrel
open Leave225Front LeaveSelector Leave225Selector Leave225OutputPorts LeaveReadoutFrame IntegerHigh
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

open Leave225FullArithmetic Leave225Word Leave225Join Leave225Close
end ECDSAAdd.Entrant.StairPacket.Leave225HighZero

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225PostReady
open Arithmetic Partial LeaveCompanion LeaveCompanion225 PortalValues Leave225Barrel Leave225High HighBankBarrel
open Leave225Front LeaveSelector Leave225Selector Leave225OutputPorts LeaveReadoutFrame IntegerHigh Leave225Close
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave225PostReady

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240HighZero
open Arithmetic Partial LeaveCompanion LeaveCompanion240 PortalValues Leave240Barrel Leave240High HighBankBarrel
open Leave240Front LeaveSelector Leave240Selector Leave240OutputPorts LeaveReadoutFrame IntegerHigh
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

open Leave240FullArithmetic Leave240Word Leave240Join Leave240Close
end ECDSAAdd.Entrant.StairPacket.Leave240HighZero

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240PostReady
open Arithmetic Partial LeaveCompanion LeaveCompanion240 PortalValues Leave240Barrel Leave240High HighBankBarrel
open Leave240Front LeaveSelector Leave240Selector Leave240OutputPorts LeaveReadoutFrame IntegerHigh Leave240Close
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave240PostReady

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255HighZero
open Arithmetic Partial LeaveCompanion LeaveCompanion255 PortalValues Leave255Barrel Leave255High HighBankBarrel
open Leave255Front LeaveSelector Leave255Selector Leave255OutputPorts LeaveReadoutFrame IntegerHigh
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

open Leave255FullArithmetic Leave255Word Leave255Join Leave255Close
end ECDSAAdd.Entrant.StairPacket.Leave255HighZero

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255PostReady
open Arithmetic Partial LeaveCompanion LeaveCompanion255 PortalValues Leave255Barrel Leave255High HighBankBarrel
open Leave255Front LeaveSelector Leave255Selector Leave255OutputPorts LeaveReadoutFrame IntegerHigh Leave255Close
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

end ECDSAAdd.Entrant.StairPacket.Leave255PostReady

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket EnterProof WideReference
set_option maxRecDepth 25000
set_option maxHeartbeats 2500000
attribute [local irreducible] run
namespace NativePack225
end NativePack225
namespace NativePack240
end NativePack240
namespace NativePack255
end NativePack255

end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Roundtrip
open Arithmetic Partial LeaveCompanion LeaveCompanion225 PortalValues Leave225Barrel Leave225High HighBankBarrel
open Leave225Front LeaveSelector Leave225Selector Leave225OutputPorts LeaveReadoutFrame IntegerHigh Leave225Close
attribute [local irreducible] run SkywalkNat.step
end ECDSAAdd.Entrant.StairPacket.Leave225Roundtrip

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Whole
open Arithmetic Partial LeaveCompanion LeaveCompanion225 PortalValues Leave225Barrel Leave225High HighBankBarrel
open Leave225Front LeaveSelector Leave225Selector Leave225OutputPorts LeaveReadoutFrame IntegerHigh Leave225Close
open Leave225Relocated StairArchiveTrace
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave225Whole

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Roundtrip
open Arithmetic Partial LeaveCompanion LeaveCompanion240 PortalValues Leave240Barrel Leave240High HighBankBarrel
open Leave240Front LeaveSelector Leave240Selector Leave240OutputPorts LeaveReadoutFrame IntegerHigh Leave240Close
attribute [local irreducible] run SkywalkNat.step
end ECDSAAdd.Entrant.StairPacket.Leave240Roundtrip

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Whole
open Arithmetic Partial LeaveCompanion LeaveCompanion240 PortalValues Leave240Barrel Leave240High HighBankBarrel
open Leave240Front LeaveSelector Leave240Selector Leave240OutputPorts LeaveReadoutFrame IntegerHigh Leave240Close
open Leave240Relocated StairArchiveTrace
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave240Whole

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Roundtrip
open Arithmetic Partial LeaveCompanion LeaveCompanion255 PortalValues Leave255Barrel Leave255High HighBankBarrel
open Leave255Front LeaveSelector Leave255Selector Leave255OutputPorts LeaveReadoutFrame IntegerHigh Leave255Close
attribute [local irreducible] run SkywalkNat.step
end ECDSAAdd.Entrant.StairPacket.Leave255Roundtrip

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Whole
open Arithmetic Partial LeaveCompanion LeaveCompanion255 PortalValues Leave255Barrel Leave255High HighBankBarrel
open Leave255Front LeaveSelector Leave255Selector Leave255OutputPorts LeaveReadoutFrame IntegerHigh Leave255Close
open Leave255Relocated StairArchiveTrace
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

end ECDSAAdd.Entrant.StairPacket.Leave255Whole

end

section

namespace ECDSAAdd.Entrant.StairPacket.WideReference
open Arithmetic MappedCompressed
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
attribute [local irreducible] run
theorem full_carry (i n x p:Nat) (lim:i+n≤512) (good:Bounds x p) (raw:State) (domain:Domain i x p raw)
    (m:List Bool) (q:Nat) (low:1556≤q) (high:q≤1812) :
    (run (span i n) m raw).basis q=false:=by
  obtain ⟨ref,match',stage⟩:=domain
  have finish:=full_span i n x p lim good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime ref m stage
  have fields:=(W.compactSkywalkStage_fields_iff base _ (i+n) lim base_pool_nodup _).mp finish
  have outside:=outside_above (q:=q) (i:=i) (by omega)
  have link:=fixed_span i i n (Nat.le_refl _) lim raw ref m match'
  apply (link.2 q outside).trans
  apply (regValue_zero _ _).mp fields.2.2.2.2.2.1
  exact List.mem_map.mpr ⟨q-16,List.mem_range'_1.mpr (by (clear * - low high; omega)),by change (q-16)+16=q;(clear * - low high; omega)⟩
theorem carry_origin {i upper x p:Nat} (limit:i+15≤512) (upper_ok:upper≤1812) (good:Bounds x p) (raw history:State)
    (domain:Domain i x p raw)
    (fixed:∀q:Nat,1556≤q → q≤upper → OB5.sig (i+14) q=q)
    (q:Nat) (low:1556≤q) (high:q≤upper) : (origin i raw history).basis q=false:=by
  have clear:q∉sites i:=by
    intro hit
    have old:=(mem_sites (by omega) q).mp hit
    rw [fixed _ low high] at old
    have top:=old_bound i
    obtain ⟨r,_,lt,h|h⟩:=old_cell old <;> (clear * - limit upper_ok low high top lt h; linarith)
  rw [outside i raw history q clear,fixed _ low high]
  exact full_carry i 15 x p limit good raw domain [] q low (Nat.le_trans high upper_ok)
end ECDSAAdd.Entrant.StairPacket.WideReference

end

section

namespace ECDSAAdd.Entrant.StairPacket.WideReference
open Arithmetic MappedCompressed
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
attribute [local irreducible] run
/-- Every wire block `s`'s 15 reference ticks may touch (the exact footprint of `span s 15`): the A rail up to the
extension wire `s+30+W(s+14)` of tick `s+14` (`s+288` on the 258-wide rails before 225, `s+287` at 225 and 240, `529`
from 255 on), the B rail to `785+W(s)` (`1043` before 225, `1042` up to 256, `1298-s` after), the carry bank up to
`min 1812 (2069-s)` (the older moved history slots `[2070-s,1812]` stay outside), and the history cells
`s+1044 .. s+1058`. Matches par-c1's `leaveBox`. -/
def Box (s q:Nat):Prop :=
  (s+15≤q ∧ q≤s+30+W.narrowSkywalkRouteWidth (s+14) ∧ q≤529) ∨ (786≤q ∧ q≤785+W.narrowSkywalkRouteWidth s) ∨
  (1556≤q ∧ q≤1812 ∧ q+s≤2069) ∨ (1044+s≤q ∧ q<1059+s)
instance (s q:Nat) : Decidable (Box s q):=by unfold Box;infer_instance
/-- The route width of tick `k` in closed form: 258 before 225, 257 up to 256, `513-k` after. -/
theorem route_width (k:Nat) (hk:k≤510) :
    (k<225 ∧ W.narrowSkywalkRouteWidth k=258) ∨ (225≤k ∧ k≤256 ∧ W.narrowSkywalkRouteWidth k=257) ∨
    (257≤k ∧ W.narrowSkywalkRouteWidth k=513-k) := by
  have h:W.narrowSkywalkRouteWidth k=min (min 258 (514-k) - (min 1 (511-k) - min 1 (256-k))) (257 + min 1 (225-k)):=by
    unfold W.narrowSkywalkRouteWidth;rfl
  generalize W.narrowSkywalkRouteWidth k=n at h ⊢
  rw [Nat.min_def,Nat.min_def,Nat.min_def,Nat.min_def,Nat.min_def] at h
  split_ifs at h <;> omega
/-- The route width in `railP`'s form (par-b/par-c1), so `railP k=W.narrowSkywalkRouteWidth k` is `(route_eq k hk).symm`
after unfolding `railP`. -/
theorem route_eq (k:Nat) (hk:k≤510) : W.narrowSkywalkRouteWidth k=(if k<225 then 258 else if k<257 then 257 else 513-k) := by
  rcases route_width k hk with ⟨a,h⟩|⟨a,b,h⟩|⟨a,h⟩ <;> rw [h] <;> split_ifs <;> omega
theorem box_away {s:Nat} (lo:0<s) (hi:s+15≤511) {q:Wire} (out:¬Box s q) : ∀a<15,¬RawRead (s+a) q := by
  intro a ha hit
  apply out
  have pos:s+a≠0:=by omega
  have w:=route_width (s+a) (by omega)
  have w':=route_width (s+14) (by omega)
  have w0:=route_width s (by omega)
  unfold RawRead at hit
  simp only [W.compactSkywalkTickPreWidth,skywalkPoolPreviousId,if_neg pos,base,Wire] at hit
  unfold Box
  omega
/-- `exterior_origin` for every block start `s` of the window range: outside `Box s`, the window's snapshot agrees
with the reference origin wherever it agrees with the pre-block state. Outside `Box s` the placements before and after
the block agree, and their common image is again outside `Box s`, which the reference ticks leave alone; this covers
the band `[1301,1043+s]` and the older moved slots `[2070-s,1812]` too. -/
theorem box_origin {s:Nat} (lo:1≤ s) (hi:s≤420) {q:Wire} (out:¬Box s q) (raw history:State)
    (same:q∉sites s → history.basis q=(pullState (OB5.sig (s-1)) raw).basis q) :
    history.basis q=(origin s raw history).basis q:=by
  by_cases h:q∈sites s
  · exact (inside s raw history q h).symm
  rw [same h,outside s raw history q h]
  change raw.basis (OB5.sig (s-1) q)=_
  have box:=out
  unfold Box at box
  have w0:=route_width s (by omega)
  have agree:OB5.sig (s-1) q=OB5.sig (s+14) q:=by
    rw [OB5.sig_nat,OB5.sig_nat]
    unfold OB5.sigNat
    split_ifs <;> first | rfl | omega
  have away:¬Box s (OB5.sig (s+14) q):=by
    rw [OB5.sig_nat]
    unfold Box OB5.sigNat
    split_ifs <;> omega
  rw [agree,span_unchanged s 15 _ (by omega) (box_away (by omega) (by (clear * - lo hi; omega)) away)]
/-- `box_origin` at block `j`. -/
theorem box_origin_j (j:Fin 26) {q:Wire} (out:¬Box (StairPacket.start j) q) (raw history:State)
    (same:q∉sites (StairPacket.start j) → history.basis q=(pullState (OB5.sig (StairPacket.start j-1)) raw).basis q) :
    history.basis q=(origin (StairPacket.start j) raw history).basis q:=
  box_origin (by have h:=j.isLt;change 1≤45+15*(j:Nat);omega) (by have h:=j.isLt;change 45+15*(j:Nat)≤420;omega)
    out raw history same
end ECDSAAdd.Entrant.StairPacket.WideReference


end

-- ==== w4: step 8: proof-q1542 nj/src/NJ/Two.lean (NativeJ.admin_outside, agree_origin keyed on firstBlock) ====
section

namespace ECDSAAdd.Entrant.StairPacket.NativeJ
open Arithmetic MappedCompressed IntegerPacket ArchivePortAction Partial
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-! `NativePack{s}.agree_origin` for an interior block, on wires `OB5.sig (s+14)` does not move.
    The band `[1301,1044+s+14]` is excluded by `still`: `sig` is not the identity there.
    Comparison is `box_origin_j`; the unmoved frame is `sig_fixed`. -/
/-! The first block of the window (`WideReference.firstBlock`) keeps only the last five stock ticks in
    `oldSites`, so the `rawHead`/`support` wires of the ten ticks before those are in neither `Box` nor `sites`.
    Every other block has the full 15. -/
end ECDSAAdd.Entrant.StairPacket.NativeJ

end

section

namespace ECDSAAdd.Entrant.StairPacket.WideReference
open Arithmetic MappedCompressed
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
end ECDSAAdd.Entrant.StairPacket.WideReference

end

-- a relocation leaves every wire that no move mentions in place (used by the `routed` proofs).
theorem ECDSAAdd.Entrant.WSlimV3.source_fix (xs : List (Nat × Nat)) (q : Nat)
    (h1 : q ∉ xs.map Prod.fst) (h2 : q ∉ xs.map Prod.snd) :
    ECDSAAdd.Entrant.StairPacket.LeaveRelocation.source xs q = q := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h1 h2
    have e : ECDSAAdd.Entrant.StairPacket.LeaveRelocation.source (p :: ps) q =
        ECDSAAdd.Entrant.StairPacket.LeaveRelocation.flip p.1 p.2
          (ECDSAAdd.Entrant.StairPacket.LeaveRelocation.source ps q) := rfl
    rw [e, ih h1.2 h2.2]
    unfold ECDSAAdd.Entrant.StairPacket.LeaveRelocation.flip
    rw [if_neg h1.1, if_neg h2.1]
namespace ECDSAAdd.Entrant.WSlimV3
/-- `source xs q = q` is decided without evaluating `source` when no move mentions `q` -/
scoped instance (priority := high) decSourceFix (xs : List (Nat × Nat)) (q : Nat) :
    Decidable (ECDSAAdd.Entrant.StairPacket.LeaveRelocation.source xs q = q) :=
  if h : q ∉ xs.map Prod.fst ∧ q ∉ xs.map Prod.snd then isTrue (source_fix xs q h.1 h.2)
  else Nat.decEq _ _
end ECDSAAdd.Entrant.WSlimV3

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225BoundaryClean
open Arithmetic Partial LeaveCompanion LeaveCompanion225 PortalValues Leave225Barrel Leave225High HighBankBarrel
open Leave225Front LeaveSelector Leave225Selector Leave225OutputPorts LeaveReadoutFrame IntegerHigh Leave225Close
open Leave225Relocated StairArchiveTrace
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

open Leave225Word

end ECDSAAdd.Entrant.StairPacket.Leave225BoundaryClean

end
end
-- ==== w4: step 6: par-c3 Reloc, Wide, Adm, Rel (scratch-real) ====
-- ---- w4 step 6: ParC3/Reloc.lean ----

/-! par-c3: closed form of the leave's relocation `LeaveRelocation.source (movesP s)` for every window block
(replaces dadon's per-block decides `Leave{s}Relocated.upperMap` and the `routed` part of `Leave{s}BoundaryClean`).

`movesP s` = the bank pairs `(a i, d i)`, `i < n = wpP (s+15) - 3`, then six flag pairs. With `D0 = 805 + sbP (s+15)`:
`d i = D0 + i` (the next tick's B words) and `a i = bankW s (L+i)`, which is `D0 + 15 + i` on the B branch
(`L + i < wpP s`) and a pool wire `1598..1612` after it. So the bank pairs form a shift chain of step 15:
`source (D0 + i) = a i` and, for the `a i` that are not a `d` (freed B top, pool), `source (a i) = D0 + i % 15`. -/

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated
open Partial LeaveRelocation
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.flip_ne
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.flip_fst
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.flip_snd
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.src_succ
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.src_untouched
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.src_above
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.bankPair
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.flagPairs
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.moves_split
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.chain_geo
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.src_d
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.src_chain
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.src_top
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.src_flags
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.src_out
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.upperMapB
end ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated

end

-- ---- w4 step 6: ParC3/Wide.lean ----

/-! par-c3: generic `Leave{s}WideWords` (Tail10d9): where the next tick's stock rails (`L`, tick s+15) and the block's
short rails (`shortL`) sit, and what they read. dadon decides `shortMapping` (Fin 144) and `wideMapping` (Fin 257)
per block; here both are closed forms (`IntegerPacket.ports` and `W.compactSkywalkTick_a/_b`). -/

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.WideWords
open Arithmetic MappedCompressed PortalValues LeaveSignedCoordinates Partial
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.WideWords.L
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.WideWords.shortL
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.WideWords.width
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.WideWords.wideMapping
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.WideWords.shortMapping
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.WideWords.wide
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.WideWords.short
end ECDSAAdd.Entrant.StairPacket.LeaveJ.WideWords

end

-- ---- w4 step 6: ParC3/Adm.lean ----

/-! par-c3: generic `Leave{s}Admission` (Tail10d9), part 1: the numeric envelope, the native carry, the admission
geometry and `assemble`, for every window block `j ∈ [1,21]` (s = 90..390).

dadon's `actualNumbers` uses the tick-independent envelope `u+v ≤ 2^256+2^255`. That gives `room` only while the
rail is at least 257 wide (s < 257). From 257 on (R = 513-s) it uses the product bound instead: with `x.Coprime p`,
either u = 0 and v = 1, or `u+v ≤ uv+1 ≤ 2^(512-s)`. So the generic `actualNumbers` takes `good : Bounds x p`. -/

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial SkywalkNat
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-- The true walk's sum from the first tick on: `u+v ≤ 2^256+2^255` (dadon's `after_first`). -/
theorem sum_early (x p t : Nat) (hx : x < 2^256) (hp : p < 2^256) (ht : 1 ≤ t) :
    (step^[t] (init x p)).u + (step^[t] (init x p)).v ≤ 2^256 + 2^255 := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by (clear * - ht; omega)⟩
  have h : (step^[k+1] (init x p)).u + (step^[k+1] (init x p)).v ≤ 2^256 + 2^256/2 :=
    LeaveBankEnvelope.after_first x p (2^256) hx.le hp.le k
  have e : (2:Nat)^256/2 = 2^255 := by norm_num
  rw [e] at h
  exact h

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.sum_late
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.terminal_fit
namespace Admission

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Admission.Numeric
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Admission.flags
end Admission

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.native_carryJ
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.sig_carry
namespace Admission

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Admission.Inputs
end Admission

end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

-- ==== w4: build-w4b B2-b admitted (b2b/Window_Admitted.lean) ====
-- BEGIN build-w4b NativeJ.admitted (B2-b part 4)
-- Window (w4r): after par-c3's `LeaveJ.Admission` sections (Window ~36063, before `namespace ...WideReference`).
section

namespace ECDSAAdd.Entrant.StairPacket.NativeJ
open Arithmetic MappedCompressed IntegerPacket SkywalkRails EnterProof Partial ArchivePortAction
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] run measurementCount
end ECDSAAdd.Entrant.StairPacket.NativeJ

end
-- END build-w4b NativeJ.admitted
-- ==== w4: end admitted ====

-- ==== w4: build-w4b B2-b from_domain (b2b/Window_FromDomain.lean) ====
-- BEGIN build-w4b NativeJ.from_domain (B2-b part 4)
-- Window (w4r): right after build-w4b's NativeJ.admitted section.
section

namespace ECDSAAdd.Entrant.StairPacket.NativeJ
open Arithmetic MappedCompressed IntegerPacket SkywalkRails EnterProof Partial ArchivePortAction WideReference
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] run SkywalkNat.step measurementCount
end ECDSAAdd.Entrant.StairPacket.NativeJ

end
-- END build-w4b NativeJ.from_domain
-- ==== w4: end from_domain ====

-- ---- w4 step 6: ParC3/Rel.lean ----

/-! par-c3: generic `Leave{s}ReleasedOrigin` (Tail10d9; dadon has it at 255 only, build-window2 at 210).
The wires a block hands back to the stock layout when the rail narrows from `R(s)` to `R(s+15)` (A top wire,
B top band) and the sig-moved band `[1301, s+1058]` are clean in the reference `origin`.
Needs par-a's WideReference (`sites` in the `OB5.sig (i+14)` frame, `mem_sites`, `old_cell`, `old_bound`). -/

section

namespace ECDSAAdd.Entrant.StairPacket.WideReference
open Arithmetic MappedCompressed
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 2500000
attribute [local irreducible] run

/-- par-a's `band_origin`, widened from `1043+i` to `1058+i` (the block's own sig-moved history cells, dadon's
255 mirror case `1301..1313`). -/
theorem band_origin_wide {i x p : Nat} (limit : i+15 ≤ 512) (good : Bounds x p) (raw history : State)
    (domain : Domain i x p raw) (q : Nat) (low : 1301 ≤ q) (high : q ≤ 1058+i) :
    (origin i raw history).basis q = false := by
  have map : OB5.sig (i+14) q = (3113-q:Nat) := by
    unfold OB5.sig
    rw [if_pos (by (try simp only [Wire]); omega)]
  have clear : q ∉ sites i := by
    intro hit
    have old := (mem_sites (by (clear * - limit; omega)) q).mp hit
    rw [map] at old
    have top := old_bound i
    obtain ⟨r, _, lt, h|h⟩ := old_cell old <;> omega
  rw [outside i raw history q clear, map]
  exact full_carry i 15 x p limit good raw domain [] _ (by omega) (by omega)

/-- The released part of the A pool of tick `t`: `t+16+R(t) .. t+273`. -/
theorem poolA_released (t q : Nat) (hn : W.narrowSkywalkRouteWidth t ≤ 258)
    (lo : t + 16 + W.narrowSkywalkRouteWidth t ≤ q) (hi : q < t + 274) :
    q ∈ (W.compactSkywalkSignPoolA base t).released := by
  have e := wireBlock_append base t (W.narrowSkywalkRouteWidth t) (258 - W.narrowSkywalkRouteWidth t)
  rw [show W.narrowSkywalkRouteWidth t + (258 - W.narrowSkywalkRouteWidth t) = 258 by omega] at e
  show q ∈ (skywalkPoolA base t).drop (W.narrowSkywalkRouteWidth t)
  unfold skywalkPoolA
  rw [← e, List.drop_left' (wireBlock_length _ _ _)]
  refine List.mem_map.mpr ⟨q - 16, List.mem_range'_1.mpr ⟨by omega, by omega⟩, ?_⟩
  unfold base; ((try unfold Wire at *); omega)

/-- The released part of the B pool of tick `t`: `786+R(t) .. 1043`. -/
theorem poolB_released (t q : Nat) (hn : W.narrowSkywalkRouteWidth t ≤ 258)
    (lo : 786 + W.narrowSkywalkRouteWidth t ≤ q) (hi : q < 1044) :
    q ∈ (W.compactSkywalkSignPoolB base t).released := by
  have e := wireBlock_append base 770 (W.narrowSkywalkRouteWidth t) (258 - W.narrowSkywalkRouteWidth t)
  rw [show W.narrowSkywalkRouteWidth t + (258 - W.narrowSkywalkRouteWidth t) = 258 by (clear * - hn; omega)] at e
  show q ∈ (skywalkPoolB base).drop (W.narrowSkywalkRouteWidth t)
  unfold skywalkPoolB
  rw [← e, List.drop_left' (wireBlock_length _ _ _)]
  refine List.mem_map.mpr ⟨q - 16, List.mem_range'_1.mpr ⟨by omega, by omega⟩, ?_⟩
  unfold base; ((try unfold Wire at *); omega)

/-- A wire released by the stock pools at tick `i+15` (and outside the old history) is clean in `origin i`. -/
theorem pool_origin {i x p : Nat} (limit : i+15 ≤ 512) (good : Bounds x p) (raw history : State)
    (dom : Domain i x p raw) (q : Nat) (hq1 : i + 31 ≤ q) (hq2 : q < 1044)
    (rel : q ∈ (W.compactSkywalkSignPoolA base (i+15)).released ∨ q ∈ (W.compactSkywalkSignPoolB base (i+15)).released) :
    (origin i raw history).basis q = false := by
  have ident : OB5.sig (i+14) q = q := by
    unfold OB5.sig; rw [if_neg (by (try simp only [Wire] at *); omega)]
  have clear : q ∉ sites i := by
    intro hit
    have old := (mem_sites (by (clear * - limit; omega)) q).mp hit
    rw [ident] at old
    have top := old_bound i
    obtain ⟨r, _, lt, h|h⟩ := old_cell old <;> ((try unfold Wire at *); omega)
  rw [outside i raw history q clear, ident]
  obtain ⟨reference, same, stage⟩ := dom
  have finish := full_span i 15 x p limit good.positive good.nonzero good.odd good.cap good.gap good.small
    good.coprime reference [] stage
  have offHist : ¬ Earlier i q := outside_between (by (clear * - hq1; omega)) (by omega)
  have link := fixed_span i i 15 (Nat.le_refl _) limit raw reference [] same
  apply (link.2 q offHist).trans
  rcases rel with a | b
  · exact finish.2.1 q a
  · exact finish.2.2 q b

end ECDSAAdd.Entrant.StairPacket.WideReference

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.ReleasedOrigin
open Arithmetic MappedCompressed WideReference Partial
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false

/-- dadon's `Leave{s}ReleasedOrigin.releasedSite`: the A wire and B band freed when the rail narrows from `R(s)` to
`R(s+15)`, the sig-moved band `[1301, s+1058]`, and (window390, blocks 375 and 390) the released B-rail wires
`[1302-s, 933]` that host the archive scratch beyond the stock carry: used by the block's loader, blank after it and
clean in the stock state. 210: {498, 1043}; 225, 240: {}; 255: {529, 1029..1042, 1301..1313}. -/
def releasedSite (j : Fin 26) (q : Nat) : Prop :=
  (railP (start j + 15) < railP (start j) ∧ q = start j + 31 + railP (start j + 15)) ∨
  (785 + railP (start j + 15) < q ∧ q ≤ 785 + railP (start j)) ∨ (1301 ≤ q ∧ q ≤ 1058 + start j) ∨
  (369 ≤ start j ∧ 1302 ≤ q + start j ∧ q ≤ 933)
instance (j : Fin 26) (q : Nat) : Decidable (releasedSite j q) := by unfold releasedSite; infer_instance

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.ReleasedOrigin.released
end ECDSAAdd.Entrant.StairPacket.LeaveJ.ReleasedOrigin

end

-- ==== w4: step 10: P2 leave chain (proof-q1542 Fam8..11, Dest, Wrap1..7; build-w4b Records, PreservedA/B, EndWords) ====
-- ---- w4 step 10: proof-q1542/win/src/ParC1/Fam8.lean (md5 e738bba82905) ----

/-! par-c1: generic leave families, batch 8: the full arithmetic (dadon's `Leave{s}FullArithmetic`, cut 0..2318 =
entry ++ body ++ companion restore). -/

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror SkywalkNat IntegerHigh Shadow LeaveSelector
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.entry_dest
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.entry_keep
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.fullProgram
/-! FlagScratch (dadon's `Leave{s}FlagScratch`). -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.pendingPairs
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.clearFlagPairs
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.flagTargets
end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

-- ---- w4 step 10: proof-q1542/win/src/ParC1/Fam9.lean (md5 4191811e3865) ----

/-! par-c1: generic leave families, batch 9: the StoreMapped segment as dadon's gadgets (pending threshold, nextU,
clear-flag latch), the scanned output register, and the readout of the next flag (dadon's `LeaveCompanion{s}`
pending/clearFlag parts, `Leave{s}OutputPorts.outputRegisters`, `Leave{s}Readout`, `Leave{s}NextFlagTruth`). -/

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror PortalAnd SkywalkNat IntegerHigh Shadow LeaveCompanion
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

/-! Gate-level chains are dadon's `PortalAnd.chain`. -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.forward_xsG
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.forward_cons'
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.forward_nil'
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.forward_chainG
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.sites_perm
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.pending_fst
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.forward_chainG0
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.clearFlag_fst
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.storeMapped_parts
/-! The scanned output register (dadon's `OutputPorts.scanned`, `outputRegisters` high part). -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.scanned
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.scanned_eq
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.outputScanned
/-! The pending threshold (dadon's `LeaveCompanion{s}.pending_three`). -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.pending_layout
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.pending_three
end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

-- ---- w4 step 10: proof-q1542/win/src/ParC1/Fam10.lean (md5 2ddd74c9a921) ----

/-! par-c1: generic leave families, batch 10: the tail flags (dadon's `Leave{s}NextFlagTruth`, the clear-flag latch
and nextU of `LeaveCompanion{s}`, `Leave{s}TailFlags`). The StoreMapped segment is `threshold ++ nextU ++ latch`
(`storeMapped_parts`). -/

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror PortalAnd SkywalkNat IntegerHigh Shadow LeaveCompanion
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

/-! NextFlagTruth. -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.nextFlag_value
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.nextFlag_orientation
/-! nextU and the clear-flag latch. -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.nextU_run
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.clearFlag_layout
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.clearFlag_digits
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.clearFlag_value
/-! TailFlags (dadon's `Leave{s}TailFlags.result`: the StoreMapped segment). -/

end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

-- ---- w4 step 10: proof-q1542/win/src/ParC1/Fam11.lean (md5 7795c5b1a450) ----

/-! par-c1: generic leave families, batch 11: the mask through the full arithmetic and the leave up to the store
(dadon's `Leave{s}MaskThrough`, `Leave{s}MaskCut`, `Leave{s}BeforeStore`). The mask interior's destinations are
generic (the companion erase/restore are forwards of `addG` gate lists); no new decide. -/

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror SkywalkNat IntegerHigh Shadow LeaveSelector
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

/-! MaskThrough. -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.beforeOpen
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.interior
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.full_split
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.erase_gates
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.restoreG
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.restore_gates
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.compT
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.erase_dest
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.restore_dest
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.interior_dest
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.interior_layout
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.mask_wires
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.maskThrough_released
/-! MaskCut. -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.head_state
/-! BeforeStore. -/

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.live_away
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.smallM_away
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.flagTargets_away
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.beforeStoreProgram
end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

-- ---- w4 step 10: proof-q1542/win/src/ParC1/Dest.lean (md5 ddb6001208ec) ----

/-! par-c1: operand footprint of the leave avoiding the stock words (for par-c3's BoundaryRails/HighZero): every operand
(so every destination) of `leaveOps s` lies in `leaveBox s` and outside the A low words `[s+31, a0-1)`, the B low words
`[786, b0-1)` and the A high words `[a0+18, 785]`, the wire `s+15`, and the raw history band `[1301, s+1058]`
(the moved cells are in the scratch range). -/

section

namespace ECDSAAdd.Entrant.StairPacket.Partial
open GateMirror
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

/-! The box is five plain intervals. Each is proved once; everything below goes through them. -/

theorem rail14 (s : Nat) : railP (s+15) ≤ railP (s+14) := by unfold railP; split_ifs <;> omega





theorem allW_iff_flat2 {P : Wire → Prop} {gs : List Gate} : AllW P gs ↔ ∀ q ∈ gs.flatMap Gate.wires, P q := by
  constructor
  · intro h q hq; obtain ⟨g, hg, hq⟩ := List.mem_flatMap.mp hq; exact h g hg q hq
  · intro h g hg q hq; exact h q (List.mem_flatMap.mpr ⟨g, hg, hq⟩)



section Main


end Main

end ECDSAAdd.Entrant.StairPacket.Partial

end

-- ---- w4 step 10: proof-q1542/win/src/ParC1/Wrap2.lean (md5 2da707d26ae1) ----

/-! par-c1 real wrappers, part 2: `LeaveJ.CoreCheckpoint` (dadon's `Leave{s}CoreCheckpoint`), with the statements of
`WrapStub.lean`. The checkpoint program is `leaveHeadOps` = entry ++ body (cut 2260 of the leave). -/

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror SkywalkNat IntegerHigh Shadow LeaveSelector
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.head_eq
namespace CoreCheckpoint

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.CoreCheckpoint.program
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.CoreCheckpoint.rawSites
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.CoreCheckpoint.magSites
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.CoreCheckpoint.targets
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.CoreCheckpoint.raw_range
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.CoreCheckpoint.oracle
end CoreCheckpoint

end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

-- ---- w4 step 10: proof-q1542/win/src/ParC1/Wrap3.lean (md5 bcf27c88e053) ----

/-! par-c1 real wrappers, part 3: the programs of the later families (`Routed.body`, `FullArithmetic.program`,
`BeforeStore.program`, `StoreMapped.program`), `BeforeStore.result`, and `LeaveJ.Roundtrip.result` (dadon's
`Leave{s}Roundtrip.result`): the leave is undone by its mirror. Statements as in `WrapStub.lean`.

The Mirror (`Partial.leave_inverts`) asks for two facts on the run from `s`: the five core wires are clean after the
head (`CoreCheckpoint.oracle`), and wire 1556 is clean after the head and the mid segment. The second one is read off
`beforeStore_result` (1556 is cleared by the clear-flag latch); the low close that follows never writes 1556. -/

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror SkywalkNat IntegerHigh Shadow LeaveSelector
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

namespace Routed
end Routed

namespace FullArithmetic
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.FullArithmetic.program
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.FullArithmetic.restoreShape
end FullArithmetic

namespace BeforeStore
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.BeforeStore.program
end BeforeStore

namespace StoreMapped
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.StoreMapped.program
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.StoreMapped.program_eq
end StoreMapped

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.lowClose_keeps
namespace Roundtrip
end Roundtrip

end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

-- ---- w4 step 10: proof-q1542/win/src/ParC1/Wrap4.lean (md5 124873e32f6b) ----

/-! par-c1 real wrappers, part 4: `LeaveJ.Close` (dadon's `Leave{s}Close`), low part: the low close is the history
flip followed by dadon's `RailPair.store` on the low columns, generic in the block. -/

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror SkywalkNat IntegerHigh Shadow LeaveSelector RailPair
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

namespace Close

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Close.history
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Close.low
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Close.events
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Close.afterLow
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Close.lowShape
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Close.mem_low_sites
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Close.low_fst
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Close.low_snd
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Close.low_fst_nodup
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Close.low_snd_nodup
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Close.low_geometry
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Close.lowResult
end Close

end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

-- ---- w4 step 10: proof-q1542/win/src/ParC1/Wrap5.lean (md5 911f5eaae6b6) ----

/-! par-c1 real wrappers, part 5: `LeaveJ.StoreCoordinates.result` and `LeaveJ.StoreMapped.result` (dadon's
`Leave{s}StoreCoordinates`, `Leave{s}StoreMapped`), generic in the block.

What dadon reads off slices of the literal program by `decide` (`q ∉ afterFront.map destination`) comes here from the
frame of `beforeStore_result` (only 1556..1558 change after the full arithmetic) and the destination footprints of the
body and the companion restore (`body_dest`, `restore_dest`); the flipped history letters come from `entry_parity`. -/

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror SkywalkNat IntegerHigh Shadow LeaveSelector
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.lowClose_store
namespace StoreCoordinates
end StoreCoordinates

namespace StoreMapped
end StoreMapped

end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

-- ---- w4 step 10: proof-q1542/win/src/ParC1/Wrap6.lean (md5 8244e64ffbca) ----

/-! par-c1 real wrappers, part 6: `LeaveJ.PostReady.result` (dadon's `Leave{s}PostReady`): after the store, the two
window flags and the five event cells are as before the leave, the near flag and the crossing bit hold the selector's
values, and the five event targets are clean.

dadon's `rawLayout` / `keptLayout` (decides on slices of the literal leave) are replaced by the frames of
`StoreMapped.result` and `beforeStore_result`, the footprints `work_dest`, `restore_dest`, `prefix_keep`,
`entry_keep`, and the exact position of the history cells (`swaps_exact`). -/

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror SkywalkNat IntegerHigh Shadow LeaveSelector
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] run SkywalkNat.step

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.swaps_exact
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.prior_near
namespace PostReady

end PostReady

end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

-- ---- w4 step 10: proof-q1542/win/src/ParC1/Wrap7.lean (md5 73ddd4a26450) ----

/-! par-c1 real wrappers, part 7: the end of the leave. `LeaveJ.Relocated.{moves,lastPart,forward,src_back,upperMap}`
(on par-c3's closed form of the relocation), `LeaveJ.Close.{tailShape,after}`, `LeaveJ.Posted.result`,
`LeaveJ.Whole.result` (dadon's `Leave{s}Relocated`, `Leave{s}Close`, `Leave{s}Posted`, `Leave{s}Whole`), generic in the
block. Statements as in `WrapStub.lean`. -/

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated
open Partial LeaveRelocation GateMirror
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.moves
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.lastPart
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.lastPart_eq
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.moves_diff
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.forward
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.src_back
end ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror SkywalkNat IntegerHigh Shadow LeaveSelector
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
attribute [local irreducible] run SkywalkNat.step

namespace Relocated
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.upperMap
end Relocated

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.forward_eventsG
namespace Close

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Close.tailShape
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Close.events_layout
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Close.after
end Close

namespace Posted
open StairArchiveTrace

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Posted.result
end Posted

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.leave_split
namespace Whole

end Whole

end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

-- ---- w4 step 10: build-w4b/p2/src/W4BP2/Records.lean (md5 5475d2248e64) ----

/-! build-w4b (B2, owner's P2 split): `LeaveJ.RecordedParity.result`, `LeaveJ.RecordedEvents.result` for every window
block, from dadon's `Leave{225,240,255}Recorded{Parity,Events}` (PrizeScopeLeaveTickPreservedRecordsbaa4). The only
per-block content of dadon's proofs was the `rfl` reading the packet's history cells; here it is `cells_eq`.
Statements = WrapStub's, plus dadon's two hypotheses `small` and `odd` (WrapStub dropped them; without them the
recorded trace of `z` and of the shadow `Shadow.reduced sb 15 z` need not agree, `true_records` needs both). -/

section
namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial IntegerPacket IntegerHigh SkywalkRails
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.cells_eq
namespace RecordedParity
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.RecordedParity.result
end RecordedParity

namespace RecordedEvents
open LeaveSelector
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.RecordedEvents.result
end RecordedEvents

end ECDSAAdd.Entrant.StairPacket.LeaveJ
end

-- ---- w4 step 10: build-w4b/p2/src/W4BP2/PreservedA.lean (md5 b873c5376dd0) ----

/-! build-w4b (B2, owner's P2 split): `LeaveJ.PreservedRecords.result` for every window block (dadon's
`Leave{225,240,255}PreservedRecords`). dadon's per-block `swapPolarity` (a `decide` of `parityAt` on the whole leave)
becomes: the gadget segments and the relocation moves never touch the swap cells (`gadgets_free`, a copy of par-c1's
`leaveOps_box` proof with the box `hfree`), the fixed segments never target them (`fixed_targets`, one decide over the
blocks, like par-c1's `fixed_box`), and the event chain flips each of the first five twice (`events_parity`, one small
decide). -/

section
namespace ECDSAAdd.Entrant.StairPacket.Partial
open GateMirror
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

/-- par-c1's leave box without the swap cells: below the history band, or above 1300 and below where the moved
history cells land (`OB5.sig (s+14) (s+1044+i) ≥ 2055-s` once moved). -/
def hfree (s q : Nat) : Prop := leaveBox s q ∧ (q < s+1044 ∨ (1300 < q ∧ q+s < 2055))



/-- Targets of a gate list, as the instructions see them. -/
theorem front_target_mem (g : Gate) : CodecBitSliceVerify.target (front g) ∈ g.wires := by
  cases g <;> simp [front,erase,Gate.wires,CodecBitSliceVerify.target]


/-- The fixed segments of the head never target a swap cell (their controls may read one: `leaveFix4`): every target
is below the history band, or above 1300 and below the moved cells. -/
def tgtOK (s q : Nat) : Bool := decide (q < s+1044) || (decide (1300 < q) && decide (q+s < 2055))
def segT (s : Nat) (gs : List Gate) : Bool := gs.all (fun g => tgtOK s (CodecBitSliceVerify.target (front g)))


end ECDSAAdd.Entrant.StairPacket.Partial
end

-- ---- w4 step 10: build-w4b/p2/src/W4BP2/PreservedB.lean (md5 25300300f485) ----

section
namespace ECDSAAdd.Entrant.StairPacket.Partial
open GateMirror
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
attribute [local irreducible] run measurementCount leaveFix1 leaveFix3 leaveFix4 leaveFix5
             leaveFix11 leaveFix12
  eventsG swapsG

theorem keep_append (P Q : Program) (q : Wire) (hP : ∀ m s, (run P m s).basis q = s.basis q)
    (hQ : ∀ m s, (run Q m s).basis q = s.basis q) (m : List Bool) (s : State) : (run (P ++ Q) m s).basis q = s.basis q := by
  rw [run_append, hQ, hP]


end ECDSAAdd.Entrant.StairPacket.Partial
end

section
namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial IntegerPacket
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
attribute [local irreducible] run
namespace PreservedRecords
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.PreservedRecords.result
end PreservedRecords
end ECDSAAdd.Entrant.StairPacket.LeaveJ
end

-- ---- w4 step 10: build-w4b/p2/src/W4BP2/EndWords.lean (md5 56b6fdb1398c) ----

/-! build-w4b (B2, owner's P2 split): `LeaveJ.EndWords.result` for every window block (dadon's `Leave{s}EndWords`),
from the prover's `Whole.result`, `StoreMapped.result`, `BeforeStore.result`, `StoreCoordinates.result` (ParC1.Wrap3..7)
and par-c3's relocation closed forms (`src_out`, `Relocated.upperMap`). dadon's per-block `decide`s on
`LeaveRelocation.source moves` become `src_back` (the three flag sites) and `src_out` (the untouched sites). -/

section
namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated
open Partial LeaveRelocation
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated.src_flagsBack
end ECDSAAdd.Entrant.StairPacket.LeaveJ.Relocated
end

section
namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial SkywalkNat LeaveSelector IntegerHigh
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
attribute [local irreducible] run SkywalkNat.step

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.upper_away
namespace EndWords
end EndWords

end ECDSAAdd.Entrant.StairPacket.LeaveJ
end

-- ==== end PrizeTail10d9efffc.b ====

-- ==== begin PrizeTail752d1574c ====
section

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225EndWords
open Arithmetic Partial LeaveCompanion LeaveCompanion225 PortalValues Leave225Barrel Leave225High HighBankBarrel
open Leave225Front LeaveSelector Leave225Selector Leave225OutputPorts LeaveReadoutFrame IntegerHigh Leave225Close
open Leave225Relocated StairArchiveTrace
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave225EndWords

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240BoundaryClean
open Arithmetic Partial LeaveCompanion LeaveCompanion240 PortalValues Leave240Barrel Leave240High HighBankBarrel
open Leave240Front LeaveSelector Leave240Selector Leave240OutputPorts LeaveReadoutFrame IntegerHigh Leave240Close
open Leave240Relocated StairArchiveTrace
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

open Leave240Word

end ECDSAAdd.Entrant.StairPacket.Leave240BoundaryClean

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240EndWords
open Arithmetic Partial LeaveCompanion LeaveCompanion240 PortalValues Leave240Barrel Leave240High HighBankBarrel
open Leave240Front LeaveSelector Leave240Selector Leave240OutputPorts LeaveReadoutFrame IntegerHigh Leave240Close
open Leave240Relocated StairArchiveTrace
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave240EndWords

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255BoundaryClean
open Arithmetic Partial LeaveCompanion LeaveCompanion255 PortalValues Leave255Barrel Leave255High HighBankBarrel
open Leave255Front LeaveSelector Leave255Selector Leave255OutputPorts LeaveReadoutFrame IntegerHigh Leave255Close
open Leave255Relocated StairArchiveTrace
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

open Leave255Word

end ECDSAAdd.Entrant.StairPacket.Leave255BoundaryClean

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255EndWords
open Arithmetic Partial LeaveCompanion LeaveCompanion255 PortalValues Leave255Barrel Leave255High HighBankBarrel
open Leave255Front LeaveSelector Leave255Selector Leave255OutputPorts LeaveReadoutFrame IntegerHigh Leave255Close
open Leave255Relocated StairArchiveTrace
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave255EndWords

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255ReleasedOrigin
open Arithmetic MappedCompressed WideReference
set_option maxRecDepth 25000
set_option maxHeartbeats 2500000

end ECDSAAdd.Entrant.StairPacket.Leave255ReleasedOrigin

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket EnterProof WideReference
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
attribute [local irreducible] run
namespace NativePack225
end NativePack225
namespace NativePack240
end NativePack240
namespace NativePack255
end NativePack255



end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225BoundaryRails
open Arithmetic Partial LeaveCompanion LeaveCompanion225 PortalValues Leave225Barrel Leave225High HighBankBarrel
open Leave225Front LeaveSelector Leave225Selector Leave225OutputPorts LeaveReadoutFrame IntegerHigh Leave225Close
open Leave225Relocated StairArchiveTrace
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

open MappedCompressed
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave225BoundaryRails

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225PreservedRecords
open LeaveSelector LeaveReadoutFrame Arithmetic IntegerPacket Partial LeaveCompanion LeaveCompanion225 Leave225Front Leave225Selector
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

end ECDSAAdd.Entrant.StairPacket.Leave225PreservedRecords

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240BoundaryRails
open Arithmetic Partial LeaveCompanion LeaveCompanion240 PortalValues Leave240Barrel Leave240High HighBankBarrel
open Leave240Front LeaveSelector Leave240Selector Leave240OutputPorts LeaveReadoutFrame IntegerHigh Leave240Close
open Leave240Relocated StairArchiveTrace
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

open MappedCompressed
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave240BoundaryRails

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240PreservedRecords
open LeaveSelector LeaveReadoutFrame Arithmetic IntegerPacket Partial LeaveCompanion LeaveCompanion240 Leave240Front Leave240Selector
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

end ECDSAAdd.Entrant.StairPacket.Leave240PreservedRecords

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255BoundaryRails
open Arithmetic Partial LeaveCompanion LeaveCompanion255 PortalValues Leave255Barrel Leave255High HighBankBarrel
open Leave255Front LeaveSelector Leave255Selector Leave255OutputPorts LeaveReadoutFrame IntegerHigh Leave255Close
open Leave255Relocated StairArchiveTrace
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

open MappedCompressed
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave255BoundaryRails

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255PreservedRecords
open LeaveSelector LeaveReadoutFrame Arithmetic IntegerPacket Partial LeaveCompanion LeaveCompanion255 Leave255Front Leave255Selector
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

end ECDSAAdd.Entrant.StairPacket.Leave255PreservedRecords

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225ActualHistory
open Arithmetic Partial LeaveCompanion LeaveCompanion225 PortalValues Leave225Barrel Leave225High HighBankBarrel
open Leave225Front LeaveSelector Leave225Selector Leave225OutputPorts LeaveReadoutFrame IntegerHigh Leave225Close
open Leave225Relocated StairArchiveTrace
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

open IntegerPacket
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave225ActualHistory

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225AssembleCut
open Arithmetic WideReference RailPair
set_option maxRecDepth 35000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.Leave225AssembleCut

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240ActualHistory
open Arithmetic Partial LeaveCompanion LeaveCompanion240 PortalValues Leave240Barrel Leave240High HighBankBarrel
open Leave240Front LeaveSelector Leave240Selector Leave240OutputPorts LeaveReadoutFrame IntegerHigh Leave240Close
open Leave240Relocated StairArchiveTrace
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

open IntegerPacket
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave240ActualHistory

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240AssembleCut
open Arithmetic WideReference RailPair
set_option maxRecDepth 35000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.Leave240AssembleCut

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255ActualHistory
open Arithmetic Partial LeaveCompanion LeaveCompanion255 PortalValues Leave255Barrel Leave255High HighBankBarrel
open Leave255Front LeaveSelector Leave255Selector Leave255OutputPorts LeaveReadoutFrame IntegerHigh Leave255Close
open Leave255Relocated StairArchiveTrace
set_option maxRecDepth 50000
set_option maxHeartbeats 2000000

open IntegerPacket
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave255ActualHistory

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255AssembleCut
open Arithmetic WideReference RailPair
set_option maxRecDepth 35000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.Leave255AssembleCut

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255ReleasedActual
open Arithmetic MappedCompressed IntegerPacket WideReference EnterProof NativePack255 Partial LeaveReadoutFrame
set_option maxRecDepth 32000
set_option maxHeartbeats 2700000

end ECDSAAdd.Entrant.StairPacket.Leave255ReleasedActual

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Admission
open Arithmetic Partial LeaveCompanion LeaveCompanion225 PortalValues Leave225Barrel Leave225High HighBankBarrel
open Leave225Front LeaveSelector Leave225Selector Leave225OutputPorts LeaveReadoutFrame IntegerHigh Leave225Close
open Leave225Relocated StairArchiveTrace
open IntegerPacket
open MappedCompressed IntegerPacket SkywalkRails
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024
attribute [local irreducible] run SkywalkNat.step
end ECDSAAdd.Entrant.StairPacket.Leave225Admission

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225FrameHistory
open Arithmetic IntegerPacket MappedCompressed WideReference SkywalkRails Partial LeaveSelector
set_option maxRecDepth 40000
set_option maxHeartbeats 3500000

end ECDSAAdd.Entrant.StairPacket.Leave225FrameHistory

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Admission
open Arithmetic Partial LeaveCompanion LeaveCompanion240 PortalValues Leave240Barrel Leave240High HighBankBarrel
open Leave240Front LeaveSelector Leave240Selector Leave240OutputPorts LeaveReadoutFrame IntegerHigh Leave240Close
open Leave240Relocated StairArchiveTrace
open IntegerPacket
open MappedCompressed IntegerPacket SkywalkRails
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024
attribute [local irreducible] run SkywalkNat.step
end ECDSAAdd.Entrant.StairPacket.Leave240Admission

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240FrameHistory
open Arithmetic IntegerPacket MappedCompressed WideReference SkywalkRails Partial LeaveSelector
set_option maxRecDepth 40000
set_option maxHeartbeats 3500000

end ECDSAAdd.Entrant.StairPacket.Leave240FrameHistory

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Admission
open Arithmetic Partial LeaveCompanion LeaveCompanion255 PortalValues Leave255Barrel Leave255High HighBankBarrel
open Leave255Front LeaveSelector Leave255Selector Leave255OutputPorts LeaveReadoutFrame IntegerHigh Leave255Close
open Leave255Relocated StairArchiveTrace
open IntegerPacket
open MappedCompressed IntegerPacket SkywalkRails
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024
attribute [local irreducible] run SkywalkNat.step
end ECDSAAdd.Entrant.StairPacket.Leave255Admission

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255FrameHistory
open Arithmetic IntegerPacket MappedCompressed WideReference SkywalkRails Partial LeaveSelector
set_option maxRecDepth 40000
set_option maxHeartbeats 3500000

end ECDSAAdd.Entrant.StairPacket.Leave255FrameHistory

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225Admission
open Arithmetic Partial LeaveCompanion LeaveCompanion225 PortalValues Leave225Barrel Leave225High HighBankBarrel
open Leave225Front LeaveSelector Leave225Selector Leave225OutputPorts LeaveReadoutFrame IntegerHigh Leave225Close
open Leave225Relocated StairArchiveTrace
open IntegerPacket
attribute [local irreducible] run SkywalkNat.step
end ECDSAAdd.Entrant.StairPacket.Leave225Admission

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225CertifiedCut
open Arithmetic WideReference SkywalkRails IntegerPacket Partial IntegerHigh LeaveSelector
set_option maxRecDepth 40000
set_option maxHeartbeats 4500000
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave225CertifiedCut

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240Admission
open Arithmetic Partial LeaveCompanion LeaveCompanion240 PortalValues Leave240Barrel Leave240High HighBankBarrel
open Leave240Front LeaveSelector Leave240Selector Leave240OutputPorts LeaveReadoutFrame IntegerHigh Leave240Close
open Leave240Relocated StairArchiveTrace
open IntegerPacket
attribute [local irreducible] run SkywalkNat.step
end ECDSAAdd.Entrant.StairPacket.Leave240Admission

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240CertifiedCut
open Arithmetic WideReference SkywalkRails IntegerPacket Partial IntegerHigh LeaveSelector
set_option maxRecDepth 40000
set_option maxHeartbeats 4500000
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave240CertifiedCut

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255Admission
open Arithmetic Partial LeaveCompanion LeaveCompanion255 PortalValues Leave255Barrel Leave255High HighBankBarrel
open Leave255Front LeaveSelector Leave255Selector Leave255OutputPorts LeaveReadoutFrame IntegerHigh Leave255Close
open Leave255Relocated StairArchiveTrace
open IntegerPacket
attribute [local irreducible] run SkywalkNat.step
end ECDSAAdd.Entrant.StairPacket.Leave255Admission

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255CertifiedCut
open Arithmetic WideReference SkywalkRails IntegerPacket Partial IntegerHigh LeaveSelector
set_option maxRecDepth 40000
set_option maxHeartbeats 4500000
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave255CertifiedCut

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack225
open Arithmetic MappedCompressed IntegerPacket SkywalkRails EnterProof
set_option maxRecDepth 25000
attribute [local irreducible] run measurementCount
end ECDSAAdd.Entrant.StairPacket.NativePack225

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack240
open Arithmetic MappedCompressed IntegerPacket SkywalkRails EnterProof
set_option maxRecDepth 25000
attribute [local irreducible] run measurementCount
open ArchiveBoundary240
end ECDSAAdd.Entrant.StairPacket.NativePack240

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack255
open Arithmetic MappedCompressed IntegerPacket SkywalkRails EnterProof
set_option maxRecDepth 25000
attribute [local irreducible] run measurementCount
open ArchiveBoundary255
end ECDSAAdd.Entrant.StairPacket.NativePack255

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225ArchiveCut
open Arithmetic IntegerPacket SkywalkRails Partial WideReference
set_option maxRecDepth 30000
set_option maxHeartbeats 2300000
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.Leave225ArchiveCut

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240ArchiveCut
open Arithmetic IntegerPacket SkywalkRails Partial WideReference
set_option maxRecDepth 30000
set_option maxHeartbeats 2300000
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.Leave240ArchiveCut

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255ArchiveCut
open Arithmetic IntegerPacket SkywalkRails Partial WideReference
set_option maxRecDepth 30000
set_option maxHeartbeats 2300000
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.Leave255ArchiveCut

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket SkywalkRails WideReference
attribute [local irreducible] run SkywalkNat.step
namespace NativePack240
open ArchiveBoundary240
end NativePack240
namespace NativePack255
open ArchiveBoundary255
end NativePack255
end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket SkywalkRails WideReference
attribute [local irreducible] run SkywalkNat.step
namespace NativePack240
open ArchiveBoundary240
end NativePack240
namespace NativePack255
open ArchiveBoundary255
end NativePack255
end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.ArchiveStockRows
open Arithmetic IntegerPacket SkywalkRails WideReference StairArchiveRaw StairArchiveTrace CodecBitSliceVerify ArchivePortAction
set_option maxRecDepth 16000

def Chronology (i x p row:Nat) : Prop :=
  ∀q:Fin 20,(rawCol q).testBit row=letterBit (read ((SkywalkTrace.trace 15 (WideReference.canonical i x p)).drop 5) (q.val/2)) q

end ECDSAAdd.Entrant.StairPacket.ArchiveStockRows

end

section

namespace ECDSAAdd.Entrant.StairPacket.ArchiveStockSuffix
open Arithmetic MappedCompressed
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
end ECDSAAdd.Entrant.StairPacket.ArchiveStockSuffix

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave225BodyCut
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial NativePack225 LeaveSelector
set_option maxRecDepth 35000
set_option maxHeartbeats 3000000
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave225BodyCut

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave240BodyCut
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial NativePack240 LeaveSelector
set_option maxRecDepth 35000
set_option maxHeartbeats 3000000
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave240BodyCut

end

section

namespace ECDSAAdd.Entrant.StairPacket.Leave255BodyCut
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial NativePack255 LeaveSelector
set_option maxRecDepth 35000
set_option maxHeartbeats 3000000
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.Leave255BodyCut

end

section

namespace ECDSAAdd.Entrant.StairPacket.ArchivePersistence
open Arithmetic MappedCompressed IntegerPacket EnterProof ArchivePortAction ArchiveStockSuffix WideReference CodecBitSliceVerify Partial
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.ArchivePersistence

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack225
open Arithmetic IntegerPacket WideReference SkywalkRails Partial MappedCompressed
set_option maxRecDepth 35000
set_option maxHeartbeats 3500000
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.NativePack225

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack240
open Arithmetic MappedCompressed IntegerPacket SkywalkRails WideReference Partial ArchiveBoundary240
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
attribute [local irreducible] run SkywalkNat.step
end ECDSAAdd.Entrant.StairPacket.NativePack240

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack255
open Arithmetic MappedCompressed IntegerPacket SkywalkRails WideReference Partial ArchiveBoundary255
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
attribute [local irreducible] run SkywalkNat.step
end ECDSAAdd.Entrant.StairPacket.NativePack255

end

section

namespace ECDSAAdd.Entrant.StairPacket.ArchiveWindowPreserve
open Arithmetic IntegerPacket Partial ArchivePortAction WideReference LeaveReadoutFrame
set_option maxRecDepth 60000
set_option maxHeartbeats 5000000

def bank (ps:Ports):List Wire:=(List.finRange 16).map (fun j=>ps ⟨j.val,by omega⟩)
theorem keep {d:Bool} {row:Nat} {s t:State} {ps:Ports} (h:Kept ps d row s)
    (stable:∀q∈bank ps,t.basis q=s.basis q) : Kept ps d row t := by
  intro i
  rw [stable _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩),h i]

end ECDSAAdd.Entrant.StairPacket.ArchiveWindowPreserve

end

section

namespace ECDSAAdd.Entrant.StairPacket.StockWindowTicket
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial ArchivePortAction ArchiveStockRows
set_option maxRecDepth 25000
attribute [local irreducible] run SkywalkNat.step

def signedAt (i x p:Nat) (g s:Bool) := encode g s (unsigned i x p).u (unsigned i x p).v
def flagNeg (i x p:Nat) (sg:Bool) := PortalValues.negative sg (unsigned i x p).u
def farAt (b i x p:Nat) := Shadow.far b 15 (unsigned i x p)
instance (b i x p:Nat) : Decidable (farAt b i x p) := by unfold farAt;infer_instance

theorem readInput (i x p:Nat) (raw:State) (g sg:Bool) (h:InputAt i (signedAt i x p g sg) raw) :
    SkywalkIntegerInput (W.compactSkywalkTickLayout base i) (signedAt i x p g sg).a (signedAt i x p g sg).b g raw.basis := by
  have eq:(signedAt i x p g sg).g=g:=by cases g <;> rfl
  unfold InputAt at h
  rwa [eq] at h

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.StockWindowTicket.stepInput_gen
end ECDSAAdd.Entrant.StairPacket.StockWindowTicket

end

section

namespace ECDSAAdd.Entrant.StairPacket.StockWindowTicket
open Arithmetic MappedCompressed
attribute [local irreducible] run measurementCount

def Checked (F R:Program) (pre post:State→Prop) := ∀s m,pre s →
  let out:=run F m s
  out.phase=s.phase ∧ post out ∧ ∀n,run R n out=s

theorem composition {F R F' R':Program} {A B C:State→Prop}
    (left:Checked F R A B) (right:Checked F' R' B C) : Checked (F++F') (R'++R) A C := by
  intro s m h
  obtain ⟨ph,mid,undo⟩:=left s m h
  obtain ⟨ph',post,undo'⟩:=right _ (m.drop (measurementCount F)) mid
  dsimp only
  rw [run_append,run_take]
  refine ⟨ph'.trans ph,post,?_⟩
  intro n
  rw [run_append,run_take,undo',undo]

theorem pair {F R F' R':Program} {A B:State→Prop}
    (law:∀s m, A s →
      let first:=run F m s
      let out:=run F' (m.drop (measurementCount F)) first
      out.phase=s.phase ∧ B out ∧ (∀k,run R' k out=first) ∧ (∀k,run R k first=s)) :
    Checked (F++F') (R'++R) A B := by
  intro s m h
  obtain ⟨ph,post,inv,inv'⟩:=law s m h
  dsimp only
  rw [run_append,run_take]
  refine ⟨ph,post,?_⟩
  intro n
  rw [run_append,run_take,inv,inv']

theorem cutPhase {lo hi:List (Wire×Wire)} {g n f u:Wire} {neg far long:Bool}
    {sig:Wire→Wire} {raw s:State} {pending:List Wire}
    (cut:PackedCut lo hi g n f u neg far long (pullState sig raw) (eraseSites pending s)) :
    s.phase=raw.phase := cut.phase

end ECDSAAdd.Entrant.StairPacket.StockWindowTicket

end


end
-- ==== end PrizeTail752d1574c ====

-- ==== begin PrizeTail2024ba497 ====
section



end
-- ==== w4: build-w4b B2-a WindowChain + StrongChainW (b2a/src) ====
-- BEGIN par-d WindowChain
section

namespace ECDSAAdd.Entrant.StairPacket.WindowChain
open Arithmetic MappedCompressed WindowFold StockWindowTicket
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! The window's stock chain as a fold over its blocks (par-d, Job D). Block steps come from the generic
per-block families (par-c2): `Ready t` is the hand-off predicate at the start tick `t` of a block (or at the exit
tick), the first form opens the window at `start j`, the last form closes it at `exitTick`. -/




end ECDSAAdd.Entrant.StairPacket.WindowChain

end

-- BEGIN par-d2 StrongChainW (Tail2024, after par-d's WindowChain)
section

namespace ECDSAAdd.Entrant.StairPacket.WindowChain
open Arithmetic MappedCompressed WindowFold StockWindowTicket
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! par-d2 (job D2): dadon's `StockStrongChain`, generic over the window's blocks. The strong chain is par-d's
`window_checked` run with a richer hand-off predicate: `ReadyS t` is `Ready t` together with the saved keys of
every block whose archive was loaded before tick `t`. That is block `i` with `i+2 ≤ blockOf t`, since block
`i`'s archive is loaded inside block `i+1`. The per-block obligations are:
- `receipt`: block `k = i+1` saves the key of block `i`. This is par-c2's `selected_receipt` plus the keep
  through `leave k`.
- `keep`: the step of block `k` keeps the older keys (`ArchiveWindowPreserve`, generic through par-c1's leave
  footprint).
- `keepLast`: the exit pieces keep all keys.
dadon's `selected225/240/255` and `final` are these steps at n = 3 and 4. -/








end ECDSAAdd.Entrant.StairPacket.WindowChain

end
-- END par-d2 StrongChainW
-- END par-d WindowChain
-- ==== w4: end strongchain ====

-- ==== end PrizeTail2024ba497 ====

-- ===== odd division cell on packets 1..45 =====
-- Odd-word half-cell laws and odd packets (P1Life, DirectPass, RouteA), the odd division slice on packets 1..45
-- (slice45) with its frames, counts and slots, and the cell lemmas used by the window.
-- Credit: odd-word cell spariev (8572aff9); window code dadon (0923a0d6 / 3b1a7f50).

-- ===== P1Cell =====
section
namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1Junction =====
section
namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== PassCoherent =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassLiteral =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassLoan =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassMapped =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassFoldFlags =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassFoldWindow =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassContracts =====
section
namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassFoldMath =====
section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassFold =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassShift =====
section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassFoldBoundary =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassUnfold =====
section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassUnshift =====
section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassCompareLeaf =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassCompareChain =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassCompareLoan =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassCompareHead =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassCompareWindow =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassCarryHead =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassRawHead =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassRaw =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassRawTriple =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassCompare =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassComparePrepare =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassCompareModes =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassCompareView =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassFoldView =====
section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassLowFrame =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassCompareBoundary =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassUnbias =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassDependent =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassDependentPrefix =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassDependentLoan =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassSubHead =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassSubLayout =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassSubMath =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassSubInner =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassSubCore =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassRawBoundary =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.DirectPass

end -- ticket 8 pasted module

-- ===== PassSubFinish =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassSubBoundary =====
section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassSignedMagnitude =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassPrepareSign =====
section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField

end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassRestoreSign =====
section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== PassSeed =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== P1OddRep =====
section
namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedField


end ECDSAAdd.Entrant.P1Life



end -- ticket 8 pasted module

-- ===== P1FoldMath =====
section
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedField


end ECDSAAdd.Entrant.P1Life

end -- ticket 8 pasted module

-- ===== P1CompareMath =====
section
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedField


end ECDSAAdd.Entrant.P1Life

end -- ticket 8 pasted module

-- ===== P1ShortMath =====
section
namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedField


end ECDSAAdd.Entrant.P1Life


end -- ticket 8 pasted module

-- ===== P1BiasMath =====
section
set_option exponentiation.threshold 1024
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedField


end ECDSAAdd.Entrant.P1Life

end -- ticket 8 pasted module

-- ===== P1RawMath =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1Raw =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life

end -- ticket 8 pasted module

-- ===== P1RawBoundary =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1Seed =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1SignFrames =====
section
namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1Chunks =====
section
namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== PassShortLiteral =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== P1Short =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life

end -- ticket 8 pasted module

-- ===== P1ShortBoundary =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== PassFlipBias =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== P1FoldView =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1CompareBoundary =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1Unbias =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1InverseBoundary =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1FoldBoundary =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1UnfoldBoundary =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1SubBoundary =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life

end -- ticket 8 pasted module

-- ===== P1Kernel =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life

end -- ticket 8 pasted module

-- ===== PassKernelFrame =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== P1KernelFrame =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== PassHalfFrame =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.DirectPass
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.DirectPass
end -- ticket 8 pasted module

-- ===== P1HalfFrame =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life

end -- ticket 8 pasted module

-- ===== P1RecodeMath =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedField


end ECDSAAdd.Entrant.P1Life

end -- ticket 8 pasted module

-- ===== P1RecodeBits =====
section
namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1RecodeCore =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1RecodeLayout =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1RecodeTriple =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


























































end ECDSAAdd.Entrant.P1Life



end -- ticket 8 pasted module

-- ===== P1JunctionMath =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1JunctionViews =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1JunctionPasses =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life

end -- ticket 8 pasted module

-- ===== P1JunctionChains =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1JunctionKernelFrame =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1JunctionCompose =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1JunctionFrames =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life

end -- ticket 8 pasted module

-- ===== P1CountCore =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1PassCounts =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1Counts =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life

end -- ticket 8 pasted module

-- ===== P1JunctionCountCore =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1JunctionCounts =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life

end -- ticket 8 pasted module

-- ===== P1ResourceCoherent =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1ResourceTop =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1ResourceCompare =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1ResourceLayout =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1ResourceEnds =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1ResourceActive =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1ResourceData =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1ResourceSmall =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1ResourceViews =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1ResourceTails =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1ResourceRaw =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1ResourceSub =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1ResourceComparePass =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1ResourceFold =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1ResourceChains =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1Resources =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life

end -- ticket 8 pasted module

-- ===== P1ResourcePorts =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life


end -- ticket 8 pasted module

-- ===== P1CenterMath =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life

end -- ticket 8 pasted module

-- ===== P1CenterViews =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end -- ticket 8 pasted module

-- ===== P1CenterCorrect =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life

end -- ticket 8 pasted module

-- ===== RouteASlotCore =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace ECDSAAdd.Entrant.RouteA
open Arithmetic Challenge Baselines


end ECDSAAdd.Entrant.RouteA
end -- ticket 8 pasted module

-- ===== RouteASlotChains =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Entrant.RouteA
open Arithmetic Challenge Baselines


end ECDSAAdd.Entrant.RouteA
end -- ticket 8 pasted module

-- ===== RouteASlotShape =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace ECDSAAdd.Entrant.RouteA
open Arithmetic


end ECDSAAdd.Entrant.RouteA
end -- ticket 8 pasted module

-- ===== RouteASlotPasses =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace ECDSAAdd.Entrant.RouteA
open Arithmetic BalancedCircuit BalancedField Challenge Baselines
attribute [local irreducible] Q6LifetimeResearch.half Q6LifetimeResearch.forward Q6LifetimeResearch.inverse


end ECDSAAdd.Entrant.RouteA
end -- ticket 8 pasted module

-- ===== RouteASlotBodies =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace ECDSAAdd.Entrant.RouteA
open Arithmetic BalancedCircuit BalancedField Challenge Baselines
attribute [local irreducible] Q6LifetimeResearch.half Q6LifetimeResearch.forward Q6LifetimeResearch.inverse


end ECDSAAdd.Entrant.RouteA
end -- ticket 8 pasted module

-- ===== RouteASlotJunctions =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace ECDSAAdd.Entrant.RouteA
open Arithmetic BalancedCircuit BalancedField Challenge Baselines MappedCompressed
attribute [local irreducible] Q6LifetimeResearch.half Q6LifetimeResearch.forward Q6LifetimeResearch.inverse


end ECDSAAdd.Entrant.RouteA
end -- ticket 8 pasted module

-- ===== RouteASlotShift =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace ECDSAAdd.Entrant.RouteA
open Arithmetic Challenge Baselines
attribute [local irreducible] gateSlots


end ECDSAAdd.Entrant.RouteA
end -- ticket 8 pasted module

-- ===== RouteASchedule =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed
open ECDSAAdd.Entrant.Rolling1588


end ECDSAAdd.Entrant.RouteA.Rolling1588
end -- ticket 8 pasted module

-- ===== RouteAFrames =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic Secp256k1 BalancedField OffsetBorrowedCanonical CompressedFieldSupport
  MappedCompressed Challenge RecordedQuantum Baselines
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] run wires


end ECDSAAdd.Entrant.RouteA.Rolling1588
end -- ticket 8 pasted module

-- ===== RouteAStageFrames =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField
  OffsetBorrowedCanonical Rolling1588Lifetime
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] run wires


end ECDSAAdd.Entrant.RouteA.Rolling1588
end -- ticket 8 pasted module

-- ===== RouteACutFrames =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic Secp256k1 BalancedField OffsetBorrowedCanonical CompressedFieldSupport
  MappedCompressed Challenge RecordedQuantum Baselines
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] run wires


end ECDSAAdd.Entrant.RouteA.Rolling1588
end -- ticket 8 pasted module

-- ===== RouteABodyFacts =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField
  OffsetBorrowedCanonical Rolling1588Lifetime
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] run wires


end ECDSAAdd.Entrant.RouteA.Rolling1588
end -- ticket 8 pasted module

-- ===== RouteAHalfLoan =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField
  OffsetBorrowedCanonical Rolling1588Lifetime
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] run wires


end ECDSAAdd.Entrant.RouteA.Rolling1588
end -- ticket 8 pasted module

-- ===== RouteASelected =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField
  OffsetBorrowedCanonical Rolling1588Lifetime
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] run wires


end ECDSAAdd.Entrant.RouteA.Rolling1588
end -- ticket 8 pasted module

-- ===== RouteACell =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField
  OffsetBorrowedCanonical Rolling1588Lifetime
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] run wires


end ECDSAAdd.Entrant.RouteA.Rolling1588


end -- ticket 8 pasted module

-- ===== RouteARegularCell =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField OffsetBorrowedCanonical
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] run wires


end ECDSAAdd.Entrant.RouteA.Rolling1588
end -- ticket 8 pasted module

-- ===== RouteARegularPacket =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField OffsetBorrowedCanonical CompressedFieldSupport
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] run wires


end ECDSAAdd.Entrant.RouteA.Rolling1588
end -- ticket 8 pasted module

-- ===== RouteASupport =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField OffsetBorrowedCanonical
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] wires


end ECDSAAdd.Entrant.RouteA.Rolling1588
end -- ticket 8 pasted module

-- ===== RouteAGroups =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed Secp256k1 CompressedFieldSupport
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] run wires


end ECDSAAdd.Entrant.RouteA.Rolling1588
end -- ticket 8 pasted module

-- ===== RouteALastDivide =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField OffsetBorrowedCanonical CompressedFieldSupport
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] run wires


end ECDSAAdd.Entrant.RouteA.Rolling1588
end -- ticket 8 pasted module

-- ===== RouteADivideGroups =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed Secp256k1 BalancedField CompressedFieldSupport
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] run wires


end ECDSAAdd.Entrant.RouteA.Rolling1588
end -- ticket 8 pasted module

-- ===== RouteASupportOld =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic BalancedCircuit MappedCompressed RecordedQuantum
attribute [local irreducible] wires


end ECDSAAdd.Entrant.RouteA.Rolling1588
end -- ticket 8 pasted module

-- ===== RouteAFreeWires =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField OffsetBorrowedCanonical
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] wires


end ECDSAAdd.Entrant.RouteA.Rolling1588
end -- ticket 8 pasted module

-- ===== RouteARegularFree =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField OffsetBorrowedCanonical
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] wires


end ECDSAAdd.Entrant.RouteA.Rolling1588
end -- ticket 8 pasted module

-- ===== RouteAResourcePhysical =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace ECDSAAdd.Entrant.RouteA
open Arithmetic BalancedCircuit BalancedField MappedCompressed Challenge Baselines RecordedQuantum
attribute [local irreducible] GatePhysical
attribute [local irreducible] JointForward1588.paddedGD JointInverse1588.paddedD


namespace Rolling1588
open ECDSAAdd.Entrant.Rolling1588
open Rolling1588Lifetime
attribute [local irreducible] entryField exitField entryTail exitHead


section
attribute [local irreducible] SW.selW FrontierSW1591.swapBody
attribute [local irreducible] ECDSAAdd.Entrant.Rolling1588.triple
attribute [local irreducible] ECDSAAdd.Entrant.Rolling1588.e3 ECDSAAdd.Entrant.Rolling1588.d3
attribute [local irreducible] ECDSAAdd.Entrant.Rolling1588.e3short ECDSAAdd.Entrant.Rolling1588.d3short


end


end Rolling1588
end ECDSAAdd.Entrant.RouteA
end -- ticket 8 pasted module

-- ===== RouteAResourceSupportCore =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed Secp256k1 BalancedField OffsetBorrowedCanonical DirectSkywalk Challenge RecordedQuantum
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] wires run
attribute [local irreducible] ControlLoan1589.cell ControlLoan1589.halfWindow ControlLoan1589.groups








end ECDSAAdd.Entrant.RouteA.Rolling1588
end -- ticket 8 pasted module

-- ===== RouteAResourceCounts =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic BalancedCircuit BalancedField MappedCompressed
open ECDSAAdd.Entrant.Rolling1588
open Rolling1588Lifetime
attribute [local irreducible] toffoliCount measurementCount


end ECDSAAdd.Entrant.RouteA.Rolling1588
end -- ticket 8 pasted module

-- ===== RouteAFieldSlotDeltas =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed BalancedCircuit BalancedField Challenge Baselines
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] gateSlots


end ECDSAAdd.Entrant.RouteA.Rolling1588
end -- ticket 8 pasted module


-- ===== RouteAOddPrefix (M1a: odd division slice, packets 1..84) =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField OffsetBorrowedCanonical CompressedFieldSupport
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] run wires

end ECDSAAdd.Entrant.RouteA.Rolling1588
end

-- ===== RouteARecordHalfLower (support bridge: footprint minus 760 inside the record half) =====
section
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic BalancedCircuit MappedCompressed RecordedQuantum
attribute [local irreducible] ECDSAAdd.wires

end ECDSAAdd.Entrant.RouteA.Rolling1588
end


-- ===== odd45: the odd division slice on packets 1..45 =====
/-
# odd45: odd division slice on packets 1..45

The window needs standard words in the first staircase group's packets 46..53.  The odd division slice
therefore runs `dstart` in packet 1, ordinary odd packets 2..44 and `dend` in packet 45 (`slice45`),
followed by the record packets 46..84 (`dslice`).  It saves 164 T / 389 M against the record packets.
`dendBasePacket` is the division packet with its last cell on `dend`, generic in `j` (`basePacket`
fixes the `dend` packet at `j = 84`).
-/
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField OffsetBorrowedCanonical CompressedFieldSupport Rolling1588Lifetime
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] run wires

end ECDSAAdd.Entrant.RouteA.Rolling1588
end


section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField OffsetBorrowedCanonical CompressedFieldSupport
open ECDSAAdd.Entrant.Rolling1588
end ECDSAAdd.Entrant.RouteA.Rolling1588
end

-- ===== cell support: the hosted odd45 slice is physical, stays inside the
-- record packets 1..45 and, on a record cut frame at cut 1, ends where the record packets 1..45 end =====
section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField OffsetBorrowedCanonical CompressedFieldSupport
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] run wires

end ECDSAAdd.Entrant.RouteA.Rolling1588
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed Challenge RecordedQuantum
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] GatePhysical

end ECDSAAdd.Entrant.RouteA.Rolling1588
end

section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
namespace ECDSAAdd.Entrant.StairLoanGroupSupport
open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
attribute [local irreducible] wires StairLoan.half760Loan StairGroups.halfWindow StairGroups.cell Rolling1588.onPacket

end ECDSAAdd.Entrant.StairLoanGroupSupport
end

-- ===== end odd division cell =====

-- ==== part MCell ====
/-!
# Multiplication junction half `mstart`: standard words in, odd words out

The mirror of `P1Life.mend`.  The recoder first puts `Y` into the odd-word code; the word `X`
is accepted in the standard code by the record's sign preparation and literal normalisation,
followed by one complement of the low register (the standard normalised value and the odd
normalised value of the same field element are complements of each other); the rest of the
half is the odd-word comparison, unfolding and raw subtraction of `P1Life.inverse`.

Cost: 254 (recoder) + 254 (literal normalisation) + 766 = 1,274 Toffolis.
-/

section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField

end ECDSAAdd.Entrant.P1Life
end

section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField

end ECDSAAdd.Entrant.P1Life
end

section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField




end ECDSAAdd.Entrant.P1Life
end

section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace ECDSAAdd.Entrant.RouteA
open Arithmetic BalancedCircuit BalancedField Challenge Baselines MappedCompressed




end ECDSAAdd.Entrant.RouteA
end


/-!
# Multiplication junction half `mstart`: standard words in, odd words out

The mirror of `P1Life.mend`.  The recoder first puts `Y` into the odd-word code; the word `X`
is accepted in the standard code by the record's sign preparation and literal normalisation,
followed by one complement of the low register (the standard normalised value and the odd
normalised value of the same field element are complements of each other); the rest of the
half is the odd-word comparison, unfolding and raw subtraction of `P1Life.inverse`.

Cost: 254 (recoder) + 254 (literal normalisation) + 766 = 1,274 Toffolis.
-/

section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField










end ECDSAAdd.Entrant.P1Life
end

section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField


end ECDSAAdd.Entrant.P1Life
end

section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.P1Life
open Arithmetic BalancedCircuit BalancedField

end ECDSAAdd.Entrant.P1Life
end

section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace ECDSAAdd.Entrant.RouteA
open Arithmetic BalancedCircuit BalancedField Challenge Baselines MappedCompressed

end ECDSAAdd.Entrant.RouteA
end


/-!
# Kernel checks for the odd-word head

Static facts about the odd-word cells used by the head and the tail (`P1Life.half`,
`P1Life.dstart`, `P1Life.dend`, `P1Life.mstart`, `P1Life.mend`, all at the record placement
`base 760`):

* the zero tracker of `StairField13V3ZT` on the 44 exclusive roles.  Only the resetting
  suffix of each cell is evaluated (its last ripple pass; for the ordinary half the last two,
  because the short constant adder does not use the two highest roles);
* the record half `R2Life760.half760 true` mentions every wire of the cell footprint.  Only
  five top-level pieces of the record half are scanned, into one bit mask.

No program run is evaluated.
-/

section

set_option autoImplicit false
set_option maxRecDepth 100000

namespace ECDSAAdd.Entrant.StairOddHead

open ECDSAAdd Arithmetic Challenge MappedCompressed
open StairField13V3Clean

end ECDSAAdd.Entrant.StairOddHead

end

section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField OffsetBorrowedCanonical CompressedFieldSupport
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] run wires

end ECDSAAdd.Entrant.RouteA.Rolling1588
end

section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField OffsetBorrowedCanonical
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] wires

end ECDSAAdd.Entrant.RouteA.Rolling1588
end

section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed Secp256k1 BalancedField CompressedFieldSupport
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] run wires

end ECDSAAdd.Entrant.RouteA.Rolling1588
end


-- ===== mslice45: the odd multiplication slice on packets 45..1 =====
section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField OffsetBorrowedCanonical CompressedFieldSupport
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] run wires

end ECDSAAdd.Entrant.RouteA.Rolling1588
end

section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed BalancedField
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] wires onPacket

end ECDSAAdd.Entrant.RouteA.Rolling1588
end

section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic BalancedCircuit BalancedField MappedCompressed
open ECDSAAdd.Entrant.Rolling1588
open Rolling1588Lifetime
attribute [local irreducible] toffoliCount measurementCount

end ECDSAAdd.Entrant.RouteA.Rolling1588
end

section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic BalancedCircuit BalancedField MappedCompressed
open ECDSAAdd.Entrant.Rolling1588
open Rolling1588Lifetime
attribute [local irreducible] toffoliCount measurementCount



end ECDSAAdd.Entrant.RouteA.Rolling1588
end

section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed BalancedCircuit BalancedField Challenge Baselines
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] gateSlots

end ECDSAAdd.Entrant.RouteA.Rolling1588
end

section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic BalancedCircuit BalancedField MappedCompressed Challenge Baselines RecordedQuantum
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] GatePhysical

end ECDSAAdd.Entrant.RouteA.Rolling1588
end


section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic BalancedCircuit BalancedField MappedCompressed Challenge Baselines RecordedQuantum
open ECDSAAdd.Entrant.Rolling1588
open Rolling1588Lifetime

end ECDSAAdd.Entrant.RouteA.Rolling1588
end

section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed BalancedField
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] wires onPacket

end ECDSAAdd.Entrant.RouteA.Rolling1588
end


section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed BalancedField
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] wires onPacket

end ECDSAAdd.Entrant.RouteA.Rolling1588
end

-- ==== build-chain: par-c3 Glue first half (proof-q1542 GlueA) ====
/-! The first half of par-c3's generic Glue on the relocated tree (proof-q1542): helpers, ActualHistory,
HighZero, BoundaryRails. Body copied from helpers/proof-q1542/win/src/ParC3/GlueA.lean (which compiles real on the
dadon-388 base); the second half (BoundaryClean, FrameHistory, ReleasedActual, Admission.roundtrip) is build-w4b's.
-/
section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial SkywalkNat GateMirror
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.leave_keeps
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.storeMapped_keeps
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.smallC_targets
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.smallM_mag
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.row_free
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.not_low
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.not_history
end ECDSAAdd.Entrant.StairPacket.LeaveJ


namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.ActualHistory
open Arithmetic Partial SkywalkNat StairArchiveTrace
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.LeaveJ.ActualHistory


namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.HighZero
open Arithmetic Partial SkywalkNat
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.LeaveJ.HighZero


namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.BoundaryRails
open Arithmetic Partial SkywalkNat MappedCompressed
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.BoundaryRails.lowFrame
end ECDSAAdd.Entrant.StairPacket.LeaveJ.BoundaryRails

end

-- ==== build-chain: par-c3 Glue second half (build-w4b GlueB, finished by build-chain) ====
/-! par-c3 glue, second half: `LeaveJ.BoundaryClean`, `AssembleCut.leftovers`, `LeaveJ.FrameHistory`,
`LeaveJ.ReleasedActual`, `LeaveJ.Admission.Inputs.roundtrip`. From `helpers/par-c3/src/ParC3/Glue.lean`. -/

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.BoundaryClean
open Arithmetic Partial SkywalkNat
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.BoundaryClean.zeros
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.BoundaryClean.retired
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.BoundaryClean.mem_targets
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.BoundaryClean.retired_of
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.BoundaryClean.routed
end ECDSAAdd.Entrant.StairPacket.LeaveJ.BoundaryClean


namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.AssembleCut
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.AssembleCut.leftovers
end ECDSAAdd.Entrant.StairPacket.LeaveJ.AssembleCut

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.FrameHistory
open Arithmetic IntegerPacket MappedCompressed WideReference SkywalkRails Partial LeaveSelector
attribute [local irreducible] run SkywalkNat.step
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.FrameHistory.result
end ECDSAAdd.Entrant.StairPacket.LeaveJ.FrameHistory

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.ReleasedActual
open Arithmetic MappedCompressed WideReference Partial
attribute [local irreducible] run SkywalkNat.step
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.ReleasedActual.agree
end ECDSAAdd.Entrant.StairPacket.LeaveJ.ReleasedActual

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.Admission
open Arithmetic Partial SkywalkNat
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.LeaveJ.Admission

end

-- ==== leave-move: c9cc6a76 R1 on the generic leave — the move bridge from the leave input ====
section
namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror RecordedQuantum HighBankFirstHit LeaveSelector
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.moveA_split
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.fullPrefix_split
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.prefix302_targets
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.cross_kept
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.tags_kept
end ECDSAAdd.Entrant.StairPacket.LeaveJ
end

section
namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.Admission
open Arithmetic Partial GateMirror LeaveSelector
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.LeaveJ.Admission
end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ
open Arithmetic Partial GateMirror SkywalkNat IntegerHigh Shadow LeaveSelector
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

namespace Roundtrip
end Roundtrip

end ECDSAAdd.Entrant.StairPacket.LeaveJ

end

section

namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.Admission
open Arithmetic Partial SkywalkNat
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.LeaveJ.Admission

end

-- ==== build-chain: par-d2 ScratchClean + ScratchWrap ====
-- BEGIN par-d2 ScratchClean (place after the section holding NativeJ.next_window, PrizeTail227303371)
section

namespace ECDSAAdd.Entrant.StairPacket.NativeJ
open Arithmetic MappedCompressed IntegerPacket SkywalkRails EnterProof Partial
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-! par-d2 (job D2): the archive scratch of block `j-1` is clean after block `j`'s head (enter, routed first tick,
pack), for every loader `2 ≤ j ≤ 19`. Each scratch wire `scratchW (start j) kk` is either
- below the live anchored block `e0..e0+9`: a carry wire of block `j`'s tick 1, clean on the rails; or
- above it (`e0+10 .. 1699`, only for loaders from 285 on: the old anchored blocks of blocks 270..j-1): a carry
  wire of the stock tick `start j`. The hand-off cut keeps it at its stock value (`PackedCut.frame`, it is no flag,
  pending flag or rail-pair site), `SkywalkIntegerInput` says that value is zero, and neither the enter, the first
  tick nor the pack touch it.
So no chain invariant is needed: the cut of `At{s}` already carries it. All geometry is `omega` over `j`. -/


end ECDSAAdd.Entrant.StairPacket.NativeJ

end
-- END par-d2 ScratchClean

-- BEGIN par-d2 ScratchWrap (Tail10d9, after WideReference.full_carry / future_history; uses Tail227's NativeJ)
section

namespace ECDSAAdd.Entrant.StairPacket.NativeJ
open Arithmetic MappedCompressed IntegerPacket SkywalkRails EnterProof Partial
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-! par-d2: D2's invariant for the 90..390 target, loaders `2 ≤ j ≤ 21`, for `Partial.scratchS` (window390: the
ports beyond the stock carry are re-hosted on released B-rail wires). With `w := scratchW t kk`, `t = start j`:
- `w` below `e0`: a tick-1 carry wire (as in `scratch_clean`).
- `w ≥ e0+10` and `w+t < 2068`: the port is `w`. The cut keeps it at its stock value, and the stock state has
  the whole 257-wire carry `1556..1812` clean (`WideReference.full_carry` from `Domain`).
- `w+t ≥ 2068` (only `t = 375, 390`): the port is the host `w-766 ∈ [1302-t, 933]`, a released wire of the stock
  B rail. The cut keeps it at its stock value, clean by `WideReference.released_clear`.
Enter, first tick and pack never touch these ports. -/

end ECDSAAdd.Entrant.StairPacket.NativeJ

end
-- END par-d2 ScratchWrap

-- ==== build-chain: the generic Cut families and NativeJ.stock_endpoint (build-chain) ====
/-! build-chain: the generic Cut families (ArchiveCut, AssembleCut, CertifiedCut, BodyCut) and the interior
`NativeJ.stock_endpoint`. -/
section
namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.ArchiveCut
open Arithmetic IntegerPacket SkywalkRails Partial WideReference
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.LeaveJ.ArchiveCut
end

section
namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.AssembleCut
open Arithmetic WideReference RailPair Partial
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 35000
set_option maxHeartbeats 4000000

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.AssembleCut.route_rail
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.AssembleCut.box_of_box2
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.AssembleCut.result
end ECDSAAdd.Entrant.StairPacket.LeaveJ.AssembleCut
end

section
namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.CertifiedCut
open Arithmetic WideReference SkywalkRails IntegerPacket Partial IntegerHigh LeaveSelector
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.CertifiedCut.flagEq
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.CertifiedCut.both
-- assemble.py: dropped ECDSAAdd.Entrant.StairPacket.LeaveJ.CertifiedCut.rail_step
end ECDSAAdd.Entrant.StairPacket.LeaveJ.CertifiedCut
end

section
namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.BodyCut
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial LeaveSelector
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 35000
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.LeaveJ.BodyCut
end

section
namespace ECDSAAdd.Entrant.StairPacket.NativeJ
open Arithmetic MappedCompressed IntegerPacket SkywalkRails EnterProof Partial ArchivePortAction WideReference
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.NativeJ
end

-- ==== build-chain: the generic stock chain of the window 120..255 (exit 270) ====
-- ==== build-chain: skeleton: FinalW (from Main), hand-off AtJ/ReadyW, the leaf statements, the three step forms ====
/-! build-chain skeleton: the 120..255 stock chain (exit 270) over the generic fold, with every missing leaf as a
named hypothesis (`*Spec`). Part A (the restated fold chain) and Part B (generic hand-off, FinalW) go into Window;
the leaves are proved one by one and the `Leaves` bundle disappears. -/

-- Part A (the restated fold chain) is in Window since w4r 4295495.

-- ===== Part B: FinalW (moved from Main), the generic hand-off and the window's Before =====
section
namespace ECDSAAdd.Entrant.StairPacket.ArchiveStockRows
open Arithmetic IntegerPacket SkywalkRails WideReference StairArchiveRaw StairArchiveTrace CodecBitSliceVerify ArchivePortAction





end ECDSAAdd.Entrant.StairPacket.ArchiveStockRows
end

section
namespace ECDSAAdd.Entrant.StairPacket.StockWindowW
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial ArchivePortAction ArchiveStockRows
open StockWindowTicket WindowFold WindowChain Secp256k1
set_option linter.unusedVariables false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.StockWindowW
end

-- ==== build-chain: the exit at 270 is the record exit ====
/-! build-chain leaves L7 (ExitProg) and L8 (ExitBridge): the generic exit at 270 is dadon's. -/
section
namespace ECDSAAdd.Entrant.StairPacket.StockWindowW
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial ArchivePortAction ArchiveStockRows
open StockWindowTicket WindowFold WindowChain
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

end ECDSAAdd.Entrant.StairPacket.StockWindowW
end

-- ==== build-chain: archive-key footprints ====
/-! build-chain: the archive-key footprint leaves L4 (KeepLeave), L5 (KeepOlder), L6 (KeepExit). A saved key of
block `i` sits on the 16 code cells of `cellsRestoreP (start i+15)`: the cells of ticks `t-10..t-1` and their
history cells (`t = start i+15 ≤ 255`, where `OB5.sig t` fixes them). -/

section
namespace ECDSAAdd.Entrant.StairPacket.StockWindowW
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial ArchivePortAction ArchiveStockRows
open StockWindowTicket WindowFold WindowChain
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] run

end ECDSAAdd.Entrant.StairPacket.StockWindowW
end

-- ==== build-chain: endpoint, scratch, roundtrip ====
/-! build-chain: the skeleton's leaves L1 (Endpoint), L2 (Scratch), L3 (Roundtrip). -/

section
namespace ECDSAAdd.Entrant.StairPacket.NativeJ
open Arithmetic MappedCompressed IntegerPacket SkywalkRails EnterProof Partial ArchivePortAction WideReference
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.NativeJ
end

section
namespace ECDSAAdd.Entrant.StairPacket.StockWindowW
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial ArchivePortAction ArchiveStockRows
open StockWindowTicket WindowFold WindowChain
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

end ECDSAAdd.Entrant.StairPacket.StockWindowW
end

-- ==== w4entry: the entry portal at 90 ====
/-! w4entry: the entry portal at tick 90 (Portal225Flag family rendered at 90 by portal/render.py). -/

section
namespace ECDSAAdd.Entrant.StairPacket.Portal90Flag
open Arithmetic PortalAnd
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
end ECDSAAdd.Entrant.StairPacket.Portal90Flag

namespace ECDSAAdd.Entrant.StairPacket.Portal90Flag
open Arithmetic PortalAnd
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
end ECDSAAdd.Entrant.StairPacket.Portal90Flag

namespace ECDSAAdd.Entrant.StairPacket.Portal90Flag
open Arithmetic
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
end ECDSAAdd.Entrant.StairPacket.Portal90Flag

namespace ECDSAAdd.Entrant.StairPacket.Portal90Flag
open Arithmetic
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
end ECDSAAdd.Entrant.StairPacket.Portal90Flag

namespace ECDSAAdd.Entrant.StairPacket.Portal90Flag
open Arithmetic MappedCompressed PortalValues
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
end ECDSAAdd.Entrant.StairPacket.Portal90Flag

namespace ECDSAAdd.Entrant.StairPacket.Portal90Flag
open Arithmetic MappedCompressed PortalValues
set_option maxRecDepth 22000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

end ECDSAAdd.Entrant.StairPacket.Portal90Flag

namespace ECDSAAdd.Entrant.StairPacket.Portal90Flag
open Arithmetic MappedCompressed PortalValues RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
end ECDSAAdd.Entrant.StairPacket.Portal90Flag

namespace ECDSAAdd.Entrant.StairPacket.Portal90Flag
open Arithmetic MappedCompressed PortalValues RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

end ECDSAAdd.Entrant.StairPacket.Portal90Flag
end

-- ==== build-chain: the first block at 90 (block 1) ====
/-! build-chain: the first block at 90 (block 1) (first form, after the entry portal): leaves L9 (First) and L10 (FirstBack). -/

section
namespace ECDSAAdd.Entrant.StairPacket.NativeFirstJ
open Arithmetic MappedCompressed IntegerPacket SkywalkRails EnterProof Partial WideReference
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.NativeFirstJ
end

section
namespace ECDSAAdd.Entrant.StairPacket.NativeFirstJ
open Arithmetic MappedCompressed IntegerPacket SkywalkRails EnterProof Partial WideReference
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.NativeFirstJ
end

section
namespace ECDSAAdd.Entrant.StairPacket.StockWindowW
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial ArchivePortAction ArchiveStockRows
open StockWindowTicket WindowFold WindowChain Secp256k1

end ECDSAAdd.Entrant.StairPacket.StockWindowW
end

-- ==== build-chain (120..345): the chain generic in the last block J, and the leaves up to block 18 ====
-- ==== build-chain: SkelG ====
/-! build-chain: the window chain generic in its last block `J` (exit tick `start J+15`); the ship is `J = 12`
(exit 270), the 120..345 window `J = 18` (exit 360). The exit enters through `ExitLeaves`. -/

section
namespace ECDSAAdd.Entrant.StairPacket.StockWindowW
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial ArchivePortAction ArchiveStockRows
open StockWindowTicket WindowFold WindowChain Secp256k1
set_option linter.unusedVariables false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

end ECDSAAdd.Entrant.StairPacket.StockWindowW
end

-- ==== build-chain: Late ====
/-! build-chain (120..345): the head-state facts of an interior block up to `j = 18` (`start j ≤ 345`) that the
Cut needs and that were vacuous up to 255: the older moved history agrees with the origin (`mirror_origin`) and the
sig band is clean before the leave (`band_clean_gen`). -/

section
namespace ECDSAAdd.Entrant.StairPacket.NativeJ
open Arithmetic MappedCompressed IntegerPacket SkywalkRails EnterProof Partial ArchivePortAction WideReference
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.NativeJ
end

section
namespace ECDSAAdd.Entrant.StairPacket.LeaveJ.BodyCut
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial LeaveSelector
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option maxRecDepth 35000
set_option maxHeartbeats 4000000
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.LeaveJ.BodyCut
end

section
namespace ECDSAAdd.Entrant.StairPacket.NativeJ
open Arithmetic MappedCompressed IntegerPacket SkywalkRails EnterProof Partial ArchivePortAction WideReference
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] run SkywalkNat.step

end ECDSAAdd.Entrant.StairPacket.NativeJ
end

-- ==== build-chain: KeepsG ====
/-! build-chain (120..345): the archive-key footprints up to block 18. From tick 267 on, part of a bank's B-side
code cells is moved by the sig frame to the fold `[2071-t, 2079-t]`. -/
section
namespace ECDSAAdd.Entrant.StairPacket.StockWindowW
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial ArchivePortAction ArchiveStockRows
open StockWindowTicket WindowFold WindowChain
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] run

end ECDSAAdd.Entrant.StairPacket.StockWindowW
end

-- ==== build-chain: LeavesG ====
/-! build-chain: the leaves of the 120..345 window (`J = 18`). -/
section
namespace ECDSAAdd.Entrant.StairPacket.StockWindowW
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial ArchivePortAction ArchiveStockRows
open StockWindowTicket WindowFold WindowChain
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

end ECDSAAdd.Entrant.StairPacket.StockWindowW
end

-- ==== window405 (90..390): the exit at 405 (build-chain's render360.py at 405 via helpers/window405/exit/render_x.py:
-- the exit archive's scratch is SA's scratchX 405: 1556+k while a carry wire of the stock tick, the released B-rail
-- wire 790+k beyond, with the end tick's host case from exit/hostpatch.py) ====
-- ==== window405: Exit405 ====
/-! build-chain: dadon's exit-270 families rendered at the exit tick 405 (render360.py): the entry-side portal flags,
the park, the stock end tick, the last-form pack and archive, and the terminal reference. Lists are the closed
formulas at 405; programs are par-b's generic pieces at 405. -/

section

namespace ECDSAAdd.Entrant.StairPacket.Portal405Flag
open Arithmetic PortalAnd
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
end ECDSAAdd.Entrant.StairPacket.Portal405Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal405Flag
open Arithmetic PortalAnd
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
def railA : List Wire := [491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,525,526,527,528]
def railB : List Wire := [856,857,858,859,860,861,862,863,864,865,866,867,868,869,870,871,872,873,874,875,876,877,878,879,880,881,882,883,884,885,886,887,888,889,890,891,892,893]
def bulkA := railA.drop 3
def bulkB := railB.drop 3
end ECDSAAdd.Entrant.StairPacket.Portal405Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal405Flag
open Arithmetic
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
end ECDSAAdd.Entrant.StairPacket.Portal405Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal405Flag
open Arithmetic
set_option maxRecDepth 30000
set_option maxHeartbeats 7000000
end ECDSAAdd.Entrant.StairPacket.Portal405Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.ArchiveBoundary405
open ArchivePortAction StairArchiveIntegerHook CodecBitSliceVerify
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
end ECDSAAdd.Entrant.StairPacket.ArchiveBoundary405

end

section

namespace ECDSAAdd.Entrant.StairPacket.ArchiveBoundary405
open ArchivePortAction CodecBitSliceVerify StairArchiveRaw StairArchiveGates
end ECDSAAdd.Entrant.StairPacket.ArchiveBoundary405

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal405Flag
open Arithmetic MappedCompressed PortalValues
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
end ECDSAAdd.Entrant.StairPacket.Portal405Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal405Flag
open Arithmetic MappedCompressed PortalValues
set_option maxRecDepth 22000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

end ECDSAAdd.Entrant.StairPacket.Portal405Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal405Flag
open Arithmetic MappedCompressed PortalValues RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
def hiPairs := bulkA.zip bulkB
end ECDSAAdd.Entrant.StairPacket.Portal405Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket.Portal405Flag
open Arithmetic MappedCompressed PortalValues RailPair
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option exponentiation.threshold 1024

end ECDSAAdd.Entrant.StairPacket.Portal405Flag

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic IntegerPacket SkywalkRails StairArchiveTrace StairArchiveRaw ArchivePortAction
namespace ArchiveBoundary405
end ArchiveBoundary405
end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket ArchivePortAction
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
attribute [local irreducible] run unrouted
namespace NativePack405
end NativePack405
end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket ArchivePortAction
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
attribute [local irreducible] run unrouted
namespace NativePack405
end NativePack405
end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed RailPair
namespace Portal405Flag
set_option exponentiation.threshold 1024
end Portal405Flag
end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic IntegerPacket MappedCompressed StairArchiveRaw StairArchiveTrace SkywalkRails ArchivePortAction
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
attribute [local irreducible] run
namespace NativePack405
open ArchiveBoundary405
end NativePack405
end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.ParkEndpoint405
open Arithmetic ArchivePortAction
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 1024
def src : List Wire := [1634,1635,1636]
def dst : List Wire := [894,895,896]
end ECDSAAdd.Entrant.StairPacket.ParkEndpoint405

end

section

namespace ECDSAAdd.Entrant.StairPacket.ParkEndpoint405
open Arithmetic MappedCompressed Portal405Flag
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 1024
end ECDSAAdd.Entrant.StairPacket.ParkEndpoint405

end

section

namespace ECDSAAdd.Entrant.StairPacket.ParkEndpoint405
open Arithmetic MappedCompressed
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
end ECDSAAdd.Entrant.StairPacket.ParkEndpoint405

end

section

namespace ECDSAAdd.Entrant.StairPacket.ParkEndpoint405
open Arithmetic MappedCompressed
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.ParkEndpoint405

end

section

namespace ECDSAAdd.Entrant.StairPacket.EndTick405
open Arithmetic MappedCompressed Secp256k1
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
def L:=W.compactSkywalkTickLayout base 405
end ECDSAAdd.Entrant.StairPacket.EndTick405

end

section

namespace ECDSAAdd.Entrant.StairPacket.EndTick405
open Arithmetic Secp256k1 MappedCompressed
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.EndTick405

end

section

namespace ECDSAAdd.Entrant.StairPacket.EndTick405
open Arithmetic Secp256k1 MappedCompressed
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.EndTick405

end

section

namespace ECDSAAdd.Entrant.StairPacket.EndTick405
open Arithmetic MappedCompressed Secp256k1
attribute [local irreducible] run
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
end ECDSAAdd.Entrant.StairPacket.EndTick405

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic ArchivePortAction StairArchiveIntegerHook
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000
namespace ArchiveBoundary405
end ArchiveBoundary405
end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.EndTick405
open Arithmetic MappedCompressed IntegerPacket
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
attribute [local irreducible] run
def readOnly (q:Wire) := OB5.sig 405 q∉L.wires ∨ q=420
instance (q:Wire) : Decidable (readOnly q) := by unfold readOnly;infer_instance
end ECDSAAdd.Entrant.StairPacket.EndTick405

end

section

namespace ECDSAAdd.Entrant.StairPacket.EndTick405
open Arithmetic MappedCompressed Secp256k1
set_option maxHeartbeats 3500000
set_option maxRecDepth 18000
set_option exponentiation.threshold 1024
attribute [local irreducible] run

end ECDSAAdd.Entrant.StairPacket.EndTick405

end

section

namespace ECDSAAdd.Entrant.StairPacket.EndTick405
open Arithmetic MappedCompressed Secp256k1
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.EndTick405

end

section

namespace ECDSAAdd.Entrant.StairPacket.EndTick405
open Arithmetic MappedCompressed Secp256k1 ArchiveBoundary405 ParkEndpoint405
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.EndTick405

end

section

namespace ECDSAAdd.Entrant.StairPacket.ParkEndpoint405
open Arithmetic MappedCompressed IntegerPacket RailPair Portal405Flag ArchiveBoundary405
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def ordinary (q:Wire) : Prop := q∉src ∧ q∉dst ∧ q≠1633 ∧ q≠1631 ∧ q≠1632 ∧ q∉sites hiPairs
instance (q:Wire) : Decidable (ordinary q):=by unfold ordinary;infer_instance
end ECDSAAdd.Entrant.StairPacket.ParkEndpoint405

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack405
open Arithmetic IntegerPacket MappedCompressed SkywalkRails StairArchiveRaw StairArchiveTrace ArchiveBoundary405 ArchivePortAction
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
attribute [local irreducible] run

end ECDSAAdd.Entrant.StairPacket.NativePack405

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack405
open Arithmetic MappedCompressed Secp256k1 IntegerPacket ArchivePortAction ArchiveBoundary405
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.NativePack405

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack405
open Arithmetic MappedCompressed Secp256k1 IntegerPacket ArchivePortAction ArchiveBoundary405 ParkEndpoint405 Portal405Flag StairArchiveTrace SkywalkRails
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 1024
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.NativePack405

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack405
open Arithmetic MappedCompressed Secp256k1 IntegerPacket ArchivePortAction ArchiveBoundary405 ParkEndpoint405 Portal405Flag StairArchiveTrace SkywalkRails
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option exponentiation.threshold 1024
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.NativePack405

end

section

namespace ECDSAAdd.Entrant.StairPacket.WideReference
open Arithmetic MappedCompressed Secp256k1
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000
end ECDSAAdd.Entrant.StairPacket.WideReference

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack405
open Arithmetic MappedCompressed Secp256k1 IntegerPacket ArchivePortAction ArchiveBoundary405
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
attribute [local irreducible] run
open ArchiveBoundary405 ParkEndpoint405 Portal405Flag Secp256k1 SkywalkRails StairArchiveTrace
end ECDSAAdd.Entrant.StairPacket.NativePack405

end

-- ==== window405: LExit405 ====
/-! window405 stage 2: the exit of the window at 405 (`ExitLeaves ⟨20⟩ ArchiveBoundary405.codePorts`), from build-chain's
LExit360.lean with the block-21 hand-off, the last block 20 and the 405 numbers (helpers/window405/exit/lexit.py). -/
section
namespace ECDSAAdd.Entrant.StairPacket.StockWindowW
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial ArchivePortAction ArchiveStockRows
open StockWindowTicket WindowFold WindowChain Secp256k1
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
attribute [local irreducible] run

end ECDSAAdd.Entrant.StairPacket.StockWindowW
end

end
end
end

section
-- Rebalanced closed source chunks; all ordinary declarations and circuit literals retained.
section
open ECDSAAdd
namespace ECDSAAdd.Entrant.A161SupportCover
open Arithmetic FourthASavedCarryDevelop A161FixedFold

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
attribute [local irreducible] ECDSAAdd.wires
theorem used11 : (((A161GenericFold.ambient L g hs96).drop 880).take 80).all cover=true := owChunk 880
theorem used12 : (((A161GenericFold.ambient L g hs96).drop 960).take 80).all cover=true := owChunk 960
theorem used13 : (((A161GenericFold.ambient L g hs96).drop 1040).take 80).all cover=true := owChunk 1040
theorem used14 : (((A161GenericFold.ambient L g hs96).drop 1120).take 80).all cover=true := owChunk 1120
theorem used15 : (((A161GenericFold.ambient L g hs96).drop 1200).take 80).all cover=true := owChunk 1200
theorem used16 : (((A161GenericFold.ambient L g hs96).drop 1280).take 80).all cover=true := owChunk 1280
theorem partition : A161GenericFold.ambient L g hs96 = (((A161GenericFold.ambient L g hs96).drop 0).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 80).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 160).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 240).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 320).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 400).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 480).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 560).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 640).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 720).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 800).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 880).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 960).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 1040).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 1120).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 1200).take 80) ++ (((A161GenericFold.ambient L g hs96).drop 1280).take 80) := by decide +kernel
theorem all_cover : (A161GenericFold.ambient L g hs96).all cover=true := by
 rw [partition]
 simp only [List.all_append,used0,used1,used2,used3,used4,used5,used6,used7,used8,used9,used10,used11,used12,used13,used14,used15,used16,Bool.true_and]


end ECDSAAdd.Entrant.A161SupportCover

section
namespace ECDSAAdd.Entrant.A161FineSupport
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 FourthASavedCarryDevelop A161FixedFold

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
attribute [local irreducible] ECDSAAdd.wires ECDSAAdd.run List.toFinset

theorem middle_in_body (L:CuccaroStreamedSquareWideLayout) (g:Wire) :
 wires (aMiddle L g)⊆wires (aBodyTriple L g) := by
 intro u hu
 simp only [aBodyTriple,aFoldTriple,wires_append,Finset.mem_union]
 exact Or.inr (Or.inr (Or.inl (Or.inr hu)))

theorem ambient_fine : (A161GenericFold.ambient L g hs96).toFinset⊆insert d (wires (aBodyTriple L g)) := by
 intro u hu
 have hh := List.all_eq_true.mp A161SupportCover.all_cover u (List.mem_toFinset.mp hu)
 simp only [A161SupportCover.cover,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at hh
 rcases hh with (hd|hdomain)|hmid
 · exact Finset.mem_insert.mpr (Or.inl hd)
 · exact Finset.mem_insert_of_mem ((hasWire_iff _ _).mp (FullPadSupport.actual_support_ready u hdomain))
 · have hm : u∈wires ParkAData.p0 := A161SupportCover.witness_support ((A161SupportCover.touched_spec _ _).mp hmid)
   have e := congrArg ECDSAAdd.wires ParkAStagedProof.input_eq
   have hn : u∈wires (aMiddle L g) := e ▸ hm
   exact Finset.mem_insert_of_mem (middle_in_body L g hn)

















end ECDSAAdd.Entrant.A161FineSupport
end

section
namespace ECDSAAdd.Entrant.A161Low4Fine
open Arithmetic Arithmetic.CuccaroStreamedSquareWideLayout InverseCarryDevelop ThirdSavedCarryDevelop
 ControlLoan1589BFFold

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
attribute [local irreducible] ECDSAAdd.wires ECDSAAdd.run List.toFinset

theorem ambient_subset (L:CuccaroStreamedSquareWideLayout) (g d:Wire) (hs:List Wire) :
 (A161Low4GenericFold.ambient L g ((hs++L.core.work.take 4)++[d])).toFinset⊆
 (A161GenericFold.ambient L g (hs++[d])).toFinset := by
 intro u hu
 have low:∀u∈L.core.work.take 4,u∈A161GenericFold.domain L := by
  intro u hu
  have sub:(L.core.work.take 4).Sublist (A161Fold.accReg L) := by
   have h:=List.take_sublist 4 (L.core.work.take 161)
   simpa only [A161Fold.accReg,List.take_take,show min 4 161=4 by decide] using h
  have acc:=sub.subset hu
  simp only [A161GenericFold.domain,List.mem_cons,List.mem_append]
  tauto
 simp only [A161Low4GenericFold.ambient,List.mem_toFinset,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hu
 simp only [A161GenericFold.ambient,List.mem_toFinset,List.mem_cons,List.mem_append,List.not_mem_nil,or_false]
 rcases hu with h|h|h|h|((h|h)|h)
 · tauto
 · tauto
 · tauto
 · tauto
 · tauto
 · tauto
 · have hLow:u∈L.core.work.take 4→u∈A161GenericFold.domain L:=low u
   tauto

open A161Low4FixedFold

theorem ambient_fine : (A161Low4GenericFold.ambient L g hs100).toFinset⊆insert d (wires (aBodyTriple L g)) :=
 (ambient_subset L g d (A161Facts.loans95 L)).trans A161FineSupport.ambient_fine

-- assemble.py: dropped ECDSAAdd.Entrant.A161Low4Fine.fold_fine
-- assemble.py: dropped ECDSAAdd.Entrant.A161Low4Fine.body_fine
end ECDSAAdd.Entrant.A161Low4Fine

end

end
section
















section
open ECDSAAdd

-- Verified component KnownSparseFold
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.KnownSparseFold
open Arithmetic ZeroReadDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false

def Zero (K:List Wire)(s:State):Prop:=∀q∈K,s.basis q=false
def remove (K:List Wire)(t:Wire):List Wire:=K.filter (fun q=>decide (q≠t))
def tracked:List Wire:=[4760,4373,4374,4375,4376]
def next (K:List Wire):Instr→List Wire
 | .X t=>remove K t
 | .CX a t=>if a∈K then K else remove K t
 | .CCX a b t=>if a∈K ∨ b∈K then K else remove K t
 | .measureX t _ _=>if t∈tracked then t::remove K t else remove K t

def emit (K:List Wire):Instr→Program
 | .CCX a b t=>if a∈K ∨ b∈K then [] else [.CCX a b t]
 | i=>[i]

theorem zero_remove(K:List Wire)(i:Instr)(s:State)(m:List Bool)(hz:Zero K s):
 Zero (remove K (targetOf i)) (run [i] m s):=by
 intro q hq
 have h:=List.mem_filter.mp hq
 exact (single_target_preserves q i s m (by simpa using Ne.symm (of_decide_eq_true h.2))).trans (hz q h.1)

theorem cx_zero(a t:Wire)(s:State)(m:List Bool)(hz:s.basis a=false):
 run [.CX a t] m s=s:=by simp [run,hz,writeBit]
theorem ccx_zero(a b t:Wire)(s:State)(m:List Bool)(hz:s.basis a=false ∨ s.basis b=false):
 run [.CCX a b t] m s=s:=by rcases hz with hz|hz <;> simp [run,hz,writeBit]

theorem next_zero(K:List Wire)(i:Instr)(s:State)(m:List Bool)(hz:Zero K s):
 Zero (next K i) (run [i] m s):=by
 cases i with
 | X t=>simpa only [next,targetOf] using zero_remove K (.X t) s m hz
 | CX a t=>
  by_cases ha:a∈K
  · simp only [next,if_pos ha]
    rw [cx_zero a t s m (hz a ha)]
    exact hz
  · simpa only [next,if_neg ha] using zero_remove K (.CX a t) s m hz
 | CCX a b t=>
  by_cases h:a∈K ∨ b∈K
  · simp only [next,if_pos h]
    rw [ccx_zero a b t s m (h.elim (fun h=>Or.inl (hz a h)) (fun h=>Or.inr (hz b h)))]
    exact hz
  · simpa only [next,if_neg h] using zero_remove K (.CCX a b t) s m hz
 | measureX t c0 c1=>
  by_cases ht:t∈tracked
  · intro q hq
    simp only [next,if_pos ht,List.mem_cons] at hq
    rcases hq with rfl|hq
    · simp [run,measureAndCorrect,writeBit]
    · exact zero_remove K (.measureX t c0 c1) s m hz q hq
  · simpa only [next,if_neg ht] using zero_remove K (.measureX t c0 c1) s m hz

theorem emit_eq(K:List Wire)(i:Instr)(s:State)(m:List Bool)(hz:Zero K s):
 run (emit K i) m s=run [i] m s:=by
 cases i with
 | X t=>rfl
 | CX a t=>rfl
 | measureX t c0 c1=>rfl
 | CCX a b t=>
  by_cases h:a∈K ∨ b∈K
  · simp only [emit,if_pos h,run]
    exact (ccx_zero a b t s m (h.elim (fun h=>Or.inl (hz a h)) (fun h=>Or.inr (hz b h)))).symm
  · simp only [emit,if_neg h]

theorem majority_zero(K:List Wire)(a b c d:Wire)(nd:[a,b,c,d].Nodup)
 (s:State)(m:List Bool)(hz:Zero K s):Zero (remove K d) (run (majority a b c d) m s):=by
 rw [majority_correct a b c d nd s m]
 intro q hq
 have h:=List.mem_filter.mp hq
 simpa [writeBit,Function.update_apply,of_decide_eq_true h.2,Ne.symm (of_decide_eq_true h.2)] using hz q h.1




end ECDSAAdd.Entrant.KnownSparseFold

end

-- Verified component KnownSparseCert
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.KnownSparseFold
open Arithmetic ZeroReadDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false

def removed(K:List Wire):Instr→Nat
 | .CCX a b _=>if a∈K ∨ b∈K then 1 else 0
 | _=>0

theorem emit_counts(K:List Wire)(i:Instr):
 toffoliCount (emit K i)+removed K i=toffoliCount [i] ∧
 measurementCount (emit K i)=measurementCount [i]:=by
 cases i with
 | X t=>exact ⟨rfl,rfl⟩
 | CX a t=>exact ⟨rfl,rfl⟩
 | measureX t c0 c1=>exact ⟨rfl,rfl⟩
 | CCX a b t=>by_cases h:a∈K ∨ b∈K <;> simp [emit,removed,h,toffoliCount,measurementCount]

theorem emit_sublist(K:List Wire)(i:Instr):(emit K i).Sublist [i]:=by
 cases i with
 | X t=>exact List.Sublist.refl _
 | CX a t=>exact List.Sublist.refl _
 | measureX t c0 c1=>exact List.Sublist.refl _
 | CCX a b t=>by_cases h:a∈K ∨ b∈K <;> simp [emit,h]

inductive Cert : List Wire→Program→Program→List Wire→Nat→Prop
 | nil(K):Cert K [] [] K 0
 | normal(K)(i)(p r)(Kf)(n)(tail:Cert (next K i) p r Kf n):
  Cert K (i::p) (emit K i++r) Kf (removed K i+n)
 | maj(K)(a b c d)(p r)(Kf)(n)(nd:[a,b,c,d].Nodup)
  (tail:Cert (remove K d) p r Kf n):
  Cert K (majority a b c d++p) (majority a b c d++r) Kf n

theorem Cert.correct(K:List Wire)(p r:Program)(Kf:List Wire)(n:Nat)(h:Cert K p r Kf n)
 (s:State)(m:List Bool)(hz:Zero K s):run r m s=run p m s ∧ Zero Kf (run p m s):=by
 induction h generalizing s m with
 | nil K=>exact ⟨rfl,hz⟩
 | normal K i p r Kf n tail ih=>
  have z:=next_zero K i s m hz
  have hi:=ih (run [i] m s) (m.drop (measurementCount [i])) z
  have mm:measurementCount (emit K i)=measurementCount [i]:=(emit_counts K i).2
  constructor
  · change run (emit K i++r) m s=run ([i]++p) m s
    rw [run_cat,run_cat,mm,emit_eq K i s m hz]
    exact hi.1
  · change Zero Kf (run ([i]++p) m s)
    rw [run_cat]
    exact hi.2
 | maj K a b c d p r Kf n nd tail ih=>
  have z:=majority_zero K a b c d nd s m hz
  have hi:=ih (run (majority a b c d) m s) (m.drop (measurementCount (majority a b c d))) z
  constructor
  · rw [run_cat,run_cat]
    exact hi.1
  · rw [run_cat]
    exact hi.2

theorem Cert.counts(K:List Wire)(p r:Program)(Kf:List Wire)(n:Nat)(h:Cert K p r Kf n):
 toffoliCount r+n=toffoliCount p ∧ measurementCount r=measurementCount p:=by
 induction h with
 | nil K=>exact ⟨rfl,rfl⟩
 | normal K i p r Kf n tail ih=>
  have e:=emit_counts K i
  change toffoliCount (emit K i++r)+(removed K i+n)=toffoliCount ([i]++p) ∧
   measurementCount (emit K i++r)=measurementCount ([i]++p)
  simp only [toffoliCount_append,measurementCount_append]
  exact ⟨by omega,by (clear * - ih e; omega)⟩
 | maj K a b c d p r Kf n nd tail ih=>
  simp only [toffoliCount_append,measurementCount_append]
  exact ⟨by omega,by omega⟩

theorem Cert.sublist(K:List Wire)(p r:Program)(Kf:List Wire)(n:Nat)(h:Cert K p r Kf n):r.Sublist p:=by
 induction h with
 | nil K=>exact List.Sublist.refl _
 | normal K i p r Kf n tail ih=>exact (emit_sublist K i).append ih
 | maj K a b c d p r Kf n nd tail ih=>exact (List.Sublist.refl _).append ih

theorem Cert.append(K Kmid Kf:List Wire)(p r p' r':Program)(n n':Nat)
 (h:Cert K p r Kmid n)(h':Cert Kmid p' r' Kf n'):
 Cert K (p++p') (r++r') Kf (n+n'):=by
 induction h with
 | nil K=>simpa using h'
 | normal K i p r Kmid n tail ih=>
  simpa only [List.cons_append,List.append_assoc,Nat.add_assoc] using Cert.normal K i (p++p') (r++r') Kf (n+n') (ih h')
 | maj K a b c d p r Kmid n nd tail ih=>
  simpa only [List.append_assoc] using Cert.maj K a b c d (p++p') (r++r') Kf (n+n') nd (ih h')





end ECDSAAdd.Entrant.KnownSparseFold

end

-- Verified component KnownSparseCompiler
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.KnownSparseFold
open Arithmetic ZeroReadDevelop
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false

structure Checked(K:List Wire)(p:Program) where
 out:Program
 final:List Wire
 saved:Nat
 proof:Cert K p out final saved

def normal(K:List Wire)(i:Instr)(p:Program)(r:Option (Checked (next K i) p)):
 Option (Checked K (i::p)):=r.map (fun v=>⟨emit K i++v.out,v.final,removed K i+v.saved,Cert.normal K i p v.out v.final v.saved v.proof⟩)

def compileFuel(K:List Wire):Nat→(p:Program)→Option (Checked K p)
 | 0,_=>none
 | _+1,[]=>some ⟨[],K,0,Cert.nil K⟩
 | n+1,.CX a b::.CX aa c::.CCX bb cc d::i3::i4::i5::rest=>
  if hm:(Instr.CX a b::.CX aa c::.CCX bb cc d::i3::i4::i5::rest).take 6=majority a b c d ∧ [a,b,c,d].Nodup then
   match compileFuel (remove K d) n rest with
   | none=>none
   | some r=>some ⟨majority a b c d++r.out,r.final,r.saved,by
      have hp:(Instr.CX a b::.CX aa c::.CCX bb cc d::i3::i4::i5::rest)=majority a b c d++rest:=by
       calc
        _=(Instr.CX a b::.CX aa c::.CCX bb cc d::i3::i4::i5::rest).take 6++
          (Instr.CX a b::.CX aa c::.CCX bb cc d::i3::i4::i5::rest).drop 6:=(List.take_append_drop 6 _).symm
        _=majority a b c d++rest:=by rw [hm.1];rfl
      simpa only [←hp] using Cert.maj K a b c d rest r.out r.final r.saved hm.2 r.proof⟩
  else normal K (.CX a b) (.CX aa c::.CCX bb cc d::i3::i4::i5::rest)
   (compileFuel (next K (.CX a b)) n (.CX aa c::.CCX bb cc d::i3::i4::i5::rest))
 | n+1,i::rest=>normal K i rest (compileFuel (next K i) n rest)

-- assemble.py: dropped ECDSAAdd.Entrant.KnownSparseFold.majorityHead
-- assemble.py: dropped ECDSAAdd.Entrant.KnownSparseFold.cutAux
end ECDSAAdd.Entrant.KnownSparseFold

end

-- Verified component KnownSparseApply
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.KnownSparseFold
open Arithmetic
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000


























end ECDSAAdd.Entrant.KnownSparseFold

end

-- Verified component KnownSparseResult
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.KnownSparseFold
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

theorem result_isSome {α β:Type}(o:Option α)(f:α→β)(v:β)(h:o.map f=some v):o.isSome=true:=by
 cases o with
 | none=>simp at h
 | some a=>rfl

def fromResult {α β:Type}(o:Option α)(f:α→β)(v:β)(h:o.map f=some v):α:=
 o.get (result_isSome o f v h)

theorem fromResult_eq {α β:Type}(o:Option α)(f:α→β)(v:β)(h:o.map f=some v):
 f (fromResult o f v h)=v:=by
 cases o with
 | none=>simp at h
 | some a=>exact Option.some.inj h

structure ExactChecked(K:List Wire)(p:Program)(Kf:List Wire)(n:Nat) where
 out:Program
 proof:Cert K p out Kf n

def normalize(K:List Wire)(p:Program)(Kf:List Wire)(n:Nat)(o:Option (Checked K p))
 (h:o.map (fun r=>(r.saved,r.final))=some (n,Kf)):ExactChecked K p Kf n:=
 let r:=fromResult o (fun r=>(r.saved,r.final)) (n,Kf) h
 have he:(r.saved,r.final)=(n,Kf):=fromResult_eq o (fun r=>(r.saved,r.final)) (n,Kf) h
 ⟨r.out,by
   have hs:r.saved=n:=congrArg Prod.fst he
   have hf:r.final=Kf:=congrArg Prod.snd he
   simpa only [hs,hf] using r.proof⟩

def ExactChecked.append(K Km Kf:List Wire)(p q:Program)(n m:Nat)
 (a:ExactChecked K p Km n)(b:ExactChecked Km q Kf m):ExactChecked K (p++q) Kf (n+m):=
 ⟨a.out++b.out,Cert.append K Km Kf p a.out q b.out n m a.proof b.proof⟩

end ECDSAAdd.Entrant.KnownSparseFold

end

-- Verified component KnownCMidStaged
section
open ECDSAAdd ECDSAAdd.Entrant
namespace ECDSAAdd.Entrant.KnownCMidStaged
open Arithmetic KnownSparseFold
set_option autoImplicit false

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000
set_option linter.unusedSimpArgs false
def known0:List Wire:=[4373,4374,4375,4376,4760]
def known1:List Wire:=[4760]
def known2:List Wire:=[4760]
def known3:List Wire:=[4373,4374,4375,4376,4760]
def known4:List Wire:=[4373,4374,4375,4376,4760]
def known5:List Wire:=[4373,4374,4375,4376,4760]
def known6:List Wire:=[4373,4374,4375,4376,4760]
def known7:List Wire:=[4373,4374,4375,4376,4760]
def known8:List Wire:=[4373,4374,4375,4376,4760]
def known9:List Wire:=[4373,4374,4375,4376,4760]
def known10:List Wire:=[4373,4374,4375,4376,4760]
def known11:List Wire:=[4373,4374,4375,4376,4760]
def known12:List Wire:=[4373,4374,4375,4376,4760]
def known13:List Wire:=[4373,4374,4375,4376,4760]
def known14:List Wire:=[4373,4374,4375,4376,4760]
def known15:List Wire:=[4373,4374,4375,4376,4760]
def known16:List Wire:=[4373,4374,4375,4376,4760]
def known17:List Wire:=[4373,4374,4375,4376,4760]
def known18:List Wire:=[4373,4374,4375,4376,4760]
def known19:List Wire:=[4373,4374,4375,4376,4760]
def known20:List Wire:=[4760]
def known21:List Wire:=[4760]
def known22:List Wire:=[4760]
def known23:List Wire:=[4760]
def known24:List Wire:=[4760]
def known25:List Wire:=[4760]
def known26:List Wire:=[4760]
def known27:List Wire:=[4760]
def known28:List Wire:=[4760]
def known29:List Wire:=[4760]
def known30:List Wire:=[4760]
def known31:List Wire:=[4760]
def known32:List Wire:=[4760]
def known33:List Wire:=[4760]
def known34:List Wire:=[4760]
def known35:List Wire:=[4760]
def known36:List Wire:=[4760]
def known37:List Wire:=[4760]
def known38:List Wire:=[4373,4374,4375,4376,4760]
def known39:List Wire:=[4373,4374,4375,4376,4760]
def known40:List Wire:=[4373,4374,4375,4376,4760]
def known41:List Wire:=[4373,4374,4375,4376,4760]
def known42:List Wire:=[4373,4374,4375,4376,4760]
def known43:List Wire:=[4373,4374,4375,4376,4760]
def known44:List Wire:=[4373,4374,4375,4376,4760]
def known45:List Wire:=[4373,4374,4375,4376,4760]
def known46:List Wire:=[4373,4374,4375,4376,4760]
def known47:List Wire:=[4373,4374,4375,4376,4760]
def known48:List Wire:=[4373,4374,4375,4376,4760]
def known49:List Wire:=[4373,4374,4375,4376,4760]
def known50:List Wire:=[4373,4374,4375,4376,4760]
def known51:List Wire:=[4373,4374,4375,4376,4760]
def known52:List Wire:=[4373,4374,4375,4376,4760]
def known53:List Wire:=[4373,4374,4375,4376,4760]
def known54:List Wire:=[4373,4374,4375,4376,4760]
def known55:List Wire:=[4373,4374,4375,4376,4760]
def known56:List Wire:=[4373,4374,4375,4376,4760]
def known57:List Wire:=[4376,4760]
def known58:List Wire:=[4760]
def known59:List Wire:=[4760]
def known60:List Wire:=[4373,4374,4375,4376,4760]
theorem result0:(compileFuel known0 127 block0).map (fun r=>(r.saved,r.final))=some (0,known1):=by decide +kernel
def opt0:ExactChecked known0 block0 known1 0:=normalize _ _ _ _ _ result0
theorem result1:(compileFuel known1 129 block1).map (fun r=>(r.saved,r.final))=some (0,known2):=by decide +kernel
def opt1:ExactChecked known1 block1 known2 0:=normalize _ _ _ _ _ result1
theorem result2:(compileFuel known2 129 block2).map (fun r=>(r.saved,r.final))=some (0,known3):=by decide +kernel
def opt2:ExactChecked known2 block2 known3 0:=normalize _ _ _ _ _ result2
theorem result3:(compileFuel known3 129 block3).map (fun r=>(r.saved,r.final))=some (0,known4):=by decide +kernel
def opt3:ExactChecked known3 block3 known4 0:=normalize _ _ _ _ _ result3
theorem result4:(compileFuel known4 129 block4).map (fun r=>(r.saved,r.final))=some (0,known5):=by decide +kernel
def opt4:ExactChecked known4 block4 known5 0:=normalize _ _ _ _ _ result4
theorem result5:(compileFuel known5 126 block5).map (fun r=>(r.saved,r.final))=some (4,known6):=by decide +kernel
def opt5:ExactChecked known5 block5 known6 4:=normalize _ _ _ _ _ result5
theorem result6:(compileFuel known6 127 block6).map (fun r=>(r.saved,r.final))=some (0,known7):=by decide +kernel
def opt6:ExactChecked known6 block6 known7 0:=normalize _ _ _ _ _ result6
theorem result7:(compileFuel known7 127 block7).map (fun r=>(r.saved,r.final))=some (0,known8):=by decide +kernel
def opt7:ExactChecked known7 block7 known8 0:=normalize _ _ _ _ _ result7
theorem result8:(compileFuel known8 127 block8).map (fun r=>(r.saved,r.final))=some (0,known9):=by decide +kernel
def opt8:ExactChecked known8 block8 known9 0:=normalize _ _ _ _ _ result8
theorem result9:(compileFuel known9 127 block9).map (fun r=>(r.saved,r.final))=some (0,known10):=by decide +kernel
def opt9:ExactChecked known9 block9 known10 0:=normalize _ _ _ _ _ result9
theorem result10:(compileFuel known10 127 block10).map (fun r=>(r.saved,r.final))=some (0,known11):=by decide +kernel
def opt10:ExactChecked known10 block10 known11 0:=normalize _ _ _ _ _ result10
theorem result11:(compileFuel known11 127 block11).map (fun r=>(r.saved,r.final))=some (0,known12):=by decide +kernel
def opt11:ExactChecked known11 block11 known12 0:=normalize _ _ _ _ _ result11
theorem result12:(compileFuel known12 127 block12).map (fun r=>(r.saved,r.final))=some (0,known13):=by decide +kernel
def opt12:ExactChecked known12 block12 known13 0:=normalize _ _ _ _ _ result12
theorem result13:(compileFuel known13 129 block13).map (fun r=>(r.saved,r.final))=some (0,known14):=by decide +kernel
def opt13:ExactChecked known13 block13 known14 0:=normalize _ _ _ _ _ result13
theorem result14:(compileFuel known14 129 block14).map (fun r=>(r.saved,r.final))=some (0,known15):=by decide +kernel
def opt14:ExactChecked known14 block14 known15 0:=normalize _ _ _ _ _ result14
theorem result15:(compileFuel known15 129 block15).map (fun r=>(r.saved,r.final))=some (0,known16):=by decide +kernel
def opt15:ExactChecked known15 block15 known16 0:=normalize _ _ _ _ _ result15
theorem result16:(compileFuel known16 129 block16).map (fun r=>(r.saved,r.final))=some (0,known17):=by decide +kernel
def opt16:ExactChecked known16 block16 known17 0:=normalize _ _ _ _ _ result16
theorem result17:(compileFuel known17 129 block17).map (fun r=>(r.saved,r.final))=some (0,known18):=by decide +kernel
def opt17:ExactChecked known17 block17 known18 0:=normalize _ _ _ _ _ result17
theorem result18:(compileFuel known18 129 block18).map (fun r=>(r.saved,r.final))=some (0,known19):=by decide +kernel
def opt18:ExactChecked known18 block18 known19 0:=normalize _ _ _ _ _ result18
theorem result19:(compileFuel known19 125 block19).map (fun r=>(r.saved,r.final))=some (0,known20):=by decide +kernel
def opt19:ExactChecked known19 block19 known20 0:=normalize _ _ _ _ _ result19
theorem result20:(compileFuel known20 128 block20).map (fun r=>(r.saved,r.final))=some (0,known21):=by decide +kernel
def opt20:ExactChecked known20 block20 known21 0:=normalize _ _ _ _ _ result20
theorem result21:(compileFuel known21 127 block21).map (fun r=>(r.saved,r.final))=some (0,known22):=by decide +kernel
def opt21:ExactChecked known21 block21 known22 0:=normalize _ _ _ _ _ result21
theorem result22:(compileFuel known22 127 block22).map (fun r=>(r.saved,r.final))=some (0,known23):=by decide +kernel
def opt22:ExactChecked known22 block22 known23 0:=normalize _ _ _ _ _ result22
theorem result23:(compileFuel known23 127 block23).map (fun r=>(r.saved,r.final))=some (0,known24):=by decide +kernel
def opt23:ExactChecked known23 block23 known24 0:=normalize _ _ _ _ _ result23
theorem result24:(compileFuel known24 127 block24).map (fun r=>(r.saved,r.final))=some (0,known25):=by decide +kernel
def opt24:ExactChecked known24 block24 known25 0:=normalize _ _ _ _ _ result24
theorem result25:(compileFuel known25 127 block25).map (fun r=>(r.saved,r.final))=some (0,known26):=by decide +kernel
def opt25:ExactChecked known25 block25 known26 0:=normalize _ _ _ _ _ result25
theorem result26:(compileFuel known26 127 block26).map (fun r=>(r.saved,r.final))=some (0,known27):=by decide +kernel
def opt26:ExactChecked known26 block26 known27 0:=normalize _ _ _ _ _ result26
theorem result27:(compileFuel known27 127 block27).map (fun r=>(r.saved,r.final))=some (0,known28):=by decide +kernel
def opt27:ExactChecked known27 block27 known28 0:=normalize _ _ _ _ _ result27
theorem result28:(compileFuel known28 127 block28).map (fun r=>(r.saved,r.final))=some (0,known29):=by decide +kernel
def opt28:ExactChecked known28 block28 known29 0:=normalize _ _ _ _ _ result28
theorem result29:(compileFuel known29 127 block29).map (fun r=>(r.saved,r.final))=some (0,known30):=by decide +kernel
def opt29:ExactChecked known29 block29 known30 0:=normalize _ _ _ _ _ result29
theorem result30:(compileFuel known30 127 block30).map (fun r=>(r.saved,r.final))=some (0,known31):=by decide +kernel
def opt30:ExactChecked known30 block30 known31 0:=normalize _ _ _ _ _ result30
theorem result31:(compileFuel known31 129 block31).map (fun r=>(r.saved,r.final))=some (0,known32):=by decide +kernel
def opt31:ExactChecked known31 block31 known32 0:=normalize _ _ _ _ _ result31
theorem result32:(compileFuel known32 129 block32).map (fun r=>(r.saved,r.final))=some (0,known33):=by decide +kernel
def opt32:ExactChecked known32 block32 known33 0:=normalize _ _ _ _ _ result32
theorem result33:(compileFuel known33 129 block33).map (fun r=>(r.saved,r.final))=some (0,known34):=by decide +kernel
def opt33:ExactChecked known33 block33 known34 0:=normalize _ _ _ _ _ result33
theorem result34:(compileFuel known34 129 block34).map (fun r=>(r.saved,r.final))=some (0,known35):=by decide +kernel
def opt34:ExactChecked known34 block34 known35 0:=normalize _ _ _ _ _ result34
theorem result35:(compileFuel known35 129 block35).map (fun r=>(r.saved,r.final))=some (0,known36):=by decide +kernel
def opt35:ExactChecked known35 block35 known36 0:=normalize _ _ _ _ _ result35
theorem result36:(compileFuel known36 129 block36).map (fun r=>(r.saved,r.final))=some (0,known37):=by decide +kernel
def opt36:ExactChecked known36 block36 known37 0:=normalize _ _ _ _ _ result36
theorem result37:(compileFuel known37 129 block37).map (fun r=>(r.saved,r.final))=some (4,known38):=by decide +kernel
def opt37:ExactChecked known37 block37 known38 4:=normalize _ _ _ _ _ result37
theorem result38:(compileFuel known38 129 block38).map (fun r=>(r.saved,r.final))=some (0,known39):=by decide +kernel
def opt38:ExactChecked known38 block38 known39 0:=normalize _ _ _ _ _ result38
theorem result39:(compileFuel known39 129 block39).map (fun r=>(r.saved,r.final))=some (0,known40):=by decide +kernel
def opt39:ExactChecked known39 block39 known40 0:=normalize _ _ _ _ _ result39
theorem result40:(compileFuel known40 129 block40).map (fun r=>(r.saved,r.final))=some (0,known41):=by decide +kernel
def opt40:ExactChecked known40 block40 known41 0:=normalize _ _ _ _ _ result40
theorem result41:(compileFuel known41 129 block41).map (fun r=>(r.saved,r.final))=some (0,known42):=by decide +kernel
def opt41:ExactChecked known41 block41 known42 0:=normalize _ _ _ _ _ result41
theorem result42:(compileFuel known42 129 block42).map (fun r=>(r.saved,r.final))=some (0,known43):=by decide +kernel
def opt42:ExactChecked known42 block42 known43 0:=normalize _ _ _ _ _ result42
theorem result43:(compileFuel known43 129 block43).map (fun r=>(r.saved,r.final))=some (0,known44):=by decide +kernel
def opt43:ExactChecked known43 block43 known44 0:=normalize _ _ _ _ _ result43
theorem result44:(compileFuel known44 129 block44).map (fun r=>(r.saved,r.final))=some (0,known45):=by decide +kernel
def opt44:ExactChecked known44 block44 known45 0:=normalize _ _ _ _ _ result44
theorem result45:(compileFuel known45 129 block45).map (fun r=>(r.saved,r.final))=some (0,known46):=by decide +kernel
def opt45:ExactChecked known45 block45 known46 0:=normalize _ _ _ _ _ result45
theorem result46:(compileFuel known46 129 block46).map (fun r=>(r.saved,r.final))=some (0,known47):=by decide +kernel
def opt46:ExactChecked known46 block46 known47 0:=normalize _ _ _ _ _ result46
theorem result47:(compileFuel known47 129 block47).map (fun r=>(r.saved,r.final))=some (0,known48):=by decide +kernel
def opt47:ExactChecked known47 block47 known48 0:=normalize _ _ _ _ _ result47
theorem result48:(compileFuel known48 129 block48).map (fun r=>(r.saved,r.final))=some (0,known49):=by decide +kernel
def opt48:ExactChecked known48 block48 known49 0:=normalize _ _ _ _ _ result48
theorem result49:(compileFuel known49 129 block49).map (fun r=>(r.saved,r.final))=some (0,known50):=by decide +kernel
def opt49:ExactChecked known49 block49 known50 0:=normalize _ _ _ _ _ result49
theorem result50:(compileFuel known50 129 block50).map (fun r=>(r.saved,r.final))=some (0,known51):=by decide +kernel
def opt50:ExactChecked known50 block50 known51 0:=normalize _ _ _ _ _ result50
theorem result51:(compileFuel known51 129 block51).map (fun r=>(r.saved,r.final))=some (0,known52):=by decide +kernel
def opt51:ExactChecked known51 block51 known52 0:=normalize _ _ _ _ _ result51
theorem result52:(compileFuel known52 129 block52).map (fun r=>(r.saved,r.final))=some (0,known53):=by decide +kernel
def opt52:ExactChecked known52 block52 known53 0:=normalize _ _ _ _ _ result52
theorem result53:(compileFuel known53 129 block53).map (fun r=>(r.saved,r.final))=some (0,known54):=by decide +kernel
def opt53:ExactChecked known53 block53 known54 0:=normalize _ _ _ _ _ result53
theorem result54:(compileFuel known54 129 block54).map (fun r=>(r.saved,r.final))=some (0,known55):=by decide +kernel
def opt54:ExactChecked known54 block54 known55 0:=normalize _ _ _ _ _ result54
theorem result55:(compileFuel known55 129 block55).map (fun r=>(r.saved,r.final))=some (0,known56):=by decide +kernel
def opt55:ExactChecked known55 block55 known56 0:=normalize _ _ _ _ _ result55
theorem result56:(compileFuel known56 129 block56).map (fun r=>(r.saved,r.final))=some (0,known57):=by decide +kernel
def opt56:ExactChecked known56 block56 known57 0:=normalize _ _ _ _ _ result56
theorem result57:(compileFuel known57 127 block57).map (fun r=>(r.saved,r.final))=some (0,known58):=by decide +kernel
def opt57:ExactChecked known57 block57 known58 0:=normalize _ _ _ _ _ result57
theorem result58:(compileFuel known58 129 block58).map (fun r=>(r.saved,r.final))=some (0,known59):=by decide +kernel
def opt58:ExactChecked known58 block58 known59 0:=normalize _ _ _ _ _ result58
theorem result59:(compileFuel known59 72 block59).map (fun r=>(r.saved,r.final))=some (0,known60):=by decide +kernel
def opt59:ExactChecked known59 block59 known60 0:=normalize _ _ _ _ _ result59
def join1_3Opt:ExactChecked known1 join1_3 known3 0:=ExactChecked.append _ _ _ _ _ _ _ opt1 opt2
def join0_3Opt:ExactChecked known0 join0_3 known3 0:=ExactChecked.append _ _ _ _ _ _ _ opt0 join1_3Opt
def join3_5Opt:ExactChecked known3 join3_5 known5 0:=ExactChecked.append _ _ _ _ _ _ _ opt3 opt4
def join5_7Opt:ExactChecked known5 join5_7 known7 4:=ExactChecked.append _ _ _ _ _ _ _ opt5 opt6
def join3_7Opt:ExactChecked known3 join3_7 known7 4:=ExactChecked.append _ _ _ _ _ _ _ join3_5Opt join5_7Opt
def join0_7Opt:ExactChecked known0 join0_7 known7 4:=ExactChecked.append _ _ _ _ _ _ _ join0_3Opt join3_7Opt
def join7_9Opt:ExactChecked known7 join7_9 known9 0:=ExactChecked.append _ _ _ _ _ _ _ opt7 opt8
def join9_11Opt:ExactChecked known9 join9_11 known11 0:=ExactChecked.append _ _ _ _ _ _ _ opt9 opt10
def join7_11Opt:ExactChecked known7 join7_11 known11 0:=ExactChecked.append _ _ _ _ _ _ _ join7_9Opt join9_11Opt
def join11_13Opt:ExactChecked known11 join11_13 known13 0:=ExactChecked.append _ _ _ _ _ _ _ opt11 opt12
def join13_15Opt:ExactChecked known13 join13_15 known15 0:=ExactChecked.append _ _ _ _ _ _ _ opt13 opt14
def join11_15Opt:ExactChecked known11 join11_15 known15 0:=ExactChecked.append _ _ _ _ _ _ _ join11_13Opt join13_15Opt
def join7_15Opt:ExactChecked known7 join7_15 known15 0:=ExactChecked.append _ _ _ _ _ _ _ join7_11Opt join11_15Opt
def join0_15Opt:ExactChecked known0 join0_15 known15 4:=ExactChecked.append _ _ _ _ _ _ _ join0_7Opt join7_15Opt
def join16_18Opt:ExactChecked known16 join16_18 known18 0:=ExactChecked.append _ _ _ _ _ _ _ opt16 opt17
def join15_18Opt:ExactChecked known15 join15_18 known18 0:=ExactChecked.append _ _ _ _ _ _ _ opt15 join16_18Opt
def join18_20Opt:ExactChecked known18 join18_20 known20 0:=ExactChecked.append _ _ _ _ _ _ _ opt18 opt19
def join20_22Opt:ExactChecked known20 join20_22 known22 0:=ExactChecked.append _ _ _ _ _ _ _ opt20 opt21
def join18_22Opt:ExactChecked known18 join18_22 known22 0:=ExactChecked.append _ _ _ _ _ _ _ join18_20Opt join20_22Opt
def join15_22Opt:ExactChecked known15 join15_22 known22 0:=ExactChecked.append _ _ _ _ _ _ _ join15_18Opt join18_22Opt
def join22_24Opt:ExactChecked known22 join22_24 known24 0:=ExactChecked.append _ _ _ _ _ _ _ opt22 opt23
def join24_26Opt:ExactChecked known24 join24_26 known26 0:=ExactChecked.append _ _ _ _ _ _ _ opt24 opt25
def join22_26Opt:ExactChecked known22 join22_26 known26 0:=ExactChecked.append _ _ _ _ _ _ _ join22_24Opt join24_26Opt
def join26_28Opt:ExactChecked known26 join26_28 known28 0:=ExactChecked.append _ _ _ _ _ _ _ opt26 opt27
def join28_30Opt:ExactChecked known28 join28_30 known30 0:=ExactChecked.append _ _ _ _ _ _ _ opt28 opt29
def join26_30Opt:ExactChecked known26 join26_30 known30 0:=ExactChecked.append _ _ _ _ _ _ _ join26_28Opt join28_30Opt
def join22_30Opt:ExactChecked known22 join22_30 known30 0:=ExactChecked.append _ _ _ _ _ _ _ join22_26Opt join26_30Opt
def join15_30Opt:ExactChecked known15 join15_30 known30 0:=ExactChecked.append _ _ _ _ _ _ _ join15_22Opt join22_30Opt
def join0_30Opt:ExactChecked known0 join0_30 known30 4:=ExactChecked.append _ _ _ _ _ _ _ join0_15Opt join15_30Opt
def join31_33Opt:ExactChecked known31 join31_33 known33 0:=ExactChecked.append _ _ _ _ _ _ _ opt31 opt32
def join30_33Opt:ExactChecked known30 join30_33 known33 0:=ExactChecked.append _ _ _ _ _ _ _ opt30 join31_33Opt
def join33_35Opt:ExactChecked known33 join33_35 known35 0:=ExactChecked.append _ _ _ _ _ _ _ opt33 opt34
def join35_37Opt:ExactChecked known35 join35_37 known37 0:=ExactChecked.append _ _ _ _ _ _ _ opt35 opt36
def join33_37Opt:ExactChecked known33 join33_37 known37 0:=ExactChecked.append _ _ _ _ _ _ _ join33_35Opt join35_37Opt
def join30_37Opt:ExactChecked known30 join30_37 known37 0:=ExactChecked.append _ _ _ _ _ _ _ join30_33Opt join33_37Opt
def join37_39Opt:ExactChecked known37 join37_39 known39 4:=ExactChecked.append _ _ _ _ _ _ _ opt37 opt38
def join39_41Opt:ExactChecked known39 join39_41 known41 0:=ExactChecked.append _ _ _ _ _ _ _ opt39 opt40
def join37_41Opt:ExactChecked known37 join37_41 known41 4:=ExactChecked.append _ _ _ _ _ _ _ join37_39Opt join39_41Opt
def join41_43Opt:ExactChecked known41 join41_43 known43 0:=ExactChecked.append _ _ _ _ _ _ _ opt41 opt42
def join43_45Opt:ExactChecked known43 join43_45 known45 0:=ExactChecked.append _ _ _ _ _ _ _ opt43 opt44
def join41_45Opt:ExactChecked known41 join41_45 known45 0:=ExactChecked.append _ _ _ _ _ _ _ join41_43Opt join43_45Opt
def join37_45Opt:ExactChecked known37 join37_45 known45 4:=ExactChecked.append _ _ _ _ _ _ _ join37_41Opt join41_45Opt
def join30_45Opt:ExactChecked known30 join30_45 known45 4:=ExactChecked.append _ _ _ _ _ _ _ join30_37Opt join37_45Opt
def join46_48Opt:ExactChecked known46 join46_48 known48 0:=ExactChecked.append _ _ _ _ _ _ _ opt46 opt47
def join45_48Opt:ExactChecked known45 join45_48 known48 0:=ExactChecked.append _ _ _ _ _ _ _ opt45 join46_48Opt
def join48_50Opt:ExactChecked known48 join48_50 known50 0:=ExactChecked.append _ _ _ _ _ _ _ opt48 opt49
def join50_52Opt:ExactChecked known50 join50_52 known52 0:=ExactChecked.append _ _ _ _ _ _ _ opt50 opt51
def join48_52Opt:ExactChecked known48 join48_52 known52 0:=ExactChecked.append _ _ _ _ _ _ _ join48_50Opt join50_52Opt
def join45_52Opt:ExactChecked known45 join45_52 known52 0:=ExactChecked.append _ _ _ _ _ _ _ join45_48Opt join48_52Opt
def join52_54Opt:ExactChecked known52 join52_54 known54 0:=ExactChecked.append _ _ _ _ _ _ _ opt52 opt53
def join54_56Opt:ExactChecked known54 join54_56 known56 0:=ExactChecked.append _ _ _ _ _ _ _ opt54 opt55
def join52_56Opt:ExactChecked known52 join52_56 known56 0:=ExactChecked.append _ _ _ _ _ _ _ join52_54Opt join54_56Opt
def join56_58Opt:ExactChecked known56 join56_58 known58 0:=ExactChecked.append _ _ _ _ _ _ _ opt56 opt57
def join58_60Opt:ExactChecked known58 join58_60 known60 0:=ExactChecked.append _ _ _ _ _ _ _ opt58 opt59
def join56_60Opt:ExactChecked known56 join56_60 known60 0:=ExactChecked.append _ _ _ _ _ _ _ join56_58Opt join58_60Opt
def join52_60Opt:ExactChecked known52 join52_60 known60 0:=ExactChecked.append _ _ _ _ _ _ _ join52_56Opt join56_60Opt
def join45_60Opt:ExactChecked known45 join45_60 known60 0:=ExactChecked.append _ _ _ _ _ _ _ join45_52Opt join52_60Opt
def join30_60Opt:ExactChecked known30 join30_60 known60 4:=ExactChecked.append _ _ _ _ _ _ _ join30_45Opt join45_60Opt
def join0_60Opt:ExactChecked known0 join0_60 known60 8:=ExactChecked.append _ _ _ _ _ _ _ join0_30Opt join30_60Opt
def body:Program:=join0_60Opt.out
-- D1 (gate margin): the compiler output is stated once, in Fold98 (`bank_match`).
theorem literal_verified:ParkAProgramBool.programEq literal (C163Low4Middle.bankChecked.out)=true:=by
 unfold C163Low4Middle.bankChecked
 exact ECDSAAdd.Entrant.D1Opt.get_of_elim C163Low4Middle.bank_match C163Low4Middle.compiled_bank
theorem literal_eq:literal=C163Low4Middle.bankChecked.out:=ParkAProgramBool.programEq_sound _ _ literal_verified
theorem cert:Cert known0 (C163Low4Middle.bankChecked.out) body known60 8:=
 Eq.mp (congrArg (fun P:Program=>Cert known0 P body known60 8) literal_eq) join0_60Opt.proof

end ECDSAAdd.Entrant.KnownCMidStaged

end

-- Verified component KnownAMidStaged
-- stack-split: close scopes open at original line 25424
end
end
end
