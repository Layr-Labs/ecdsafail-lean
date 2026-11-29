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
import ECDSAAdd.Submission.Entrant.MainC5
-- (split from 6c298856 Main.lean lines 49735-53293; scoped state replayed)
section
section
section
set_option linter.unusedSimpArgs false
section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
open ECDSAAdd.Entrant.OddStockLockstep (v_in_used7)
open ECDSAAdd.Entrant.OddStockLockstep (v_safe_canon)
open ECDSAAdd.Entrant.OddStockLockstep (hlab_p0_1542)
set_option Elab.async false
set_option stderrAsMessages false
set_option Elab.async false
set_option stderrAsMessages false
set_option Elab.async false
set_option stderrAsMessages false
set_option Elab.async false
set_option stderrAsMessages false
open ECDSAAdd.Entrant.StairPacket.ExteriorDivReady (begin_pair_odd)
open ECDSAAdd.Entrant.OddOuterBridge (mapped_regNC)
open ECDSAAdd.Entrant.StairPacket.WindowKernelReplay (stdOfOdd_val)
open ECDSAAdd.Entrant.StairPacket.WindowKernelReplay (stdOfOdd_agree)
open ECDSAAdd.Entrant.Window45Dialog (chainComm)
open ECDSAAdd.Entrant.Window45Dialog (outerClean)
open ECDSAAdd.Entrant.StairPacket.WindowSites (packet_avoids_wire)
open ECDSAAdd.Entrant.StairPacket.WindowSites (ogroup_avoids_wire)
open ECDSAAdd.Entrant.StairPacket.ExteriorDivReady (begin_pair_odd)
open ECDSAAdd.Entrant.OddStockLockstep (lowMap_eq_fieldPlace)
open ECDSAAdd.Entrant.OddStockLockstep (grpL_eq)
open ECDSAAdd.Entrant.OddStockLockstep (groupsRolesAfter_eps)
open ECDSAAdd.Entrant.StairPacket.ExteriorDivReady (starts_odd)
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
open ECDSAAdd.Entrant.OddStockLockstep (exitGroupsBefore_xps)
open ECDSAAdd.Entrant.OddStockLockstep (exitGroupsRolesAfter_xps)


namespace ECDSAAdd.Entrant.SquareSupport938

open ECDSAAdd Arithmetic Secp256k1 Challenge
open StairSquareContract StairSquareHolesCore PDSplitLeafSquare
set_option linter.unusedSimpArgs false

open private cfgC_fast realAll_fast hs_lit from ECDSAAdd.Submission.Entrant.OddField

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
attribute [local irreducible] wires

abbrev home : Wire := 4832
abbrev loan : Wire := 4758

def misses (q : Wire) (p : Program) : Bool :=
  p.all fun i => !(StairWireCheck.instrWs i).contains q

theorem off (q : Wire) (p : Program) (h : misses q p = true) : q ∉ wires p := by
  intro used
  obtain ⟨i, hi, iq⟩ := (StairWireCheck.mem_wires q p).mp used
  have r := List.all_eq_true.mp h i hi
  simp only [List.contains_iff_mem.mpr iq, Bool.not_true, Bool.false_eq_true] at r

theorem off_cat (q : Wire) (P Q : Program) (hp : q ∉ wires P) (hq : q ∉ wires Q) :
    q ∉ wires (P ++ Q) := by
  simp only [wires_append, Finset.mem_union, not_or]
  exact ⟨hp, hq⟩

theorem off_rename {f : Wire → Wire} (inj : Function.Injective f) {p : Program} {q : Wire}
    (h : q ∉ wires p) : f q ∉ wires (renameProgram f p) := by
  rw [renameProgram_support]
  intro hused
  obtain ⟨x, hx, e⟩ := Finset.mem_image.mp hused
  exact h ((inj e) ▸ hx)

theorem off_swap {p : Program} {a b : Wire} (h : b ∉ wires p) :
    a ∉ wires (renameProgram (Equiv.swap a b) p) := by
  have f := off_rename (Equiv.swap a b).injective h
  rwa [Equiv.swap_apply_right] at f

def move (a b : Wire) : Program := [.CX a b, .CX b a]
def held (q : Wire) (p : Program) : Program := renameProgram (Equiv.swap G0 q) p

def parkHosts : List Wire := ParkCopyS.hostsS E0
def prepare : Program := SquareOdd.gPrepO ++ copyRegister (some G0) cfgC.src cfgC.bank
def park : Program :=
  eraseMask G0 (cfgC.src.take 124) (cfgC.bank.take 124) ++
    ParkCopy.dummies parkHosts ++ ParkCopy.move (cfgC.bank.drop 124) parkHosts
def unpark : Program :=
  CachedSquareCopy.copy G0 (LowZero18Square.cacheWire K0 cfgC.dst)
    (cfgC.src.take 124) (cfgC.bank.take 124) ++ ParkCopy.move parkHosts (cfgC.bank.drop 124)
def finish : Program := eraseMask G0 cfgC.src cfgC.bank ++ SquareOdd.gClearO

def cLead : Program := prepare ++ cfgC.make ++ park
def cAfter : Program := unpark ++ cfgC.clear ++ finish

def bodyPlace (p : Program) : Program :=
  renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 p)

def cPlacedFold : Program := bodyPlace dFC

def cacheHosts : List Wire := keepC.take 22
def cacheForward : Program :=
  ReorderedGenericCache.cachedAdd 22 C105Research.xs C105Research.ys C105Research.cs
    cacheHosts C105PrefixResearch.cin
def cacheInverse : Program :=
  ReorderedConsumedSub.consumed 22 C105Research.xs C105Research.ys C105Research.cs
    cacheHosts C105PrefixResearch.cin
def loop22 : Program :=
  SignCHead.head ++ C105LowEraseResearch.clear ++ cacheForward ++ C105Research.top ++ C105Research.M ++
    (C105Research.preInv ++ cacheInverse) ++ C105LowEraseResearch.clear ++ C105Research.tail
def padding : Program := ReorderedRecordPadding.program 7 K0.core.cin
def suffix22 : Program := hostRename (StairSqLoopC.pairs hs) loop22 ++ padding
def replacement : Program := dFC ++ suffix22

def cTail22 : Program := bodyPlace suffix22 ++ cAfter

def branchC22 : Program :=
  move home loan ++ held loan cLead ++ move loan home ++ held home cPlacedFold ++
    move home loan ++ held loan cTail22 ++ move loan home

theorem loan_free_geometry : loan ∉ cfgC.realAll := by
  rw [realAll_fast, cfgC_fast]
  decide +kernel

theorem outer_cuts : loan ∉ wires cLead ∧ loan ∉ wires cAfter := by
  have outside (c : SplitCfg) (valid : CfgValid c) (q : Wire) (free : q ∉ c.realAll) :
      q ∉ wires c.make ∧ q ∉ wires c.clear := by
    obtain ⟨mk, cl⟩ := cfg_support c valid
    exact ⟨fun h => free (List.mem_toFinset.mp (mk h)), fun h => free (List.mem_toFinset.mp (cl h))⟩
  obtain ⟨mk, cl⟩ := outside cfgC cfgC_valid loan loan_free_geometry
  simp only [cLead, cAfter, wires_append, Finset.mem_union, not_or, and_assoc]
  exact ⟨off loan prepare (by decide +kernel), mk, off loan park (by decide +kernel),
    off loan unpark (by decide +kernel), cl, off loan finish (by decide +kernel)⟩


theorem from_body (q : Wire) (p : Program)
    (h : q ∉ wires p) (h₁ : R2SqEp760.sqSwap K0 E0 q = q)
    (h₂ : LowZero18Square.foldPerm K0 E0 q = q) : q ∉ wires (bodyPlace p) := by
  have a := off_rename (R2SqEp760.sqSwap K0 E0).injective h
  rw [h₁] at a
  have b := off_rename (LowZero18Square.foldPerm K0 E0).injective a
  rw [h₂] at b
  exact b

theorem fixed_host_rename (q : Wire) (pairs : List (Wire × Wire)) (p : Program)
    (h : q ∉ wires p) (fixed : pairs.all (fun pair => Equiv.swap pair.1 pair.2 q == q) = true) :
    q ∉ wires (hostRename pairs p) := by
  induction pairs with
  | nil => exact h
  | cons pair pairs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at fixed
    have a := off_rename (Equiv.swap pair.1 pair.2).injective (ih fixed.2)
    rw [fixed.1] at a
    exact a

open StairSquareDirectFold StairSquareAssembly in
theorem fold_cut : home ∉ wires cPlacedFold := by
  have nd := (List.nodup_cons.mp controlND).2
  have pad : ∀ q ∈ [home], q ∈ K0.foldPad := by
    intro q hq
    have e : q = home := by simpa only [List.mem_singleton] using hq
    rw [e, K0_eq]
    decide +kernel
  have no : home ∉ wires (directFoldQTq K0 (negRot K0)) :=
    directFoldQ_holes K0 nd (negRot K0) (negRot_count K0) [home] pad home (by simp)
  have kept : home ∉ wires dFC := by
    unfold dFC
    exact fixed_host_rename home foldPairsC _ no (by rw [foldPairsC, workTC_lit, K0_eq]; decide +kernel)
  exact from_body home dFC kept (by rw [StairSquareSites.LT48K.sqSwap_eq]; decide +kernel)
    (by rw [StairSquareSites.LT48K.foldPerm_eq]; decide +kernel)

theorem was_cache_host : loan ∈ C105Research.hosts := by
  simp [C105Research.hosts, loan]

open C105PrefixResearch C105Research in
theorem cache_cuts : loan ∉ wires cacheForward ∧ loan ∉ wires cacheInverse := by
  have ⟨hX, hY, hC⟩ := C105Research.raw_lengths
  have f := ReorderedSupport.cached 22 xs ys cs cacheHosts cin (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have i := ReorderedSupport.consumed 22 xs ys cs cacheHosts cin (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have miss : loan ∉ (cin :: (xs ++ ys ++ cs)).toFinset ∪ cacheHosts.toFinset := by
    have missDomain := C105Research.geometry.2.2 loan was_cache_host
    have missCache : loan ∉ cacheHosts := by decide +kernel
    simp only [Finset.mem_union, List.mem_toFinset, not_or]
    exact ⟨missDomain, missCache⟩
  exact ⟨fun h => miss (f.1 h), fun h => miss (i h)⟩

theorem suffix_cut : loan ∉ wires (bodyPlace suffix22) := by
  apply from_body loan suffix22
  · have pushed : loan ∉ wires (hostRename (StairSqLoopC.pairs hs) loop22) := by
      apply fixed_host_rename
      · have headOff : loan ∉ wires SignCHead.head := off _ _ (by decide +kernel)
        have clearOff : loan ∉ wires C105LowEraseResearch.clear := off _ _ (by decide +kernel)
        have forwardOff := cache_cuts.1
        have topOff := C105Research.top_off loan was_cache_host
        have middleOff := C105Research.middle_fresh loan was_cache_host
        have preInvOff := C105Research.preInv_off loan was_cache_host
        have inverseOff := cache_cuts.2
        have tailOff : loan ∉ wires C105Research.tail := off _ _ (by decide +kernel)
        simp only [loop22, wires_append, Finset.mem_union, not_or, and_assoc]
        exact ⟨headOff, clearOff, forwardOff, topOff, middleOff, preInvOff, inverseOff, clearOff, tailOff⟩
      · simp only [StairSqLoopC.pairs, StairSqLoopC.hostOf, show StairSqLoopA.hostDomain = hs from rfl, hs_lit]
        decide +kernel
    exact off_cat _ _ _ pushed (fun h => (by rw [K0_eq]; decide : loan ≠ K0.core.cin)
      (Finset.mem_singleton.mp (StairSquareDirectFold.padding_wires 7 K0.core.cin h)))
  · rw [StairSquareSites.LT48K.sqSwap_eq]; decide +kernel
  · rw [StairSquareSites.LT48K.foldPerm_eq]; decide +kernel

theorem branchC_holders_free :
    loan ∉ wires cLead ∧ home ∉ wires cPlacedFold ∧ loan ∉ wires cTail22 :=
  ⟨outer_cuts.1, fold_cut, off_cat _ _ _ suffix_cut outer_cuts.2⟩

theorem home_is_pad : home ∈ K0.foldPad := by rw [K0_eq]; decide +kernel
theorem loan_is_out_high : loan = K0.core.outHigh := by rw [K0_eq]; decide +kernel

theorem frame_geometry :
    ∀ q ∈ [home, loan], q ∉ cfgC.dst ∧ q ∉ cfgC.liveT ∧
      q ∉ parkHosts ∧ q ∉ K0.core.out := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> decide +kernel

theorem clean_pair (s : State) (clean : K0.PairClean s.basis) :
    ∀ q ∈ [home, loan], s.basis q = false := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact (regValue_zero _ _).mp clean.pad _ home_is_pad
  · rw [loan_is_out_high]; exact clean.outHigh

/-- Apply the stock C preparation frame and the placed fold frame at the
two internal switch points. The preparation state is the state after gPrepO. -/
theorem c_cut_hosts_zero (s before after : State) (clean : K0.PairClean s.basis)
    (leadFrame : ∀ q, q ∉ cfgC.dst → q ∉ cfgC.liveT → q ∉ parkHosts →
      before.basis q = s.basis q)
    (foldFrame : ∀ q, q ∉ K0.core.out → after.basis q = before.basis q) :
    ∀ q ∈ [home, loan], before.basis q = false ∧ after.basis q = false := by
  intro q hq
  obtain ⟨a, b, c, d⟩ := frame_geometry q hq
  have z := (leadFrame q a b c).trans (clean_pair s clean q hq)
  exact ⟨z, (foldFrame q d).trans z⟩

theorem c_stock_outer_hosts_zero (s : State) (m : List Bool) (pre : BranchPre s) :
    ∀ q ∈ [home, loan], s.basis q = false ∧ (run SquareOdd.brCo m s).basis q = false := by
  intro q hq
  have z := clean_pair s pre.clean q hq
  exact ⟨z, ((SquareOdd.brCo_frame s m pre).2.2 q (frame_geometry q hq).2.2.2).trans z⟩


theorem branchC_raw_omits : G0 ∉ wires branchC22 := by
  have c := branchC_holders_free
  have p := off_swap (a := G0) c.1
  have f := off_swap (a := G0) c.2.1
  have s := off_swap (a := G0) c.2.2
  have y : G0 ∉ wires (move home loan) := by rw [G0_eq]; decide +kernel
  have z : G0 ∉ wires (move loan home) := by rw [G0_eq]; decide +kernel
  simp only [branchC22, held, wires_append, Finset.mem_union, not_or, and_assoc]
  exact ⟨y, p, z, f, y, s, z⟩

def corePlacement (q : Wire) : Wire :=
  StairSiteAvoidance.UG (SquareOdd.rotY (StairSquareAssembly.placeFn q))

theorem actual_labels : corePlacement G0 = 9814 ∧ corePlacement home = 4112 ∧
    corePlacement loan = 5019 ∧ StairSiteAvoidance.UG home = 4112 ∧
    StairSiteAvoidance.UG G0 = 9814 := by
  simp only [corePlacement, StairSquareSites.LT48K.placeFn_eq, StairSiteEasy.UG_fast, G0_eq]
  decide +kernel

theorem paid_holders : StairPhysicalLayout.goodB 4112 = true ∧
    StairPhysicalLayout.goodB 5019 = true := by decide +kernel

theorem core_inj : Function.Injective corePlacement := by
  intro a b h
  exact StairSquareAssembly.placeFn_inj (SquareOdd.rotY.injective (StairSquareSites.UG_inj h))

theorem cSelector_omits_9814 : (9814 : Wire) ∉ wires (renameProgram corePlacement branchC22) := by
  rw [← actual_labels.1]
  exact off_rename core_inj branchC_raw_omits

theorem c_split :
    cLead ++ cPlacedFold ++ cTail22 =
    SquareOdd.gPrepO ++ withSplitPark cfgC 124 parkHosts replacement ++ SquareOdd.gClearO := by
  simp only [cLead, prepare, park, cPlacedFold, cTail22, replacement,
    cAfter, unpark, finish, withSplitPark, bodyPlace, R2SqEp760.bodySwap,
    SquareOdd.renameProgram_append', List.append_assoc]

theorem fan_omits : (9814 : Wire) ∉ wires (renameProgram StairSiteAvoidance.UG SquareOdd.fanY) := by
  have h : G0 ∉ wires SquareOdd.fanY := fun h => SquareOdd.G0_off_y (SquareOdd.wires_fanY _ h)
  rw [← actual_labels.2.2.2.2]
  exact off_rename StairSquareSites.UG_inj h

theorem fan_home_free : (4112 : Wire) ∉ wires (renameProgram StairSiteAvoidance.UG SquareOdd.fanY) := by
  have away : home ∉ L0.point.y := by decide +kernel
  have h : home ∉ wires SquareOdd.fanY := fun used => away (SquareOdd.wires_fanY _ used)
  rw [← actual_labels.2.2.2.1]
  exact off_rename StairSquareSites.UG_inj h

theorem tail_home_free (k : Fp) :
    (4112 : Wire) ∉ wires (renameProgram StairSiteAvoidance.UG (StairEntryRehost.routed k)) := by
  have old : home ∉ StairEntryRehost.labels := by decide +kernel
  have free : home ∉ wires (StairEntryRehost.routed k) :=
    fun h => old (List.mem_toFinset.mp (StairEntryRehost.uses_labels k h))
  rw [← actual_labels.2.2.2.1]
  exact off_rename StairSquareSites.UG_inj free

theorem tail_handoff (k : Fp) (s : State) (m : List Bool) :
    let stock := renameProgram StairSiteAvoidance.UG (StairEntryRehost.routed k)
    let swap := Equiv.swap (9814 : Wire) 4112
    run (renameProgram swap stock) m (pullState swap s) = pullState swap (run stock m s) := by
  dsimp only
  rw [StairRename.rename_run_conjugate _ (Equiv.swap (9814 : Wire) 4112).injective
    (Equiv.swap_apply_self (9814 : Wire) 4112)]
  rw [StairReplay.pullState_involutive _ (Equiv.swap_apply_self (9814 : Wire) 4112)]

def squarePhysical (k : Fp) (b a : Program) : Program :=
  renameProgram StairSiteAvoidance.UG SquareOdd.fanY ++
  renameProgram corePlacement (branchC22 ++ b ++ a) ++
  renameProgram StairSiteAvoidance.UG SquareOdd.fanY ++
  renameProgram (Equiv.swap (9814 : Wire) 4112)
    (renameProgram StairSiteAvoidance.UG (StairEntryRehost.routed (k - (C163Low4Offsets.delta : Fp))))

/-- The square side of the whole-point omitted-9814 proof. Its remaining
premises are the raw support statements from the A and B park proofs. -/
theorem square_omits_9814 (k : Fp) (b a : Program) (hb : G0 ∉ wires b) (ha : G0 ∉ wires a) :
    (9814 : Wire) ∉ wires (squarePhysical k b a) := by
  have core : (9814 : Wire) ∉ wires (renameProgram corePlacement (branchC22 ++ b ++ a)) := by
    rw [← actual_labels.1]
    exact off_rename core_inj (off_cat _ _ _ (off_cat _ _ _ branchC_raw_omits hb) ha)
  exact off_cat _ _ _ (off_cat _ _ _ (off_cat _ _ _ fan_omits core) fan_omits)
    (off_swap (tail_home_free _))

open InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop

theorem copy_targets (xs hs : List Wire) (room : hs.length ≤ xs.length) :
    hs.toFinset ⊆ wires (copyMany xs hs) := by
  induction hs generalizing xs with
  | nil => simp
  | cons h hs ih =>
    cases xs with
    | nil => simp at room
    | cons x xs =>
      intro q hq
      rcases List.mem_cons.mp (List.mem_toFinset.mp hq) with rfl | tail
      · simp [copyMany, wires, Instr.wires]
      · simp only [copyMany, wires]
        exact Finset.mem_union_right _
          (ih xs (by simpa only [List.length_cons, Nat.succ_le_succ_iff] using room) (List.mem_toFinset.mpr tail))

open C105PrefixResearch C105Research in
theorem cache_under_stock :
    wires cacheForward ⊆ wires PDSplitLeafSquare.rawFC ∧
    wires cacheInverse ⊆ wires PDSplitLeafSquare.rawFC := by
  have ⟨hX,hY,hC⟩ := C105Research.raw_lengths
  have split := mappedAdd_split 31 xs ys cs cin (by omega) (by omega) (by omega)
  have oldDomain : (cin :: (xs ++ ys ++ cs)).toFinset ⊆ wires PDSplitLeafSquare.rawFC := by
    change C105Research.domain.toFinset ⊆ _
    rw [← C105Research.raw_wires, C105Research.rawF, split]
    simp only [PDSplitLeafSquare.rawFC, ReorderedGenericCache.cachedAdd, wires_append]
    exact Finset.union_subset
      (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right
  have oldHosts : keepC.toFinset ⊆ wires PDSplitLeafSquare.rawFC := by
    have room : keepC.length ≤ ((cs.drop 4).take 27).length := by
      rw [keepC_geometry.2.1, List.length_take, List.length_drop, hC]
      decide
    have keep := copy_targets ((cs.drop 4).take 27) keepC room
    simp only [PDSplitLeafSquare.rawFC, ReorderedGenericCache.cachedAdd, wires_append]
    exact keep.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  have newHosts : cacheHosts.toFinset ⊆ keepC.toFinset :=
    fun _ h => List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp h))
  have a := ReorderedSupport.cached 22 xs ys cs cacheHosts cin
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have b := ReorderedSupport.consumed 22 xs ys cs cacheHosts cin
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have bound := Finset.union_subset oldDomain (newHosts.trans oldHosts)
  exact ⟨a.1.trans bound, b.trans bound⟩

theorem rename_subset (r : Wire → Wire) {p q : Program} (h : wires p ⊆ wires q) :
    wires (renameProgram r p) ⊆ wires (renameProgram r q) := by
  rw [renameProgram_support, renameProgram_support]
  exact Finset.image_subset_image h

theorem loop_rename_subset (pairs : List (Wire × Wire)) (p q : Program)
    (h : wires p ⊆ wires q) : wires (hostRename pairs p) ⊆ wires (hostRename pairs q) := by
  induction pairs with
  | nil => exact h
  | cons first rest ih => exact rename_subset (Equiv.swap first.1 first.2) ih

theorem c_body_within_stock : wires replacement ⊆ wires bodyC := by
  have inside : wires loop22 ⊆ wires loopPCC := by
    intro q hq
    have add := @cache_under_stock.1 q
    have sub := @cache_under_stock.2 q
    simp only [loop22, loopPCC, restC, newIC, wires_append, Finset.mem_union] at hq ⊢
    tauto
  have placed := loop_rename_subset (StairSqLoopC.pairs hs) loop22 loopPCC inside
  intro q hq
  simp only [replacement, suffix22, padding, bodyC, loopC, wires_append, Finset.mem_union] at hq ⊢
  rcases hq with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr (placed h))
  · exact Or.inr h

/-- Before the flag swaps, the new C slices add no wires to stock. -/
theorem c_slices_within_stock : wires (cLead ++ cPlacedFold ++ cTail22) ⊆ wires SquareOdd.brCo := by
  rw [c_split, SquareOdd.brCo]
  have inner := rename_subset (R2SqEp760.sqSwap K0 E0) c_body_within_stock
  have outer := rename_subset (LowZero18Square.foldPerm K0 E0) inner
  intro q hq
  have support := @outer q
  simp only [withSplitPark, parkHosts, R2SqEp760.bodySwap, wires_append, Finset.mem_union] at hq ⊢
  tauto



open private keepC_sub cfgC_geom bank_fast withSplitPark_physical
  from ECDSAAdd.Submission.Entrant.OddField

theorem loop22_physical : GatePhysical loop22 := by
  have f := ReorderedPhysical.cached 22 C105Research.xs C105Research.ys C105Research.cs cacheHosts
    C105PrefixResearch.cin
    (by rw [C105Research.raw_lengths.1]; decide) (by rw [C105Research.raw_lengths.2.1]; decide)
    (by rw [C105Research.raw_lengths.2.2]; decide) C105Research.raw_nd
    (fun q hq bad => C105Research.geometry.2.2 q (keepC_sub q (List.mem_of_mem_take hq))
      (C105Research.c_in q bad))
  have n := notRegister_physical C105Research.ys
  simp only [loop22, cacheForward, cacheInverse, ReorderedConsumedSub.consumed, gatePhysical_append]
  exact ⟨⟨⟨⟨⟨⟨⟨SignCHeadResources.physical, C105LowEraseResearch.physical⟩, f.1⟩,
    C105Research.endpoint_physical.1⟩, CKAliasesResearch.physical⟩,
    ⟨C105Research.endpoint_physical.2.1, ⟨⟨n, f.2⟩, n⟩⟩⟩,
    C105LowEraseResearch.physical⟩, C105Research.endpoint_physical.2.2⟩

theorem replacement_physical : GatePhysical replacement := by
  have old := bodyC_physical
  simp only [bodyC, gatePhysical_append] at old
  simp only [replacement, suffix22, gatePhysical_append]
  exact ⟨old.1.1, ⟨hostRename_physical _ _ loop22_physical, old.2⟩⟩

theorem c_slices_physical : GatePhysical (cLead ++ cPlacedFold ++ cTail22) := by
  have old := SquareOdd.brCo_physical
  simp only [SquareOdd.brCo, gatePhysical_append] at old
  rw [c_split]
  simp only [gatePhysical_append]
  exact ⟨⟨old.1.1, withSplitPark_physical cfgC cfgC_valid 124 parkHosts replacement replacement_physical
    cfgC_geom.1 (by decide) cfgC_geom.2.1 cfgC_geom.2.2.1 (fun h hh => (cfgC_geom.2.2.2.2.1 h hh).1)
    cfgC_geom.2.2.2.2.2.2.1 (by simp only [cfgC_fast, bank_fast]; decide +kernel)⟩, old.2⟩

theorem branchC_physical : GatePhysical branchC22 := by
  have slices := c_slices_physical
  simp only [gatePhysical_append] at slices
  have hl : GatePhysical (move home loan) := by
    simp [GatePhysical, move, home, loan, RecordedQuantum.PhysicalInstr, ProperGate]
  have lh : GatePhysical (move loan home) := by
    simp [GatePhysical, move, home, loan, RecordedQuantum.PhysicalInstr, ProperGate]
  simp only [branchC22, held, gatePhysical_append]
  exact ⟨⟨⟨⟨⟨⟨hl, gatePhysical_rename _ (Equiv.swap G0 loan).injective _ slices.1.1⟩, lh⟩,
    gatePhysical_rename _ (Equiv.swap G0 home).injective _ slices.1.2⟩, hl⟩,
    gatePhysical_rename _ (Equiv.swap G0 loan).injective _ slices.2⟩, lh⟩

section

attribute [local irreducible] toffoliCount measurementCount gateSlots

theorem change_cache_width (xs ys cs hs22 hs27 : List Wire) (cin : Wire)
    (hx : 33 ≤ xs.length) (hy : 33 ≤ ys.length) (hc : 31 ≤ cs.length)
    (len22 : hs22.length = 22) (len27 : hs27.length = 27) :
    let f22 := ReorderedGenericCache.cachedAdd 22 xs ys cs hs22 cin
    let f27 := ReorderedGenericCache.cachedAdd 27 xs ys cs hs27 cin
    let i22 := ReorderedConsumedSub.consumed 22 xs ys cs hs22 cin
    let i27 := ReorderedConsumedSub.consumed 27 xs ys cs hs27 cin
    toffoliCount f22 = toffoliCount f27 ∧ measurementCount f22 = measurementCount f27 ∧
      toffoliCount i22 = toffoliCount i27 + 5 ∧ measurementCount i22 = measurementCount i27 ∧
      gateSlots f22 + 5 = gateSlots f27 ∧ gateSlots i22 = gateSlots i27 + 20 := by
  obtain ⟨tF22, mF22, tI22, mI22⟩ := ReorderedGenericCache.count_balance 22 xs ys cs hs22 cin
    (by omega) (by omega) (by omega)
  obtain ⟨tF27, mF27, tI27, mI27⟩ := ReorderedGenericCache.count_balance 27 xs ys cs hs27 cin hx hy hc
  obtain ⟨sF22, sI22⟩ := ReorderedSlots.cache 22 xs ys cs hs22 cin
    (by omega) (by omega) (by omega) len22
  obtain ⟨sF27, sI27⟩ := ReorderedSlots.cache 27 xs ys cs hs27 cin hx hy hc len27
  simp only [ReorderedConsumedSub.consumed, toffoliCount_append, measurementCount_append, gateSlots_append]
  exact ⟨tF22.trans tF27.symm, mF22.trans mF27.symm, by omega, by omega, by omega, by omega⟩


open C105PrefixResearch C105Research in
theorem exact_cache_delta :
    toffoliCount replacement = toffoliCount bodyC + 5 ∧
    measurementCount replacement = measurementCount bodyC ∧
    gateSlots replacement = gateSlots bodyC + 15 := by
  have ⟨hX, hY, hC⟩ := C105Research.raw_lengths
  have len22 : cacheHosts.length = 22 := by
    simp only [cacheHosts, List.length_take, keepC_geometry.2.1]
    decide
  obtain ⟨tF, mF, tI, mI, sF, sI⟩ := change_cache_width xs ys cs cacheHosts keepC cin
    (by omega) (by omega) (by omega) len22 keepC_geometry.2.1
  simp only [replacement, suffix22, loop22, padding, bodyC, loopC, loopPCC, restC, rawFC, newIC,
    cacheForward, cacheInverse, toffoliCount_append, measurementCount_append, gateSlots_append,
    (hostRename_counts _ _).1, (hostRename_counts _ _).2, hostRename_slots, tF, mF, tI, mI, sI]
  exact ⟨by omega, by omega, by omega⟩

theorem branchC_counts :
    toffoliCount branchC22 = toffoliCount SquareOdd.brCo + 5 ∧
    measurementCount branchC22 = measurementCount SquareOdd.brCo ∧
    gateSlots branchC22 = gateSlots SquareOdd.brCo + 23 := by
  have tc (a b : Wire) : toffoliCount (move a b) = 0 := by simp [move, toffoliCount]
  have mc (a b : Wire) : measurementCount (move a b) = 0 := by simp [move, measurementCount]
  have sc (a b : Wire) : gateSlots (move a b) = 2 := by simp [move, gateSlots, instructionSlots]
  rcases exact_cache_delta with ⟨deltaT, deltaM, deltaS⟩
  have bodyTc := congrArg toffoliCount c_split
  have bodyMc := congrArg measurementCount c_split
  have bodySc := congrArg gateSlots c_split
  simp only [withSplitPark, parkHosts, R2SqEp760.bodySwap, toffoliCount_append, measurementCount_append,
    gateSlots_append, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2,
    Baselines.rename_gateSlots] at bodyTc bodyMc bodySc
  simp only [branchC22, held, SquareOdd.brCo, withSplitPark, parkHosts, R2SqEp760.bodySwap,
    toffoliCount_append, measurementCount_append, gateSlots_append, (renameProgram_counts _ _).1,
    (renameProgram_counts _ _).2, Baselines.rename_gateSlots, tc, mc, sc]
  exact ⟨by omega, by omega, by omega⟩


end

end ECDSAAdd.Entrant.SquareSupport938

namespace ECDSAAdd.Entrant.SquareABSupport938

open ECDSAAdd Arithmetic StairSquareContract StairSquareAssembly PDSplitLeafSquare SquareOdd
open private cfgA_fast cfgB_fast realAll_fast parkHostsB7 e0_dis_bodyB e0_dis_bodyA
  from ECDSAAdd.Submission.Entrant.OddField

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def move (a b : Wire) : Program := [.CX a b, .CX b a]
def bParkHosts : List Wire := parkHostsB7

def preparation (c : SplitCfg) (keepBits : Nat) (parkHosts : List Wire) : Program :=
  copyRegister (some G0) c.src c.bank ++ c.make ++
    eraseMask G0 (c.src.take keepBits) (c.bank.take keepBits) ++
    ParkCopy.dummies parkHosts ++ ParkCopy.move (c.bank.drop keepBits) parkHosts

def placedBody (body : Program) : Program :=
  renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 body)

def finish (c : SplitCfg) (keepBits : Nat) (parkHosts : List Wire) : Program :=
  CachedSquareCopy.copy G0 (LowZero18Square.cacheWire K0 c.dst)
    (c.src.take keepBits) (c.bank.take keepBits) ++
    ParkCopy.move parkHosts (c.bank.drop keepBits) ++ c.clear ++ eraseMask G0 c.src c.bank

theorem split_stock (c : SplitCfg) (k : Nat) (sites : List Wire) (p : Program) :
    withSplitPark c k sites p = preparation c k sites ++ placedBody p ++ finish c k sites := by
  simp only [withSplitPark, preparation, placedBody, finish, List.append_assoc]


def home : Wire := 4832
def loan : Wire := 5479
def aSource : Wire := 379
def bSource : Wire := 508

theorem rename_avoids_fixed (p : Program) (f : Equiv.Perm Wire) (q : Wire)
    (same : f q = q) (free : q ∉ wires p) : q ∉ wires (renameProgram f p) := by
  intro used
  rw [renameProgram_support, Finset.mem_image] at used
  obtain ⟨r, hr, hq⟩ := used
  exact free ((f.injective (hq.trans same.symm)) ▸ hr)

theorem placed_avoids_loan (p : Program) (free : loan ∉ wires p) :
    loan ∉ wires (placedBody p) := by
  have f : LowZero18Square.foldPerm K0 E0 loan = loan := by decide +kernel
  have s : R2SqEp760.sqSwap K0 E0 loan = loan := by decide +kernel
  exact rename_avoids_fixed _ _ _ f (rename_avoids_fixed _ _ _ s free)

theorem a_body_loan_free : loan ∉ wires (placedBody bodyA) :=
  placed_avoids_loan bodyA (e0_dis_bodyA _ (by rw [E0_eq]; decide +kernel))

theorem b_body_loan_free : loan ∉ wires (placedBody bodyB) :=
  placed_avoids_loan bodyB (e0_dis_bodyB _ (by rw [E0_eq]; decide +kernel))

def stockToggle (source : Wire) : Program := [.CCX G0 source loan]

def toggle (source : Wire) : Program := renameProgram (Equiv.swap G0 home) (stockToggle source)

def heldBody (source : Wire) (p : Program) : Program :=
  toggle source ++ move home loan ++ renameProgram (Equiv.swap G0 loan) p ++
    move loan home ++ toggle source

def routed (c : SplitCfg) (keepBits : Nat) (hosts : List Wire) (p : Program) (source : Wire) : Program :=
  renameProgram (Equiv.swap G0 home) (preparation c keepBits hosts) ++
    heldBody source (placedBody p) ++ renameProgram (Equiv.swap G0 home) (finish c keepBits hosts)

def brASelector : Program := routed cfgAo 120 parkA8 bodyA aSource
def brBSelector : Program := routed cfgB 121 bParkHosts bodyB bSource

def prepRemainder (c : SplitCfg) (k : Nat) (hosts : List Wire) : Program :=
  copyRegister (some G0) c.src c.bank ++ eraseMask G0 (c.src.take k) (c.bank.take k) ++
    ParkCopy.dummies hosts ++ ParkCopy.move (c.bank.drop k) hosts

def finishRemainder (c : SplitCfg) (k : Nat) (hosts : List Wire) : Program :=
  CachedSquareCopy.copy G0 (LowZero18Square.cacheWire K0 c.dst) (c.src.take k) (c.bank.take k) ++
    ParkCopy.move hosts (c.bank.drop k) ++ eraseMask G0 c.src c.bank

attribute [local irreducible] wires in
theorem outside_omits (c : SplitCfg) (v : CfgValid c) (k : Nat) (hosts : List Wire)
    (real : home ∉ c.realAll) (lead : home ∉ wires (prepRemainder c k hosts))
    (tail : home ∉ wires (finishRemainder c k hosts)) :
    home ∉ wires (preparation c k hosts) ∧ home ∉ wires (finish c k hosts) := by
  have cfg := cfg_support c v
  have make : home ∉ wires c.make := fun h => real (List.mem_toFinset.mp (cfg.1 h))
  have clear : home ∉ wires c.clear := fun h => real (List.mem_toFinset.mp (cfg.2 h))
  simp only [prepRemainder, finishRemainder, wires_append, Finset.mem_union, not_or, and_assoc] at lead tail
  constructor
  · simp only [preparation, wires_append, Finset.mem_union, not_or, and_assoc]
    exact ⟨lead.1, make, lead.2⟩
  · simp only [finish, wires_append, Finset.mem_union, not_or, and_assoc]
    exact ⟨tail.1, tail.2.1, clear, tail.2.2⟩

theorem a_outside_omits_home : home ∉ wires (preparation cfgAo 120 parkA8) ∧
    home ∉ wires (finish cfgAo 120 parkA8) := by
  apply outside_omits cfgAo cfgAo_valid 120 parkA8
  · simp only [cfgAo, home, realAll_fast, cfgA_fast]
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem b_outside_omits_home : home ∉ wires (preparation cfgB 121 bParkHosts) ∧
    home ∉ wires (finish cfgB 121 bParkHosts) := by
  apply outside_omits cfgB cfgB_valid 121 bParkHosts
  · simp only [home, realAll_fast, cfgB_fast]
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem swap_forgets_flag (p : Program) (slot : Wire) (free : slot ∉ wires p) :
    G0 ∉ wires (renameProgram (Equiv.swap G0 slot) p) := by
  rw [renameProgram_support]
  intro used
  obtain ⟨q, hq, hb⟩ := Finset.mem_image.mp used
  exact free (((Equiv.swap G0 slot).injective
    (hb.trans (Equiv.swap_apply_right G0 slot).symm)) ▸ hq)

theorem no_flag (c : SplitCfg) (k : Nat) (hosts : List Wire) (body : Program)
    (source : Wire) (ts : G0 ∉ wires (toggle source))
    (outside : home ∉ wires (preparation c k hosts) ∧ home ∉ wires (finish c k hosts))
    (core : loan ∉ wires (placedBody body)) : G0 ∉ wires (routed c k hosts body source) := by
  have pf := swap_forgets_flag _ home outside.1
  have sf := swap_forgets_flag _ home outside.2
  have cf := swap_forgets_flag _ loan core
  have mf : G0 ∉ wires (move home loan) := by rw [G0_eq]; decide +kernel
  have mr : G0 ∉ wires (move loan home) := by rw [G0_eq]; decide +kernel
  simp only [routed, heldBody, wires_append, Finset.mem_union, not_or]
  tauto

theorem a_no_flag : G0 ∉ wires brASelector :=
  no_flag cfgAo 120 parkA8 bodyA aSource (by rw [G0_eq]; decide +kernel)
    a_outside_omits_home a_body_loan_free

theorem b_no_flag : G0 ∉ wires brBSelector :=
  no_flag cfgB 121 bParkHosts bodyB bSource (by rw [G0_eq]; decide +kernel)
    b_outside_omits_home b_body_loan_free


theorem routed_physical (c : SplitCfg) (n : Nat) (hosts : List Wire) (body : Program)
    (source : Wire) (toggleOK : GatePhysical (toggle source))
    (original : GatePhysical (withSplitPark c n hosts body)) : GatePhysical (routed c n hosts body source) := by
  rw [split_stock] at original
  simp only [gatePhysical_append] at original
  have hl : GatePhysical (move home loan) := by
    simp [GatePhysical, move, home, loan, RecordedQuantum.PhysicalInstr, ProperGate]
  have lh : GatePhysical (move loan home) := by
    simp [GatePhysical, move, home, loan, RecordedQuantum.PhysicalInstr, ProperGate]
  simp only [routed, heldBody, gatePhysical_append]
  exact ⟨⟨gatePhysical_rename _ (Equiv.swap G0 home).injective _ original.1.1,
      ⟨⟨⟨⟨toggleOK, hl⟩, gatePhysical_rename _ (Equiv.swap G0 loan).injective _ original.1.2⟩,
        lh⟩, toggleOK⟩⟩,
    gatePhysical_rename _ (Equiv.swap G0 home).injective _ original.2⟩

theorem a_physical : GatePhysical brASelector := by
  refine routed_physical cfgAo 120 parkA8 bodyA aSource ?_ SquareOdd.brAo_physical
  rw [toggle, stockToggle, G0_eq]
  simp [GatePhysical, renameProgram, renameInstr, Equiv.swap_apply_def, aSource, home, loan,
    RecordedQuantum.PhysicalInstr, ProperGate]

theorem b_physical : GatePhysical brBSelector := by
  refine routed_physical cfgB 121 bParkHosts bodyB bSource ?_ PDSplitLeafSquare.brB_physical
  rw [toggle, stockToggle, G0_eq]
  simp [GatePhysical, renameProgram, renameInstr, Equiv.swap_apply_def, bSource, home, loan,
    RecordedQuantum.PhysicalInstr, ProperGate]

section
attribute [local irreducible] toffoliCount measurementCount Challenge.gateSlots

theorem zeroToggle (source : Wire) : measurementCount (toggle source) = 0 := by simp [toggle, stockToggle, renameProgram, renameInstr, measurementCount]
theorem zeroMove (u v : Wire) : measurementCount (move u v) = 0 := by simp [move, measurementCount]

theorem heldBody_counts (source : Wire) (p : Program) :
    toffoliCount (heldBody source p) = toffoliCount p + 2 ∧
    measurementCount (heldBody source p) = measurementCount p ∧
    Challenge.gateSlots (heldBody source p) = Challenge.gateSlots p + 6 := by
  have t (s : Wire) : toffoliCount (toggle s) = 1 := by simp [toggle, stockToggle, renameProgram, renameInstr, toffoliCount]
  have ct (u v : Wire) : toffoliCount (move u v) = 0 := by simp [move, toffoliCount]
  have sg (s : Wire) : Challenge.gateSlots (toggle s) = 1 := by simp [toggle, stockToggle, renameProgram, renameInstr, Challenge.gateSlots, Challenge.instructionSlots]
  have sc (u v : Wire) : Challenge.gateSlots (move u v) = 2 := by simp [move, Challenge.gateSlots, Challenge.instructionSlots]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [heldBody, toffoliCount_append, measurementCount_append, Challenge.gateSlots_append,
      (renameProgram_counts _ _).1, (renameProgram_counts _ _).2, Baselines.rename_gateSlots,
      t, ct, sg, sc, zeroToggle, zeroMove] <;> omega

def BranchCounts (branch stock : Program) : Prop :=
  toffoliCount branch = toffoliCount stock + 2 ∧
    measurementCount branch = measurementCount stock ∧
    Challenge.gateSlots branch = Challenge.gateSlots stock + 6

theorem branch_counts (c : SplitCfg) (k : Nat) (hosts : List Wire) (p : Program) (source : Wire) :
    BranchCounts (routed c k hosts p source) (withSplitPark c k hosts p) := by
  unfold BranchCounts
  have h := heldBody_counts source (placedBody p)
  rw [split_stock]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [routed, toffoliCount_append, measurementCount_append, Challenge.gateSlots_append,
      (renameProgram_counts _ _).1, (renameProgram_counts _ _).2, Baselines.rename_gateSlots,
      h.1, h.2.1, h.2.2] <;> omega

theorem brASelector_counts : BranchCounts brASelector brAo :=
  branch_counts cfgAo 120 parkA8 bodyA aSource

theorem brBSelector_counts : BranchCounts brBSelector brB :=
  branch_counts cfgB 121 bParkHosts bodyB bSource

end

end ECDSAAdd.Entrant.SquareABSupport938


namespace ECDSAAdd.Entrant.SquareSupport938
open ECDSAAdd Arithmetic Secp256k1 Challenge StairSquareContract StairSquareAssembly
open PDSplitLeafSquare SquareABSupport938

def integrated (k : Fp) : Program := squarePhysical k brBSelector brASelector

/-- Pass this square omission to the whole-point width proof. -/
theorem integrated_omits_9814 (k : Fp) : (9814 : Wire) ∉ wires (integrated k) :=
  square_omits_9814 k brBSelector brASelector b_no_flag a_no_flag

theorem placed_square_physical (k : Fp) : GatePhysical (squarePhysical k brBSelector brASelector) := by
  have fan := gatePhysical_rename _ StairSquareSites.UG_inj _ SquareOdd.fanY_physical
  have tail := gatePhysical_rename _ StairSquareSites.UG_inj _
    (Stair44Square.routedPhysical (k - (C163Low4Offsets.delta : Fp)))
  have core : GatePhysical (branchC22 ++ brBSelector ++ brASelector) := by
    simp only [gatePhysical_append]
    exact ⟨⟨branchC_physical, b_physical⟩, a_physical⟩
  simp only [squarePhysical, gatePhysical_append]
  exact ⟨⟨⟨fan, gatePhysical_rename _ core_inj _ core⟩, fan⟩,
    gatePhysical_rename _ (Equiv.swap (9814 : Wire) 4112).injective _ tail⟩


def extra : Finset Wire := {G0, home, loan, 5479, 379, 508}

theorem extra_flag : G0 ∈ extra := by simp [extra]
theorem extra_home : home ∈ extra := by simp [extra]
theorem extra_loan : loan ∈ extra := by simp [extra]

theorem swap_within (site : Wire) (hs : site ∈ extra) (stock p : Program)
    (sub : wires p ⊆ wires stock) :
    wires (renameProgram (Equiv.swap G0 site) p) ⊆ wires stock ∪ extra := by
  rw [renameProgram_support]
  intro q used
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp used
  by_cases atFlag : w = G0
  · subst w
    exact Finset.mem_union_right _ (by simpa only [Equiv.swap_apply_left] using hs)
  by_cases atSite : w = site
  · subst w
    exact Finset.mem_union_right _ (by simpa only [Equiv.swap_apply_right] using extra_flag)
  exact Finset.mem_union_left _ (by simpa [Equiv.swap_apply_def, atFlag, atSite] using sub hw)

theorem move_within (stock : Program) (a b : Wire) (ha : a ∈ extra) (hb : b ∈ extra) :
    wires (move a b) ⊆ wires stock ∪ extra := by
  intro q hq
  simp only [move, wires, Instr.wires, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.notMem_empty, or_false] at hq
  rcases hq with (rfl | rfl) | (rfl | rfl)
  all_goals first | exact Finset.mem_union_right _ ha | exact Finset.mem_union_right _ hb

attribute [local irreducible] wires renameProgram

theorem c_within :
    wires branchC22 ⊆ wires SquareOdd.brCo ∪ extra := by
  have lead : wires cLead ⊆ wires SquareOdd.brCo := by
    apply Finset.Subset.trans _ c_slices_within_stock
    simp only [wires_append]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have fold : wires cPlacedFold ⊆ wires SquareOdd.brCo := by
    apply Finset.Subset.trans _ c_slices_within_stock
    simp only [wires_append]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  have suffix : wires cTail22 ⊆ wires SquareOdd.brCo := by
    apply Finset.Subset.trans _ c_slices_within_stock
    simp only [wires_append]
    exact Finset.subset_union_right
  simp only [branchC22, held, wires_append, Finset.union_subset_iff]
  exact ⟨⟨⟨⟨⟨⟨move_within _ _ _ extra_home extra_loan, swap_within _ extra_loan _ _ lead⟩,
    move_within _ _ _ extra_loan extra_home⟩, swap_within _ extra_home _ _ fold⟩,
    move_within _ _ _ extra_home extra_loan⟩, swap_within _ extra_loan _ _ suffix⟩,
    move_within _ _ _ extra_loan extra_home⟩

theorem ab_within (c : SplitCfg) (n : Nat) (hosts : List Wire) (body : Program)
    (source : Wire) (hs : source ∈ extra) :
    wires (SquareABSupport938.routed c n hosts body source) ⊆ wires (withSplitPark c n hosts body) ∪ extra := by
  let old := withSplitPark c n hosts body
  have lead : wires (SquareABSupport938.preparation c n hosts) ⊆ wires old := by
    rw [show old = _ from SquareABSupport938.split_stock c n hosts body]
    simp only [wires_append]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have mid : wires (SquareABSupport938.placedBody body) ⊆ wires old := by
    rw [show old = _ from SquareABSupport938.split_stock c n hosts body]
    simp only [wires_append]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  have tail : wires (SquareABSupport938.finish c n hosts) ⊆ wires old := by
    rw [show old = _ from SquareABSupport938.split_stock c n hosts body]
    simp only [wires_append]
    exact Finset.subset_union_right
  have third : (5479 : Wire) ∈ extra := by simp [extra]
  have toggle : wires (SquareABSupport938.toggle source) ⊆ wires old ∪ extra := by
    have fixed : (Equiv.swap G0 home) source = source ∨
        (Equiv.swap G0 home) source ∈ extra := by
      by_cases ha : source = G0
      · subst source; exact Or.inr (by simpa only [Equiv.swap_apply_left] using extra_home)
      by_cases hb : source = home
      · subst source; exact Or.inr (by simpa only [Equiv.swap_apply_right] using extra_flag)
      · exact Or.inl (by simp [Equiv.swap_apply_def, ha, hb])
    have loanFix : (Equiv.swap G0 home) 5479 = 5479 := by rw [G0_eq]; decide
    intro q hq
    apply Finset.mem_union_right
    simp only [SquareABSupport938.toggle, SquareABSupport938.stockToggle, SquareABSupport938.home,
      SquareABSupport938.loan, renameProgram, List.map_cons, List.map_nil, renameInstr, wires, Instr.wires,
      Equiv.swap_apply_left, loanFix, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, or_false, extra_home, third] at hq
    rcases hq with rfl | rfl | rfl
    · exact extra_home
    · rcases fixed with e | e
      · rw [e]; exact hs
      · exact e
    · exact third
  have m1 : wires (SquareABSupport938.move home 5479) ⊆ wires old ∪ extra :=
    move_within old _ _ extra_home third
  have m2 : wires (SquareABSupport938.move 5479 home) ⊆ wires old ∪ extra :=
    move_within old _ _ third extra_home
  simp only [SquareABSupport938.routed, SquareABSupport938.heldBody, SquareABSupport938.home,
    SquareABSupport938.loan, wires_append, Finset.union_subset_iff]
  exact ⟨⟨swap_within _ extra_home _ _ lead,
    ⟨⟨⟨⟨toggle, m1⟩, swap_within _ third _ _ mid⟩, m2⟩, toggle⟩⟩, swap_within _ extra_home _ _ tail⟩

theorem raw_core_within :
    wires (branchC22 ++ SquareABSupport938.brBSelector ++ SquareABSupport938.brASelector) ⊆
      wires SquareOdd.coreO ∪ extra := by
  have a := ab_within SquareOdd.cfgAo 120 SquareOdd.parkA8 bodyA SquareABSupport938.aSource
    (by simp [extra, SquareABSupport938.aSource])
  have b := ab_within cfgB 121 SquareABSupport938.bParkHosts bodyB SquareABSupport938.bSource
    (by simp [extra, SquareABSupport938.bSource])
  intro q used
  have cAt := @c_within q
  have aAt := @a q
  have bAt := @b q
  simp only [SquareABSupport938.brASelector, SquareABSupport938.brBSelector, SquareOdd.coreO,
    StairSquareAssembly.coreN, SquareOdd.brAo, show brB = withSplitPark cfgB 121 SquareABSupport938.bParkHosts bodyB from rfl,
    wires_append, Finset.mem_union] at used ⊢
  simp only [Finset.mem_union] at cAt aAt bAt
  tauto

theorem placed_core_within_stock_or_holders :
    wires (renameProgram corePlacement
      (branchC22 ++ SquareABSupport938.brBSelector ++ SquareABSupport938.brASelector)) ⊆
      wires (renameProgram corePlacement SquareOdd.coreO) ∪
        ({9814, 4112, 5019, 5479, 378, 507} : Finset Wire) := by
  intro q hq
  rw [renameProgram_support] at hq ⊢
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
  rcases Finset.mem_union.mp (raw_core_within hw) with old | added
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨w, old, rfl⟩)
  · have h : ∀ w ∈ extra, corePlacement w ∈ ({9814, 4112, 5019, 5479, 378, 507} : Finset Wire) := by
      simp only [extra, corePlacement, StairSquareSites.LT48K.placeFn_eq, StairSiteEasy.UG_fast, G0_eq]
      decide +kernel
    exact Finset.mem_union_right _ (h w added)

def physicalExtra : Finset Wire := {9814, 4112, 5019, 5479, 378, 507}
def stockFan : Program := renameProgram StairSiteAvoidance.UG SquareOdd.fanY
def stockTail (k : Fp) : Program :=
  renameProgram StairSiteAvoidance.UG (StairEntryRehost.routed (k - (C163Low4Offsets.delta : Fp)))

theorem stock_square_shape (k : Fp) :
    renameProgram StairSiteAvoidance.UG (SquareOdd.program k) =
      stockFan ++ renameProgram corePlacement SquareOdd.coreO ++ stockFan ++ stockTail k := by
  simp only [SquareOdd.program, SquareOdd.placedO_def, SquareCarryLoan719BF.place,
    SquareOdd.renameProgram_append', renameProgram_comp]
  rfl

theorem tail_within (k : Fp) :
    wires (renameProgram (Equiv.swap (9814 : Wire) 4112) (stockTail k)) ⊆
      wires (stockTail k) ∪ physicalExtra := by
  rw [renameProgram_support]
  intro q used
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp used
  by_cases hFlag : w = 9814
  · subst w
    apply Finset.mem_union_right
    simp [physicalExtra]
  by_cases hHome : w = 4112
  · subst w
    apply Finset.mem_union_right
    simp [physicalExtra]
  exact Finset.mem_union_left _ (by simpa [Equiv.swap_apply_def, hFlag, hHome] using hw)

theorem around_square_subset (fan core oldCore tail oldTail : Program) (extraSites : Finset Wire)
    (center : wires core ⊆ wires oldCore ∪ extraSites)
    (exitSites : wires tail ⊆ wires oldTail ∪ extraSites) :
    wires (fan ++ core ++ fan ++ tail) ⊆ wires (fan ++ oldCore ++ fan ++ oldTail) ∪ extraSites := by
  intro q used
  have atCore := @center q
  have atTail := @exitSites q
  simp only [wires_append, Finset.mem_union] at used atCore atTail ⊢
  tauto

/-- The 1,541-wire square adds only charged holders and point wires to its
stock operand footprint. This bound includes both correction lists. -/
theorem placed_square_within_stock_or_holders (k : Fp) :
    wires (squarePhysical k SquareABSupport938.brBSelector SquareABSupport938.brASelector) ⊆
      wires (renameProgram StairSiteAvoidance.UG (SquareOdd.program k)) ∪ physicalExtra := by
  rw [stock_square_shape]
  exact around_square_subset stockFan _ _ _ (stockTail k) physicalExtra
    placed_core_within_stock_or_holders (tail_within k)

theorem paid_physical_holders : ∀ q ∈ physicalExtra, StairPhysicalLayout.goodB q = true := by
  decide +kernel

theorem square_sites_of_subset (candidate ref : Program)
    (inc : wires candidate ⊆ wires ref ∪ physicalExtra)
    (stock : StairSiteAvoidance.PieceOK Stair44Release.holes id ref) :
    StairSiteAvoidance.PieceOK Stair44Release.holes id candidate := by
  have sites : ∀ q ∈ wires candidate,
      (q ∈ StairHoleSupport.recordArena ∧ q ∉ StairHoleSupport.oldHoles) ∧ q ∉ Stair44Release.holes := by
    intro q hq
    rcases Finset.mem_union.mp (inc hq) with kept | added
    · exact ⟨stock.1 q kept, stock.2 q kept⟩
    · have good := StairPhysicalLayout.good_of_goodB q (paid_physical_holders q added)
      rw [StairPhysicalLayout.recordArena_eq, StairPhysicalLayout.oldHoles_eq,
        show Stair44Release.holes = StairPhysicalLayout.newHolesNat from
          StairPhysicalLayout.physicalHoles_eq_nat]
      exact ⟨⟨good.1, good.2.1⟩, good.2.2⟩
  exact ⟨fun q hq => (sites q hq).1, fun q hq => (sites q hq).2⟩

theorem selected_square_piece_ok (k : Fp) :
    StairSiteAvoidance.PieceOK Stair44Release.holes id
      (squarePhysical k SquareABSupport938.brBSelector SquareABSupport938.brASelector) := by
  have stock : StairSiteAvoidance.PieceOK Stair44Release.holes id
      (renameProgram StairSiteAvoidance.UG (SquareOdd.program k)) :=
    StairSiteAvoidance.PieceOK.rename (SquareOdd.program_sites k)
  exact square_sites_of_subset _ _ (placed_square_within_stock_or_holders k) stock

theorem selected_square_hole_placement (k : Fp)
    (awayFromHost : 9814 ∉ wires (squarePhysical k SquareABSupport938.brBSelector SquareABSupport938.brASelector)) :
    StairCertificate.HolePlacement (9814 :: Stair44Release.holes)
      (squarePhysical k SquareABSupport938.brBSelector SquareABSupport938.brASelector) := by
  apply StairSiteAvoidance.holePlacement_of_ok
  have old := selected_square_piece_ok k
  refine ⟨old.1, ?_⟩
  intro q used hq
  change q ∈ 9814 :: Stair44Release.holes at hq
  rcases List.mem_cons.mp hq with same | inOld
  · subst q; exact awayFromHost used
  · exact old.2 q used inOld



theorem integrated_hole_placement (k : Fp) :
    StairCertificate.HolePlacement (9814 :: Stair44Release.holes) (integrated k) :=
  selected_square_hole_placement k (integrated_omits_9814 k)


section
attribute [local irreducible] toffoliCount measurementCount gateSlots

/-- Actual square counts relative to PR938, including the output tail. -/
theorem integrated_counts (k : Fp) :
    toffoliCount (integrated k) = toffoliCount (SquareOdd.program k) + 9 ∧
    measurementCount (integrated k) = measurementCount (SquareOdd.program k) ∧
    gateSlots (integrated k) = gateSlots (SquareOdd.program k) + 35 := by
  have c := branchC_counts
  have a := brASelector_counts
  have b := brBSelector_counts
  dsimp only [BranchCounts] at a b
  simp only [integrated, squarePhysical, SquareOdd.program, SquareOdd.placedO_def, SquareOdd.coreO,
    coreN, SquareCarryLoan719BF.place, toffoliCount_append, measurementCount_append, gateSlots_append,
    (renameProgram_counts _ _).1, (renameProgram_counts _ _).2, Baselines.rename_gateSlots]
  exact ⟨by omega, by omega, by omega⟩


/-- The routed A preparation retains the repeated control used by linear normalization. -/
theorem integrated_rc (k : Fp) : 1 ≤ Baselines.repeatedControls (integrated k) := by
  have copy : copyRegister (some G0) SquareOdd.cfgAo.src SquareOdd.cfgAo.bank = SquareOdd.pAo := rfl
  have first : 1 ≤ Baselines.repeatedControls (preparation SquareOdd.cfgAo 120 SquareOdd.parkA8) := by
    have h := SquareOdd.pAo_rc
    simp only [preparation, SquareOdd.rc_append, copy]
    omega
  have prep := SquareOdd.rc_rename (Equiv.swap G0 SquareABSupport938.home)
    (preparation SquareOdd.cfgAo 120 SquareOdd.parkA8)
  have a : 1 ≤ Baselines.repeatedControls brASelector := by
    simp only [brASelector, routed, SquareOdd.rc_append]
    omega
  have core := SquareOdd.rc_rename corePlacement (branchC22 ++ brBSelector ++ brASelector)
  simp only [integrated, squarePhysical, SquareOdd.rc_append] at core ⊢
  omega

end

end ECDSAAdd.Entrant.SquareSupport938


namespace ECDSAAdd.Entrant.Width1541C

open Arithmetic PDSplitLeafSquare StairSquareContract StairSquareHolesCore
open InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

def cacheHosts : List Wire := keepC.take 22

def cacheForward : Program :=
  ReorderedGenericCache.cachedAdd 22 C105Research.xs C105Research.ys C105Research.cs
    cacheHosts C105PrefixResearch.cin

def cacheInverse : Program :=
  ReorderedConsumedSub.consumed 22 C105Research.xs C105Research.ys C105Research.cs
    cacheHosts C105PrefixResearch.cin

def bodyPrefix : Program := dFC

def bodySuffix : Program :=
  hostRename (StairSqLoopC.pairs hs)
    (SignCHead.head ++ C105LowEraseResearch.clear ++ cacheForward ++ C105Research.top ++ C105Research.M ++
      (C105Research.preInv ++ cacheInverse) ++ C105LowEraseResearch.clear ++ C105Research.tail) ++
    ReorderedRecordPadding.program 7 K0.core.cin

def replacement : Program := bodyPrefix ++ bodySuffix

def parked (p : Program) : Program :=
  renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 p)

end ECDSAAdd.Entrant.Width1541C


open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.PDSplitLeafSquare

open Arithmetic.CuccaroStreamedSquareWideLayout ControlledPointLayout OwnDiagAll12Square
  StairSquareContract StairSquareAssembly StairSquareHolesCore StairSquareDirectFold
open private directFold_rename_run swap_run_eq realAll_count list_nodup_of_count_le not_mem_allowedWires_4834
  not_mem_allowedWires_4875 cfgA_fast cfgB_fast cfgC_fast
  holesA_lit hs_lit hosts88_fast hostsBSup_fast hostsB95_fast keepKB_fast
  hsC_fast hostsCFix_fast hostsC105_fast keepKC_fast from ECDSAAdd.Submission.Entrant.OddField
open private bank_fast S_fast T_fast liveT_fast realAll_fast cleanScratch_fast R_fast R8_fast
  Q1_fast Q2_fast Q5_fast from ECDSAAdd.Submission.Entrant.OddField

theorem dFC_frame_only (s : State) (m : List Bool) (M O : Nat)
    (hp : regValue K0.core.product s.basis = M^2)
    (hout : regValue K0.core.out s.basis = O) (hc : K0.PairClean s.basis)
    (hO : O < SquareReduction.p) :
    (run dFC m s).phase = s.phase ∧
      ∀ q, q ∉ K0.core.out → (run dFC m s).basis q = s.basis q := by
  have nd := (List.nodup_cons.mp controlND).2
  have views := accC_views K0 hwK s.basis M hp
  have hv : K0.MeasuredFoldView s.basis (negRot K0) :=
    views (.inl (negRot K0)) (by simp [accCMix])
  have hf : SquareFrame K0.core.out s.basis O s.basis := ⟨hout, fun _ _ => rfl⟩
  have same : run dFC m s = run (directFoldQTq K0 (negRot K0)) m s :=
    directFold_rename_run foldPairsC (negRot K0) (negRot_count K0) (negRot_length K0 hwK)
      rfl rfl
      (fun ab hab => ⟨(foldPairsC_geom.2.2.2.1 ab hab).1, (foldPairsC_geom.2.2.2.1 ab hab).2.1⟩)
      (fun ab hab => ⟨(foldPairsC_geom.2.2.2.1 ab hab).2.2.1,
        (foldPairsC_geom.2.2.2.1 ab hab).2.2.2.1⟩)
      s.basis hv hc O hO s m hf
  rw [same]
  have h := directFoldQ_frameTq K0 hwK nd s.basis (negRot K0) hv rfl hc
    (negRot_length K0 hwK) rfl O hO s m hf
  exact ⟨h.1, h.2.2⟩

theorem withSplitPark_fold_frames (c : SplitCfg) (v : CfgValid c) (keepBits : Nat) (parkHosts : List Wire)
    (body : Program)
    (hkLen : keepBits + parkHosts.length = c.n)
    (hkPos : 0 < keepBits)
    (hsrcLen : c.src.length = c.n)
    (hParkNd : parkHosts.Nodup)
    (hParkIn : ∀ h ∈ parkHosts, h ∈ E0 ∨ h = ControlLoan1589BFFold.eU K0)
    (hParkDisBank : ∀ h ∈ parkHosts, h ∉ c.bank)
    (hParkDisSrc : ∀ h ∈ parkHosts, h ∉ c.src)
    (hParkDisDst : ∀ h ∈ parkHosts, h ∉ c.dst)
    (hParkDisOut : ∀ h ∈ parkHosts, h ∉ K0.core.out)
    (hParkDisG0 : G0 ∉ parkHosts)
    (hParkDisSw : ∀ h ∈ parkHosts, h ≠ 4834 ∧ h ≠ 5093 ∧ h ≠ 4875 ∧ h ≠ 5478)
    (hSrcDis : (G0 :: c.src ++ c.bank).Nodup)
    (hE0DisBank : ∀ q ∈ E0, q ∉ c.bank)
    (hWorkTSub : ∀ q ∈ c.workT, q ∈ K0.core.work ∨ q = D0)
    (hBodyDisE0 : ∀ q ∈ E0, q ∉ wires body)
    (hBodyDisWorkT : ∀ q ∈ c.workT, q ∉ wires body)
    (hBodyDisEU : ControlLoan1589BFFold.eU K0 ∈ parkHosts → ControlLoan1589BFFold.eU K0 ∉ wires body)
    (hLiveSub : ∀ q ∈ c.liveT, q ∈ E0 ∨ q ∈ c.workT)
    (hLiveDisBank : ∀ q ∈ c.liveT, q ∉ c.bank)
    (hLiveDisSrc : ∀ q ∈ c.liveT, q ∉ c.src)
    (hLiveDisOut : ∀ q ∈ c.liveT, q ∉ K0.core.out)
    (hScSub : ∀ q ∈ c.cleanScratch, q ∈ K0.foldPad ∨ q ∈ K0.core.work)
    (hScDisBank : ∀ q ∈ c.cleanScratch, q ∉ c.bank)
    (hScDisSrc : ∀ q ∈ c.cleanScratch, q ∉ c.src)
    (hScDisOut : ∀ q ∈ c.cleanScratch, q ∉ K0.core.out)
    (hScDisPark : ∀ q ∈ c.cleanScratch, q ∉ parkHosts)
    (hDstDisBank : ∀ q ∈ c.dst, q ∉ c.bank)
    (hDstDisSrc : ∀ q ∈ c.dst, q ∉ c.src)
    (hDstDisOut : ∀ q ∈ c.dst, q ∉ K0.core.out)
    (hBankDisOut : ∀ q ∈ c.bank, q ∉ K0.core.out)
    (hSrcDisOut : ∀ q ∈ c.src, q ∉ K0.core.out)
    (hG0Out : G0 ∉ c.bank ∧ G0 ∉ c.dst ∧ G0 ∉ c.liveT ∧ G0 ∉ c.cleanScratch ∧ G0 ∉ K0.core.out)
    (hCacheEq : LowZero18Square.cacheWire K0 c.dst = c.dst.headD 0)
    (hParkZeroAfterMake : ∀ s0 : State, ∀ m0 : List Bool,
      regValue c.dst s0.basis = 0 → regValue c.liveT s0.basis = 0 →
      regValue c.cleanScratch s0.basis = 0 → s0.basis K0.core.cin = false →
      (ControlLoan1589BFFold.eU K0 ∈ parkHosts → s0.basis (ControlLoan1589BFFold.eU K0) = false) →
      (∀ q ∈ E0, s0.basis q = false) →
      (∀ h ∈ parkHosts, (run c.make m0 s0).basis h = false) ∧
      (run c.make m0 s0).basis 5093 = false ∧ (run c.make m0 s0).basis 5478 = false)
    (s : State) (records : List Bool) (hc : K0.PairClean s.basis)
    (hd0 : regValue c.dst s.basis = 0) (he0 : regValue E0 s.basis = 0)
    (hd0_bit : s.basis D0 = false)
    (heu0 : ControlLoan1589BFFold.eU K0 ∈ parkHosts → s.basis (ControlLoan1589BFFold.eU K0) = false)
    (callback : ∀ t : State, ∀ m : List Bool,
      regValue c.dst t.basis = (if s.basis G0 then regValue c.src s.basis else 0) ^ 2 →
      (∀ q, q ∉ c.dst → t.basis q = s.basis q) →
      (run body m t).phase = t.phase ∧
      ∀ q, q ∉ K0.core.out → (run body m t).basis q = t.basis q) :
    let lead := copyRegister (some G0) c.src c.bank ++ c.make ++
      eraseMask G0 (c.src.take keepBits) (c.bank.take keepBits) ++
      ParkCopy.dummies parkHosts ++ ParkCopy.move (c.bank.drop keepBits) parkHosts
    let core := renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 body)
    let before := run lead records s
    let after := run core (records.drop (measurementCount lead)) before
    (before.phase = s.phase ∧ ∀ q, q ∉ c.dst → q ∉ c.liveT → q ∉ parkHosts →
      before.basis q = s.basis q) ∧
    (after.phase = before.phase ∧ ∀ q, q ∉ K0.core.out → after.basis q = before.basis q) := by
  intro lead core before after
  have hbankLen : c.bank.length = c.n := v.bankLen
  have hsrc_bank : c.src.length = c.bank.length := by omega
  have hkeepLe : keepBits ≤ c.n := by omega
  have hE0_all : ∀ q ∈ E0, s.basis q = false := (regValue_zero _ _).mp he0
  have hWork_all : ∀ q ∈ K0.core.work, s.basis q = false := (regValue_zero _ _).mp hc.work
  have hPad_all : ∀ q ∈ K0.foldPad, s.basis q = false := (regValue_zero _ _).mp hc.pad
  have hSc0_s : regValue c.cleanScratch s.basis = 0 :=
    (regValue_zero _ _).mpr (fun q hq => (hScSub q hq).elim (hPad_all q) (hWork_all q))
  have hLive0_s : regValue c.liveT s.basis = 0 :=
    (regValue_zero _ _).mpr (fun q hq => (hLiveSub q hq).elim (hE0_all q) (fun hw => (hWorkTSub q hw).elim (hWork_all q) (fun h => h ▸ hd0_bit)))
  have hSwMem : (4834 : Wire) ∈ K0.foldPad ∧ (4875 : Wire) ∈ K0.foldPad ∧
      (4834 : Wire) ∉ K0.core.out ∧ (5093 : Wire) ∉ K0.core.out ∧
      (4875 : Wire) ∉ K0.core.out ∧ (5478 : Wire) ∉ K0.core.out ∧
      (4834 : Wire) ∉ allowedWires ∧ (4875 : Wire) ∉ allowedWires :=
    have h6 : (4834 : Wire) ∈ K0.foldPad ∧ (4875 : Wire) ∈ K0.foldPad ∧
        (4834 : Wire) ∉ K0.core.out ∧ (5093 : Wire) ∉ K0.core.out ∧
        (4875 : Wire) ∉ K0.core.out ∧ (5478 : Wire) ∉ K0.core.out := by rw [K0_eq]; decide +kernel
    ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2, not_mem_allowedWires_4834, not_mem_allowedWires_4875⟩
  have h4834_0 : s.basis 4834 = false := hPad_all 4834 hSwMem.1
  have h4875_0 : s.basis 4875 = false := hPad_all 4875 hSwMem.2.1
  have h4834_notReal : (4834 : Wire) ∉ c.realAll := fun h => hSwMem.2.2.2.2.2.2.1 (v.realAllowed _ h)
  have h4875_notReal : (4875 : Wire) ∉ c.realAll := fun h => hSwMem.2.2.2.2.2.2.2 (v.realAllowed _ h)
  have h5093_notBank : (5093 : Wire) ∉ c.bank := hE0DisBank 5093 (by rw [E0_eq]; decide +kernel)
  have h5478_notBank : (5478 : Wire) ∉ c.bank := hE0DisBank 5478 (by rw [E0_eq]; decide +kernel)
  have hCin_notBank : K0.core.cin ∉ c.bank :=
    kdis v.realNd (r := [K0.core.cin]) (fun q => by clear * - c q; rw [realAll_count]; simp only [List.count_cons, List.count_nil]; omega) _ (by simp)
  have hCin_notDst : K0.core.cin ∉ c.dst :=
    kdis v.realNd (r := [K0.core.cin]) (fun q => by clear * - c q; rw [realAll_count]; simp only [List.count_cons, List.count_nil]; omega) _ (by simp)
  have hCin_notLive : K0.core.cin ∉ c.liveT :=
    kdis v.realNd (r := [K0.core.cin]) (fun q => by clear * - c q; rw [realAll_count]; simp only [SplitCfg.liveT, List.count_append, List.count_cons, List.count_nil]; omega) _ (by simp)
  have hCin_notPark : K0.core.cin ∉ parkHosts := fun hp =>
    (by simp only [cfgA_fast, cfgB_fast, cfgC_fast, bank_fast, S_fast, T_fast, liveT_fast, realAll_fast, cleanScratch_fast, R_fast, R8_fast, Q1_fast, Q2_fast, Q5_fast, workTA_lit, workTB_lit, workTC_lit, efSwapB_lit, K0_eq, E0_eq, G0_eq, D0_eq, allowedWires_eq, holesA_lit, hs_lit, hosts88_fast, hostsBSup_fast, hostsB95_fast, keepKB_fast, hsC_fast, hostsCFix_fast, hostsC105_fast, keepKC_fast]; decide +kernel : K0.core.cin ∉ E0 ∧ K0.core.cin ≠ ControlLoan1589BFFold.eU K0) |>
      fun h => (hParkIn _ hp).elim h.1 h.2
  have hCin_notOut : K0.core.cin ∉ K0.core.out := by simp only [cfgA_fast, cfgB_fast, cfgC_fast, bank_fast, S_fast, T_fast, liveT_fast, realAll_fast, cleanScratch_fast, R_fast, R8_fast, Q1_fast, Q2_fast, Q5_fast, workTA_lit, workTB_lit, workTC_lit, efSwapB_lit, K0_eq, E0_eq, G0_eq, D0_eq, allowedWires_eq, holesA_lit, hs_lit, hosts88_fast, hostsBSup_fast, hostsB95_fast, keepKB_fast, hsC_fast, hostsCFix_fast, hostsC105_fast, keepKC_fast]; decide +kernel
  have hParkDisReal : ∀ h ∈ parkHosts, h ∉ c.dst ∧ h ∉ c.bank := fun h hh => ⟨hParkDisDst h hh, hParkDisBank h hh⟩
  let P := if s.basis G0 then regValue c.src s.basis else 0
  let pA := copyRegister (some G0) c.src c.bank
  let pM := c.make
  let pE1 := eraseMask G0 (c.src.take keepBits) (c.bank.take keepBits)
  let pD := ParkCopy.dummies parkHosts
  let pMI := ParkCopy.move (c.bank.drop keepBits) parkHosts
  let pB := renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 body)
  let r5 := records.take (measurementCount lead)
  let mB := records.drop (measurementCount lead)
  let r4 := r5.take (measurementCount (pA ++ pM ++ pE1 ++ pD))
  let mMI := r5.drop (measurementCount (pA ++ pM ++ pE1 ++ pD))
  let r3 := r4.take (measurementCount (pA ++ pM ++ pE1))
  let mD := r4.drop (measurementCount (pA ++ pM ++ pE1))
  let r2 := r3.take (measurementCount (pA ++ pM))
  let mE1 := r3.drop (measurementCount (pA ++ pM))
  let mA := r2.take (measurementCount pA)
  let mM := r2.drop (measurementCount pA)
  have scheduled : run lead records s =
      run pMI mMI (run pD mD (run pE1 mE1 (run pM mM (run pA mA s)))) := by
    rw [← run_take lead records s]
    change run (pA ++ pM ++ pE1 ++ pD ++ pMI) r5 s = _
    rw [run_append (pA ++ pM ++ pE1 ++ pD) pMI r5 s,
      run_append (pA ++ pM ++ pE1) pD r4 s,
      run_append (pA ++ pM) pE1 r3 s, run_append pA pM r2 s]
  change ((run lead records s).phase = s.phase ∧
    ∀ q, q ∉ c.dst → q ∉ c.liveT → q ∉ parkHosts → (run lead records s).basis q = s.basis q) ∧
    ((run pB mB (run lead records s)).phase = (run lead records s).phase ∧
      ∀ q, q ∉ K0.core.out → (run pB mB (run lead records s)).basis q = (run lead records s).basis q)
  rw [scheduled]
  -- 1. pA: copy controlled src into bank
  have hndSB : (c.src ++ c.bank).Nodup := (List.nodup_cons.mp hSrcDis).2
  have hG0B : ∀ x ∈ some G0, x ∉ c.bank := fun x hx => by
    cases Option.some.inj hx; exact hG0Out.1
  have hBank0_s : regValue c.bank s.basis = 0 :=
    (regValue_zero _ _).mpr (fun q hq => hWork_all q (List.mem_of_mem_take (List.mem_of_mem_take hq)))
  have stA := copyRegister_correct (some G0) c.src c.bank hsrc_bank hndSB hG0B s mA
  generalize hsA : run pA mA s = sA at stA ⊢
  have sA_bank : regValue c.bank sA.basis = P := by
    have h := stA.2.2
    rw [hBank0_s, Nat.zero_xor] at h
    simpa [P] using h
  have sA_out (q : Wire) (hb : q ∉ c.bank) : sA.basis q = s.basis q := stA.2.1 q hb
  have hTakeA : regValue (c.bank.take keepBits) sA.basis =
      if s.basis G0 = true then regValue (c.src.take keepBits) s.basis else 0 := by
    have eA := regValue_append (c.bank.take keepBits) (c.bank.drop keepBits) sA.basis
    rw [List.take_append_drop, sA_bank] at eA
    have eS := regValue_append (c.src.take keepBits) (c.src.drop keepBits) s.basis
    rw [List.take_append_drop] at eS
    have hlenT : (c.bank.take keepBits).length = keepBits := by simp [hbankLen, hkeepLe]
    have hlenS : (c.src.take keepBits).length = keepBits := by simp [hsrcLen, hkeepLe]
    have hltA : regValue (c.bank.take keepBits) sA.basis < 2 ^ keepBits := by
      simpa [hlenT] using regValue_lt (c.bank.take keepBits) sA.basis
    have hltS : regValue (c.src.take keepBits) s.basis < 2 ^ keepBits := by
      simpa [hlenS] using regValue_lt (c.src.take keepBits) s.basis
    cases hg : s.basis G0
    · simp only [P, hg, Bool.false_eq_true, if_false] at eA ⊢
      omega
    · simp only [P, hg, if_true] at eA ⊢
      rw [hlenT] at eA; rw [hlenS] at eS
      have m1 : regValue (c.bank.take keepBits) sA.basis = regValue c.src s.basis % 2 ^ keepBits := by
        rw [eA, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltA]
      have m2 : regValue (c.src.take keepBits) s.basis = regValue c.src s.basis % 2 ^ keepBits := by
        rw [eS, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltS]
      exact m1.trans m2.symm
  -- 2. pM: c.make computes dst = P^2 and liveT
  have sA_dst0 : regValue c.dst sA.basis = 0 := (regValue_congr _ _ s.basis (fun q hq => sA_out q (hDstDisBank q hq))).trans hd0
  have sA_live0 : regValue c.liveT sA.basis = 0 := (regValue_congr _ _ s.basis (fun q hq => sA_out q (hLiveDisBank q hq))).trans hLive0_s
  have sA_sc0 : regValue c.cleanScratch sA.basis = 0 := (regValue_congr _ _ s.basis (fun q hq => sA_out q (hScDisBank q hq))).trans hSc0_s
  have sA_cin0 : sA.basis K0.core.cin = false := (sA_out _ hCin_notBank).trans hc.cin
  have stM := cfg_make_correct c v sA mM sA_dst0 sA_live0 sA_sc0 sA_cin0
  have hZeros := hParkZeroAfterMake sA mM sA_dst0 sA_live0 sA_sc0 sA_cin0
    (fun hm => (sA_out _ (hParkDisBank _ hm)).trans (heu0 hm))
    (fun q hq => (sA_out q (hE0DisBank q hq)).trans (hE0_all q hq))
  generalize hsM : run pM mM sA = sM at stM hZeros ⊢
  have sM_dst : regValue c.dst sM.basis = P ^ 2 := by rw [stM.2.1, sA_bank]
  have sM_out (q : Wire) (hd : q ∉ c.dst) (hl : q ∉ c.liveT) : sM.basis q = sA.basis q := stM.2.2.2.2.2.2 q hd hl
  have hSrcDisBank : ∀ q ∈ c.src, q ∉ c.bank := fun q hq hb => (List.nodup_append.mp hndSB).2.2 q hq q hb rfl
  -- 3. pE1: erase bank.take keepBits
  have hndMask : (G0 :: c.src.take keepBits ++ c.bank.take keepBits).Nodup :=
    list_nodup_of_count_le hSrcDis (fun q => by
      have a := (List.take_sublist keepBits c.src).count_le q
      have b := (List.take_sublist keepBits c.bank).count_le q
      simp only [List.count_cons, List.count_append]; omega)
  have stE1 := eraseMask_correct G0 (c.src.take keepBits) (c.bank.take keepBits)
    (by simp [hsrcLen, hbankLen]) hndMask sM mE1 (by
      have e1 : regValue (c.bank.take keepBits) sM.basis = regValue (c.bank.take keepBits) sA.basis :=
        regValue_congr _ _ _ (fun q hq => sM_out q (fun h => hDstDisBank _ h (List.mem_of_mem_take hq))
          (fun h => hLiveDisBank _ h (List.mem_of_mem_take hq)))
      have e2 : sM.basis G0 = s.basis G0 := (sM_out _ hG0Out.2.1 hG0Out.2.2.1).trans (sA_out _ hG0Out.1)
      have e3 : regValue (c.src.take keepBits) sM.basis = regValue (c.src.take keepBits) s.basis :=
        regValue_congr _ _ _ (fun q hq => (sM_out q (fun h => hDstDisSrc _ h (List.mem_of_mem_take hq))
          (fun h => hLiveDisSrc _ h (List.mem_of_mem_take hq))).trans (sA_out q (hSrcDisBank _ (List.mem_of_mem_take hq))))
      rw [e1, e2, e3]; exact hTakeA)
  generalize hsE1 : run pE1 mE1 sM = sE1 at stE1 ⊢
  have sE1_park0 : ∀ h ∈ parkHosts, sE1.basis h = false := fun h hh =>
    (stE1.2.1 h (fun hb => hParkDisBank h hh (List.mem_of_mem_take hb))).trans (hZeros.1 h hh)
  -- 4. pD: dummies on zero parkHosts (no-op on state!)
  have stD : run pD mD sE1 = sE1 := ParkCopy.dummies_run parkHosts sE1 mD sE1_park0
  rw [stD]
  -- 5. pMI: move bank.drop keepBits into parkHosts
  have hDropLen : (c.bank.drop keepBits).length = parkHosts.length := by simp [hbankLen]; omega
  have hBankNd : c.bank.Nodup := (List.nodup_append.mp hndSB).2.1
  have hndMP : (c.bank.drop keepBits ++ parkHosts).Nodup :=
    List.nodup_append.mpr ⟨hBankNd.sublist (List.drop_sublist _ _), hParkNd,
      fun q hq r hr heq => hParkDisBank r hr (heq ▸ List.mem_of_mem_drop hq)⟩
  have stMI := ParkCopy.move_correct (c.bank.drop keepBits) parkHosts hDropLen hndMP sE1 mMI
    ((regValue_zero _ _).mpr sE1_park0)
  generalize hsMI : run pMI mMI sE1 = sMI at stMI ⊢
  -- Helper: track sMI vs s outside dst ∪ liveT ∪ parkHosts
  have hBankZero_MI : regValue c.bank sMI.basis = 0 := by
    rw [← List.take_append_drop keepBits c.bank, regValue_append]
    have h1 : regValue (c.bank.take keepBits) sMI.basis = 0 := by
      rw [regValue_congr _ _ sE1.basis (fun q hq => by
        have hnD : q ∉ c.bank.drop keepBits := by
          have := hBankNd; rw [← List.take_append_drop keepBits c.bank] at this
          exact fun hd => (List.nodup_append.mp this).2.2 q hq q hd rfl
        exact stMI.2.1 q hnD (fun hp => hParkDisBank q hp (List.mem_of_mem_take hq)))]
      exact stE1.2.2
    rw [h1, stMI.2.2.2]; simp
  have sMI_eq_s (q : Wire) (hd : q ∉ c.dst) (hl : q ∉ c.liveT) (hp : q ∉ parkHosts) :
      sMI.basis q = s.basis q := by
    by_cases hb : q ∈ c.bank
    · exact ((regValue_zero _ _).mp hBankZero_MI q hb).trans ((regValue_zero _ _).mp hBank0_s q hb).symm
    · have h1 := stMI.2.1 q (fun h => hb (List.mem_of_mem_drop h)) hp
      have h2 := stE1.2.1 q (fun h => hb (List.mem_of_mem_take h))
      exact h1.trans (h2.trans ((sM_out q hd hl).trans (sA_out q hb)))
  have sMI_eq_sM_dst (q : Wire) (hd : q ∈ c.dst) : sMI.basis q = sM.basis q := by
    have hnb : q ∉ c.bank := fun hb => hDstDisBank q hd hb
    have hnp : q ∉ parkHosts := fun hp => hParkDisDst q hp hd
    exact (stMI.2.1 q (fun h => hnb (List.mem_of_mem_drop h)) hnp).trans
      (stE1.2.1 q (fun h => hnb (List.mem_of_mem_take h)))
  -- 6. pB: renameProgram foldPerm (bodySwap body) = body on sMI
  have sMI_4834 : sMI.basis 4834 = false :=
    (sMI_eq_s 4834 (fun h => h4834_notReal (by simp [SplitCfg.realAll, h]))
      (fun h => h4834_notReal (by clear * - h; simp only [SplitCfg.realAll, SplitCfg.liveT, List.mem_cons, List.mem_append] at h ⊢; tauto))
      (fun h => (hParkDisSw _ h).1 rfl)).trans h4834_0
  have sMI_4875 : sMI.basis 4875 = false :=
    (sMI_eq_s 4875 (fun h => h4875_notReal (by simp [SplitCfg.realAll, h]))
      (fun h => h4875_notReal (by clear * - h; simp only [SplitCfg.realAll, SplitCfg.liveT, List.mem_cons, List.mem_append] at h ⊢; tauto))
      (fun h => (hParkDisSw _ h).2.2.1 rfl)).trans h4875_0
  have sMI_5093 : sMI.basis 5093 = false :=
    ((stMI.2.1 5093 (fun h => h5093_notBank (List.mem_of_mem_drop h)) (fun h => (hParkDisSw _ h).2.1 rfl)).trans
      (stE1.2.1 5093 (fun h => h5093_notBank (List.mem_of_mem_take h)))).trans hZeros.2.1
  have sMI_5478 : sMI.basis 5478 = false :=
    ((stMI.2.1 5478 (fun h => h5478_notBank (List.mem_of_mem_drop h)) (fun h => (hParkDisSw _ h).2.2.2 rfl)).trans
      (stE1.2.1 5478 (fun h => h5478_notBank (List.mem_of_mem_take h)))).trans hZeros.2.2
  -- Build clean reference state t for callback
  let t : State := { phase := sMI.phase, basis := fun q => if q ∈ c.dst then sM.basis q else s.basis q }
  have t_dst : regValue c.dst t.basis = P ^ 2 := by
    rw [regValue_congr c.dst t.basis sM.basis (fun q hq => by simp [t, hq]), sM_dst]
  have cb := callback t mB t_dst (fun q hq => by simp [t, hq])
  have body_dis_live : ∀ q ∈ wires body, q ∉ c.liveT := fun q hq hl =>
    (hLiveSub q hl).elim (fun h => hBodyDisE0 q h hq) (fun h => hBodyDisWorkT q h hq)
  have body_dis_park : ∀ q ∈ wires body, q ∉ parkHosts := fun q hq hp =>
    (hParkIn q hp).elim (fun h => hBodyDisE0 q h hq) (fun h => hBodyDisEU (h ▸ hp) (h ▸ hq))
  have locB := ECDSAAdd.run_measured_locality body (wires body) (Finset.Subset.refl _) sMI t mB rfl
    (fun q hq => by
      by_cases hd : q ∈ c.dst
      · simp [t, hd]; exact sMI_eq_sM_dst q hd
      · simp [t, hd]; exact sMI_eq_s q hd (body_dis_live q hq) (body_dis_park q hq))
  have runBody_phase : (run body mB sMI).phase = sMI.phase := locB.1.trans cb.1
  have runBody_keep (q : Wire) (ho : q ∉ K0.core.out) : (run body mB sMI).basis q = sMI.basis q := by
    by_cases hw : q ∈ wires body
    · rw [locB.2 q hw, cb.2 q ho]
      by_cases hd : q ∈ c.dst
      · simp [t, hd]; exact (sMI_eq_sM_dst q hd).symm
      · simp [t, hd]; exact (sMI_eq_s q hd (body_dis_live q hw) (body_dis_park q hw)).symm
    · exact run_preserves_outside body mB sMI q hw
  have hFoldPerm : LowZero18Square.foldPerm K0 E0 = Equiv.swap 4834 5093 := by
    ext x; rw [StairSquareSites.LT48K.foldPerm_eq, Equiv.swap_apply_def]; rfl
  have hSqSwap : R2SqEp760.sqSwap K0 E0 = Equiv.swap 4875 5478 := by
    ext x; rw [StairSquareSites.LT48K.sqSwap_eq, Equiv.swap_apply_def]; rfl
  have eqSq : run (R2SqEp760.bodySwap K0 E0 body) mB sMI = run body mB sMI := by
    rw [R2SqEp760.bodySwap, hSqSwap]
    exact swap_run_eq 4875 5478 body sMI mB (sMI_4875.trans sMI_5478.symm)
      ((runBody_keep 4875 hSwMem.2.2.2.2.1).trans (sMI_4875.trans (sMI_5478.symm.trans (runBody_keep 5478 hSwMem.2.2.2.2.2.1).symm)))
  have eqPB : run pB mB sMI = run body mB sMI := by
    change run (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 body)) mB sMI = _
    rw [hFoldPerm]
    refine (swap_run_eq 4834 5093 (R2SqEp760.bodySwap K0 E0 body) sMI mB
      (sMI_4834.trans sMI_5093.symm) ?_).trans eqSq
    rw [eqSq, runBody_keep 4834 hSwMem.2.2.1, runBody_keep 5093 hSwMem.2.2.2.1, sMI_4834, sMI_5093]
  generalize hsB : run pB mB sMI = sB at eqPB ⊢
  have sB_phase : sB.phase = sMI.phase := by rw [eqPB]; exact runBody_phase
  have sB_keep (q : Wire) (ho : q ∉ K0.core.out) : sB.basis q = sMI.basis q := by rw [eqPB]; exact runBody_keep q ho
  refine ⟨⟨?_, sMI_eq_s⟩, sB_phase, sB_keep⟩
  exact stMI.1.trans (stE1.1.trans (stM.1.trans stA.1))

def cSumHost : Wire := cfgC.S.getD 65 0

theorem cHandoff_labels : cSumHost = 4832 ∧ K0.core.outHigh = 4758 := by
  simp only [cSumHost, S_fast, cfgC_fast, K0_eq]
  decide +kernel

theorem cSumHost_mem : cSumHost ∈ K0.foldPad := by
  have h : 65 < cfgC.S.length := by rw [cfgC_valid.sLen]; decide
  have mem : cSumHost ∈ cfgC.S := by
    rw [cSumHost, List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h
  change cSumHost ∈ ((K0.foldPad.drop 131).take 66).take (cfgC.n - 63) at mem
  exact List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take mem))

theorem cHandoff_away :
    ∀ q ∈ [cSumHost, K0.core.outHigh],
      q ∉ cfgC.dst ∧ q ∉ cfgC.liveT ∧ q ∉ ParkCopyS.hostsS E0 ∧ q ∉ K0.core.out := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;>
    simp only [cHandoff_labels.1, cHandoff_labels.2, liveT_fast, cfgC_fast, K0_eq, E0_eq] <;>
    decide +kernel

theorem cHandoff_outAway :
    cSumHost ∉ K0.core.out ∧ K0.core.outHigh ∉ K0.core.out :=
  ⟨(cHandoff_away cSumHost (by simp)).2.2.2,
    (cHandoff_away K0.core.outHigh (by simp)).2.2.2⟩

/-- Both sites are zero at both cuts of the actual placed C body. -/
theorem cHandoff_clean (s before after : State) (clean : K0.PairClean s.basis)
    (beforeFrame : ∀ q, q ∉ cfgC.dst → q ∉ cfgC.liveT → q ∉ ParkCopyS.hostsS E0 →
      before.basis q = s.basis q)
    (afterFrame : ∀ q, q ∉ K0.core.out → after.basis q = before.basis q) :
    ∀ q ∈ [cSumHost, K0.core.outHigh], before.basis q = false ∧ after.basis q = false := by
  intro q hq
  obtain ⟨hDst, hLive, hPark, hOut⟩ := cHandoff_away q hq
  have initial : s.basis q = false := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact (regValue_zero _ _).mp clean.pad _ cSumHost_mem
    · exact clean.outHigh
  have entering := (beforeFrame q hDst hLive hPark).trans initial
  exact ⟨entering, (afterFrame q hOut).trans entering⟩

def cBeforeBody : Program :=
  copyRegister (some G0) cfgC.src cfgC.bank ++ cfgC.make ++
    eraseMask G0 (cfgC.src.take 124) (cfgC.bank.take 124) ++
    ParkCopy.dummies (ParkCopyS.hostsS E0) ++
    ParkCopy.move (cfgC.bank.drop 124) (ParkCopyS.hostsS E0)


def cPlacedFold : Program := Width1541C.parked dFC

end ECDSAAdd.Entrant.PDSplitLeafSquare

namespace ECDSAAdd.Entrant.SquareOdd

open Arithmetic.CuccaroStreamedSquareWideLayout ControlledPointLayout
  StairSquareContract StairSquareAssembly PDSplitLeafSquare
open private cfgC_geom cfgC_zeros cfgC_fast e0_dis_bodyC from ECDSAAdd.Submission.Entrant.OddField

attribute [local irreducible] wires run measurementCount

theorem square_fold_prep (t : State) (m : List Bool) (pre : BranchPre t) :
    let u := run gPrepO m t
    u.phase = t.phase ∧ K0.PairClean u.basis ∧ regValue K0.core.product u.basis = 0 ∧
      regValue E0 u.basis = 0 ∧ u.basis D0 = false ∧
      regValue K0.core.out u.basis = regValue K0.core.out t.basis := by
  dsimp only
  have nd := (List.nodup_cons.mp controlND).2
  have dis := K0.measured_sum_disjoint nd
  set A := regValue srcA t.basis
  set B := regValue K0.core.sum t.basis
  set O := regValue K0.core.out t.basis
  have hLowLt : A < 2 ^ 128 := by
    have h := regValue_lt srcA t.basis
    rwa [srcA_len] at h
  have hSumEq : B = regValue K0.core.high t.basis := by
    simp [B, CuccaroStreamedSquareLayout.sum, regValue_append, regValue, pre.sum0]
  have hHiLt : regValue K0.core.high t.basis < 2 ^ 128 := by
    simpa [K0.core.high_length hwK.core] using regValue_lt K0.core.high t.basis
  have hSumBd : A + B < 2 ^ 129 := by rw [hSumEq]; omega
  let mP := m
  have hprep := gPrepO_frame t.basis A B rfl hSumBd
    (PairClean.corePad K0 t.basis pre.clean) pre.clean.cin pre.clean.work t mP ⟨rfl, fun _ _ => rfl⟩
  generalize hu : run gPrepO mP t = u at hprep ⊢
  have u_prod0 : regValue K0.core.product u.basis = 0 :=
    (regValue_congr _ _ _ (fun q hq => hprep.2.2 q (fun bad => List.disjoint_left.mp dis.1 bad hq))).trans pre.prod0
  have u_out : regValue K0.core.out u.basis = O :=
    regValue_congr _ _ _ (fun q hq => hprep.2.2 q (fun bad => List.disjoint_left.mp dis.2 bad hq))
  have u_clean : K0.PairClean u.basis := by
    have keep (q : Wire) (hq : q ∈ K0.foldPad ++ K0.core.work ++ [K0.core.productHigh, K0.core.outHigh,
        K0.core.workHigh, K0.core.cin, K0.core.normFlag, K0.core.modFlag]) : u.basis q = t.basis q :=
      hprep.2.2 q (K0.measured_sum_aux_away nd q hq)
    exact ⟨(regValue_congr _ _ _ (fun q hq => keep q (by simp [hq]))).trans pre.clean.pad,
      (regValue_congr _ _ _ (fun q hq => keep q (by simp [hq]))).trans pre.clean.work,
      (keep _ (by simp)).trans pre.clean.productHigh, (keep _ (by simp)).trans pre.clean.outHigh,
      (keep _ (by simp)).trans pre.clean.workHigh, (keep _ (by simp)).trans pre.clean.cin,
      (keep _ (by simp)).trans pre.clean.normFlag, (keep _ (by simp)).trans pre.clean.modFlag⟩
  have u_ext0 : regValue E0 u.basis = 0 :=
    (regValue_congr _ _ _ (fun q hq => hprep.2.2 q (fun bad => hext.away q hq (OwnDiagAll12Square.sum_in K0 G0 q bad)))).trans pre.ext0
  have u_d0 : u.basis D0 = false :=
    (hprep.2.2 D0 (fun bad => (B3CarryPort.pool1540_facts L0 hw0 hn0).1 (OwnDiagAll12Square.sum_in K0 G0 D0 bad))).trans pre.d0
  exact ⟨hprep.1, u_clean, u_prod0, u_ext0, u_d0, u_out⟩

def FoldResultOn (c : SplitCfg) (parkHosts : List Wire) (lead core : Program)
    (records : List Bool) (s : State) : Prop :=
    let before := run lead records s
    let after := run core (records.drop (measurementCount lead)) before
    (before.phase = s.phase ∧ ∀ q, q ∉ c.dst → q ∉ c.liveT → q ∉ parkHosts →
      before.basis q = s.basis q) ∧
    (after.phase = before.phase ∧ ∀ q, q ∉ K0.core.out → after.basis q = before.basis q)

def FoldRunFrame (c : SplitCfg) (keepBits : Nat) (parkHosts : List Wire) (body : Program)
    (records : List Bool) (s : State) : Prop :=
    let lead := copyRegister (some G0) c.src c.bank ++ c.make ++
      eraseMask G0 (c.src.take keepBits) (c.bank.take keepBits) ++
      ParkCopy.dummies parkHosts ++ ParkCopy.move (c.bank.drop keepBits) parkHosts
    let core := renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 body)
    FoldResultOn c parkHosts lead core records s

theorem fold_run_record (u : State) (mM : List Bool)
    (u_clean : K0.PairClean u.basis) (u_prod0 : regValue K0.core.product u.basis = 0)
    (u_ext0 : regValue E0 u.basis = 0) (u_d0 : u.basis D0 = false)
    (outLt : regValue K0.core.out u.basis < SquareReduction.p) :
    FoldRunFrame cfgC 124 (ParkCopyS.hostsS E0) dFC mM u := by
  let O := regValue K0.core.out u.basis
  have g := cfgC_geom
  have outside (P Q R : Program) (q : Wire) (away : q ∉ wires ((P ++ Q) ++ R)) : q ∉ wires P := by
    intro hit
    apply away
    rw [wires_append (P ++ Q) R, wires_append P Q]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hit)
  have offE (q : Wire) (hq : q ∈ E0) : q ∉ wires dFC :=
    outside dFC loopC _ q (e0_dis_bodyC q hq)
  have offT (q : Wire) (hq : q ∈ cfgC.workT) : q ∉ wires dFC :=
    outside dFC loopC _ q (bodyC_avoids_workTC q hq)
  exact withSplitPark_fold_frames cfgC cfgC_valid 124 (ParkCopyS.hostsS E0) dFC
    g.1 (by decide) g.2.1 g.2.2.1 g.2.2.2.1
    (fun h hh => (g.2.2.2.2.1 h hh).1) (fun h hh => (g.2.2.2.2.1 h hh).2.1)
    (fun h hh => (g.2.2.2.2.1 h hh).2.2.1) (fun h hh => (g.2.2.2.2.1 h hh).2.2.2.1)
    g.2.2.2.2.2.1 (fun h hh => (g.2.2.2.2.1 h hh).2.2.2.2) g.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.1
    (fun q hq => Or.inl (g.2.2.2.2.2.2.2.2.1 q hq)) offE offT
    (fun hm => absurd hm g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.2.1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2.2)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2) g.2.2.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cfgC_zeros u mM u_clean u_prod0 u_ext0 u_d0
    (fun hm => absurd hm g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    (fun t' m' hdst hkeep => by
      have haux : ∀ q ∈ K0.foldPad ++ K0.core.work ++ [K0.core.productHigh, K0.core.outHigh, K0.core.workHigh,
            K0.core.cin, K0.core.normFlag, K0.core.modFlag, D0, G0], q ∉ cfgC.dst :=
        StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [cfgC_fast, K0_eq, D0_eq, G0_eq]; decide +kernel)
      have hpc : K0.PairClean t'.basis := ⟨
        (regValue_congr _ _ _ (fun q hq => hkeep q (haux q (by simp [hq])))).trans u_clean.pad,
        (regValue_congr _ _ _ (fun q hq => hkeep q (haux q (by simp [hq])))).trans u_clean.work,
        (hkeep _ (haux _ (by simp))).trans u_clean.productHigh,
        (hkeep _ (haux _ (by simp))).trans u_clean.outHigh,
        (hkeep _ (haux _ (by simp))).trans u_clean.workHigh,
        (hkeep _ (haux _ (by simp))).trans u_clean.cin,
        (hkeep _ (haux _ (by simp))).trans u_clean.normFlag,
        (hkeep _ (haux _ (by simp))).trans u_clean.modFlag⟩
      have hout : regValue K0.core.out t'.basis = O :=
        (regValue_congr _ _ _ (fun q hq => hkeep q (fun hd => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hd).2.2 hq)))
      exact dFC_frame_only t' m' _ O hdst hout hpc outLt)

theorem folded_record_at (u v w : State) (clean : K0.PairClean u.basis)
    (frames : (v.phase = u.phase ∧ ∀ q, q ∉ cfgC.dst → q ∉ cfgC.liveT →
      q ∉ ParkCopyS.hostsS E0 → v.basis q = u.basis q) ∧
      (w.phase = v.phase ∧ ∀ q, q ∉ K0.core.out → w.basis q = v.basis q)) :
    v.phase = u.phase ∧ w.phase = v.phase ∧
      ∀ q ∈ [cSumHost, K0.core.outHigh], v.basis q = false ∧ w.basis q = false :=
  ⟨frames.1.1, frames.2.1, cHandoff_clean u v w clean frames.1.2 frames.2.2⟩

theorem report_fold (lead core : Program) (u : State) (mM : List Bool)
    (clean : K0.PairClean u.basis) (record : FoldResultOn cfgC (ParkCopyS.hostsS E0) lead core mM u) :
    let v := run lead mM u
    let w := run core (mM.drop (measurementCount lead)) v
    v.phase = u.phase ∧ w.phase = v.phase ∧
      ∀ q ∈ [cSumHost, K0.core.outHigh], v.basis q = false ∧ w.basis q = false := by
  intro v w
  exact folded_record_at u v w clean record

theorem square_fold_core (u : State) (mM : List Bool)
    (u_clean : K0.PairClean u.basis) (u_prod0 : regValue K0.core.product u.basis = 0)
    (u_ext0 : regValue E0 u.basis = 0) (u_d0 : u.basis D0 = false)
    (outLt : regValue K0.core.out u.basis < SquareReduction.p) :
    let v := run cBeforeBody mM u
    let w := run cPlacedFold (mM.drop (measurementCount cBeforeBody)) v
    v.phase = u.phase ∧ w.phase = v.phase ∧
      ∀ q ∈ [cSumHost, K0.core.outHigh], v.basis q = false ∧ w.basis q = false := by
  apply report_fold cBeforeBody cPlacedFold u mM u_clean
  unfold cBeforeBody cPlacedFold Width1541C.parked
  exact fold_run_record u mM u_clean u_prod0 u_ext0 u_d0 outLt

theorem joined_fold (P Q K : Program) (t : State) (m : List Bool)
    (phase : (run P m t).phase = t.phase)
    (cut : let records := m.drop (measurementCount P)
      let u := run P m t
      let v := run Q records u
      let w := run K (records.drop (measurementCount Q)) v
      v.phase = u.phase ∧ w.phase = v.phase ∧
        ∀ q ∈ [cSumHost, K0.core.outHigh], v.basis q = false ∧ w.basis q = false) :
    let v := run (P ++ Q) m t
    let w := run K (m.drop (measurementCount (P ++ Q))) v
    v.phase = t.phase ∧ w.phase = v.phase ∧
      ∀ q ∈ [cSumHost, K0.core.outHigh], v.basis q = false ∧ w.basis q = false := by
  dsimp only
  rw [run_append P Q m t, run_take, measurementCount_append, ← List.drop_drop]
  exact ⟨cut.1.trans phase, cut.2⟩

theorem brCo_fold_handoff (t : State) (m : List Bool) (pre : BranchPre t) :
    let lead := gPrepO ++ cBeforeBody
    let before := run lead m t
    let after := run cPlacedFold (m.drop (measurementCount lead)) before
    before.phase = t.phase ∧ after.phase = before.phase ∧
      ∀ q ∈ [cSumHost, K0.core.outHigh], before.basis q = false ∧ after.basis q = false := by
  let u := run gPrepO m t
  have prep := square_fold_prep t m pre
  have outLt : regValue K0.core.out u.basis < SquareReduction.p := prep.2.2.2.2.2.trans_lt pre.outLt
  exact joined_fold gPrepO cBeforeBody cPlacedFold t m prep.1
    (square_fold_core u (m.drop (measurementCount gPrepO)) prep.2.1 prep.2.2.1 prep.2.2.2.1
      prep.2.2.2.2.1 outLt)

end ECDSAAdd.Entrant.SquareOdd


open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.PDSplitLeafSquare.Cache22Reference

open Arithmetic.CuccaroStreamedSquareWideLayout ControlledPointLayout OwnDiagAll12Square
  StairSquareContract StairSquareAssembly StairSquareHolesCore StairSquareDirectFold
  InverseCarryDevelop ThirdSavedCarryDevelop ManyACarryDevelop ControlledBorrowResearch
open private sub_allowedWires keepKC_fast hostsC105_fast hostsCFix_fast hsC_fast hs_lit
  directFold_rename_run directFold_rename_support from ECDSAAdd.Submission.Entrant.OddField
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
  Challenge.gateSlots GatePhysical directFoldQTq

theorem lc_eq_K0 : C163Low4Middle.L = K0 := rfl

def keepC : List Wire := (C105Research.keepK.filter (fun q => !workTC.contains q)).take 22

theorem keepC_geometry : keepC.Nodup ∧ keepC.length = 22 ∧
    (∀ q ∈ keepC, q ∈ C105Research.hosts) ∧
    (∀ q ∈ workTC, q ∉ keepC) ∧
    (∀ i, i < 44 → C163Low4Middle.hs.getD i 0 ∉ keepC) ∧
    (∀ q ∈ keepC, q ∈ allowedWires) := by
  have hall : ∀ q ∈ keepC, q ∈ allowedWires :=
    sub_allowedWires _
      (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by rw [keepC, keepKC_fast, workTC_lit, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
      (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [keepC, keepKC_fast, workTC_lit, hs_lit]; decide +kernel))
  have hr : keepC.Nodup ∧ keepC.length = 22 ∧
      (∀ q ∈ keepC, q ∈ C105Research.hosts) ∧
      (∀ q ∈ workTC, q ∉ keepC) ∧
      (∀ i, i < 44 → C163Low4Middle.hs.getD i 0 ∉ keepC) := by
    rw [keepC, keepKC_fast, hostsC105_fast, hsC_fast, workTC_lit]; decide +kernel
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2, hall⟩

def rawFC : Program := ReorderedGenericCache.cachedAdd 22 C105Research.xs C105Research.ys C105Research.cs keepC C105PrefixResearch.cin
def newFC : Program := C105Research.head ++ C105LowEraseResearch.clear ++ rawFC ++ C105Research.top
def newIC : Program := C105Research.preInv ++ ReorderedConsumedSub.consumed 22 C105Research.xs C105Research.ys C105Research.cs keepC C105PrefixResearch.cin
def coreC : Program := (newFC ++ C105Research.M ++ newIC) ++ (C105LowEraseResearch.clear ++ C105Research.tail)
def restC : Program := C105LowEraseResearch.clear ++ rawFC ++ C105Research.top ++ C105Research.M ++ newIC ++ C105LowEraseResearch.clear ++ C105Research.tail
def loopPCC : Program := SignCHead.head ++ restC
def loopC : Program := hostRename (StairSqLoopC.pairs hs) loopPCC
def foldPairsC : List (Wire × Wire) := workTC.zip (K0.core.pad.take 34)
def dFC : Program := hostRename foldPairsC (directFoldQTq K0 (negRot K0))
def bodyC : Program := (dFC ++ loopC) ++ ReorderedRecordPadding.program 7 K0.core.cin
def bodyCPlain : Program := C105SignResearch.directBody loopC

theorem foldPairsC_geom :
    (holesOf foldPairsC ++ hostsOf foldPairsC).Nodup ∧
    holesOf foldPairsC = workTC ∧
    hostsOf foldPairsC = K0.core.pad.take 34 ∧
    (∀ ab ∈ foldPairsC, ab.1 ∈ K0.core.work ∧ ab.1 ∉ K0.core.out ∧ ab.2 ∈ K0.core.pad ∧ ab.2 ∉ K0.core.out ∧ ab.2 ∈ allowedWires) ∧
    (∀ q ∈ hostsOf foldPairsC, q ∉ hs ∧ q ∈ K0.wires ∧ q ∈ allowedWires) := by
  have hall : ∀ q ∈ hostsOf foldPairsC, q ∈ allowedWires :=
    sub_allowedWires _
      (StairSquareBChecks.LT48B.sub_of_maskL _ _ (by rw [foldPairsC, workTC_lit, K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel))
      (StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [foldPairsC, workTC_lit, K0_eq, hs_lit]; decide +kernel))
  have hK : ∀ q ∈ hostsOf foldPairsC, q ∈ K0.wires :=
    StairSquareBChecks.LT48B.sub_of_maskL _ _ (by rw [foldPairsC, workTC_lit, K0_eq]; decide +kernel)
  have hr : (holesOf foldPairsC ++ hostsOf foldPairsC).Nodup ∧
      holesOf foldPairsC = workTC ∧
      hostsOf foldPairsC = K0.core.pad.take 34 ∧
      (∀ ab ∈ foldPairsC, ab.1 ∈ K0.core.work ∧ ab.1 ∉ K0.core.out ∧ ab.2 ∈ K0.core.pad ∧ ab.2 ∉ K0.core.out) ∧
      (∀ q ∈ hostsOf foldPairsC, q ∉ hs) := by rw [foldPairsC, workTC_lit, K0_eq, hs_lit]; decide +kernel
  refine ⟨hr.1, hr.2.1, hr.2.2.1, ?_, ?_⟩
  · intro ab hab; have h := hr.2.2.2.1 ab hab
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hall ab.2 (List.mem_map.mpr ⟨ab, hab, rfl⟩)⟩
  · intro q hq; exact ⟨hr.2.2.2.2 q hq, hK q hq, hall q hq⟩

theorem keepC_sub (q : Wire) (hq : q ∈ keepC) : q ∈ C105Research.hosts := keepC_geometry.2.2.1 q hq

theorem core_plainC (s : State) (m : List Bool)
    (hz : ∀ q ∈ C105PrefixResearch.pad, s.basis q = false) (hb : ∀ q ∈ C105PrefixResearch.bank, s.basis q = false)
    (hi : s.basis C105PrefixResearch.cin = false) (ha : regValue C105PrefixResearch.acc s.basis = 0)
    (zero : ∀ q ∈ ReorderedCFixed.hosts, s.basis q = false)
    (after : WReady C105PrefixResearch.acc C105PrefixResearch.pad C105PrefixResearch.bank C105PrefixResearch.cin C105PrefixResearch.src
      (regValue C105PrefixResearch.src s.basis) (middleState C105Research.oldF C105Research.oldM s m))
    (flag : (run C105Research.oldF (m.take (measurementCount C105Research.oldF)) s).basis 4762 = false) :
    run coreC m s = run (C105Research.oldF ++ C105Research.oldM ++
      ReorderedCPlain.unbuild C105PrefixResearch.acc C105PrefixResearch.pad C105PrefixResearch.bank C105PrefixResearch.cin C105PrefixResearch.src) m s := by
  let H := regValue C105PrefixResearch.src s.basis
  let vs := ReorderedCacheBits.values 4 22 H (976 * H / 1024)
  have keepSubK (q : Wire) (hq : q ∈ keepC) : q ∈ C105Research.keepK := (List.mem_filter.mp (List.mem_of_mem_take hq)).1
  have fwdM : measurementCount newFC = measurementCount C105Research.F := by
    have h := (ReorderedGenericCache.count_balance 22 C105Research.xs C105Research.ys C105Research.cs keepC C105PrefixResearch.cin
      (by rw [C105Research.raw_lengths.1]; decide) (by rw [C105Research.raw_lengths.2.1]; decide)
      (by rw [C105Research.raw_lengths.2.2]; decide)).2.1
    simp only [newFC, rawFC, C105Research.F, C105Research.rawF, measurementCount_append]; rw [h]
  have invM : measurementCount newIC = measurementCount C105Research.I := by
    have h := ReorderedConsumedSub.measurement_eq 22 C105Research.xs C105Research.ys C105Research.cs keepC C105PrefixResearch.cin
      (by rw [C105Research.raw_lengths.1]; decide) (by rw [C105Research.raw_lengths.2.1]; decide)
      (by rw [C105Research.raw_lengths.2.2]; decide)
    simp only [newIC, C105Research.I, C105Research.rawI, measurementCount_append]; rw [h]
  have fwdVal : (((C105Research.cs.drop 4).take 22).map (run (carryPrefix (4 + 22) C105Research.xs C105Research.ys C105Research.cs C105PrefixResearch.cin) []
      (run (C105Research.head ++ C105LowEraseResearch.clear)
        ((m.take (measurementCount C105Research.F)).take (measurementCount (C105Research.head ++ C105LowEraseResearch.clear))) s)).basis) = vs := by
    let m0 := (m.take (measurementCount C105Research.F)).take (measurementCount (C105Research.head ++ C105LowEraseResearch.clear))
    let u := run C105Research.head m0 s
    let t := run (C105Research.head ++ C105LowEraseResearch.clear) m0 s
    have te : t = C105LowEraseResearch.erase u := C105Research.prefix_erased s m0 hz hb hi ha
    have hH : H < 2 ^ 130 := by simpa only [H, C105PrefixResearch.source_length] using regValue_lt C105PrefixResearch.src s.basis
    have ready := CHeadArithmeticResearch.ready C105PrefixResearch.acc C105PrefixResearch.pad C105PrefixResearch.bank
      C105PrefixResearch.cin C105PrefixResearch.src C105PrefixResearch.acc_length C105PrefixResearch.source_length C105PrefixResearch.fits s m0 hz hb hi ha
    have eb (q : Wire) (hq : q ∈ C105Research.domain) : t.basis q = u.basis q := by
      rw [te]; exact C105LowEraseResearch.bit_same _ q (C105Research.domain_away_low q hq)
    have er (r : List Wire) (sub : ∀ q ∈ r, q ∈ C105Research.domain) : regValue r t.basis = regValue r u.basis :=
      regValue_congr _ _ _ (fun q hq => eb q (sub q hq))
    exact ReorderedCacheBits.forward_values 4 22 H (((2 ^ 140 - 48 * H) % 2 ^ 140) / 1024) (976 * H / 1024)
      C105Research.xs C105Research.ys C105Research.cs C105PrefixResearch.cin t
      (by rw [C105Research.raw_lengths.1]; decide) (by rw [C105Research.raw_lengths.2.1]; decide)
      (by rw [C105Research.raw_lengths.2.2]; decide) C105Research.raw_nd
      (fun q hq => (eb q (C105Research.c_in q hq)).trans (ready.1 q hq))
      ((eb _ C105Research.cin_in).trans ready.2.1)
      ((er _ C105Research.x_in).trans ready.2.2.1)
      ((er _ C105Research.y_in).trans ready.2.2.2)
      (fun j hj => by simpa only [show 130 + 10 = 140 by decide] using ReorderedCacheArithmetic.high_add_low 130 (4 + j + 1) H (by omega) hH)
  have forward : run newFC (m.take (measurementCount C105Research.F)) s =
      scatterState keepC vs (run C105Research.F (m.take (measurementCount C105Research.F)) s) := by
    have h := CacheBetweenFrameResearch.forward (C105Research.head ++ C105LowEraseResearch.clear) C105Research.top
      22 C105Research.xs C105Research.ys C105Research.cs keepC C105PrefixResearch.cin
      (by rw [C105Research.raw_lengths.1]; decide) (by rw [C105Research.raw_lengths.2.1]; decide)
      (by rw [C105Research.raw_lengths.2.2]; decide) keepC_geometry.1
      (fun q hq bad => C105Research.geometry.2.2 q (keepC_sub q hq) (by clear * - bad; simp only [C105Research.domain, List.mem_cons, List.mem_append] at bad ⊢; tauto))
      (fun q hq => C105Research.rawF_off q (keepC_sub q hq)) (fun q hq => C105Research.top_off q (keepC_sub q hq))
      s (m.take (measurementCount C105Research.F))
      (fun q hq => C105Research.prefix_zeroK s _ hz hb hi ha zero q (keepSubK q hq))
    rw [fwdVal] at h; exact h
  have mid := C105Research.middle_erased s m hz hb hi ha after flag
  have cacheEq : run (newFC ++ C105Research.M ++ newIC) m s = run (C105Research.F ++ C105Research.M ++ C105Research.I) m s := by
    apply CacheFromCleanForwardResearch.equivalent C105Research.F newFC C105Research.M C105Research.I newIC keepC vs
      fwdM (fun q hq => C105Research.middle_fresh q (keepC_sub q hq))
      (fun q hq => C105Research.I_off q (keepC_sub q hq)) keepC_geometry.1 s m
      (fun q hq => C105Research.forward_zeroK s _ hz hb hi ha zero q (keepSubK q hq)) forward
    rw [mid]
    let ms := middleState C105Research.oldF C105Research.oldM s m
    let mr := m.drop (measurementCount C105Research.F + measurementCount C105Research.M)
    let t := scatterState keepC vs (C105LowEraseResearch.erase ms)
    have comm : run C105Research.preInv mr t = scatterState keepC vs (C105LowEraseResearch.erase (run C105Research.preInv mr ms)) := by
      rw [show t = scatterState keepC vs (C105LowEraseResearch.erase ms) from rfl,
        run_scatter C105Research.preInv keepC vs _ _ (fun q hq => C105Research.preInv_off q (keepC_sub q hq)),
        C105LowEraseResearch.commute C105Research.preInv mr ms (fun q hq => C105Research.preInv_off q (C105Research.low_hosts q hq))]
    have bits (q : Wire) (hq : q ∈ C105Research.domain) : (run C105Research.preInv mr t).basis q = (run C105Research.preInv mr ms).basis q := by
      rw [comm, scatter_outside keepC vs _ q (fun bad => C105Research.geometry.2.2 q (keepC_sub q bad) hq)]
      exact C105LowEraseResearch.bit_same _ q (C105Research.domain_away_low q hq)
    have regs (r : List Wire) (sub : ∀ q ∈ r, q ∈ C105Research.domain) :
        regValue r (run C105Research.preInv mr t).basis = regValue r (run C105Research.preInv mr ms).basis :=
      regValue_congr _ _ _ (fun q hq => bits q (sub q hq))
    have rr := C105Research.pre_raw_ready H ms mr after
    have saved : keepC.map t.basis = vs := scatter_saved_map keepC vs _ keepC_geometry.1
      (by simp only [vs, ReorderedCacheBits.values, List.length_map, keepC_geometry.2.1, List.length_range])
    have same : keepC.map (run C105Research.preInv mr t).basis = keepC.map t.basis :=
      List.map_congr_left (fun q hq => run_preserves_outside C105Research.preInv mr t q (C105Research.preInv_off q (keepC_sub q hq)))
    simp only [newIC, C105Research.I, C105Research.rawI, ControlledBorrowResearch.run_cat]
    exact ReorderedConsumedSub.frame 22 C105Research.xs C105Research.ys C105Research.cs keepC C105PrefixResearch.cin
      (by rw [C105Research.raw_lengths.1]; decide) (by rw [C105Research.raw_lengths.2.1]; decide)
      (by rw [C105Research.raw_lengths.2.2]; decide)
      (by rw [C105Research.raw_lengths.1, C105Research.raw_lengths.2.1])
      (by rw [C105Research.raw_lengths.2.1, C105Research.raw_lengths.2.2])
      C105Research.raw_nd keepC_geometry.1 keepC_geometry.2.1 (fun q hq => C105Research.geometry.2.2 q (keepC_sub q hq))
      (run C105Research.preInv mr t) _ (fun q hq => (bits q (C105Research.c_in q hq)).trans (rr.1 q hq))
      ((bits _ C105Research.cin_in).trans rr.2.1) H (976 * H / 1024)
      ((regs _ C105Research.x_in).trans rr.2.2.1) ((regs _ C105Research.y_in).trans rr.2.2.2) (same.trans saved)
  have eq := ClearContextResearch.append_at (newFC ++ C105Research.M ++ newIC)
    (C105Research.F ++ C105Research.M ++ C105Research.I) (C105LowEraseResearch.clear ++ C105Research.tail) s m
    (by simp only [measurementCount_append, fwdM, invM]) cacheEq
  have shape : (C105Research.F ++ C105Research.M ++ C105Research.I) ++ (C105LowEraseResearch.clear ++ C105Research.tail) =
      C105Research.F ++ C105Research.M ++ (C105Research.I ++ C105LowEraseResearch.clear ++ C105Research.tail) := by
    have g (A B C D E : Program) : (A ++ B ++ C) ++ (D ++ E) = A ++ B ++ (C ++ D ++ E) := by simp only [List.append_assoc]
    exact g _ _ _ _ _
  exact eq.trans ((congrArg (fun P => run P m s) shape).trans (C105Research.plain_loop s m hz hb hi ha after flag))

theorem coreC_frame (base : BasisState) (hc : C163Low4Middle.L.PairClean base)
    (hp : base C163Low4Middle.p = false) (hd : base C163Low4Middle.d = false) (O : Nat) (hO : O < SquareReduction.p) :
    Triple (SquareFrame C163Low4Middle.L.core.out base O) coreC
      (SquareFrame C163Low4Middle.L.core.out base
        (((if base C163Low4Middle.g then C163Low4Facts.Klow - C163Fold.payload C163Low4Middle.L base
           else C163Fold.payload C163Low4Middle.L base) + (SquareReduction.p - 1 - O)) % SquareReduction.p)) := by
  intro s m hf
  have len := C163Low4Middle.lengths; have fit := C163Low4Middle.fits
  have clean := C163Low4Middle.L.squareFrame_clean C163Low4Middle.hn base s.basis O hf hc
  have hz : ∀ u ∈ C163Low4Middle.pad, s.basis u = false := fun u hu => (regValue_zero _ _).mp clean.pad u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
  have hb : ∀ u ∈ C163Low4Middle.bank, s.basis u = false := fun u hu => (regValue_zero _ _).mp clean.pad u (List.mem_of_mem_take hu)
  have ha : regValue C163Low4Middle.ga s.basis = 0 := C163Low4Ghost.ghostAcc_zero C163Low4Middle.L s.basis clean
  have zeroU : ∀ u ∈ C163Low4Middle.hs, s.basis u = false := StairSqLoopC.hs_zero base hc hd O s hf
  have zeroOld : ∀ u ∈ ReorderedCFixed.hosts, s.basis u = false := by
    have qz : s.basis C163Low4Middle.q = false := (regValue_zero _ _).mp clean.work C163Low4Middle.q (by decide)
    have rz : s.basis C163Low4Middle.r = false := (regValue_zero _ _).mp clean.work C163Low4Middle.r (by decide)
    have pz : s.basis C163Low4Middle.p = false := (hf.2 C163Low4Middle.p (by decide)).trans hp
    intro u hu; simp only [ReorderedCFixed.hosts, List.mem_cons] at hu
    rcases hu with rfl | rfl | rfl | hu; exact qz; exact rz; exact pz; exact zeroU u hu
  have offHs : ∀ u ∈ C163Low4Middle.hs, u ∉ wires (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src) :=
    fun u hu => (ReorderedCFixed.off_plain u (StairSqLoopC.hosts_of_hs u hu)).1
  have goodOld := fun record => C163Low4Middle.good base hc O hO s record hf
  have goodSpecial : WReady C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src
      (regValue C163Low4Middle.src s.basis)
      (middleState (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src) C163Low4Middle.specialChecked.out s m) := by
    rw [ReorderedRetape.c_middle_eq C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src
      C163Low4Middle.specialChecked.out len.1 len.2.2.2 fit s m hz hb clean.cin ha]
    exact goodOld _
  have middleEq := C163Low4Middle.bank_cert.middle_eq C163Low4Middle.hs C163Low4Middle.specialChecked.out C163Low4Middle.bankChecked.out
    (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src) s m zeroU offHs
  have knownEq := CKKnownMiddleResearch.middle_eq s m hz hb clean.cin ha
  have goodKnown : WReady C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src
      (regValue C163Low4Middle.src s.basis)
      (middleState (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src) KnownCMidStaged.body s m) := by
    rw [knownEq, middleEq]; exact goodSpecial
  have buildFrame := ReorderedCPlain.build_triple C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src
    len.1 len.2.2.2 fit s.basis hz hb clean.cin s
    (m.take (measurementCount (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src))) ⟨ha, fun _ _ => rfl⟩
  have flag : (run (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src)
      (m.take (measurementCount (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src))) s).basis 4762 = false :=
    (buildFrame.2.2 4762 (by simp only [C163Low4Middle.ga, C163Low4Middle.pad, C163Low4Middle.bank, C163Low4Middle.src, C163Low4Middle.L, C163Middle.L, show Baselines.layout.dialogStreamedSquareWide = K0 from rfl, K0_eq]; decide +kernel)).trans clean.modFlag
  have plainNew := core_plainC s m hz hb clean.cin ha zeroOld goodKnown flag
  have midEq : run KnownCMidStaged.body (m.drop (measurementCount (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src)))
      (run (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src) m s) =
      run C163Low4Middle.bankChecked.out (m.drop (measurementCount (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src)))
      (run (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src) m s) := by
    simpa only [middleState, run_take] using knownEq
  have ctxt := ReorderedKnownA.context_eq (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src)
    C163Low4Middle.bankChecked.out KnownCMidStaged.body (ReorderedCPlain.unbuild C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src)
    s m CKKnownMiddleResearch.measurements midEq
  have middleReplace := C163Low4Middle.bank_cert.surround_eq C163Low4Middle.hs C163Low4Middle.specialChecked.out C163Low4Middle.bankChecked.out
    (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src)
    (ReorderedCPlain.unbuild C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src) s m zeroU offHs
  have plainEq := ReorderedRetape.c_loop_eq C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src C163Low4Middle.specialChecked.out
    len.1 len.2.2.2 fit s m hz hb clean.cin ha goodOld
  let record := ReorderedRetape.tape (measurementCount (C163NarrowAcc.build8 C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src))
    (measurementCount (ReorderedCPlain.build C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src)) m
  have oldFrame := C163Low4Middle.frame base hc hp hd O hO s record hf
  rw [C163Low4Middle.eq_plain base hc hp hd O hO s record hf] at oldFrame
  exact ReorderedCFixed.transport _ s _ _ (plainNew.trans (ctxt.trans (middleReplace.trans plainEq))) oldFrame

theorem keepC_cached_wires : wires rawFC ⊆ C105Research.domain.toFinset ∪ keepC.toFinset :=
  (ReorderedSupport.cached 22 C105Research.xs C105Research.ys C105Research.cs keepC C105PrefixResearch.cin
    (by rw [C105Research.raw_lengths.1]; decide) (by rw [C105Research.raw_lengths.2.1]; decide)
    (by rw [C105Research.raw_lengths.2.2]; decide)
    (by rw [C105Research.raw_lengths.1, C105Research.raw_lengths.2.1])
    (by rw [C105Research.raw_lengths.2.1, C105Research.raw_lengths.2.2])).1

theorem keepC_consumed_wires :
    wires (ReorderedConsumedSub.consumed 22 C105Research.xs C105Research.ys C105Research.cs keepC C105PrefixResearch.cin) ⊆
      C105Research.domain.toFinset ∪ keepC.toFinset :=
  ReorderedSupport.consumed 22 C105Research.xs C105Research.ys C105Research.cs keepC C105PrefixResearch.cin
    (by rw [C105Research.raw_lengths.1]; decide) (by rw [C105Research.raw_lengths.2.1]; decide)
    (by rw [C105Research.raw_lengths.2.2]; decide)
    (by rw [C105Research.raw_lengths.1, C105Research.raw_lengths.2.1])
    (by rw [C105Research.raw_lengths.2.1, C105Research.raw_lengths.2.2])

theorem loopPCC_off (h : Wire) (hh : h ∈ ReorderedCFixed.hosts) (hk : h ∉ keepC) : h ∉ wires loopPCC := by
  have hA : h ∈ C105Research.hosts := List.mem_append.mpr (Or.inl hh)
  have hb : h ∉ wires (ReorderedCPlain.build C105PrefixResearch.acc C105PrefixResearch.pad
      C105PrefixResearch.bank C105PrefixResearch.cin C105PrefixResearch.src) := (ReorderedCFixed.off_plain h hh).1
  rw [C105Research.plain_split] at hb
  simp only [wires_append, Finset.mem_union, not_or] at hb
  have ht : h ∉ wires (ReorderedCPlain.unbuild C105PrefixResearch.acc C105PrefixResearch.pad
      C105PrefixResearch.bank C105PrefixResearch.cin C105PrefixResearch.src) := (ReorderedCFixed.off_plain h hh).2
  rw [C105Research.unbuild_split] at ht
  simp only [wires_append, Finset.mem_union, not_or] at ht
  have clearOff : h ∉ wires C105LowEraseResearch.clear := by
    rw [StairSqLoopC.clear_wires]; intro bad
    exact C105Research.old_away h hh ((by decide : ([4243, 4505, 4244, 4506, 4245, 4507] : List Wire) ⊆ C105Research.ports) (List.mem_toFinset.mp bad))
  have out : h ∉ C105Research.domain.toFinset ∪ keepC.toFinset := by
    simp only [Finset.mem_union, List.mem_toFinset, not_or]; exact ⟨C105Research.geometry.2.2 h hA, hk⟩
  simp only [loopPCC, restC, newIC, wires_append, Finset.mem_union, not_or, and_assoc]
  exact ⟨fun bad => hb.1 (SignCHeadSupport.support bad), clearOff, fun bad => out (keepC_cached_wires bad),
    C105Research.top_off h hA, C105Research.middle_fresh h hA, C105Research.preInv_off h hA,
    fun bad => out (keepC_consumed_wires bad), clearOff, ht.2⟩

theorem loopPCC_support : wires loopPCC ⊆ C105Research.S := by
  have hh : wires SignCHead.head ⊆ C105Research.S := by
    apply Finset.Subset.trans ?_ C105Research.old_prefix_support
    rw [C105Research.oldPrefix, wires_append]
    exact Finset.subset_union_left
  have ks : C105Research.domain.toFinset ∪ keepC.toFinset ⊆ C105Research.S := by
    intro q hq; apply C105Research.raw_domain_in
    simp only [Finset.mem_union, List.mem_toFinset] at hq ⊢
    rcases hq with h | h; exact Or.inl h; exact Or.inr (keepC_sub q h)
  simp only [loopPCC, restC, newIC, wires_append, Finset.union_subset_iff]
  exact ⟨hh,
    ⟨⟨⟨⟨⟨⟨C105Research.clear_support, keepC_cached_wires.trans ks⟩, C105Research.endpoint_support.1⟩,
      C105Research.middle_support⟩, ⟨C105Research.endpoint_support.2.1, keepC_consumed_wires.trans ks⟩⟩,
      C105Research.clear_support⟩, C105Research.endpoint_support.2.2⟩⟩

theorem loopC_pairs_free : ∀ ab ∈ StairSqLoopC.pairs hs, ab.2 ∉ wires loopPCC := by
  intro ab hab; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hab
  apply loopPCC_off _ (StairSqLoopC.hosts_of_hs _ (StairSqLoopC.holes_geometry44.2.2 y hy))
  have h := List.idxOf_lt_length_of_mem hy; rw [StairSqLoopA.hostDomain_length44] at h
  exact keepC_geometry.2.2.2.2.1 _ h

theorem loopC_support : wires loopC ⊆ C105Research.S := by
  intro q hq
  have sub := hostRename_support (StairSqLoopC.pairs hs) loopPCC (StairSqLoopC.pairs_nodup44 hs (List.Sublist.refl _)) loopC_pairs_free hq
  rcases Finset.mem_union.mp sub with h | h
  · exact loopPCC_support (Finset.mem_sdiff.mp h).1
  · rw [StairSqLoopC.pairs_snd] at h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact C105Research.raw_domain_in (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_append.mpr (Or.inl (StairSqLoopC.hosts_of_hs _ (StairSqLoopC.holes_geometry44.2.2 y hy))))))

theorem loopC_avoids_workTC : ∀ q ∈ workTC, q ∉ wires loopC := by
  intro q hq bad
  have sub := hostRename_support (StairSqLoopC.pairs hs) loopPCC (StairSqLoopC.pairs_nodup44 hs (List.Sublist.refl _)) loopC_pairs_free bad
  rcases Finset.mem_union.mp sub with h | h
  · have hm : ∀ x ∈ workTC, x ∈ ReorderedCFixed.hosts := by rw [workTC_lit, hostsCFix_fast]; decide +kernel
    exact loopPCC_off q (hm q hq) (keepC_geometry.2.2.2.1 q hq) (Finset.mem_sdiff.mp h).1
  · rw [StairSqLoopC.pairs_snd] at h
    have dis : ∀ x ∈ workTC, x ∉ hs.map StairSqLoopC.hostOf := by simp only [workTC_lit, StairSqLoopC.hostOf, show StairSqLoopA.hostDomain = hs from rfl, hs_lit, hsC_fast]; decide +kernel
    exact dis q hq (List.mem_toFinset.mp h)

theorem loopC_frame : C105SignResearch.DirectLoopFrame loopC := by
  have pcFrame : C105SignResearch.DirectLoopFrame loopPCC := by
    intro base hc hp hd O hO s m hf
    have clean := C163Low4Middle.L.squareFrame_clean C163Low4Middle.hn base s.basis O hf hc
    have hz : ∀ u ∈ C163Low4Middle.pad, s.basis u = false := fun u hu => (regValue_zero _ _).mp clean.pad u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
    have hb : ∀ u ∈ C163Low4Middle.bank, s.basis u = false := fun u hu => (regValue_zero _ _).mp clean.pad u (List.mem_of_mem_take hu)
    have ha : regValue C163Low4Middle.ga s.basis = 0 := C163Low4Ghost.ghostAcc_zero C163Low4Middle.L s.basis clean
    have hhead : ∀ a b : List Bool, run SignCHead.head a s = run (ReorderedCHead.head C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src) b s :=
      fun a b => ReorderedFrameUnique.program_eq C163Low4Middle.ga s.basis 0 ((2 ^ 140 - 48 * regValue C163Low4Middle.src s.basis) % 2 ^ 140) _ _
        (SignCHead.frame s.basis hz hb clean.cin)
        (ReorderedCHead.head_triple C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src C163Low4Middle.lengths.1 C163Low4Middle.lengths.2.2.2.le C163Low4Middle.fits s.basis hz hb clean.cin)
        s a b ⟨ha, fun _ _ => rfl⟩
    have eq := SignRetape.replace SignCHead.head (ReorderedCHead.head C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src) restC s m hhead
    have hheadEq : C105Research.head = ReorderedCHead.head C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src := rfl
    have hcoreEq : coreC = ReorderedCHead.head C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src ++ restC := by
      rw [coreC, newFC, restC, hheadEq]
      have g (A B C D E F G H : Program) : (((A ++ B ++ C ++ D) ++ E ++ F) ++ (G ++ H)) = A ++ (B ++ C ++ D ++ E ++ F ++ G ++ H) := by simp only [List.append_assoc]
      exact g _ _ _ _ _ _ _ _
    have eq' : run loopPCC m s = run coreC (SignRetape.tape SignCHead.head (ReorderedCHead.head C163Low4Middle.ga C163Low4Middle.pad C163Low4Middle.bank C163Low4Middle.L.core.cin C163Low4Middle.src) m) s := by
      rw [loopPCC, hcoreEq]; exact eq
    exact ReorderedCFixed.transport _ s _ _ eq' (coreC_frame base hc hp hd O hO s _ hf)
  intro base hc hp hd O hO s m hf
  have r := pcFrame base hc hp hd O hO s m hf
  have hEq : run loopC m s = run loopPCC m s := by
    apply hostRename_run_eq (StairSqLoopC.pairs hs) loopPCC s m
    · intro ab hab; obtain ⟨y, hy, hyab⟩ := List.mem_map.mp hab
      have hfst : ab.1 = y := by rw [← hyab]
      rw [hfst]
      have hg := StairSqLoopC.holes_geometry44.2.1 y hy
      exact (hf.2 y hg.2).trans ((regValue_zero _ _).mp hc.pad y hg.1)
    · intro ab hab; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hab
      exact StairSqLoopC.hs_zero base hc hd O s hf _ (StairSqLoopC.holes_geometry44.2.2 y hy)
    · intro ab hab
      obtain ⟨y, hy, e⟩ := List.mem_map.mp hab
      have first : ab.1 = y := by rw [← e]
      rw [first]
      have hg := StairSqLoopC.holes_geometry44.2.1 y hy
      exact (r.2.2 y hg.2).trans ((regValue_zero _ _).mp hc.pad y hg.1)
    · exact loopC_pairs_free
  rw [hEq]; exact r

theorem bodyC_wires_plain : wires bodyC ⊆ wires bodyCPlain ∪ (K0.core.pad.take 34).toFinset := by
  have sp := directFold_rename_support foldPairsC (negRot K0) (negRot_count K0) foldPairsC_geom.1 (fun ab hab => (foldPairsC_geom.2.2.2.1 ab hab).2.2.1)
  rw [foldPairsC_geom.2.2.1] at sp
  intro q hq
  simp only [bodyC, wires_append, Finset.mem_union] at hq
  rcases hq with (b | b) | b
  · rcases Finset.mem_union.mp (sp b) with h | h
    · exact Finset.mem_union_left _ (by simp only [bodyCPlain, C105SignResearch.directBody, C105SignResearch.directRawBody, C163Low4Body.directBodyProgram, wires_append, Finset.mem_union]; left; left; exact (Finset.mem_sdiff.mp h).1)
    · exact Finset.mem_union_right _ h
  · exact Finset.mem_union_left _ (by simp only [bodyCPlain, C105SignResearch.directBody, C105SignResearch.directRawBody, C163Low4Body.directBodyProgram, wires_append, Finset.mem_union]; left; right; exact b)
  · exact Finset.mem_union_left _ (by simp only [bodyCPlain, C105SignResearch.directBody, wires_append, Finset.mem_union]; right; exact b)

theorem bodyC_ok : BodyCOK bodyC := by
  have s0 : wires bodyCPlain ⊆ insert D0 (G0 :: K0.wires).toFinset := by
    have h := C105SignResearch.direct_body_coarse_S loopC loopC_support
    rw [lc_eq_K0] at h
    exact h
  refine ⟨?_, ?_⟩
  · intro q hq; rcases Finset.mem_union.mp (bodyC_wires_plain hq) with h | h
    · exact s0 h
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (foldPairsC_geom.2.2.2.2 q (by rw [foldPairsC_geom.2.2.1]; exact List.mem_toFinset.mp h)).2.1))
  · intro base M hP hc hg hd O hO s m hf
    have rawRef := C105SignResearch.direct_body_frame loopC loopC_frame base M hP hc hg hd O hO s m hf
    have views := accC_views K0 hwK base M hP
    have hv : K0.MeasuredFoldView base (negRot K0) := views (.inl (negRot K0)) (by simp [accCMix])
    have mc : measurementCount dFC = measurementCount (directFoldQTq K0 (negRot K0)) := (hostRename_counts foldPairsC (directFoldQTq K0 (negRot K0))).2
    have eq1 : run dFC m s = run (directFoldQTq K0 (negRot K0)) m s :=
      directFold_rename_run foldPairsC (negRot K0) (negRot_count K0) (negRot_length K0 hwK) rfl rfl
        (fun ab hab => ⟨(foldPairsC_geom.2.2.2.1 ab hab).1, (foldPairsC_geom.2.2.2.1 ab hab).2.1⟩)
        (fun ab hab => ⟨(foldPairsC_geom.2.2.2.1 ab hab).2.2.1, (foldPairsC_geom.2.2.2.1 ab hab).2.2.2.1⟩)
        base hv hc O hO s m hf
    have bodyEq : run bodyC m s = run bodyCPlain m s := by
      simp only [bodyC, bodyCPlain, C105SignResearch.directBody, C105SignResearch.directRawBody, C163Low4Body.directBodyProgram, lc_eq_K0,
        ControlledBorrowResearch.run_cat, measurementCount_append, mc]
      rw [eq1]
    rw [bodyEq]; exact rawRef

theorem bodyC_avoids_workTC : ∀ q ∈ workTC, q ∉ wires bodyC := by
  intro q hq bad
  have hn := (List.nodup_cons.mp controlND).2
  have a1 := hostRename_avoids foldPairsC (directFoldQTq K0 (negRot K0)) foldPairsC_geom.1
    (fun ab hab => directFoldQ_free K0 hn (negRot K0) (negRot_count K0) ab.2 (by simp [directFree, (foldPairsC_geom.2.2.2.1 ab hab).2.2.1]))
  rw [foldPairsC_geom.2.1] at a1
  simp only [bodyC, wires_append, Finset.mem_union] at bad
  rcases bad with (b | b) | b
  · exact a1 q hq b
  · exact loopC_avoids_workTC q hq b
  · exact (by rw [workTC_lit, K0_eq]; decide +kernel : ∀ x ∈ workTC, x ≠ K0.core.cin) q hq (Finset.mem_singleton.mp (padding_wires 7 K0.core.cin b))

theorem e0_dis_bodyC : ∀ q ∈ E0, q ∉ wires bodyC := fun q hq hw => by
  have hs := bodyC_ok.support hw
  rcases Finset.mem_insert.mp hs with rfl | hmem
  · exact (by rw [E0_eq, D0_eq]; decide +kernel : D0 ∉ E0) hq
  · exact hext.away q hq (List.mem_toFinset.mp hmem)

theorem exact_emitter : bodyC = Width1541C.replacement := by
  simp only [bodyC, dFC, loopC, loopPCC, restC, rawFC, newIC, keepC, Width1541C.replacement,
    Width1541C.bodyPrefix, Width1541C.bodySuffix, Width1541C.cacheForward,
    Width1541C.cacheInverse, Width1541C.cacheHosts, PDSplitLeafSquare.dFC,
    PDSplitLeafSquare.foldPairsC, PDSplitLeafSquare.keepC, List.append_assoc]
  rfl

end ECDSAAdd.Entrant.PDSplitLeafSquare.Cache22Reference

namespace ECDSAAdd.Entrant.SquareOdd

open Arithmetic.CuccaroStreamedSquareWideLayout ControlledPointLayout StairSquareContract
  StairSquareAssembly PDSplitLeafSquare
open private withSplitPark_correct cfgC_geom cfgC_zeros cfgC_fast state_eq_of_out
  from ECDSAAdd.Submission.Entrant.OddField

def brCoCache22 : Program :=
  gPrepO ++ withSplitPark cfgC 124 (ParkCopyS.hostsS E0) Cache22Reference.bodyC ++ gClearO

attribute [local irreducible] run wires measurementCount regValue

theorem brCoCache22_frame (t : State) (m : List Bool) (pre : BranchPre t) :
    (run brCoCache22 m t).phase = t.phase ∧
    regValue K0.core.out (run brCoCache22 m t).basis =
      C163Low4Offsets.resCFlow (t.basis G0)
        ((if t.basis G0 then regValue srcA t.basis + regValue K0.core.sum t.basis else 0) ^ 2)
        (regValue K0.core.out t.basis) ∧
    ∀ q, q ∉ K0.core.out → (run brCoCache22 m t).basis q = t.basis q := by
  have g := cfgC_geom
  have nd := (List.nodup_cons.mp controlND).2
  have dis := K0.measured_sum_disjoint nd
  have ctrlAway : G0 ∉ K0.core.sum := by
    intro bad
    have h := List.nodup_iff_count.mp controlND G0
    have pos := List.count_pos_iff.mpr bad
    have sumBound := K0.measured_sum_count G0
    simp only [CuccaroStreamedSquareWideLayout.wires, CuccaroStreamedSquareLayout.wires, List.count_append, List.count_cons,
      List.count_nil, beq_self_eq_true, if_true] at h sumBound
    omega
  set A := regValue srcA t.basis
  set B := regValue K0.core.sum t.basis
  set O := regValue K0.core.out t.basis
  have hLowLt : A < 2 ^ 128 := by
    have h := regValue_lt srcA t.basis
    rwa [srcA_len] at h
  have hSumEq : B = regValue K0.core.high t.basis := by
    simp [B, CuccaroStreamedSquareLayout.sum, regValue_append, regValue, pre.sum0]
  have hHiLt : regValue K0.core.high t.basis < 2 ^ 128 := by
    simpa [K0.core.high_length hwK.core] using regValue_lt K0.core.high t.basis
  have hSumBd : A + B < 2 ^ 129 := by rw [hSumEq]; omega
  let midNew := withSplitPark cfgC 124 (ParkCopyS.hostsS E0) Cache22Reference.bodyC
  obtain ⟨r1, mC, eC⟩ := kseq (gPrepO ++ midNew) gClearO m t
  obtain ⟨mP, mM, eM⟩ := kseq gPrepO midNew r1 t
  have hbrC : run brCoCache22 m t = run gClearO mC (run midNew mM (run gPrepO mP t)) := by
    change run ((gPrepO ++ midNew) ++ gClearO) m t = _
    rw [eC, eM]
  have hprep := gPrepO_frame t.basis A B rfl hSumBd
    (PairClean.corePad K0 t.basis pre.clean) pre.clean.cin pre.clean.work t mP ⟨rfl, fun _ _ => rfl⟩
  generalize hu : run gPrepO mP t = u at hbrC hprep ⊢
  have u_prod0 : regValue K0.core.product u.basis = 0 :=
    (regValue_congr _ _ _ (fun q hq => hprep.2.2 q (fun bad => List.disjoint_left.mp dis.1 bad hq))).trans pre.prod0
  have u_out : regValue K0.core.out u.basis = O :=
    regValue_congr _ _ _ (fun q hq => hprep.2.2 q (fun bad => List.disjoint_left.mp dis.2 bad hq))
  have u_ctrl : u.basis G0 = t.basis G0 := hprep.2.2 G0 ctrlAway
  have u_clean : K0.PairClean u.basis := by
    have keep (q : Wire) (hq : q ∈ K0.foldPad ++ K0.core.work ++ [K0.core.productHigh, K0.core.outHigh,
        K0.core.workHigh, K0.core.cin, K0.core.normFlag, K0.core.modFlag]) : u.basis q = t.basis q :=
      hprep.2.2 q (K0.measured_sum_aux_away nd q hq)
    exact ⟨(regValue_congr _ _ _ (fun q hq => keep q (by simp [hq]))).trans pre.clean.pad,
      (regValue_congr _ _ _ (fun q hq => keep q (by simp [hq]))).trans pre.clean.work,
      (keep _ (by simp)).trans pre.clean.productHigh, (keep _ (by simp)).trans pre.clean.outHigh,
      (keep _ (by simp)).trans pre.clean.workHigh, (keep _ (by simp)).trans pre.clean.cin,
      (keep _ (by simp)).trans pre.clean.normFlag, (keep _ (by simp)).trans pre.clean.modFlag⟩
  have u_ext0 : regValue E0 u.basis = 0 :=
    (regValue_congr _ _ _ (fun q hq => hprep.2.2 q (fun bad => hext.away q hq (OwnDiagAll12Square.sum_in K0 G0 q bad)))).trans pre.ext0
  have u_d0 : u.basis D0 = false :=
    (hprep.2.2 D0 (fun bad => (B3CarryPort.pool1540_facts L0 hw0 hn0).1 (OwnDiagAll12Square.sum_in K0 G0 D0 bad))).trans pre.d0
  let M := if t.basis G0 then A + B else 0
  let V := C163Low4Offsets.resCFlow (t.basis G0) (M ^ 2) O
  have hM_eq : (if u.basis G0 = true then regValue cfgC.src u.basis else 0) = M := by
    change (if u.basis G0 = true then regValue K0.core.sum u.basis else 0) = M
    rw [u_ctrl, hprep.2.1]
  have used := withSplitPark_correct cfgC cfgC_valid 124 (ParkCopyS.hostsS E0) Cache22Reference.bodyC V
    g.1 (by decide) g.2.1 g.2.2.1 g.2.2.2.1
    (fun h hh => (g.2.2.2.2.1 h hh).1) (fun h hh => (g.2.2.2.2.1 h hh).2.1)
    (fun h hh => (g.2.2.2.2.1 h hh).2.2.1) (fun h hh => (g.2.2.2.2.1 h hh).2.2.2.1)
    g.2.2.2.2.2.1 (fun h hh => (g.2.2.2.2.1 h hh).2.2.2.2) g.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.1
    (fun q hq => Or.inl (g.2.2.2.2.2.2.2.2.1 q hq)) Cache22Reference.e0_dis_bodyC Cache22Reference.bodyC_avoids_workTC
    (fun hm => absurd hm g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.2.1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2.2)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2) g.2.2.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    cfgC_zeros u mM u_clean u_prod0 u_ext0 u_d0
    (fun hm => absurd hm g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    (fun t' m' hdst hkeep => by
      have haux : ∀ q ∈ K0.foldPad ++ K0.core.work ++ [K0.core.productHigh, K0.core.outHigh, K0.core.workHigh,
            K0.core.cin, K0.core.normFlag, K0.core.modFlag, D0, G0], q ∉ cfgC.dst :=
        StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [cfgC_fast, K0_eq, D0_eq, G0_eq]; decide +kernel)
      have hpc : K0.PairClean t'.basis := ⟨
        (regValue_congr _ _ _ (fun q hq => hkeep q (haux q (by simp [hq])))).trans u_clean.pad,
        (regValue_congr _ _ _ (fun q hq => hkeep q (haux q (by simp [hq])))).trans u_clean.work,
        (hkeep _ (haux _ (by simp))).trans u_clean.productHigh,
        (hkeep _ (haux _ (by simp))).trans u_clean.outHigh,
        (hkeep _ (haux _ (by simp))).trans u_clean.workHigh,
        (hkeep _ (haux _ (by simp))).trans u_clean.cin,
        (hkeep _ (haux _ (by simp))).trans u_clean.normFlag,
        (hkeep _ (haux _ (by simp))).trans u_clean.modFlag⟩
      have hG : t'.basis G0 = t.basis G0 := (hkeep G0 (haux _ (by simp))).trans u_ctrl
      have hout : regValue K0.core.out t'.basis = O :=
        (regValue_congr _ _ _ (fun q hq => hkeep q (fun hd => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hd).2.2 hq))).trans u_out
      have hdstM : regValue K0.core.product t'.basis = M ^ 2 := by rw [← hM_eq]; exact hdst
      have hfr := Cache22Reference.bodyC_ok.frame t'.basis M hdstM hpc (fun hg => by rw [hG] at hg; simp [M, hg])
        ((hkeep _ (haux _ (by simp))).trans u_d0) O pre.outLt t' m' ⟨hout, fun _ _ => rfl⟩
      rw [hG] at hfr
      exact ⟨hfr.1, hfr.2.1, hfr.2.2⟩)
  change (run midNew mM u).phase = u.phase ∧ regValue K0.core.out (run midNew mM u).basis = V ∧
    ∀ q, q ∉ K0.core.out → (run midNew mM u).basis q = u.basis q at used
  generalize hv : run midNew mM u = v at hbrC used ⊢
  let restoreBase : BasisState := fun q => if q ∈ K0.core.out then v.basis q else t.basis q
  have lowRestore : regValue srcA restoreBase = A :=
    regValue_congr _ _ _ (fun q hq => by simp [restoreBase, srcA_out q hq])
  have padRestore : regValue K0.core.pad restoreBase = 0 :=
    (regValue_congr _ _ _ (fun q hq => by
      have away := (K0.pairAuxAway nd q (by simp [CuccaroStreamedSquareWideLayout.foldPad, hq])).2
      simp [restoreBase, away])).trans (PairClean.corePad K0 t.basis pre.clean)
  have cinRestore : restoreBase K0.core.cin = false := by
    have away := (K0.pairAuxAway nd K0.core.cin (by simp)).2
    simp [restoreBase, away, pre.clean.cin]
  have workRestore : regValue K0.core.work restoreBase = 0 :=
    (regValue_congr _ _ _ (fun q hq => by
      have away := (K0.pairAuxAway nd q (by simp [hq])).2
      simp [restoreBase, away])).trans pre.clean.work
  have clearPre : SquareFrame K0.core.sum restoreBase (A + B) v.basis := by
    refine ⟨(regValue_congr _ _ _ (fun q hq => used.2.2 q (List.disjoint_left.mp dis.2 hq))).trans hprep.2.1, ?_⟩
    intro q hq
    by_cases outSite : q ∈ K0.core.out
    · simp [restoreBase, outSite]
    · simp only [restoreBase, if_neg outSite]
      exact (used.2.2 q outSite).trans (hprep.2.2 q hq)
  have cleared := gClearO_frame restoreBase A B lowRestore hSumBd padRestore cinRestore workRestore v mC clearPre
  generalize hout : run gClearO mC v = out at hbrC cleared ⊢
  have hNew : out.phase = t.phase ∧ regValue K0.core.out out.basis = V ∧ ∀ q, q ∉ K0.core.out → out.basis q = t.basis q := by
    refine ⟨cleared.1.trans (used.1.trans hprep.1), ?_, ?_⟩
    · exact (regValue_congr _ _ _ (fun q hq => by
        have same := cleared.2.2 q (fun bad => List.disjoint_left.mp dis.2 bad hq)
        simpa [restoreBase, hq] using same)).trans used.2.1
    · intro q hq
      by_cases sumSite : q ∈ K0.core.sum
      · exact (regValue_eq_iff K0.core.sum out.basis t.basis).mp cleared.2.1 q sumSite
      · have same := cleared.2.2 q sumSite
        simpa [restoreBase, hq] using same
  rw [hbrC]
  exact ⟨hNew.1, hNew.2.1, hNew.2.2⟩

theorem brCoCache22_run_eq (t : State) (m : List Bool) (pre : BranchPre t) :
    run brCoCache22 m t = run brCo m t := by
  have new := brCoCache22_frame t m pre
  have stock := brCo_frame t m pre
  exact state_eq_of_out _ _ (new.1.trans stock.1.symm) (new.2.1.trans stock.2.1.symm)
    (fun q hq => (new.2.2 q hq).trans (stock.2.2 q hq).symm)

end ECDSAAdd.Entrant.SquareOdd




open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.SelectorHandoff

open Challenge StairCertificate StairPhysicalInventory StairPhysicalLayout

theorem chunk_run (p : Program) (records : List Bool) (s : State) (flag host : Wire) :
    run (renameProgram (Equiv.swap flag host) p) records (pullState (Equiv.swap flag host) s) =
      pullState (Equiv.swap flag host) (run p records s) := by
  rw [StairRename.rename_run_conjugate _ (Equiv.swap flag host).injective
    (Equiv.swap_apply_self flag host)]
  rw [StairReplay.pullState_involutive _ (Equiv.swap_apply_self flag host)]

end ECDSAAdd.Entrant.SelectorHandoff

/- Insert after the checked SelectorHandoff module. This argument transports
   the complete stock run, including phase, for any measurement records. -/

namespace ECDSAAdd.Entrant.SelectorHandoff

open Challenge

def around (flag home loan : Wire) (P B Q : Program) : Program :=
  renameProgram (Equiv.swap flag home) P ++ move home loan ++
    renameProgram (Equiv.swap flag loan) B ++ move loan home ++
    renameProgram (Equiv.swap flag home) Q

theorem run_cat (P Q : Program) (m : List Bool) (s : State) :
    run (P ++ Q) m s = run Q (m.drop (measurementCount P)) (run P m s) := by
  rw [run_append, run_take]

theorem move_measurements (src dst : Wire) : measurementCount (move src dst) = 0 := rfl

theorem around_run (flag home loan : Wire) (P B Q : Program) (m : List Bool) (s : State)
    (flagHome : flag ≠ home) (flagLoan : flag ≠ loan) (different : home ≠ loan)
    (atEnter : let u := run P m s
      u.basis home = false ∧ u.basis loan = false)
    (atExit : let v := run B (m.drop (measurementCount P)) (run P m s)
      v.basis home = false ∧ v.basis loan = false) :
    run (around flag home loan P B Q) m (pullState (Equiv.swap flag home) s) =
      pullState (Equiv.swap flag home) (run (P ++ B ++ Q) m s) := by
  simp only [around, List.append_assoc, run_cat, (renameProgram_counts _ _).2,
    move_measurements, List.drop_zero]
  rw [chunk_run, move_run flag home loan flagHome flagLoan different _ atEnter.1 atEnter.2,
    chunk_run, move_run flag loan home flagLoan flagHome different.symm _ atExit.2 atExit.1,
    chunk_run]

end ECDSAAdd.Entrant.SelectorHandoff

namespace ECDSAAdd.Entrant.SquareOdd

open StairSquareContract PDSplitLeafSquare

def cLead : Program := gPrepO ++ cBeforeBody

def cTail22 : Program :=
  let hosts := ParkCopyS.hostsS E0
  Width1541C.parked Width1541C.bodySuffix ++
    CachedSquareCopy.copy G0 (LowZero18Square.cacheWire K0 cfgC.dst)
      (cfgC.src.take 124) (cfgC.bank.take 124) ++
    ParkCopy.move hosts (cfgC.bank.drop 124) ++ cfgC.clear ++
    eraseMask G0 cfgC.src cfgC.bank ++ gClearO

theorem cache22_split : brCoCache22 = cLead ++ cPlacedFold ++ cTail22 := by
  rw [brCoCache22, Cache22Reference.exact_emitter]
  simp only [cLead, cBeforeBody, cPlacedFold, cTail22, withSplitPark,
    Width1541C.replacement, Width1541C.bodyPrefix, Width1541C.parked,
    R2SqEp760.bodySwap, renameProgram_append', List.append_assoc]

def cAround22 : Program :=
  SelectorHandoff.around G0 K0.core.outHigh cSumHost cLead cPlacedFold cTail22

def brCoSelector22 : Program :=
  SelectorHandoff.move cSumHost K0.core.outHigh ++ cAround22 ++
    SelectorHandoff.move K0.core.outHigh cSumHost

attribute [local irreducible] run wires measurementCount regValue

theorem between_moves (flag a b : Wire) (P Q : Program) (s : State) (m : List Bool)
    (fa : flag ≠ a) (fb : flag ≠ b) (ab : a ≠ b)
    (ia : s.basis a = false) (ib : s.basis b = false)
    (oa : (run Q m s).basis a = false) (ob : (run Q m s).basis b = false)
    (middle : run P m (pullState (Equiv.swap flag b) s) = pullState (Equiv.swap flag b) (run Q m s)) :
    run (SelectorHandoff.move a b ++ P ++ SelectorHandoff.move b a) m (pullState (Equiv.swap flag a) s) =
      pullState (Equiv.swap flag a) (run Q m s) := by
  have cat (K L : Program) (r : List Bool) (u : State) :
      run (K ++ L) r u = run L (r.drop (measurementCount K)) (run K r u) := by rw [run_append, run_take]
  have zero := SelectorHandoff.move_measurements a b
  simp only [cat, zero, List.drop_zero]
  rw [SelectorHandoff.move_run flag a b fa fb ab s ia ib, middle,
    SelectorHandoff.move_run flag b a fb fa ab.symm _ ob oa]

theorem cache_edges (t : State) (m : List Bool) (pre : BranchPre t) :
    t.basis cSumHost = false ∧ t.basis K0.core.outHigh = false ∧
    (run brCo m t).basis cSumHost = false ∧ (run brCo m t).basis K0.core.outHigh = false := by
  have input := cHandoff_clean t t t pre.clean (fun _ _ _ _ => rfl) (fun _ _ => rfl)
  have inSum := (input cSumHost (by simp)).1
  have inHigh := (input K0.core.outHigh (by simp)).1
  have stock := brCo_frame t m pre
  have outSum := (stock.2.2 cSumHost cHandoff_outAway.1).trans inSum
  have outHigh := (stock.2.2 K0.core.outHigh cHandoff_outAway.2).trans inHigh
  exact ⟨inSum, inHigh, outSum, outHigh⟩

theorem cache_labels : G0 ≠ cSumHost ∧ G0 ≠ K0.core.outHigh ∧ cSumHost ≠ K0.core.outHigh := by
  rw [G0_eq, cHandoff_labels.1, cHandoff_labels.2]
  decide

theorem around_middle (P B Q old new : Program) (m : List Bool) (s : State)
    (split : new = P ++ B ++ Q) (same : run new m s = run old m s)
    (cuts : ∀ q ∈ [cSumHost, K0.core.outHigh], (run P m s).basis q = false ∧
      (run B (m.drop (measurementCount P)) (run P m s)).basis q = false) :
    run (SelectorHandoff.around G0 K0.core.outHigh cSumHost P B Q) m
      (pullState (Equiv.swap G0 K0.core.outHigh) s) =
      pullState (Equiv.swap G0 K0.core.outHigh) (run old m s) := by
  have high := cuts K0.core.outHigh (by simp)
  have sum := cuts cSumHost (by simp)
  have midd := SelectorHandoff.around_run G0 K0.core.outHigh cSumHost P B Q m s
    cache_labels.2.1 cache_labels.1 cache_labels.2.2.symm ⟨high.1, sum.1⟩ ⟨high.2, sum.2⟩
  rw [← split, same] at midd
  exact midd

theorem view_cut_only (P B : Program) (m : List Bool) (s : State)
    (full : let a := run P m s
      let b := run B (m.drop (measurementCount P)) a
      a.phase = s.phase ∧ b.phase = a.phase ∧
        ∀ q ∈ [cSumHost, K0.core.outHigh], a.basis q = false ∧ b.basis q = false) :
    ∀ q ∈ [cSumHost, K0.core.outHigh], (run P m s).basis q = false ∧
      (run B (m.drop (measurementCount P)) (run P m s)).basis q = false := full.2.2

theorem actual_cut (t : State) (m : List Bool) (pre : BranchPre t) :
    ∀ q ∈ [cSumHost, K0.core.outHigh], (run (gPrepO ++ cBeforeBody) m t).basis q = false ∧
      (run cPlacedFold (m.drop (measurementCount (gPrepO ++ cBeforeBody))) (run (gPrepO ++ cBeforeBody) m t)).basis q = false :=
  view_cut_only (gPrepO ++ cBeforeBody) cPlacedFold m t (brCo_fold_handoff t m pre)

theorem cache_lead_shape : cLead = gPrepO ++ cBeforeBody := rfl

theorem named_cut (t : State) (m : List Bool) (pre : BranchPre t) :
    ∀ q ∈ [cSumHost, K0.core.outHigh], (run cLead m t).basis q = false ∧
      (run cPlacedFold (m.drop (measurementCount cLead)) (run cLead m t)).basis q = false := by
  rw [cache_lead_shape]
  exact actual_cut t m pre

theorem cache_middle (t : State) (m : List Bool) (pre : BranchPre t) :
    run cAround22 m (pullState (Equiv.swap G0 K0.core.outHigh) t) =
      pullState (Equiv.swap G0 K0.core.outHigh) (run brCo m t) := by
  unfold cAround22
  exact around_middle cLead cPlacedFold cTail22 brCo brCoCache22 m t cache22_split
    (brCoCache22_run_eq t m pre) (named_cut t m pre)

theorem brCoSelector22_run (t : State) (m : List Bool) (pre : BranchPre t) :
    run brCoSelector22 m (pullState (Equiv.swap G0 cSumHost) t) =
      pullState (Equiv.swap G0 cSumHost) (run brCo m t) := by
  obtain ⟨inSum, inHigh, outSum, outHigh⟩ := cache_edges t m pre
  unfold brCoSelector22
  exact between_moves G0 cSumHost K0.core.outHigh cAround22 brCo t m cache_labels.1 cache_labels.2.1 cache_labels.2.2
    inSum inHigh outSum outHigh (cache_middle t m pre)

theorem phase_of_exchanged_result (f : Wire → Wire) (u v : State) (p : Bool)
    (eq : u = pullState f v) (before : v.phase = p) : u.phase = p :=
  (congrArg State.phase eq).trans before

theorem brCoSelector22_phase (t : State) (m : List Bool) (pre : BranchPre t) :
    (run brCoSelector22 m (pullState (Equiv.swap G0 cSumHost) t)).phase = t.phase := by
  exact phase_of_exchanged_result (Equiv.swap G0 cSumHost) _ (run brCo m t) t.phase
    (brCoSelector22_run t m pre) (brCo_frame t m pre).1

end ECDSAAdd.Entrant.SquareOdd


open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.SquareABSelector

open Arithmetic.CuccaroStreamedSquareWideLayout ControlledPointLayout
  StairSquareContract StairSquareAssembly PDSplitLeafSquare
open private swap_run_eq realAll_count list_nodup_of_count_le not_mem_allowedWires_4834 not_mem_allowedWires_4875
  cfgA_fast cfgB_fast cfgC_fast holesA_lit hs_lit hosts88_fast hostsBSup_fast hostsB95_fast keepKB_fast
  hsC_fast hostsCFix_fast hostsC105_fast keepKC_fast from ECDSAAdd.Submission.Entrant.OddField
open private bank_fast S_fast T_fast liveT_fast realAll_fast cleanScratch_fast R_fast R8_fast
  Q1_fast Q2_fast Q5_fast from ECDSAAdd.Submission.Entrant.OddField

def preparation (c : SplitCfg) (keepBits : Nat) (parkHosts : List Wire) : Program :=
  copyRegister (some G0) c.src c.bank ++ c.make ++
    eraseMask G0 (c.src.take keepBits) (c.bank.take keepBits) ++
    ParkCopy.dummies parkHosts ++ ParkCopy.move (c.bank.drop keepBits) parkHosts

def placedBody (body : Program) : Program :=
  renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 body)

def finish (c : SplitCfg) (keepBits : Nat) (parkHosts : List Wire) : Program :=
  CachedSquareCopy.copy G0 (LowZero18Square.cacheWire K0 c.dst)
    (c.src.take keepBits) (c.bank.take keepBits) ++
    ParkCopy.move parkHosts (c.bank.drop keepBits) ++ c.clear ++ eraseMask G0 c.src c.bank

def ParkFrames (c : SplitCfg) (keepBits : Nat) (parkHosts : List Wire)
    (body : Program) (s : State) (m : List Bool) : Prop :=
  let lead := preparation c keepBits parkHosts
  let before := run lead m s
  let after := run (placedBody body) (m.drop (measurementCount lead)) before
  (before.phase = s.phase ∧
    (∀ q, q ∉ c.dst → q ∉ c.liveT → q ∉ parkHosts → before.basis q = s.basis q) ∧
    (∀ i, i < parkHosts.length → before.basis (parkHosts.getD i 0) =
      (s.basis G0 && s.basis (c.src.getD (keepBits + i) 0)))) ∧
  (after.phase = before.phase ∧ ∀ q, q ∉ K0.core.out → after.basis q = before.basis q)

theorem split_stock (c : SplitCfg) (k : Nat) (sites : List Wire) (p : Program) :
    withSplitPark c k sites p = preparation c k sites ++ placedBody p ++ finish c k sites := by
  simp only [withSplitPark, preparation, placedBody, finish, List.append_assoc]

theorem stockParkFrames (c : SplitCfg) (v : CfgValid c) (keepBits : Nat) (parkHosts : List Wire)
    (body : Program) (V : Nat)
    (hkLen : keepBits + parkHosts.length = c.n)
    (hkPos : 0 < keepBits)
    (hsrcLen : c.src.length = c.n)
    (hParkNd : parkHosts.Nodup)
    (hParkIn : ∀ h ∈ parkHosts, h ∈ E0 ∨ h = ControlLoan1589BFFold.eU K0)
    (hParkDisBank : ∀ h ∈ parkHosts, h ∉ c.bank)
    (hParkDisSrc : ∀ h ∈ parkHosts, h ∉ c.src)
    (hParkDisDst : ∀ h ∈ parkHosts, h ∉ c.dst)
    (hParkDisOut : ∀ h ∈ parkHosts, h ∉ K0.core.out)
    (hParkDisG0 : G0 ∉ parkHosts)
    (hParkDisSw : ∀ h ∈ parkHosts, h ≠ 4834 ∧ h ≠ 5093 ∧ h ≠ 4875 ∧ h ≠ 5478)
    (hSrcDis : (G0 :: c.src ++ c.bank).Nodup)
    (hE0DisBank : ∀ q ∈ E0, q ∉ c.bank)
    (hWorkTSub : ∀ q ∈ c.workT, q ∈ K0.core.work ∨ q = D0)
    (hBodyDisE0 : ∀ q ∈ E0, q ∉ wires body)
    (hBodyDisWorkT : ∀ q ∈ c.workT, q ∉ wires body)
    (hBodyDisEU : ControlLoan1589BFFold.eU K0 ∈ parkHosts → ControlLoan1589BFFold.eU K0 ∉ wires body)
    (hLiveSub : ∀ q ∈ c.liveT, q ∈ E0 ∨ q ∈ c.workT)
    (hLiveDisBank : ∀ q ∈ c.liveT, q ∉ c.bank)
    (hLiveDisSrc : ∀ q ∈ c.liveT, q ∉ c.src)
    (hLiveDisOut : ∀ q ∈ c.liveT, q ∉ K0.core.out)
    (hScSub : ∀ q ∈ c.cleanScratch, q ∈ K0.foldPad ∨ q ∈ K0.core.work)
    (hScDisBank : ∀ q ∈ c.cleanScratch, q ∉ c.bank)
    (hScDisSrc : ∀ q ∈ c.cleanScratch, q ∉ c.src)
    (hScDisOut : ∀ q ∈ c.cleanScratch, q ∉ K0.core.out)
    (hScDisPark : ∀ q ∈ c.cleanScratch, q ∉ parkHosts)
    (hDstDisBank : ∀ q ∈ c.dst, q ∉ c.bank)
    (hDstDisSrc : ∀ q ∈ c.dst, q ∉ c.src)
    (hDstDisOut : ∀ q ∈ c.dst, q ∉ K0.core.out)
    (hBankDisOut : ∀ q ∈ c.bank, q ∉ K0.core.out)
    (hSrcDisOut : ∀ q ∈ c.src, q ∉ K0.core.out)
    (hG0Out : G0 ∉ c.bank ∧ G0 ∉ c.dst ∧ G0 ∉ c.liveT ∧ G0 ∉ c.cleanScratch ∧ G0 ∉ K0.core.out)
    (hCacheEq : LowZero18Square.cacheWire K0 c.dst = c.dst.headD 0)
    (hParkZeroAfterMake : ∀ s0 : State, ∀ m0 : List Bool,
      regValue c.dst s0.basis = 0 → regValue c.liveT s0.basis = 0 →
      regValue c.cleanScratch s0.basis = 0 → s0.basis K0.core.cin = false →
      (ControlLoan1589BFFold.eU K0 ∈ parkHosts → s0.basis (ControlLoan1589BFFold.eU K0) = false) →
      (∀ q ∈ E0, s0.basis q = false) →
      (∀ h ∈ parkHosts, (run c.make m0 s0).basis h = false) ∧
      (run c.make m0 s0).basis 5093 = false ∧ (run c.make m0 s0).basis 5478 = false)
    (s : State) (records : List Bool) (hc : K0.PairClean s.basis)
    (hd0 : regValue c.dst s.basis = 0) (he0 : regValue E0 s.basis = 0)
    (hd0_bit : s.basis D0 = false)
    (heu0 : ControlLoan1589BFFold.eU K0 ∈ parkHosts → s.basis (ControlLoan1589BFFold.eU K0) = false)
    (callback : ∀ t : State, ∀ m : List Bool,
      regValue c.dst t.basis = (if s.basis G0 then regValue c.src s.basis else 0) ^ 2 →
      (∀ q, q ∉ c.dst → t.basis q = s.basis q) →
      (run body m t).phase = t.phase ∧ regValue K0.core.out (run body m t).basis = V ∧
      ∀ q, q ∉ K0.core.out → (run body m t).basis q = t.basis q) :
    ParkFrames c keepBits parkHosts body s records := by
  unfold ParkFrames
  intro lead before after
  have hbankLen : c.bank.length = c.n := v.bankLen
  have hsrc_bank : c.src.length = c.bank.length := by omega
  have hkeepLe : keepBits ≤ c.n := by omega
  have hE0_all : ∀ q ∈ E0, s.basis q = false := (regValue_zero _ _).mp he0
  have hWork_all : ∀ q ∈ K0.core.work, s.basis q = false := (regValue_zero _ _).mp hc.work
  have hPad_all : ∀ q ∈ K0.foldPad, s.basis q = false := (regValue_zero _ _).mp hc.pad
  have hSc0_s : regValue c.cleanScratch s.basis = 0 :=
    (regValue_zero _ _).mpr (fun q hq => (hScSub q hq).elim (hPad_all q) (hWork_all q))
  have hLive0_s : regValue c.liveT s.basis = 0 :=
    (regValue_zero _ _).mpr (fun q hq => (hLiveSub q hq).elim (hE0_all q) (fun hw => (hWorkTSub q hw).elim (hWork_all q) (fun h => h ▸ hd0_bit)))
  have hSwMem : (4834 : Wire) ∈ K0.foldPad ∧ (4875 : Wire) ∈ K0.foldPad ∧
      (4834 : Wire) ∉ K0.core.out ∧ (5093 : Wire) ∉ K0.core.out ∧
      (4875 : Wire) ∉ K0.core.out ∧ (5478 : Wire) ∉ K0.core.out ∧
      (4834 : Wire) ∉ allowedWires ∧ (4875 : Wire) ∉ allowedWires :=
    have h6 : (4834 : Wire) ∈ K0.foldPad ∧ (4875 : Wire) ∈ K0.foldPad ∧
        (4834 : Wire) ∉ K0.core.out ∧ (5093 : Wire) ∉ K0.core.out ∧
        (4875 : Wire) ∉ K0.core.out ∧ (5478 : Wire) ∉ K0.core.out := by rw [K0_eq]; decide +kernel
    ⟨h6.1, h6.2.1, h6.2.2.1, h6.2.2.2.1, h6.2.2.2.2.1, h6.2.2.2.2.2, not_mem_allowedWires_4834, not_mem_allowedWires_4875⟩
  have h4834_0 : s.basis 4834 = false := hPad_all 4834 hSwMem.1
  have h4875_0 : s.basis 4875 = false := hPad_all 4875 hSwMem.2.1
  have h4834_notReal : (4834 : Wire) ∉ c.realAll := fun h => hSwMem.2.2.2.2.2.2.1 (v.realAllowed _ h)
  have h4875_notReal : (4875 : Wire) ∉ c.realAll := fun h => hSwMem.2.2.2.2.2.2.2 (v.realAllowed _ h)
  have h5093_notBank : (5093 : Wire) ∉ c.bank := hE0DisBank 5093 (by rw [E0_eq]; decide +kernel)
  have h5478_notBank : (5478 : Wire) ∉ c.bank := hE0DisBank 5478 (by rw [E0_eq]; decide +kernel)
  have hCin_notBank : K0.core.cin ∉ c.bank :=
    kdis v.realNd (r := [K0.core.cin]) (fun q => by clear * - c q; rw [realAll_count]; simp only [List.count_cons, List.count_nil]; omega) _ (by simp)
  have hCin_notDst : K0.core.cin ∉ c.dst :=
    kdis v.realNd (r := [K0.core.cin]) (fun q => by clear * - c q; rw [realAll_count]; simp only [List.count_cons, List.count_nil]; omega) _ (by simp)
  have hCin_notLive : K0.core.cin ∉ c.liveT :=
    kdis v.realNd (r := [K0.core.cin]) (fun q => by clear * - c q; rw [realAll_count]; simp only [SplitCfg.liveT, List.count_append, List.count_cons, List.count_nil]; omega) _ (by simp)
  have hCin_notPark : K0.core.cin ∉ parkHosts := fun hp =>
    (by simp only [cfgA_fast, cfgB_fast, cfgC_fast, bank_fast, S_fast, T_fast, liveT_fast, realAll_fast, cleanScratch_fast, R_fast, R8_fast, Q1_fast, Q2_fast, Q5_fast, workTA_lit, workTB_lit, workTC_lit, efSwapB_lit, K0_eq, E0_eq, G0_eq, D0_eq, allowedWires_eq, holesA_lit, hs_lit, hosts88_fast, hostsBSup_fast, hostsB95_fast, keepKB_fast, hsC_fast, hostsCFix_fast, hostsC105_fast, keepKC_fast]; decide +kernel : K0.core.cin ∉ E0 ∧ K0.core.cin ≠ ControlLoan1589BFFold.eU K0) |>
      fun h => (hParkIn _ hp).elim h.1 h.2
  have hCin_notOut : K0.core.cin ∉ K0.core.out := by simp only [cfgA_fast, cfgB_fast, cfgC_fast, bank_fast, S_fast, T_fast, liveT_fast, realAll_fast, cleanScratch_fast, R_fast, R8_fast, Q1_fast, Q2_fast, Q5_fast, workTA_lit, workTB_lit, workTC_lit, efSwapB_lit, K0_eq, E0_eq, G0_eq, D0_eq, allowedWires_eq, holesA_lit, hs_lit, hosts88_fast, hostsBSup_fast, hostsB95_fast, keepKB_fast, hsC_fast, hostsCFix_fast, hostsC105_fast, keepKC_fast]; decide +kernel
  have hParkDisReal : ∀ h ∈ parkHosts, h ∉ c.dst ∧ h ∉ c.bank := fun h hh => ⟨hParkDisDst h hh, hParkDisBank h hh⟩
  let P := if s.basis G0 then regValue c.src s.basis else 0
  let pA := copyRegister (some G0) c.src c.bank
  let pM := c.make
  let pE1 := eraseMask G0 (c.src.take keepBits) (c.bank.take keepBits)
  let pD := ParkCopy.dummies parkHosts
  let pMI := ParkCopy.move (c.bank.drop keepBits) parkHosts
  let pB := renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 body)
  let r5 := records.take (measurementCount lead)
  let mB := records.drop (measurementCount lead)
  let r4 := r5.take (measurementCount (pA ++ pM ++ pE1 ++ pD))
  let mMI := r5.drop (measurementCount (pA ++ pM ++ pE1 ++ pD))
  let r3 := r4.take (measurementCount (pA ++ pM ++ pE1))
  let mD := r4.drop (measurementCount (pA ++ pM ++ pE1))
  let r2 := r3.take (measurementCount (pA ++ pM))
  let mE1 := r3.drop (measurementCount (pA ++ pM))
  let mA := r2.take (measurementCount pA)
  let mM := r2.drop (measurementCount pA)
  have scheduled : run lead records s =
      run pMI mMI (run pD mD (run pE1 mE1 (run pM mM (run pA mA s)))) := by
    rw [← run_take lead records s]
    change run (pA ++ pM ++ pE1 ++ pD ++ pMI) r5 s = _
    rw [run_append (pA ++ pM ++ pE1 ++ pD) pMI r5 s,
      run_append (pA ++ pM ++ pE1) pD r4 s,
      run_append (pA ++ pM) pE1 r3 s, run_append pA pM r2 s]
  change ((run lead records s).phase = s.phase ∧
    (∀ q, q ∉ c.dst → q ∉ c.liveT → q ∉ parkHosts → (run lead records s).basis q = s.basis q) ∧
    (∀ i, i < parkHosts.length → (run lead records s).basis (parkHosts.getD i 0) =
      (s.basis G0 && s.basis (c.src.getD (keepBits + i) 0)))) ∧
    ((run pB mB (run lead records s)).phase = (run lead records s).phase ∧
      ∀ q, q ∉ K0.core.out → (run pB mB (run lead records s)).basis q = (run lead records s).basis q)
  rw [scheduled]
  -- 1. pA: copy controlled src into bank
  have hndSB : (c.src ++ c.bank).Nodup := (List.nodup_cons.mp hSrcDis).2
  have hG0B : ∀ x ∈ some G0, x ∉ c.bank := fun x hx => by
    cases Option.some.inj hx; exact hG0Out.1
  have hBank0_s : regValue c.bank s.basis = 0 :=
    (regValue_zero _ _).mpr (fun q hq => hWork_all q (List.mem_of_mem_take (List.mem_of_mem_take hq)))
  have stA := copyRegister_correct (some G0) c.src c.bank hsrc_bank hndSB hG0B s mA
  generalize hsA : run pA mA s = sA at stA ⊢
  have sA_bank : regValue c.bank sA.basis = P := by
    have h := stA.2.2
    rw [hBank0_s, Nat.zero_xor] at h
    simpa [P] using h
  have sA_out (q : Wire) (hb : q ∉ c.bank) : sA.basis q = s.basis q := stA.2.1 q hb
  have hTakeA : regValue (c.bank.take keepBits) sA.basis =
      if s.basis G0 = true then regValue (c.src.take keepBits) s.basis else 0 := by
    have eA := regValue_append (c.bank.take keepBits) (c.bank.drop keepBits) sA.basis
    rw [List.take_append_drop, sA_bank] at eA
    have eS := regValue_append (c.src.take keepBits) (c.src.drop keepBits) s.basis
    rw [List.take_append_drop] at eS
    have hlenT : (c.bank.take keepBits).length = keepBits := by simp [hbankLen, hkeepLe]
    have hlenS : (c.src.take keepBits).length = keepBits := by simp [hsrcLen, hkeepLe]
    have hltA : regValue (c.bank.take keepBits) sA.basis < 2 ^ keepBits := by
      simpa [hlenT] using regValue_lt (c.bank.take keepBits) sA.basis
    have hltS : regValue (c.src.take keepBits) s.basis < 2 ^ keepBits := by
      simpa [hlenS] using regValue_lt (c.src.take keepBits) s.basis
    cases hg : s.basis G0
    · simp only [P, hg, Bool.false_eq_true, if_false] at eA ⊢
      omega
    · simp only [P, hg, if_true] at eA ⊢
      rw [hlenT] at eA; rw [hlenS] at eS
      have m1 : regValue (c.bank.take keepBits) sA.basis = regValue c.src s.basis % 2 ^ keepBits := by
        rw [eA, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltA]
      have m2 : regValue (c.src.take keepBits) s.basis = regValue c.src s.basis % 2 ^ keepBits := by
        rw [eS, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hltS]
      exact m1.trans m2.symm
  -- 2. pM: c.make computes dst = P^2 and liveT
  have sA_dst0 : regValue c.dst sA.basis = 0 := (regValue_congr _ _ s.basis (fun q hq => sA_out q (hDstDisBank q hq))).trans hd0
  have sA_live0 : regValue c.liveT sA.basis = 0 := (regValue_congr _ _ s.basis (fun q hq => sA_out q (hLiveDisBank q hq))).trans hLive0_s
  have sA_sc0 : regValue c.cleanScratch sA.basis = 0 := (regValue_congr _ _ s.basis (fun q hq => sA_out q (hScDisBank q hq))).trans hSc0_s
  have sA_cin0 : sA.basis K0.core.cin = false := (sA_out _ hCin_notBank).trans hc.cin
  have stM := cfg_make_correct c v sA mM sA_dst0 sA_live0 sA_sc0 sA_cin0
  have hZeros := hParkZeroAfterMake sA mM sA_dst0 sA_live0 sA_sc0 sA_cin0
    (fun hm => (sA_out _ (hParkDisBank _ hm)).trans (heu0 hm))
    (fun q hq => (sA_out q (hE0DisBank q hq)).trans (hE0_all q hq))
  generalize hsM : run pM mM sA = sM at stM hZeros ⊢
  have sM_dst : regValue c.dst sM.basis = P ^ 2 := by rw [stM.2.1, sA_bank]
  have sM_out (q : Wire) (hd : q ∉ c.dst) (hl : q ∉ c.liveT) : sM.basis q = sA.basis q := stM.2.2.2.2.2.2 q hd hl
  have hSrcDisBank : ∀ q ∈ c.src, q ∉ c.bank := fun q hq hb => (List.nodup_append.mp hndSB).2.2 q hq q hb rfl
  -- 3. pE1: erase bank.take keepBits
  have hndMask : (G0 :: c.src.take keepBits ++ c.bank.take keepBits).Nodup :=
    list_nodup_of_count_le hSrcDis (fun q => by
      have a := (List.take_sublist keepBits c.src).count_le q
      have b := (List.take_sublist keepBits c.bank).count_le q
      simp only [List.count_cons, List.count_append]; omega)
  have stE1 := eraseMask_correct G0 (c.src.take keepBits) (c.bank.take keepBits)
    (by simp [hsrcLen, hbankLen]) hndMask sM mE1 (by
      have e1 : regValue (c.bank.take keepBits) sM.basis = regValue (c.bank.take keepBits) sA.basis :=
        regValue_congr _ _ _ (fun q hq => sM_out q (fun h => hDstDisBank _ h (List.mem_of_mem_take hq))
          (fun h => hLiveDisBank _ h (List.mem_of_mem_take hq)))
      have e2 : sM.basis G0 = s.basis G0 := (sM_out _ hG0Out.2.1 hG0Out.2.2.1).trans (sA_out _ hG0Out.1)
      have e3 : regValue (c.src.take keepBits) sM.basis = regValue (c.src.take keepBits) s.basis :=
        regValue_congr _ _ _ (fun q hq => (sM_out q (fun h => hDstDisSrc _ h (List.mem_of_mem_take hq))
          (fun h => hLiveDisSrc _ h (List.mem_of_mem_take hq))).trans (sA_out q (hSrcDisBank _ (List.mem_of_mem_take hq))))
      rw [e1, e2, e3]; exact hTakeA)
  generalize hsE1 : run pE1 mE1 sM = sE1 at stE1 ⊢
  have sE1_park0 : ∀ h ∈ parkHosts, sE1.basis h = false := fun h hh =>
    (stE1.2.1 h (fun hb => hParkDisBank h hh (List.mem_of_mem_take hb))).trans (hZeros.1 h hh)
  -- 4. pD: dummies on zero parkHosts (no-op on state!)
  have stD : run pD mD sE1 = sE1 := ParkCopy.dummies_run parkHosts sE1 mD sE1_park0
  rw [stD]
  -- 5. pMI: move bank.drop keepBits into parkHosts
  have hDropLen : (c.bank.drop keepBits).length = parkHosts.length := by simp [hbankLen]; omega
  have hBankNd : c.bank.Nodup := (List.nodup_append.mp hndSB).2.1
  have hndMP : (c.bank.drop keepBits ++ parkHosts).Nodup :=
    List.nodup_append.mpr ⟨hBankNd.sublist (List.drop_sublist _ _), hParkNd,
      fun q hq r hr heq => hParkDisBank r hr (heq ▸ List.mem_of_mem_drop hq)⟩
  have stMI := ParkCopy.move_correct (c.bank.drop keepBits) parkHosts hDropLen hndMP sE1 mMI
    ((regValue_zero _ _).mpr sE1_park0)
  generalize hsMI : run pMI mMI sE1 = sMI at stMI ⊢
  have dropNotTake : ∀ q ∈ c.bank.drop keepBits, q ∉ c.bank.take keepBits := by
    intro q hd ht
    have nd := hBankNd
    rw [← List.take_append_drop keepBits c.bank] at nd
    exact (List.nodup_append.mp nd).2.2 q ht q hd rfl
  have parkReg : regValue parkHosts sMI.basis = regValue (c.bank.drop keepBits) sA.basis := by
    rw [stMI.2.2.1]
    exact regValue_congr _ _ _ (fun q hq => (stE1.2.1 q (dropNotTake q hq)).trans
      (sM_out q (fun h => hDstDisBank _ h (List.mem_of_mem_drop hq))
        (fun h => hLiveDisBank _ h (List.mem_of_mem_drop hq))))
  have parked : ∀ i, i < parkHosts.length →
      sMI.basis (parkHosts.getD i 0) = (s.basis G0 && s.basis (c.src.getD (keepBits + i) 0)) := by
    intro i hi
    have hd : i < (c.bank.drop keepBits).length := by rwa [hDropLen]
    have hb : keepBits + i < c.bank.length := by rw [List.length_drop] at hd; omega
    have hs : keepBits + i < c.src.length := by omega
    have bit := RawClearCarryProbe.register_bit parkHosts i sMI.basis hi
    have dropBit := RawClearCarryProbe.register_bit (c.bank.drop keepBits) i sA.basis hd
    have bankBit := RawClearCarryProbe.register_bit c.bank (keepBits + i) sA.basis hb
    have sourceBit := RawClearCarryProbe.register_bit c.src (keepBits + i) s.basis hs
    have dropAt : (c.bank.drop keepBits).getD i 0 = c.bank.getD (keepBits + i) 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
    rw [parkReg, ← dropBit, dropAt, bankBit, sA_bank] at bit
    cases hg : s.basis G0
    · simpa [P, hg] using bit
    · simp only [Bool.true_and, sourceBit]
      simpa only [P, hg, if_true] using bit
  -- Helper: track sMI vs s outside dst ∪ liveT ∪ parkHosts
  have hBankZero_MI : regValue c.bank sMI.basis = 0 := by
    rw [← List.take_append_drop keepBits c.bank, regValue_append]
    have h1 : regValue (c.bank.take keepBits) sMI.basis = 0 := by
      rw [regValue_congr _ _ sE1.basis (fun q hq => by
        have hnD : q ∉ c.bank.drop keepBits := by
          have := hBankNd; rw [← List.take_append_drop keepBits c.bank] at this
          exact fun hd => (List.nodup_append.mp this).2.2 q hq q hd rfl
        exact stMI.2.1 q hnD (fun hp => hParkDisBank q hp (List.mem_of_mem_take hq)))]
      exact stE1.2.2
    rw [h1, stMI.2.2.2]; simp
  have sMI_eq_s (q : Wire) (hd : q ∉ c.dst) (hl : q ∉ c.liveT) (hp : q ∉ parkHosts) :
      sMI.basis q = s.basis q := by
    by_cases hb : q ∈ c.bank
    · exact ((regValue_zero _ _).mp hBankZero_MI q hb).trans ((regValue_zero _ _).mp hBank0_s q hb).symm
    · have h1 := stMI.2.1 q (fun h => hb (List.mem_of_mem_drop h)) hp
      have h2 := stE1.2.1 q (fun h => hb (List.mem_of_mem_take h))
      exact h1.trans (h2.trans ((sM_out q hd hl).trans (sA_out q hb)))
  have sMI_eq_sM_dst (q : Wire) (hd : q ∈ c.dst) : sMI.basis q = sM.basis q := by
    have hnb : q ∉ c.bank := fun hb => hDstDisBank q hd hb
    have hnp : q ∉ parkHosts := fun hp => hParkDisDst q hp hd
    exact (stMI.2.1 q (fun h => hnb (List.mem_of_mem_drop h)) hnp).trans
      (stE1.2.1 q (fun h => hnb (List.mem_of_mem_take h)))
  -- 6. pB: renameProgram foldPerm (bodySwap body) = body on sMI
  have sMI_4834 : sMI.basis 4834 = false :=
    (sMI_eq_s 4834 (fun h => h4834_notReal (by simp [SplitCfg.realAll, h]))
      (fun h => h4834_notReal (by clear * - h; simp only [SplitCfg.realAll, SplitCfg.liveT, List.mem_cons, List.mem_append] at h ⊢; tauto))
      (fun h => (hParkDisSw _ h).1 rfl)).trans h4834_0
  have sMI_4875 : sMI.basis 4875 = false :=
    (sMI_eq_s 4875 (fun h => h4875_notReal (by simp [SplitCfg.realAll, h]))
      (fun h => h4875_notReal (by clear * - h; simp only [SplitCfg.realAll, SplitCfg.liveT, List.mem_cons, List.mem_append] at h ⊢; tauto))
      (fun h => (hParkDisSw _ h).2.2.1 rfl)).trans h4875_0
  have sMI_5093 : sMI.basis 5093 = false :=
    ((stMI.2.1 5093 (fun h => h5093_notBank (List.mem_of_mem_drop h)) (fun h => (hParkDisSw _ h).2.1 rfl)).trans
      (stE1.2.1 5093 (fun h => h5093_notBank (List.mem_of_mem_take h)))).trans hZeros.2.1
  have sMI_5478 : sMI.basis 5478 = false :=
    ((stMI.2.1 5478 (fun h => h5478_notBank (List.mem_of_mem_drop h)) (fun h => (hParkDisSw _ h).2.2.2 rfl)).trans
      (stE1.2.1 5478 (fun h => h5478_notBank (List.mem_of_mem_take h)))).trans hZeros.2.2
  -- Build clean reference state t for callback
  let t : State := { phase := sMI.phase, basis := fun q => if q ∈ c.dst then sM.basis q else s.basis q }
  have t_dst : regValue c.dst t.basis = P ^ 2 := by
    rw [regValue_congr c.dst t.basis sM.basis (fun q hq => by simp [t, hq]), sM_dst]
  have cb := callback t mB t_dst (fun q hq => by simp [t, hq])
  have body_dis_live : ∀ q ∈ wires body, q ∉ c.liveT := fun q hq hl =>
    (hLiveSub q hl).elim (fun h => hBodyDisE0 q h hq) (fun h => hBodyDisWorkT q h hq)
  have body_dis_park : ∀ q ∈ wires body, q ∉ parkHosts := fun q hq hp =>
    (hParkIn q hp).elim (fun h => hBodyDisE0 q h hq) (fun h => hBodyDisEU (h ▸ hp) (h ▸ hq))
  have locB := ECDSAAdd.run_measured_locality body (wires body) (Finset.Subset.refl _) sMI t mB rfl
    (fun q hq => by
      by_cases hd : q ∈ c.dst
      · simp [t, hd]; exact sMI_eq_sM_dst q hd
      · simp [t, hd]; exact sMI_eq_s q hd (body_dis_live q hq) (body_dis_park q hq))
  have runBody_phase : (run body mB sMI).phase = sMI.phase := locB.1.trans cb.1
  have runBody_keep (q : Wire) (ho : q ∉ K0.core.out) : (run body mB sMI).basis q = sMI.basis q := by
    by_cases hw : q ∈ wires body
    · rw [locB.2 q hw, cb.2.2 q ho]
      by_cases hd : q ∈ c.dst
      · simp [t, hd]; exact (sMI_eq_sM_dst q hd).symm
      · simp [t, hd]; exact (sMI_eq_s q hd (body_dis_live q hw) (body_dis_park q hw)).symm
    · exact run_preserves_outside body mB sMI q hw
  have hFoldPerm : LowZero18Square.foldPerm K0 E0 = Equiv.swap 4834 5093 := by
    ext x; rw [StairSquareSites.LT48K.foldPerm_eq, Equiv.swap_apply_def]; rfl
  have hSqSwap : R2SqEp760.sqSwap K0 E0 = Equiv.swap 4875 5478 := by
    ext x; rw [StairSquareSites.LT48K.sqSwap_eq, Equiv.swap_apply_def]; rfl
  have eqSq : run (R2SqEp760.bodySwap K0 E0 body) mB sMI = run body mB sMI := by
    rw [R2SqEp760.bodySwap, hSqSwap]
    exact swap_run_eq 4875 5478 body sMI mB (sMI_4875.trans sMI_5478.symm)
      ((runBody_keep 4875 hSwMem.2.2.2.2.1).trans (sMI_4875.trans (sMI_5478.symm.trans (runBody_keep 5478 hSwMem.2.2.2.2.2.1).symm)))
  have eqPB : run pB mB sMI = run body mB sMI := by
    change run (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 body)) mB sMI = _
    rw [hFoldPerm]
    refine (swap_run_eq 4834 5093 (R2SqEp760.bodySwap K0 E0 body) sMI mB
      (sMI_4834.trans sMI_5093.symm) ?_).trans eqSq
    rw [eqSq, runBody_keep 4834 hSwMem.2.2.1, runBody_keep 5093 hSwMem.2.2.2.1, sMI_4834, sMI_5093]
  generalize hsB : run pB mB sMI = sB at eqPB ⊢
  have sB_phase : sB.phase = sMI.phase := by rw [eqPB]; exact runBody_phase
  have sB_keep (q : Wire) (ho : q ∉ K0.core.out) : sB.basis q = sMI.basis q := by rw [eqPB]; exact runBody_keep q ho
  refine ⟨⟨?_, sMI_eq_s, parked⟩, sB_phase, sB_keep⟩
  exact stMI.1.trans (stE1.1.trans (stM.1.trans stA.1))

open private cfgB_geom e0_dis_bodyB parkHostsB7 parkHostsB7_length parkHostsB7_sub
  cfg128_zeros e0_dis_bodyA parkHostsA8 parkHostsA8_length parkHostsA8_sub
  eU_zero_of_prod0 prod_eq_of_take256 from ECDSAAdd.Submission.Entrant.OddField

def bParkHosts : List Wire := parkHostsB7

theorem b_frames (t : State) (m : List Bool) (pre : BranchPre t) :
    ParkFrames cfgB 121 bParkHosts bodyB t m := by
  have g := cfgB_geom
  have h128 : regValue K0.core.high t.basis < 2 ^ 128 := by
    simpa [K0.core.high_length hwK.core] using regValue_lt K0.core.high t.basis
  let M := if t.basis G0 then regValue K0.core.high t.basis else 0
  let O := regValue K0.core.out t.basis
  let V := ControlLoan1589BFFold.resBF (M ^ 2) O (t.basis G0)
  have hMlt : M < 2 ^ 128 := by dsimp only [M]; split_ifs <;> omega
  have hNew := stockParkFrames cfgB cfgB_valid 121 parkHostsB7 bodyB V
    (by simp [parkHostsB7_length, cfgB]) (by decide) g.2.1 (g.2.2.1.sublist parkHostsB7_sub)
    (fun h hh => g.2.2.2.1 h (parkHostsB7_sub.subset hh))
    (fun h hh => (g.2.2.2.2.1 h (parkHostsB7_sub.subset hh)).1) (fun h hh => (g.2.2.2.2.1 h (parkHostsB7_sub.subset hh)).2.1)
    (fun h hh => (g.2.2.2.2.1 h (parkHostsB7_sub.subset hh)).2.2.1) (fun h hh => (g.2.2.2.2.1 h (parkHostsB7_sub.subset hh)).2.2.2.1)
    (fun hh => g.2.2.2.2.2.1 (parkHostsB7_sub.subset hh)) (fun h hh => (g.2.2.2.2.1 h (parkHostsB7_sub.subset hh)).2.2.2.2) g.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.1
    g.2.2.2.2.2.2.2.2.1 e0_dis_bodyB bodyB_avoids_workTB
    (fun hm => absurd (parkHostsB7_sub.subset hm) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.2.1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2.1)
    (fun q hq hp => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2.2 (parkHostsB7_sub.subset hp))
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2) g.2.2.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (fun s0 m0 hd0 hT0 hSc0 hi0 heu0 he0 =>
      cfg128_zeros cfgB cfgB_valid rfl g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (by simp [SplitCfg.T, cfgB, List.take_take]) rfl rfl _ (fun _ hh => Or.inl hh)
        ⟨g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1⟩
        ⟨g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1⟩
        ⟨g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1⟩
        s0 m0 hd0 hT0 hSc0 hi0 heu0 he0)
    t m pre.clean
    ((regValue_zero _ _).mpr (fun q hq => (regValue_zero _ _).mp pre.prod0 q (List.mem_of_mem_take hq)))
    pre.ext0 pre.d0 (fun hm => absurd (parkHostsB7_sub.subset hm) g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2)
    (fun t' m' hdst hkeep => by
      have h256_dis : ∀ q ∈ K0.foldPad ++ K0.core.work ++ [K0.core.productHigh, K0.core.outHigh, K0.core.workHigh,
          K0.core.cin, K0.core.normFlag, K0.core.modFlag, K0.core.product.getD 256 0, K0.core.product.getD 257 0,
          K0.core.sumCarry, G0], q ∉ cfgB.dst :=
        StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [cfgB_fast, K0_eq, G0_eq]; decide +kernel)
      have h256_in : K0.core.product.getD 256 0 ∈ K0.core.product ∧ K0.core.product.getD 257 0 ∈ K0.core.product :=
        ⟨DiagSq.getD_in _ 256 (by rw [hwK.core.product]; decide), DiagSq.getD_in _ 257 (by rw [hwK.core.product]; decide)⟩
      have hprod : regValue K0.core.product t'.basis = M ^ 2 := by
        rw [prod_eq_of_take256 t'.basis
          ((hkeep _ (h256_dis _ (by simp))).trans ((regValue_zero _ _).mp pre.prod0 _ h256_in.1))
          ((hkeep _ (h256_dis _ (by simp))).trans ((regValue_zero _ _).mp pre.prod0 _ h256_in.2))]
        exact hdst
      have hpc : K0.PairClean t'.basis := ⟨
        (regValue_congr _ _ _ (fun q hq => hkeep q (h256_dis q (by simp [hq])))).trans pre.clean.pad,
        (regValue_congr _ _ _ (fun q hq => hkeep q (h256_dis q (by simp [hq])))).trans pre.clean.work,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.productHigh,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.outHigh,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.workHigh,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.cin,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.normFlag,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.modFlag⟩
      have hG : t'.basis G0 = t.basis G0 := hkeep G0 (h256_dis _ (by simp))
      have hout : regValue K0.core.out t'.basis = O :=
        regValue_congr _ _ _ (fun q hq => hkeep q (fun hd => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hd).2.2 hq))
      have hhi : regValue K0.core.high t'.basis = regValue K0.core.high t.basis :=
        regValue_congr _ _ _ (fun q hq => hkeep q (fun hd => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hd).2.1 hq))
      have hg0 : t'.basis G0 = false → M = 0 := fun hg => by rw [hG] at hg; simp [M, hg]
      have hfr := bodyB_ok.frame t'.basis M hMlt hprod hpc ((hkeep _ (h256_dis _ (by simp))).trans pre.sum0) O pre.outLt
        hg0 (by rw [hG, hhi]) t' m' ⟨hout, fun _ _ => rfl⟩
      rw [ControlLoan1589BFFold.bO4_eq M O (t'.basis G0) hMlt hg0 pre.outLt, hG] at hfr
      exact ⟨hfr.1, hfr.2.1, hfr.2.2⟩)
  exact hNew

open SquareOdd

theorem aProof_frames (t : State) (m : List Bool) (pre : BranchPre t) :
    ParkFrames cfgAt 120 parkA8 bodyA t m := by
  have g := cfgAt_geom
  have h128 : regValue srcT t.basis < 2 ^ 128 := by
    have := regValue_lt srcT t.basis
    rwa [srcT_len] at this
  let M := if t.basis G0 then regValue srcT t.basis else 0
  let O := regValue K0.core.out t.basis
  let V := A161Low4Offsets.resAFlow (M ^ 2) O (t.basis G0)
  have hMlt : M < 2 ^ 128 := by dsimp only [M]; split_ifs <;> omega
  have hNew := stockParkFrames cfgAt cfgAt_valid 120 parkHostsA8 bodyA V
    (by rw [parkHostsA8_length]; rfl) (by decide) g.2.1 (g.2.2.1.sublist parkHostsA8_sub)
    (fun h hh => g.2.2.2.1 h (parkHostsA8_sub.subset hh))
    (fun h hh => (g.2.2.2.2.1 h (parkHostsA8_sub.subset hh)).1) (fun h hh => (g.2.2.2.2.1 h (parkHostsA8_sub.subset hh)).2.1)
    (fun h hh => (g.2.2.2.2.1 h (parkHostsA8_sub.subset hh)).2.2.1) (fun h hh => (g.2.2.2.2.1 h (parkHostsA8_sub.subset hh)).2.2.2.1)
    (fun hh => g.2.2.2.2.2.1 (parkHostsA8_sub.subset hh)) (fun h hh => (g.2.2.2.2.1 h (parkHostsA8_sub.subset hh)).2.2.2.2) g.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.1
    (fun q hq => Or.inl (g.2.2.2.2.2.2.2.2.1 q hq)) e0_dis_bodyA bodyA_avoids_workTA (fun _ => bodyA_ok.eUfree)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.2.1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2.1)
    (fun q hq hp => (g.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2.2.2 (parkHostsA8_sub.subset hp))
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).1) (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).2.1)
    (fun q hq => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hq).2.2) g.2.2.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (fun s0 m0 hd0 hT0 hSc0 hi0 heu0 he0 =>
      cfg128_zeros cfgAt cfgAt_valid rfl g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (by simp [SplitCfg.T, cfgAt, cfgA, List.take_take]) rfl rfl _
        (fun h hh => by simp only [parkHostsA8, List.mem_append, List.mem_singleton] at hh; exact hh)
        ⟨g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1⟩
        ⟨g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1⟩
        ⟨g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2⟩
        s0 m0 hd0 hT0 hSc0 hi0 heu0 he0)
    t m pre.clean
    ((regValue_zero _ _).mpr (fun q hq => (regValue_zero _ _).mp pre.prod0 q (List.mem_of_mem_take hq)))
    pre.ext0 pre.d0 (fun _ => eU_zero_of_prod0 t.basis pre.prod0)
    (fun t' m' hdst hkeep => by
      have h256_dis : ∀ q ∈ K0.foldPad ++ K0.core.work ++ [K0.core.productHigh, K0.core.outHigh, K0.core.workHigh,
          K0.core.cin, K0.core.normFlag, K0.core.modFlag, K0.core.product.getD 256 0, K0.core.product.getD 257 0,
          K0.core.sumCarry, D0, G0], q ∉ cfgA.dst :=
        StairSquareBChecks.LT48B.disj_of_maskL _ _ (by rw [cfgA_fast, K0_eq, D0_eq, G0_eq]; decide +kernel)
      have h256_in : K0.core.product.getD 256 0 ∈ K0.core.product ∧ K0.core.product.getD 257 0 ∈ K0.core.product :=
        ⟨DiagSq.getD_in _ 256 (by rw [hwK.core.product]; decide), DiagSq.getD_in _ 257 (by rw [hwK.core.product]; decide)⟩
      have hprod : regValue K0.core.product t'.basis = M ^ 2 := by
        rw [prod_eq_of_take256 t'.basis
          ((hkeep _ (h256_dis _ (by simp))).trans ((regValue_zero _ _).mp pre.prod0 _ h256_in.1))
          ((hkeep _ (h256_dis _ (by simp))).trans ((regValue_zero _ _).mp pre.prod0 _ h256_in.2))]
        exact hdst
      have hpc : K0.PairClean t'.basis := ⟨
        (regValue_congr _ _ _ (fun q hq => hkeep q (h256_dis q (by simp [hq])))).trans pre.clean.pad,
        (regValue_congr _ _ _ (fun q hq => hkeep q (h256_dis q (by simp [hq])))).trans pre.clean.work,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.productHigh,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.outHigh,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.workHigh,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.cin,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.normFlag,
        (hkeep _ (h256_dis _ (by simp))).trans pre.clean.modFlag⟩
      have hG : t'.basis G0 = t.basis G0 := hkeep G0 (h256_dis _ (by simp))
      have hout : regValue K0.core.out t'.basis = O :=
        regValue_congr _ _ _ (fun q hq => hkeep q (fun hd => (g.2.2.2.2.2.2.2.2.2.2.2.1 q hd).2.2 hq))
      have hfr := bodyA_ok.frame t'.basis M hMlt hprod hpc ((hkeep _ (h256_dis _ (by simp))).trans pre.sum0) O pre.outLt
        (fun hg => by rw [hG] at hg; simp [M, hg]) ((hkeep _ (h256_dis _ (by simp))).trans pre.d0)
        t' m' ⟨hout, fun _ _ => rfl⟩
      rw [hG] at hfr
      exact ⟨hfr.1, hfr.2.1, hfr.2.2⟩)
  exact hNew


def home : Wire := 4832
def loan : Wire := 5479
def aSource : Wire := 379
def bSource : Wire := 508

def Ready (source : Wire) (s : State) : Prop :=
  s.basis home = false ∧ s.basis loan = (s.basis G0 && s.basis source)

def Geometry (c : SplitCfg) (keepBits : Nat) (hosts : List Wire) (source : Wire) : Prop :=
  c.src.getD (keepBits + 1) 0 = source ∧ hosts.getD 1 0 = loan ∧ 1 < hosts.length ∧
  (∀ q ∈ [home, G0, source], q ∉ c.dst ∧ q ∉ c.liveT ∧ q ∉ hosts) ∧
  (∀ q ∈ [home, loan, G0, source], q ∉ K0.core.out)

theorem b_geometry : Geometry cfgB 121 bParkHosts bSource := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      simp only [home, bSource, G0_eq, liveT_fast, cfgB_fast, bParkHosts, parkHostsB7] <;>
      decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> rw [K0_eq] <;> decide +kernel

theorem a_geometry : Geometry cfgAt 120 parkA8 aSource := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl <;>
      simp only [home, aSource, G0_eq, liveT_fast, cfgAt, cfgA_fast] <;>
      decide +kernel
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> rw [K0_eq] <;> decide +kernel

theorem home_pad : home ∈ K0.foldPad := by rw [K0_eq]; decide +kernel

theorem ready_at_both (c : SplitCfg) (k : Nat) (hosts : List Wire) (p : Program)
    (source : Wire) (g : Geometry c k hosts source) (s : State) (m : List Bool)
    (cleared : s.basis home = false) (h : ParkFrames c k hosts p s m) :
    let lead := preparation c k hosts
    let u := run lead m s
    let v := run (placedBody p) (m.drop (measurementCount lead)) u
    Ready source u ∧ Ready source v := by
  intro lead u v
  obtain ⟨sourceAt, loanAt, len, outside, outFree⟩ := g
  have stable (q : Wire) (hq : q ∈ [home, G0, source]) : u.basis q = s.basis q :=
    let a := outside q hq
    h.1.2.1 q a.1 a.2.1 a.2.2
  have park := h.1.2.2 1 len
  rw [loanAt, sourceAt, ← stable G0 (by simp), ← stable source (by simp)] at park
  have z := (stable home (by simp)).trans cleared
  have keep (q : Wire) (hq : q ∈ [home, loan, G0, source]) : v.basis q = u.basis q :=
    h.2.2 q (outFree q hq)
  refine ⟨⟨z, park⟩, (keep home (by simp)).trans z, ?_⟩
  rw [keep loan (by simp), keep G0 (by simp), keep source (by simp)]
  exact park

theorem b_cut_ready (s : State) (m : List Bool) (pre : BranchPre s) :
    let lead := preparation cfgB 121 bParkHosts
    let u := run lead m s
    let v := run (placedBody bodyB) (m.drop (measurementCount lead)) u
    Ready bSource u ∧ Ready bSource v :=
  ready_at_both cfgB 121 bParkHosts bodyB bSource b_geometry s m
    ((regValue_zero _ _).mp pre.clean.pad _ home_pad) (b_frames s m pre)

theorem run_cat (P Q : Program) (m : List Bool) (s : State) :
    run (P ++ Q) m s = run Q (m.drop (measurementCount P)) (run P m s) := by
  rw [run_append, run_take]

def aParks : Program :=
  ParkCopy.dummies parkA8 ++ ParkCopy.move (cfgA.bank.drop 120) parkA8

theorem aParks_tW : tW ∉ wires aParks := by
  intro hit
  apply restA_tW
  rw [aParks, parkA8_eq] at hit
  simp only [SquareOdd.restA, wires_append, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inl (by simpa only [wires_append, Finset.mem_union] using hit))))

theorem alias_run_agrees (p : Program) (s : State) (m : List Bool)
    (free : tW ∉ wires p) :
    (run p m s).phase = (run p m (pullState fA s)).phase ∧
      ∀ q, q ≠ tW → (run p m s).basis q = (run p m (pullState fA s)).basis q := by
  have r := run_measured_locality p (wires p) (Finset.Subset.refl _) s (pullState fA s) m rfl
    (fun q hq => (pull_fA_basis s q (fun h => free (h ▸ hq))).symm)
  refine ⟨r.1, ?_⟩
  intro q hq
  by_cases used : q ∈ wires p
  · exact r.2 q used
  · rw [run_preserves_outside _ _ _ _ used, run_preserves_outside _ _ _ _ used]
    exact (pull_fA_basis s q hq).symm

theorem a_prefix_sim (s : State) (m : List Bool) :
    pullState fA (run (pAo ++ (cfgA.make ++ pE1o)) m s) =
      run (pAt ++ (cfgA.make ++ pE1t)) m (pullState fA s) := by
  have mA : measurementCount pAo = measurementCount pAt := by
    rw [pAo_eq]; exact (renameProgram_counts _ _).2
  simp only [run_cat, mA]
  have h1 : ∀ tape, pullState fA (run pAo tape s) = run pAt tape (pullState fA s) := by
    intro tape
    rw [pAo_eq]; exact run_rename_at fA pAt bank_fiber tape s
  rw [← h1 m, ← pull_fA_free cfgA.make make_free.1 make_free.2]
  rw [pE1o_eq]
  exact run_rename_at fA pE1t
    (erase_fiber' _ _ (fun q hq => List.mem_of_mem_take hq)) _ _

theorem park_after_prefix (P Q : Program) (s : State) (m : List Bool)
    (sim : pullState fA (run P m s) = run Q m (pullState fA s))
    (counts : measurementCount P = measurementCount Q) :
    let u := run (P ++ aParks) m s
    let v := run (Q ++ aParks) m (pullState fA s)
    u.phase = v.phase ∧ ∀ q, q ≠ tW → u.basis q = v.basis q := by
  dsimp only
  simp only [run_cat P aParks, run_cat Q aParks, counts, ← sim]
  exact alias_run_agrees aParks (run P m s) (m.drop (measurementCount Q)) aParks_tW

theorem a_prep_agrees (s : State) (m : List Bool) :
    let u := run (preparation cfgAo 120 parkA8) m s
    let v := run (preparation cfgAt 120 parkA8) m (pullState fA s)
    u.phase = v.phase ∧ ∀ q, q ≠ tW → u.basis q = v.basis q := by
  dsimp only
  have shapeO : preparation cfgAo 120 parkA8 = (pAo ++ cfgA.make ++ pE1o) ++ aParks := by
    simp only [preparation, cfgAo, pAo, pE1o, aParks, List.append_assoc]
    rfl
  have shapeT : preparation cfgAt 120 parkA8 = (pAt ++ cfgA.make ++ pE1t) ++ aParks := by
    simp only [preparation, cfgAt, pAt, pE1t, aParks, List.append_assoc]
    rfl
  have cA : measurementCount pAo = measurementCount pAt := by
    rw [pAo_eq]; exact (renameProgram_counts _ _).2
  have cE : measurementCount pE1o = measurementCount pE1t := by
    rw [pE1o_eq]; exact (renameProgram_counts _ _).2
  rw [shapeO, shapeT]
  apply park_after_prefix
  · simpa only [List.append_assoc] using a_prefix_sim s m
  · simp only [measurementCount_append, cA, cE]

theorem a_lead_counts : measurementCount (preparation cfgAo 120 parkA8) =
    measurementCount (preparation cfgAt 120 parkA8) := by
  have shapeO : preparation cfgAo 120 parkA8 = (pAo ++ cfgA.make ++ pE1o) ++ aParks := by
    simp only [preparation, cfgAo, pAo, pE1o, aParks, List.append_assoc]
    rfl
  have shapeT : preparation cfgAt 120 parkA8 = (pAt ++ cfgA.make ++ pE1t) ++ aParks := by
    simp only [preparation, cfgAt, pAt, pE1t, aParks, List.append_assoc]
    rfl
  have cA : measurementCount pAo = measurementCount pAt := by
    rw [pAo_eq]; exact (renameProgram_counts _ _).2
  have cE : measurementCount pE1o = measurementCount pE1t := by
    rw [pE1o_eq]; exact (renameProgram_counts _ _).2
  rw [shapeO, shapeT]
  simp only [measurementCount_append, cA, cE]

theorem a_ready_transport (s t : State) (equal : ∀ q, q ≠ tW → s.basis q = t.basis q)
    (ready : Ready aSource t) : Ready aSource s := by
  have labels : home ≠ tW ∧ loan ≠ tW ∧ G0 ≠ tW ∧ aSource ≠ tW := by
    rw [G0_eq]
    decide +kernel
  unfold Ready
  rw [equal home labels.1, equal loan labels.2.1, equal G0 labels.2.2.1, equal aSource labels.2.2.2]
  exact ready

theorem a_body_ready_transport (P : Program) (s t : State) (m n : List Bool)
    (free : tW ∉ wires P) (records : m = n)
    (agree : s.phase = t.phase ∧ ∀ q, q ≠ tW → s.basis q = t.basis q)
    (ready : Ready aSource t ∧ Ready aSource (run P n t)) :
    Ready aSource s ∧ Ready aSource (run P m s) := by
  subst n
  have same := run_measured_locality P (wires P) (Finset.Subset.refl _) s t m agree.1
    (fun q hq => agree.2 q (fun eq => free (eq ▸ hq)))
  refine ⟨a_ready_transport s t agree.2 ready.1, a_ready_transport _ _ ?_ ready.2⟩
  intro q hq
  by_cases used : q ∈ wires P
  · exact same.2 q used
  · rw [run_preserves_outside P m s q used, run_preserves_outside P m t q used]
    exact agree.2 q hq

def ReadyThroughout (P Q : Program) (m : List Bool) (s : State) : Prop :=
  Ready aSource (run P m s) ∧ Ready aSource (run Q (m.drop (measurementCount P)) (run P m s))

theorem ready_for_prefix (P R Q : Program) (s t : State) (m : List Bool)
    (free : tW ∉ wires Q) (counts : measurementCount P = measurementCount R)
    (agree : (run P m s).phase = (run R m t).phase ∧
      ∀ q, q ≠ tW → (run P m s).basis q = (run R m t).basis q)
    (ready : ReadyThroughout R Q m t) : ReadyThroughout P Q m s := by
  exact a_body_ready_transport Q (run P m s) (run R m t) (m.drop (measurementCount P))
    (m.drop (measurementCount R)) free (congrArg (fun n => m.drop n) counts) agree ready

theorem bodyA_alias_free : tW ∉ wires (placedBody bodyA) := by
  intro h
  apply restA_tW
  simp only [SquareOdd.restA, wires_append, Finset.mem_union]
  exact Or.inl (Or.inl (Or.inl (Or.inr h)))

theorem ready_on_standard (t : State) (m : List Bool) (preT : BranchPre t) :
    ReadyThroughout (preparation cfgAt 120 parkA8) (placedBody bodyA) m t :=
  ready_at_both cfgAt 120 parkA8 bodyA aSource a_geometry t m
    ((regValue_zero _ _).mp preT.clean.pad _ home_pad) (aProof_frames t m preT)

theorem a_cut_ready (s : State) (m : List Bool) (pre : BranchPre s) :
    let lead := preparation cfgAo 120 parkA8
    let u := run lead m s
    let v := run (placedBody bodyA) (m.drop (measurementCount lead)) u
    Ready aSource u ∧ Ready aSource v := by
  change ReadyThroughout (preparation cfgAo 120 parkA8) (placedBody bodyA) m s
  exact ready_for_prefix (preparation cfgAo 120 parkA8) (preparation cfgAt 120 parkA8) (placedBody bodyA)
    s (pullState fA s) m bodyA_alias_free a_lead_counts (a_prep_agrees s m)
    (ready_on_standard _ m (pre_congr s _ rfl (fun q hq => pull_fA_basis s q (tW_ne_of_lt q hq)) pre))

theorem home_ne_flag : home ≠ G0 := by rw [G0_eq]; decide
theorem loan_ne_flag : loan ≠ G0 := by rw [G0_eq]; decide
theorem home_ne_loan : home ≠ loan := by decide

theorem rename_avoids_fixed (p : Program) (f : Equiv.Perm Wire) (q : Wire)
    (same : f q = q) (free : q ∉ wires p) : q ∉ wires (renameProgram f p) := by
  intro used
  rw [renameProgram_support, Finset.mem_image] at used
  obtain ⟨r, hr, hq⟩ := used
  exact free ((f.injective (hq.trans same.symm)) ▸ hr)

theorem placed_avoids_loan (p : Program) (free : loan ∉ wires p) :
    loan ∉ wires (placedBody p) := by
  have f : LowZero18Square.foldPerm K0 E0 loan = loan := by decide +kernel
  have s : R2SqEp760.sqSwap K0 E0 loan = loan := by decide +kernel
  exact rename_avoids_fixed _ _ _ f (rename_avoids_fixed _ _ _ s free)

open private e0_dis_bodyA e0_dis_bodyB from ECDSAAdd.Submission.Entrant.OddField

theorem a_body_loan_free : loan ∉ wires (placedBody bodyA) :=
  placed_avoids_loan bodyA (e0_dis_bodyA _ (by rw [E0_eq]; decide +kernel))

theorem b_body_loan_free : loan ∉ wires (placedBody bodyB) :=
  placed_avoids_loan bodyB (e0_dis_bodyB _ (by rw [E0_eq]; decide +kernel))

def clearPark (s : State) : State := ⟨s.phase, writeBit s.basis loan false⟩

theorem clearPark_commutes (p : Program) (free : loan ∉ wires p)
    (s : State) (m : List Bool) : run p m (clearPark s) = clearPark (run p m s) := by
  have localRun := run_measured_locality p (wires p) (Finset.Subset.refl _) (clearPark s) s m rfl
    (fun q hq => by
      have h : q ≠ loan := fun eq => free (eq ▸ hq)
      simp [clearPark, writeBit, Function.update, h])
  apply State.extensionality (run p m (clearPark s)) (clearPark (run p m s)) localRun.1
  funext q
  by_cases eq : q = loan
  · subst q
    rw [run_preserves_outside _ _ _ _ free]
    simp [clearPark, writeBit]
  · simp only [clearPark, writeBit, Function.update, eq, if_false]
    by_cases used : q ∈ wires p
    · exact localRun.2 q used
    · rw [run_preserves_outside _ _ _ _ used, run_preserves_outside _ _ _ _ used]
      simp [clearPark, writeBit, Function.update, eq]

def stockToggle (source : Wire) : Program := [.CCX G0 source loan]

def toggle (source : Wire) : Program := renameProgram (Equiv.swap G0 home) (stockToggle source)

theorem toggle_entry (source : Wire) (m : List Bool) (s : State) (ready : Ready source s) :
    run (toggle source) m (pullState (Equiv.swap G0 home) s) =
      pullState (Equiv.swap G0 home) (clearPark s) := by
  rw [toggle, SelectorHandoff.chunk_run]
  simp [stockToggle, run, clearPark, ready.2]

theorem toggle_exit (source : Wire) (hs : source ≠ loan)
    (m : List Bool) (s : State) (ready : Ready source s) :
    run (toggle source) m (pullState (Equiv.swap G0 home) (clearPark s)) =
      pullState (Equiv.swap G0 home) s := by
  rw [toggle, SelectorHandoff.chunk_run]
  congr 1
  apply State.extensionality (run (stockToggle source) m (clearPark s)) s rfl
  funext q
  by_cases eq : q = loan
  · subst q
    simp [stockToggle, run, clearPark, writeBit, Function.update, loan_ne_flag.symm, hs, ready.2]
  · simp [stockToggle, run, clearPark, writeBit, Function.update, eq]

def heldBody (source : Wire) (p : Program) : Program :=
  toggle source ++ SelectorHandoff.move home loan ++ renameProgram (Equiv.swap G0 loan) p ++
    SelectorHandoff.move loan home ++ toggle source

theorem zeroToggle (source : Wire) : measurementCount (toggle source) = 0 := rfl
theorem zeroMove (u v : Wire) : measurementCount (SelectorHandoff.move u v) = 0 := rfl

theorem heldBody_records (source : Wire) (p : Program) :
    measurementCount (heldBody source p) = measurementCount p := by
  simp only [heldBody, measurementCount_append, (renameProgram_counts _ _).2, zeroToggle, zeroMove,
    Nat.zero_add, Nat.add_zero]

theorem heldBody_run (source : Wire) (hs : source ≠ loan) (p : Program)
    (free : loan ∉ wires p) (m : List Bool) (s : State)
    (before : Ready source s) (after : Ready source (run p m s)) :
    run (heldBody source p) m (pullState (Equiv.swap G0 home) s) =
      pullState (Equiv.swap G0 home) (run p m s) := by
  have hz (u : State) : (clearPark u).basis loan = false := by simp [clearPark, writeBit]
  have hhome (u : State) (h : u.basis home = false) : (clearPark u).basis home = false := by
    simpa [clearPark, writeBit, Function.update, home_ne_loan] using h
  simp only [heldBody, run_cat, measurementCount_append, Nat.zero_add, Nat.add_zero, zeroToggle, zeroMove, (renameProgram_counts _ _).2, List.drop_zero]
  rw [toggle_entry source m s before,
    SelectorHandoff.move_run G0 home loan home_ne_flag.symm loan_ne_flag.symm home_ne_loan
      _ (hhome s before.1) (hz s), SelectorHandoff.chunk_run, clearPark_commutes p free s m,
    SelectorHandoff.move_run G0 loan home loan_ne_flag.symm home_ne_flag.symm home_ne_loan.symm
      _ (hz (run p m s)) (hhome _ after.1), toggle_exit source hs _ _ after]

def routed (c : SplitCfg) (keepBits : Nat) (hosts : List Wire) (p : Program) (source : Wire) : Program :=
  renameProgram (Equiv.swap G0 home) (preparation c keepBits hosts) ++
    heldBody source (placedBody p) ++ renameProgram (Equiv.swap G0 home) (finish c keepBits hosts)

theorem routed_run (c : SplitCfg) (k : Nat) (hosts : List Wire) (p : Program) (source : Wire)
    (hs : source ≠ loan) (free : loan ∉ wires (placedBody p)) (s : State) (m : List Bool)
    (cuts : let lead := preparation c k hosts
      let u := run lead m s
      let v := run (placedBody p) (m.drop (measurementCount lead)) u
      Ready source u ∧ Ready source v) :
    run (routed c k hosts p source) m (pullState (Equiv.swap G0 home) s) =
      pullState (Equiv.swap G0 home) (run (withSplitPark c k hosts p) m s) := by
  rw [split_stock]
  simp only [routed, run_cat, measurementCount_append, (renameProgram_counts _ _).2, heldBody_records]
  rw [SelectorHandoff.chunk_run,
    heldBody_run source hs (placedBody p) free _ _ cuts.1 cuts.2, SelectorHandoff.chunk_run]

def brASelector : Program := routed cfgAo 120 parkA8 bodyA aSource
def brBSelector : Program := routed cfgB 121 bParkHosts bodyB bSource

attribute [local irreducible] run measurementCount regValue wires

theorem brASelector_run (s : State) (m : List Bool) (pre : BranchPre s) :
    run brASelector m (pullState (Equiv.swap G0 home) s) =
      pullState (Equiv.swap G0 home) (run brAo m s) := by
  unfold brASelector brAo
  exact routed_run cfgAo 120 parkA8 bodyA aSource (by decide) a_body_loan_free s m (a_cut_ready s m pre)

theorem brBSelector_run (s : State) (m : List Bool) (pre : BranchPre s) :
    run brBSelector m (pullState (Equiv.swap G0 home) s) =
      pullState (Equiv.swap G0 home) (run brB m s) := by
  unfold brBSelector brB
  exact routed_run cfgB 121 bParkHosts bodyB bSource (by decide) b_body_loan_free s m (b_cut_ready s m pre)

theorem branch_records (c : SplitCfg) (k : Nat) (hosts : List Wire) (p : Program) (source : Wire) :
    measurementCount (routed c k hosts p source) = measurementCount (withSplitPark c k hosts p) := by
  rw [split_stock]
  simp only [routed, measurementCount_append, (renameProgram_counts _ _).2, heldBody_records]

theorem brASelector_records : measurementCount brASelector = measurementCount brAo := by
  unfold brASelector brAo
  exact branch_records cfgAo 120 parkA8 bodyA aSource

theorem brBSelector_records : measurementCount brBSelector = measurementCount brB := by
  unfold brBSelector brB
  exact branch_records cfgB 121 bParkHosts bodyB bSource

theorem keep_pre (s after : State) (pre : BranchPre s)
    (hOut : regValue K0.core.out after.basis < SquareReduction.p)
    (same : ∀ q, q ∉ K0.core.out → after.basis q = s.basis q) : BranchPre after := by
  have nd := (List.nodup_cons.mp controlND).2
  have products := K0.product_out_disjoint nd
  have view : SquareFrame K0.core.out s.basis (regValue K0.core.out after.basis) after.basis := ⟨rfl, same⟩
  have hs : K0.core.sumCarry ∉ K0.core.out := (ParkCarryDevelop.sumCarry_off_regs K0 nd).1
  have hd : D0 ∉ K0.core.out := by rw [D0_eq, K0_eq]; decide +kernel
  refine ⟨hOut, ?_, K0.squareFrame_clean nd s.basis _ _ view pre.clean,
    (same _ hs).trans pre.sum0, ?_, (same _ hd).trans pre.d0⟩
  · exact (regValue_congr _ _ _ (fun q hq => same q
      (List.disjoint_left.mp products hq))).trans pre.prod0
  · exact (regValue_congr _ _ _ (fun q hq => same q
      (ext_out K0 G0 E0 hext q hq))).trans pre.ext0

theorem after_b_pre (s : State) (m : List Bool) (pre : BranchPre s) : BranchPre (run brB m s) := by
  have result := recBrB_correct bodyB bodyB_ok (regValue K0.core.high s.basis)
    (regValue K0.core.out s.basis) pre.outLt s m rfl rfl pre.prod0 pre.clean pre.sum0 pre.ext0
  rw [← brB_run_eq s m pre] at result
  apply keep_pre s _ pre _ result.2.2
  rw [result.2.1]
  exact ofCast_lt _ _

theorem after_c_pre (s : State) (m : List Bool) (pre : BranchPre s) : BranchPre (run brCo m s) := by
  have result := brCo_frame s m pre
  apply keep_pre s _ pre _ result.2.2
  rw [result.2.1, C163Low4Offsets.resCFlow, C163Low4Body.resCFK]
  exact ofCast_lt _ _

theorem brBASelector_run (s : State) (m : List Bool) (pre : BranchPre s) :
    run (brBSelector ++ brASelector) m (pullState (Equiv.swap G0 home) s) =
      pullState (Equiv.swap G0 home) (run (brB ++ brAo) m s) := by
  simp only [run_cat, brBSelector_records]
  rw [brBSelector_run s m pre,
    brASelector_run _ _ (after_b_pre s m pre)]

theorem core_after_c_run (first : Program)
    (mc : measurementCount first = measurementCount brCo)
    (hc : ∀ (s : State) (m : List Bool), BranchPre s →
      run first m (pullState (Equiv.swap G0 home) s) =
        pullState (Equiv.swap G0 home) (run brCo m s))
    (s : State) (m : List Bool) (pre : BranchPre s) :
    run (first ++ (brBSelector ++ brASelector)) m (pullState (Equiv.swap G0 home) s) =
      pullState (Equiv.swap G0 home) (run coreO m s) := by
  simp only [coreO, coreN, List.append_assoc]
  rw [run_cat first, run_cat brCo, mc, hc s m pre,
    brBASelector_run _ _ (after_c_pre s m pre)]



end ECDSAAdd.Entrant.SquareABSelector


open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.SquareOdd

open StairSquareContract StairSquareHolesCore PDSplitLeafSquare

theorem branchC22_matches_state_donor : SquareSupport938.branchC22 = brCoSelector22 := by
  simp only [SquareSupport938.branchC22, SquareSupport938.cLead, SquareSupport938.cPlacedFold,
    SquareSupport938.cTail22, SquareSupport938.prepare, SquareSupport938.park, SquareSupport938.cAfter,
    SquareSupport938.unpark, SquareSupport938.finish, SquareSupport938.parkHosts, SquareSupport938.move,
    SquareSupport938.held, SquareSupport938.bodyPlace, SquareSupport938.suffix22, SquareSupport938.loop22,
    SquareSupport938.cacheForward, SquareSupport938.cacheInverse, SquareSupport938.cacheHosts,
    SquareSupport938.padding, SquareSupport938.home, SquareSupport938.loan, brCoSelector22, cAround22, SelectorHandoff.around,
    SelectorHandoff.move, cLead, cPlacedFold, cTail22, cBeforeBody,
    Width1541C.parked, Width1541C.bodySuffix, Width1541C.cacheForward,
    Width1541C.cacheInverse, Width1541C.cacheHosts, cHandoff_labels.1, cHandoff_labels.2, List.append_assoc]

end ECDSAAdd.Entrant.SquareOdd

namespace ECDSAAdd.Entrant.SquareState938

open ECDSAAdd Arithmetic Secp256k1 StairSquareContract StairSquareAssembly
open PDSplitLeafSquare SquareSupport938

abbrev corePlacement := SquareSupport938.corePlacement

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

theorem a_emitter_matches :
    SquareABSupport938.brASelector = SquareABSelector.brASelector := rfl

theorem b_emitter_matches :
    SquareABSupport938.brBSelector = SquareABSelector.brBSelector := rfl

def coreNew : Program :=
  branchC22 ++ SquareABSupport938.brBSelector ++ SquareABSupport938.brASelector

theorem core_records :
    measurementCount coreNew = measurementCount SquareOdd.coreO := by
  simp only [coreNew, a_emitter_matches, b_emitter_matches, SquareOdd.coreO, coreN,
    measurementCount_append, SquareSupport938.branchC_counts.2.1, SquareABSelector.brASelector_records,
    SquareABSelector.brBSelector_records]

theorem square_core_state (s : State) (m : List Bool) (pre : BranchPre s) :
    run coreNew m (pullState (Equiv.swap G0 home) s) =
    pullState (Equiv.swap G0 home) (run SquareOdd.coreO m s) := by
  have first (t : State) (record : List Bool) (h : BranchPre t) :
      run branchC22 record (pullState (Equiv.swap G0 home) t) =
        pullState (Equiv.swap G0 home) (run SquareOdd.brCo record t) := by
    rw [SquareOdd.branchC22_matches_state_donor]
    simpa only [home, PDSplitLeafSquare.cHandoff_labels.1] using SquareOdd.brCoSelector22_run t record h
  rw [coreNew, a_emitter_matches, b_emitter_matches, List.append_assoc]
  have composed := SquareABSelector.core_after_c_run branchC22 SquareSupport938.branchC_counts.2.1 first s m pre
  exact composed

theorem swap_at_image (f : Wire → Wire) (hf : Function.Injective f) (a b q : Wire) :
    (Equiv.swap (f a) (f b)) (f q) = f ((Equiv.swap a b) q) := by
  by_cases ha : q = a
  · subst q; simp
  by_cases hb : q = b
  · subst q; simp
  have hfa : f q ≠ f a := fun e => ha (hf e)
  have hfb : f q ≠ f b := fun e => hb (hf e)
  simp [Equiv.swap_apply_def, ha, hb, hfa, hfb]

theorem pull_at_image (f : Wire → Wire) (hf : Function.Injective f) (a b : Wire) (s : State) :
    pullState f (pullState (Equiv.swap (f a) (f b)) s) =
      pullState (Equiv.swap a b) (pullState f s) := by
  apply State.extensionality
  · rfl
  · funext q
    exact congrArg s.basis (swap_at_image f hf a b q)

/-- Pull the exact measured-state relation through the actual placement.
Wires outside its image stay fixed and are outside the two swap endpoints. -/
theorem place_state_relation (f : Wire → Wire) (hf : Function.Injective f) (a b : Wire)
    (P Q : Program) (s : State) (m : List Bool)
    (h : run P m (pullState (Equiv.swap a b) (pullState f s)) =
      pullState (Equiv.swap a b) (run Q m (pullState f s))) :
    run (renameProgram f P) m (pullState (Equiv.swap (f a) (f b)) s) =
      pullState (Equiv.swap (f a) (f b)) (run (renameProgram f Q) m s) := by
  let outer := Equiv.swap (f a) (f b)
  let s' := pullState outer s
  let u := run (renameProgram f P) m s'
  let v := run (renameProgram f Q) m s
  have eqPull : pullState f u = pullState f (pullState outer v) := by
    dsimp only [u, v, s', outer]
    rw [run_rename f hf P, pull_at_image f hf a b s, h,
      pull_at_image f hf a b (run (renameProgram f Q) m s), run_rename f hf Q]
  apply State.extensionality
  · change u.phase = v.phase
    have phase := congrArg State.phase eqPull
    exact phase
  · funext w
    by_cases represented : ∃ q, f q = w
    · obtain ⟨q, rfl⟩ := represented
      have basis := congrArg (fun st : State => st.basis q) eqPull
      exact basis
    · have away (p : Program) : w ∉ wires (renameProgram f p) := by
        rw [renameProgram_support]
        intro hw
        obtain ⟨q, _, eq⟩ := Finset.mem_image.mp hw
        exact represented ⟨q, eq⟩
      have ha : w ≠ f a := fun e => represented ⟨a, e.symm⟩
      have hb : w ≠ f b := fun e => represented ⟨b, e.symm⟩
      have fixed : outer w = w := by simp [outer, Equiv.swap_apply_def, ha, hb]
      change u.basis w = v.basis (outer w)
      rw [fixed, run_preserves_outside _ _ _ _ (away P), run_preserves_outside _ _ _ _ (away Q)]
      exact congrArg s.basis fixed

theorem placed_core_state (s : State) (m : List Bool) (pre : BranchPre (pullState corePlacement s)) :
    run (renameProgram corePlacement coreNew) m (pullState (Equiv.swap (9814 : Wire) 4112) s) =
      pullState (Equiv.swap (9814 : Wire) 4112) (run (renameProgram corePlacement SquareOdd.coreO) m s) := by
  have put := place_state_relation corePlacement core_inj G0 home coreNew SquareOdd.coreO s m
    (square_core_state (pullState corePlacement s) m pre)
  simp only [corePlacement] at put ⊢
  rwa [actual_labels.1, actual_labels.2.1] at put

def fan : Program := renameProgram StairSiteAvoidance.UG SquareOdd.fanY
def tail (k : Fp) : Program :=
  renameProgram StairSiteAvoidance.UG (StairEntryRehost.routed (k - (C163Low4Offsets.delta : Fp)))
abbrev swapOuter := Equiv.swap (9814 : Wire) 4112

theorem fan_state (m : List Bool) (s : State) :
    run fan m (pullState swapOuter s) = pullState swapOuter (run fan m s) := by
  have h : renameProgram swapOuter fan = fan := by decide +kernel
  have e := SelectorHandoff.chunk_run fan m s 9814 4112
  rwa [h] at e

theorem stock_physical_shape (k : Fp) :
    renameProgram StairSiteAvoidance.UG (SquareOdd.program k) =
      fan ++ renameProgram corePlacement SquareOdd.coreO ++ fan ++ tail k :=
  SquareSupport938.stock_square_shape k

theorem run_cat (P Q : Program) (m : List Bool) (s : State) :
    run (P ++ Q) m s = run Q (m.drop (measurementCount P)) (run P m s) := by
  rw [run_append, run_take]

abbrev squareStateProgram (k : Fp) : Program := SquareSupport938.integrated k

/-- Full placed square relation, through fan-out and the measured tail. -/
theorem placed_square_state (k : Fp) (s : State) (m : List Bool)
    (pre : BranchPre (pullState corePlacement (run fan m s))) :
    run (squareStateProgram k) m (pullState swapOuter s) =
      pullState swapOuter (run (renameProgram StairSiteAvoidance.UG (SquareOdd.program k)) m s) := by
  have selected : squareStateProgram k =
      fan ++ renameProgram corePlacement coreNew ++ fan ++ renameProgram swapOuter (tail k) := rfl
  rw [stock_physical_shape, selected]
  simp only [List.append_assoc, run_cat, (renameProgram_counts _ _).2, core_records]
  rw [fan_state m s,
    placed_core_state (run fan m s) (m.drop (measurementCount fan)) pre,
    fan_state]
  exact SelectorHandoff.chunk_run _ _ _ _ _

theorem placed_square_state_of_clean (k : Fp) (s : State) (m : List Bool)
    (outLt : regValue K0.core.out (pullState corePlacement (run fan m s)).basis < SquareReduction.p)
    (clean : regValue L0.dialogPool (pullState corePlacement (run fan m s)).basis = 0) :
    run (squareStateProgram k) m (pullState swapOuter s) =
      pullState swapOuter (run (renameProgram StairSiteAvoidance.UG (SquareOdd.program k)) m s) := by
  apply placed_square_state
  have pre := SquareOdd.pool_pre L0 hw0 hn0 (pullState corePlacement (run fan m s)) clean
  exact ⟨outLt, pre.1, pre.2.2.1, pre.2.1, pre.2.2.2.1, pre.2.2.2.2⟩


end ECDSAAdd.Entrant.SquareState938


namespace ECDSAAdd.Entrant.SquareSupport938

open ECDSAAdd Arithmetic Secp256k1 StairSquareContract StairSquareAssembly

/-- The checked state and support modules describe the same emitted program. -/
theorem state_program_eq (k : Fp) : SquareState938.squareStateProgram k = integrated k := rfl

/-- The square relation on the selected physical program itself. -/
theorem integrated_state_of_clean (k : Fp) (s : State) (m : List Bool)
    (outLt : regValue K0.core.out
      (pullState SquareState938.corePlacement (run (renameProgram StairSiteAvoidance.UG SquareOdd.fanY) m s)).basis <
        SquareReduction.p)
    (clean : regValue L0.dialogPool
      (pullState SquareState938.corePlacement (run (renameProgram StairSiteAvoidance.UG SquareOdd.fanY) m s)).basis = 0) :
    run (integrated k) m (pullState (Equiv.swap (9814 : Wire) 4112) s) =
      pullState (Equiv.swap (9814 : Wire) 4112)
        (run (renameProgram StairSiteAvoidance.UG (SquareOdd.program k)) m s) := by
  rw [← state_program_eq]
  exact SquareState938.placed_square_state_of_clean k s m outLt clean

end ECDSAAdd.Entrant.SquareSupport938

namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic Secp256k1 StairPacket

theorem selected_square_step {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    Step (beforeDivision (.some hc) cx cy ++ divisionStock ++ beforeSquare)
      (squareStock (ReflectionE1.correction cx))
      (SquareSupport938.integrated (ReflectionE1.correction cx)) outer outer := by
  intro b R s reached records
  have admission := reached_square_admission hc b R s reached records
  exact ⟨records, SquareSupport938.integrated_state_of_clean _ s records admission.1 admission.2⟩

end ECDSAAdd.Entrant.Point1541


namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1 Baselines
open StairSiteAvoidance StairCertificate StairPhysicalInventory

def selectedEntry : Challenge.Entry := entry SquareSupport938.integrated

attribute [local irreducible] toffoliCount measurementCount gateSlots wires renameProgram

theorem cost_of_counts (P Q : Program) (f : Wire → Wire)
    (counts : toffoliCount P = toffoliCount Q + 9 ∧ measurementCount P = measurementCount Q ∧
      gateSlots P = gateSlots Q + 35) : CostBound P (renameProgram f Q) 9 0 35 := by
  rcases counts with ⟨tof, records, slots⟩
  simp only [CostBound, (renameProgram_counts f Q).1, (renameProgram_counts f Q).2,
    Baselines.rename_gateSlots, Nat.add_zero]
  exact ⟨tof.le, records.le, slots.le⟩

theorem selected_square_cost (k : Fp) :
    CostBound (SquareSupport938.integrated k) (squareStock k) 9 0 35 := by
  exact cost_of_counts (SquareSupport938.integrated k) (SquareOdd.program k) StairSiteAvoidance.UG
    (SquareSupport938.integrated_counts k)

theorem selected_square_support (k : Fp) :
    PieceOK holes id (SquareSupport938.integrated k) := by
  apply support_of_holes
  exact SquareSupport938.integrated_hole_placement k

theorem selected_support
    (divWidth : PieceOK holes id divisionField)
    (mulWidth : PieceOK holes id multiplicationField)
    (before : ∀ {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy),
      outer ∉ wires (beforeDivision (.some hc) cx cy))
    (beforeSq : outer ∉ wires beforeSquare)
    (afterSq : outer ∉ wires afterSquare)
    (afterMul : ∀ cx cy, outer ∉ wires (afterMultiplication cx cy))
    (atExit : ∀ {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy),
      final ∉ wires (pointExit (.some hc)))
    {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    Support SquareSupport938.integrated hc := by
  obtain ⟨outerStock, preSqStock, postSqStock, afterMulStock, exitStock⟩ := stock_outer_support hc
  exact ⟨outer_support _ outerStock (before hc), divWidth, outer_support _ preSqStock beforeSq,
    selected_square_support _, outer_support _ postSqStock afterSq, mulWidth,
    outer_support _ afterMulStock (afterMul cx cy), exit_support _ exitStock (atExit hc)⟩

/-- Exact point emitter with the square theorems connected to all resource fields. -/
theorem selectedCertificate
    (replay : ∀ {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy),
      Replay SquareSupport938.integrated hc)
    (divCost : CostBound divisionField divisionStock 318 276 18750)
    (mulCost : CostBound multiplicationField multiplicationStock 319 277 18460)
    (divWidth : PieceOK holes id divisionField)
    (mulWidth : PieceOK holes id multiplicationField)
    (divPhysical : GatePhysical divisionField)
    (mulPhysical : GatePhysical multiplicationField)
    (before : ∀ {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy),
      outer ∉ wires (beforeDivision (.some hc) cx cy))
    (beforeSq : outer ∉ wires beforeSquare)
    (afterSq : outer ∉ wires afterSquare)
    (afterMul : ∀ cx cy, outer ∉ wires (afterMultiplication cx cy))
    (atExit : ∀ {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy),
      final ∉ wires (pointExit (.some hc))) :
    Challenge.Certificate selectedEntry bounds := by
  apply certificate SquareSupport938.integrated replay
  · exact ⟨divCost, mulCost, selected_square_cost, SquareSupport938.integrated_rc⟩
  · exact selected_support divWidth mulWidth before beforeSq afterSq afterMul atExit
  · exact ⟨divPhysical, mulPhysical, SquareSupport938.placed_square_physical⟩

end ECDSAAdd.Entrant.Point1541


namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic Challenge Secp256k1 Baselines

/-- The bound follows from the emitted programs' support, independent of tape replay. -/
theorem selected_qubits_le (C : Point) : qubits (selectedEntry C) ≤ 1541 := by
  change qubits (normalizeProgram (program SquareSupport938.integrated C)) ≤ 1541
  rw [normalize_qubits]
  exact program_width SquareSupport938.integrated
    (selected_support divWidth mulWidth outerOmitBefore outerOmitBeforeSquare
      outerOmitAfterSquare outerOmitAfterMul outerOmitExit) C

theorem certified_resources
    (replay : ∀ {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy),
      Replay SquareSupport938.integrated hc) :
    Challenge.Certificate selectedEntry bounds :=
  selectedCertificate replay division_cost_exact multiplication_cost_exact
    divWidth mulWidth divPhysical mulPhysical outerOmitBefore outerOmitBeforeSquare
    outerOmitAfterSquare outerOmitAfterMul outerOmitExit

end ECDSAAdd.Entrant.Point1541


namespace ECDSAAdd.Entrant.Point1541

open ECDSAAdd Arithmetic Challenge Secp256k1

theorem selected_replay {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    Replay SquareSupport938.integrated hc := by
  have div := division_replay_of_parts (beforeDivision (.some hc) cx cy)
    (division_first_step hc divisionFirstStock_omits_sign) (divisionRows_replay hc)
    (division_end_step hc)
  have mul := multiplication_replay_of_parts (multiplicationPrior hc)
    (multiplication_first_step hc) (multiplication_rows_step_at hc)
    (multiplication_last_step _ multiplicationEndStock_omits_sign (multiplication_end_admission hc))
  exact replay_of_steps SquareSupport938.integrated hc div (selected_square_step hc) mul

theorem submittedCertificate : Challenge.Certificate selectedEntry bounds :=
  certified_resources selected_replay

end ECDSAAdd.Entrant.Point1541

end
namespace ECDSAAdd.Entrant

def submittedEntry : Challenge.Entry := Point1541.selectedEntry
def entry : Challenge.Entry := submittedEntry
def bounds : Challenge.Bounds := Point1541.bounds
theorem certificate : Challenge.Certificate entry bounds := Point1541.submittedCertificate

end ECDSAAdd.Entrant
