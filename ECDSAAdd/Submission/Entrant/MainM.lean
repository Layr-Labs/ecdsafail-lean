import ECDSAAdd.Submission.Entrant.BOptimizations
import ECDSAAdd.Submission.Entrant.StairSideA
import ECDSAAdd.Submission.Entrant.QTop
import ECDSAAdd.Submission.Entrant.Stair44Stock
import ECDSAAdd.Submission.Entrant.CRT
import ECDSAAdd.Submission.Entrant.MainP1
import ECDSAAdd.Submission.Entrant.Mixed20D
import ECDSAAdd.Submission.Entrant.OddField
import ECDSAAdd.Framework.RunAppendAgreement
import Mathlib.Tactic
import ECDSAAdd.Framework.WireRenamePool
import ECDSAAdd.Framework.RecordedPaths
import ECDSAAdd.Framework.MeasuredLocality
import ECDSAAdd.Submission.Entrant.MainM0

section
section

-- ==== begin RawPacket (Rossnkama 4b23bb0f), folded into MainQ1 ====

/-!
# Fully decoded field packets

A regular field packet keeps three of its five trits encoded (`e3`) while the cells run, because
the codec's clean hole `s j 2` hosts the half window's carry `base 719`.  To reach the other trits
it pays two bridges (`d3 ++ midPerm ++ e3` and `d3short ++ swapTrit 0 4 ++ e3short`, 12 Toffolis).

The packets below host the carry on the retired carry `base 760` instead, so the hole is no longer
needed: the packet decodes all five trits once after opening (`d3`) and encodes them once before
closing (`e3`).  The bridges become pure trit permutations (`midPerm`, `swapTrit 0 4`, `midInv`).
The cells run on the same physical trit positions as in the regular packet.
-/

section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.Rolling1588
open Arithmetic MappedCompressed Challenge RecordedQuantum Baselines
open MeasuredCodec5 (legalNat bitRun safe)

/-- Open a packet and decode all five trits. -/
def rawOpen : Program := stageOpen ++ d3
/-- Encode the three low trits and close the packet. -/
def rawClose : Program := e3 ++ stageClose
/-- Pure trit permutations between the raw stages. -/
def rawTransition (divide : Bool) (k : Nat) : Program :=
  if k=0 then (if divide then midPerm else swapTrit 0 4)
  else (if divide then swapTrit 0 4 else midInv)

theorem rawOpen_support : wires rawOpen⊆Finset.range 10 := by decide +kernel
theorem rawClose_support : wires rawClose⊆Finset.range 10 := by decide +kernel
theorem rawTransition_support (divide : Bool) (k : Nat) (hk : k<2) :
    wires (rawTransition divide k)⊆Finset.range 10 := by
  cases divide <;> interval_cases k <;> decide +kernel
theorem stagePermutation_support (divide : Bool) (k : Nat) (hk : k<3) :
    wires (stagePermutation divide k)⊆Finset.range 10 := by
  cases divide <;> interval_cases k <;> decide +kernel
theorem rawTransition_pure (divide : Bool) (k : Nat) (hk : k<2) :
    measurementCount (rawTransition divide k)=0 := by
  cases divide <;> interval_cases k <;> decide +kernel

private def rawActive (divide : Bool) (k x : Nat) : Bool :=
  (activeSlots divide k).all fun pair =>
    ((bitRun (stagePermutation divide k) x).testBit (2*pair.2)==x.testBit (2*pair.1)) &&
    ((bitRun (stagePermutation divide k) x).testBit (2*pair.2+1)==x.testBit (2*pair.1+1))

private theorem rawActive_true (divide : Bool) (k : Nat) (hk : k<3) (x : Nat) :
    rawActive divide k x=true := by
  have a := Replay.permA_view x
  have b := Replay.permB_view x
  have m := Replay.permMid_view x
  cases divide <;> interval_cases k <;>
    simp [rawActive,stagePermutation,activeSlots,a.1,a.2.1,a.2.2.1,a.2.2.2,
      b.1,b.2,m.1,m.2.1,m.2.2.1,m.2.2.2]

theorem rawStage_correct (divide : Bool) (k : Nat) (hk : k<3)
    (state : State) (records : List Bool) (legal : MeasuredCodec5.legal state.basis) :
    (run (stagePermutation divide k) records state).phase=state.phase ∧
    ∀logical physical,(logical,physical)∈activeSlots divide k →
      (run (stagePermutation divide k) records state).basis (2*physical)=state.basis (2*logical) ∧
      (run (stagePermutation divide k) records state).basis (2*physical+1)=state.basis (2*logical+1) := by
  obtain ⟨x,hx,lx,hb⟩ := MeasuredCodec5.local_word state legal
  have agree := pool_run_agrees (stagePermutation divide k) (Finset.range 10)
    (stagePermutation_support divide k hk) records state ⟨state.phase,MeasuredCodec5.bitsOf x⟩ rfl hb
  have modeled := MeasuredCodec5.run_sim (stagePermutation divide k) records state.phase x
  rw [MeasuredCodec5.sim_safe (stagePermutation divide k) x (stagePermutation_safe divide k hk x)] at modeled
  have modeledPhase := congrArg State.phase modeled
  have output (q : Nat) (hq : q<10) :
      (run (stagePermutation divide k) records state).basis q=
        (bitRun (stagePermutation divide k) x).testBit q :=
    (agree.2 q (Finset.mem_range.mpr hq)).trans (congrArg (fun s : State => s.basis q) modeled)
  refine ⟨agree.1.trans modeledPhase,?_⟩
  intro logical physical used
  have bounds := activeSlots_bound divide k hk (logical,physical) used
  have word := (List.all_eq_true.mp (rawActive_true divide k hk x)) (logical,physical) used
  have values :
      (bitRun (stagePermutation divide k) x).testBit (2*physical)=x.testBit (2*logical) ∧
      (bitRun (stagePermutation divide k) x).testBit (2*physical+1)=x.testBit (2*logical+1) := by
    simpa only [Bool.and_eq_true,beq_iff_eq] using word
  exact ⟨(output _ (by omega)).trans
      (values.1.trans (hb _ (Finset.mem_range.mpr (by omega))).symm),
    (output _ (by omega)).trans
      (values.2.trans (hb _ (Finset.mem_range.mpr (by omega))).symm)⟩

theorem rawOpen_run (divide : Bool) (state : State) (mE mO mS : List Bool)
    (legal : MeasuredCodec5.legal state.basis) :
    run rawOpen mO (run (codeEncode divide) mE state)=run (stagePermutation divide 0) mS state := by
  apply composition_eq (codeEncode divide) rawOpen (stagePermutation divide 0)
    (by simpa only [(code_support divide).1] using (Finset.Subset.refl (Finset.range 10)))
    rawOpen_support (stagePermutation_support divide 0 (by decide)) _ state mE mO mS legal
  intro x hx lx
  have before := finite_code_encode divide x hx lx
  have step := finite_stageOpen divide x hx lx
  have rawLegal := stagePermutation_legal divide 0 (by decide) x hx lx
  have codec := Replay.c3_facts _ (Replay.legal3_of_legalNat _ rawLegal)
  have opened : bitRun stageOpen (bitRun (codeEncode divide) x)=
      bitRun e3 (bitRun (stagePermutation divide 0) x) := by
    rw [step.2,stageCode_split,Replay.bitRun_append]
  refine ⟨before.1,?_,stagePermutation_safe divide 0 (by decide) x,?_⟩
  · rw [rawOpen,Replay.safe_append,step.1,opened,codec.2.2.1]
    rfl
  · rw [rawOpen,Replay.bitRun_append,opened,codec.2.2.2]

theorem rawTransition_run (divide : Bool) (k : Nat) (hk : k<2)
    (state : State) (mE mT mO : List Bool) (legal : MeasuredCodec5.legal state.basis) :
    run (rawTransition divide k) mT (run (stagePermutation divide k) mE state)=
      run (stagePermutation divide (k+1)) mO state := by
  apply composition_eq (stagePermutation divide k) (rawTransition divide k)
    (stagePermutation divide (k+1)) (stagePermutation_support divide k (by omega))
    (rawTransition_support divide k hk) (stagePermutation_support divide (k+1) (by omega)) _
    state mE mT mO legal
  intro x _ _
  refine ⟨stagePermutation_safe divide k (by omega) x,
    Replay.safe_of_no_measurements _ (rawTransition_pure divide k hk) _,
    stagePermutation_safe divide (k+1) (by omega) x,?_⟩
  cases divide
  · interval_cases k
    · have r := Replay.swap_B_to_mid x
      simpa [rawTransition,stagePermutation] using r
    · simp [rawTransition,stagePermutation,Replay.bitRun_append,Replay.mid_inverse]
  · interval_cases k
    · simp [rawTransition,stagePermutation,Replay.bitRun_append]
    · have r := Replay.swap_mid_to_B x
      simpa [rawTransition,stagePermutation] using r

theorem rawClose_run (divide : Bool) (state : State) (mE mC mO : List Bool)
    (legal : MeasuredCodec5.legal state.basis) :
    run rawClose mC (run (stagePermutation divide 2) mE state)=run (codeEncode (!divide)) mO state := by
  apply composition_eq (stagePermutation divide 2) rawClose (codeEncode (!divide))
    (stagePermutation_support divide 2 (by decide)) rawClose_support
    (by simpa only [(code_support (!divide)).1] using (Finset.Subset.refl (Finset.range 10)))
    _ state mE mC mO legal
  intro x hx lx
  have step := finite_stageClose divide x hx lx
  have after := finite_code_encode (!divide) x hx lx
  have rawLegal := stagePermutation_legal divide 2 (by decide) x hx lx
  have codec := Replay.c3_facts _ (Replay.legal3_of_legalNat _ rawLegal)
  have coded : bitRun (stageCode divide 2) x=bitRun e3 (bitRun (stagePermutation divide 2) x) := by
    rw [stageCode_split,Replay.bitRun_append]
  refine ⟨stagePermutation_safe divide 2 (by decide) x,?_,after.1,?_⟩
  · rw [rawClose,Replay.safe_append,codec.1,← coded,step.1]
    rfl
  · rw [rawClose,Replay.bitRun_append,← coded,step.2]

def rawStageCodeAt (divide : Bool) (k : Nat) (f : Fin 10→Wire) : Program :=
  renameProgram (MeasuredCodec5.label f) (stagePermutation divide k)

theorem rawStageCodeAt_correct (divide : Bool) (k : Nat) (hk : k<3)
    (f : Fin 10→Wire) (hf : Function.Injective f) (state : State) (records : List Bool)
    (legal : MeasuredCodec5.legalAt f state.basis) :
    (run (rawStageCodeAt divide k f) records state).phase=state.phase ∧
    ∀logical physical,(logical,physical)∈activeSlots divide k →
      (run (rawStageCodeAt divide k f) records state).basis (MeasuredCodec5.label f (2*physical))=
        state.basis (MeasuredCodec5.label f (2*logical)) ∧
      (run (rawStageCodeAt divide k f) records state).basis (MeasuredCodec5.label f (2*physical+1))=
        state.basis (MeasuredCodec5.label f (2*logical+1)) := by
  let raw : State := ⟨state.phase,fun q => state.basis (MeasuredCodec5.label f q)⟩
  have result := rawStage_correct divide k hk raw records legal
  have placed := run_rename_pool (MeasuredCodec5.label f) (Finset.range 10)
    (FirstNonzeroCodec.label_inj' f hf) (stagePermutation divide k)
    (stagePermutation_support divide k hk) records raw state rfl (fun _ _ => rfl)
  refine ⟨placed.1.trans result.1,?_⟩
  intro logical physical used
  have bounds := activeSlots_bound divide k hk (logical,physical) used
  have values := result.2 logical physical used
  exact ⟨(placed.2 (2*physical) (Finset.mem_range.mpr (by omega))).trans values.1,
    (placed.2 (2*physical+1) (Finset.mem_range.mpr (by omega))).trans values.2⟩

theorem rawOpenAt_run (divide : Bool) (f : Fin 10→Wire) (hf : Function.Injective f)
    (state : State) (mE mO mS : List Bool) (legal : MeasuredCodec5.legalAt f state.basis) :
    run (renameProgram (MeasuredCodec5.label f) rawOpen) mO
      (run (codeEncodeAt divide f) mE state)=run (rawStageCodeAt divide 0 f) mS state := by
  exact mapped_composition_eq f hf (codeEncode divide) rawOpen (stagePermutation divide 0)
    (by simpa only [(code_support divide).1] using (Finset.Subset.refl (Finset.range 10)))
    rawOpen_support (stagePermutation_support divide 0 (by decide))
    (fun raw a b c h => rawOpen_run divide raw a b c h) state mE mO mS legal

theorem rawTransitionAt_run (divide : Bool) (k : Nat) (hk : k<2)
    (f : Fin 10→Wire) (hf : Function.Injective f) (state : State) (mE mT mO : List Bool)
    (legal : MeasuredCodec5.legalAt f state.basis) :
    run (renameProgram (MeasuredCodec5.label f) (rawTransition divide k)) mT
      (run (rawStageCodeAt divide k f) mE state)=run (rawStageCodeAt divide (k+1) f) mO state := by
  exact mapped_composition_eq f hf (stagePermutation divide k) (rawTransition divide k)
    (stagePermutation divide (k+1)) (stagePermutation_support divide k (by omega))
    (rawTransition_support divide k hk) (stagePermutation_support divide (k+1) (by omega))
    (fun raw a b c h => rawTransition_run divide k hk raw a b c h) state mE mT mO legal

theorem rawCloseAt_run (divide : Bool) (f : Fin 10→Wire) (hf : Function.Injective f)
    (state : State) (mE mC mO : List Bool) (legal : MeasuredCodec5.legalAt f state.basis) :
    run (renameProgram (MeasuredCodec5.label f) rawClose) mC
      (run (rawStageCodeAt divide 2 f) mE state)=run (codeEncodeAt (!divide) f) mO state := by
  exact mapped_composition_eq f hf (stagePermutation divide 2) rawClose (codeEncode (!divide))
    (stagePermutation_support divide 2 (by decide)) rawClose_support
    (by simpa only [(code_support (!divide)).1] using (Finset.Subset.refl (Finset.range 10)))
    (fun raw a b c h => rawClose_run divide raw a b c h) state mE mC mO legal

theorem rawStageCodeAt_neutral (divide : Bool) (k : Nat) (hk : k<3) (f : Fin 10→Wire) :
    MeasuredCodec5.zeroNeutral (rawStageCodeAt divide k f)=true := by
  rw [rawStageCodeAt,zeroNeutral_rename]
  cases divide <;> interval_cases k <;> decide +kernel

theorem rawStageCodeAt_sub (divide : Bool) (k : Nat) (f : Fin 10→Wire) :
    wires (rawStageCodeAt divide k f)⊆wires (stageCodeAt divide k f) := by
  rw [rawStageCodeAt,stageCodeAt,renameProgram_support,renameProgram_support,stageCode_split,wires_append]
  exact Finset.image_subset_image Finset.subset_union_left

theorem rawStageCodeAt_free (divide : Bool) (j k : Nat) (hj : j<102) (hk : k<3)
    (q : Nat) (low : 510≤q) (gap : q<1028 ∨ 1538≤q) :
    base q∉wires (rawStageCodeAt divide k (History5.historyMap base (5*j))) :=
  fun used => stageCodeAt_free divide j k hj hk q low gap (rawStageCodeAt_sub divide k _ used)

theorem rawStageCodeAt_disjoint (divide : Bool) (j k : Nat) (hj : j<102) (hk : k<3)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) :
    Disjoint (wires (rawStageCodeAt divide k (History5.historyMap base (5*j))))
      ((balancedSharedPorts base (base 2409)).r++(balancedSharedPorts base (base 2409)).y).toFinset :=
  Finset.disjoint_of_subset_left (rawStageCodeAt_sub divide k _) (stageCodeAt_disjoint divide j k hj hk origin ctx)

end ECDSAAdd.Entrant.Rolling1588
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField
  OffsetBorrowedCanonical Rolling1588Lifetime CompressedFieldSupport
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] run wires

/-- The half window with its carry `base 719` hosted on the retired carry `base 760`. -/
def rawHalfWindow (P : Program) (j active : Nat) : Program :=
  ControlLoan1589.loanWindow (g j active) (base 2409) (packetCarry j)
    (renameProgram (Equiv.swap (base 719) (base 760)) P)

def rawCellWith (divide : Bool) (P : Program) (j active : Nat) : Program :=
  if divide then
    rawHalfWindow P j active ++ SW.selW (s j active) (base 2409) FrontierSW1591.swapBody
  else
    SW.selW (s j active) (base 2409) FrontierSW1591.swapBody ++ rawHalfWindow P j active

def rawCell (divide : Bool) (j active : Nat) : Program :=
  rawCellWith divide (P1Life.half (base 760) divide base (base 2409)) j active

/-- A field packet that decodes all five trits once: same cells and physical trit positions as
`basePacket`, the bridges replaced by pure trit permutations. -/
def rawBasePacket (divide : Bool) (j : Nat) : Program :=
  onPacket j rawOpen ++
    (if divide then
      rawCell true j 3 ++ rawCell true j 4 ++ onPacket j (rawTransition true 0) ++
      rawCell true j 4 ++ rawCell true j 3 ++ onPacket j (rawTransition true 1) ++
      rawCell true j 4
    else
      rawCell false j 4 ++ onPacket j (rawTransition false 0) ++
      rawCell false j 3 ++ rawCell false j 4 ++ onPacket j (rawTransition false 1) ++
      rawCell false j 4 ++ rawCell false j 3) ++
    onPacket j rawClose

def rawPacket (divide : Bool) (j : Nat) : Program :=
  renameProgram (shifted (Placement5.pi j)) (rawBasePacket divide j)

theorem host760_work : base 760∈Q6EndpointCell.workIds.map base :=
  List.mem_map.mpr ⟨760,by simp [Q6EndpointCell.workIds,List.mem_range'_1],rfl⟩

theorem host760_free (P : Program) (support : HalfSupport P) : base 760∉wires P :=
  fun used => (Finset.mem_erase.mp (support used)).1 rfl

theorem rawHalfWindow_selected_eq (P : Program) (divide : Bool) (wordIn wordOut : Fp → Nat)
    (law : HalfLaw P divide wordIn wordOut) (support : HalfSupport P) (j active : Nat)
    (hj : j<102) (ha : active<5) (X Y : Fp)
    (state : State) (records : List Bool) (clean : Q6EndpointCell.Clean base state.basis)
    (rValue : regValue (balancedSharedPorts base (base 2409)).r state.basis=wordIn X)
    (yValue : regValue (balancedSharedPorts base (base 2409)).y state.basis=wordIn Y)
    (flagIn : state.basis (base 2409)=false) :
    run (rawHalfWindow P j active) records state=
      run (SW.selW (g j active) (base 2409) P) records state := by
  let copied := run [.CX (g j active) (base 2409)] [] state
  let original := P
  let fresh := P
  let rebound := renameProgram (Equiv.swap (base 719) (base 760)) fresh
  have holeFlag : base 760≠base 2409 := HostOB5.host_ne _ _ (by omega)
  have holeFree : base 760∉wires fresh := host760_free P support
  have holeIn : state.basis (base 760)=false := clean _ host760_work
  have copiedHole : copied.basis (base 760)=false := by
    simpa only [copied,run,writeBit,Function.update_of_ne holeFlag] using holeIn
  have copiedClean := copied_work_clean (g j active) state clean
  have copiedFrame := copied_self_frame (g j active) state
    (wordIn X) (wordIn Y) rValue yValue
  have freshEq (m : List Bool) : run fresh m copied=run original m copied := rfl
  have member719 : base 719∈Q6EndpointCell.workIds.map base :=
    List.mem_map.mpr ⟨719,by simp [Q6EndpointCell.workIds,List.mem_range'_1],rfl⟩
  have away719 := half_work_away _ member719
  have bodyEq : ∀m,run rebound m copied=run original m copied := by
    intro m
    have result := law copied.basis copiedClean X Y copied m copiedFrame
    have after : (run fresh m copied).basis (base 719)=false := by
      rw [freshEq m]
      exact (result.2.2.2 _ (by simpa only [Q6EndpointCell.ports_r] using away719.1)
        (by simpa only [Q6EndpointCell.ports_y] using away719.2)).trans (copiedClean _ member719)
    exact (NewFieldFrameOB5.rebind_swap_run _ _ _ copied m (copiedClean _ member719) copiedHole after
      ((run_preserves_outside _ m copied _ holeFree).trans copiedHole)).trans (freshEq m)
  have oldResult := law copied.basis copiedClean X Y copied records copiedFrame
  have carryMember := packetCarry_mem_work j hj
  have carryAway := half_work_away _ carryMember
  have keep : (run rebound records copied).basis (base 2409)=copied.basis (base 2409) := by
    rw [bodyEq]
    exact oldResult.2.2.2 _
      (by simpa only [Q6EndpointCell.ports_r] using half_flag_away.1)
      (by simpa only [Q6EndpointCell.ports_y] using half_flag_away.2)
  have carryOut : (run rebound records copied).basis (packetCarry j)=false := by
    rw [bodyEq]
    exact (oldResult.2.2.2 _
      (by simpa only [Q6EndpointCell.ports_r] using carryAway.1)
      (by simpa only [Q6EndpointCell.ports_y] using carryAway.2)).trans
        (copiedClean _ carryMember)
  have activeFree : g j active∉wires rebound := by
    change g j active∉wires (renameProgram (Equiv.swap (base 719) (base 760)) fresh)
    rw [renameProgram_support]
    intro used
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp used
    have fix : Equiv.swap (base 719) (base 760) (g j active)=g j active :=
      Equiv.swap_apply_of_ne_of_ne
        (HostOB5.host_ne _ _ (by omega)) (HostOB5.host_ne _ _ (by omega))
    have same := (Equiv.swap (base 719) (base 760)).injective (eq.trans fix.symm)
    have noG : g j active∉wires fresh := body_history_gap_free P support _ (Or.inl (by omega))
    apply noG
    rw [←same]
    exact hq
  have gf : g j active≠base 2409 := HostOB5.host_ne _ _ (by omega)
  have cg : packetCarry j≠g j active := HostOB5.host_ne _ _ (by omega)
  have cf : packetCarry j≠base 2409 := HostOB5.host_ne _ _ (by omega)
  have loan := ControlLoan1589.loanWindow_eq (g j active) (base 2409) (packetCarry j)
    rebound state records gf cg cf activeFree flagIn (clean _ carryMember) keep carryOut
  have loanEq : run (rawHalfWindow P j active) records state=
      run (SW.selW (g j active) (base 2409) rebound) records state := loan
  rw [loanEq]
  have headCount : measurementCount [.CX (g j active) (base 2409)]=0 := rfl
  simp only [SW.selW,List.append_assoc,run_append,headCount,List.take_zero,
    List.drop_zero,run_take]
  rw [show measurementCount rebound=measurementCount original from
    (renameProgram_counts (Equiv.swap (base 719) (base 760)) P).2]
  rw [show run rebound records (run [.CX (g j active) (base 2409)] [] state)=
    run original records (run [.CX (g j active) (base 2409)] [] state) from bodyEq records]

theorem rawHalfWindow_frame (P : Program) (divide : Bool) (wordIn wordOut : Fp → Nat)
    (law : HalfLaw P divide wordIn wordOut) (support : HalfSupport P)
    (j active : Nat) (hj : j<102) (ha : active<5) (X Y : Fp)
    (state : State) (records : List Bool) (clean : Q6EndpointCell.Clean base state.basis)
    (enabled : state.basis (base 2400)=true) (flagIn : state.basis (base 2409)=false)
    (rValue : regValue fieldR state.basis=wordIn X) (yValue : regValue fieldY state.basis=wordIn Y) :
    (run (rawHalfWindow P j active) records state).phase=state.phase ∧
    PairFrame fieldR fieldY state.basis
      (wordOut (if divide then (X+(if state.basis (g j active) then Y else -Y))/2
        else 2*X+(if state.basis (g j active) then -Y else Y))) (wordOut Y)
      (run (rawHalfWindow P j active) records state).basis := by
  rw [rawHalfWindow_selected_eq P divide wordIn wordOut law support j active hj ha X Y
    state records clean rValue yValue flagIn]
  exact selected_half_frame P divide wordIn wordOut law support j active hj ha X Y
    state records clean enabled flagIn rValue yValue

theorem rawCellWith_frame (P : Program) (divide : Bool) (wordIn wordOut : Fp → Nat)
    (law : HalfLaw P divide wordIn wordOut) (support : HalfSupport P)
    (j active : Nat) (hj : j<102) (ha : active<5) (X Y : Fp)
    (state : State) (records : List Bool) (clean : Q6EndpointCell.Clean base state.basis)
    (enabled : state.basis (base 2400)=true) (flagIn : state.basis (base 2409)=false)
    (rValue : regValue fieldR state.basis=wordIn X) (yValue : regValue fieldY state.basis=wordIn Y) :
    (run (rawCellWith divide P j active) records state).phase=state.phase ∧
    PairFrame fieldR fieldY state.basis
      (wordOut (Q6EndpointCell.payload divide (state.basis (g j active)) (state.basis (s j active)) (X,Y)).1)
      (wordOut (Q6EndpointCell.payload divide (state.basis (g j active)) (state.basis (s j active)) (X,Y)).2)
      (run (rawCellWith divide P j active) records state).basis := by
  cases divide
  · let head := SW.selW (s j active) (base 2409) FrontierSW1591.swapBody
    let before := run head (records.take (measurementCount head)) state
    let A : Fp := if state.basis (s j active) then Y else X
    let B : Fp := if state.basis (s j active) then X else Y
    have swapped := selected_swap_frame wordIn j active hj ha X Y state
      (records.take (measurementCount head)) enabled flagIn rValue yValue
    have same (q : Nat) (hr : q<2056 ∨ 2312≤q) (hy : q<770 ∨ 1026≤q) :
        before.basis (base q)=state.basis (base q) := route_pair_numeric _ _ _ _ swapped.2 q hr hy
    have result := rawHalfWindow_frame P false wordIn wordOut law support j active hj ha A B before
      (records.drop (measurementCount head)) (route_pair_clean _ _ _ _ swapped.2 clean)
      ((same 2400 (by omega) (by omega)).trans enabled)
      ((same 2409 (by omega) (by omega)).trans flagIn) swapped.2.1 swapped.2.2.1
    have composed := route_pair_compose _ _ _ _ _ _ _ swapped.2 result.2
    have gSame : before.basis (g j active)=state.basis (g j active) := same _ (by omega) (by omega)
    simp only [rawCellWith,Bool.false_eq_true,if_false,run_append]
    refine ⟨result.1.trans swapped.1,?_⟩
    cases e : state.basis (s j active) <;>
      simpa only [Q6EndpointCell.payload,skywalkPayloadUncell,Bool.false_eq_true,if_false,
        if_true,A,B,gSame,e] using composed
  · let head := rawHalfWindow P j active
    let before := run head (records.take (measurementCount head)) state
    let A : Fp := (X+(if state.basis (g j active) then Y else -Y))/2
    have first := rawHalfWindow_frame P true wordIn wordOut law support j active hj ha X Y state
      (records.take (measurementCount head)) clean enabled flagIn rValue yValue
    have same (q : Nat) (hr : q<2056 ∨ 2312≤q) (hy : q<770 ∨ 1026≤q) :
        before.basis (base q)=state.basis (base q) := route_pair_numeric _ _ _ _ first.2 q hr hy
    have result := selected_swap_frame wordOut j active hj ha A Y before
      (records.drop (measurementCount head))
      ((same 2400 (by omega) (by omega)).trans enabled)
      ((same 2409 (by omega) (by omega)).trans flagIn) first.2.1 first.2.2.1
    have composed := route_pair_compose _ _ _ _ _ _ _ first.2 result.2
    have sSame : before.basis (s j active)=state.basis (s j active) := same _ (by omega) (by omega)
    rw [rawCellWith,if_pos rfl,run_append]
    refine ⟨result.1.trans first.1,?_⟩
    cases e : state.basis (s j active) <;>
      simpa only [Q6EndpointCell.payload,skywalkPayloadCell,if_true,A,sSame,e,
        Bool.false_eq_true,if_false] using composed

structure RawStageFacts (wordR wordY : Fp → Nat) (divide : Bool) (j k : Nat) (origin : BasisState)
    (X Y : Fp) (state : State) : Prop where
  clean : Q6EndpointCell.Clean base state.basis
  flag : state.basis (base 2409)=false
  enabled : state.basis (base 2400)=true
  rValue : regValue (balancedSharedPorts base (base 2409)).r state.basis=wordR X
  yValue : regValue (balancedSharedPorts base (base 2409)).y state.basis=wordY Y
  active : ∀logical physical,(logical,physical)∈activeSlots divide k →
    state.basis (g j physical)=origin (g j logical) ∧
    state.basis (s j physical)=origin (s j logical)

theorem raw_stage_frame_facts (wordR wordY : Fp → Nat) (divide : Bool) (j k : Nat) (hj : j<102) (hk : k<3)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400)=true) (X Y : Fp) (state : State)
    (input : CodeFrame wordR wordY (rawStageCodeAt divide k (History5.historyMap base (5*j))) origin X Y state) :
    RawStageFacts wordR wordY divide j k origin X Y state := by
  obtain ⟨raw,_,rawFrame,encoded⟩ := input
  have domain := NewHistory5.frame_history_legal base (base 2409) ctx.hn (ctx.hp _ (by simp))
    102 (by decide) origin raw.basis _ _ ctx.legal rawFrame
  have correct := rawStageCodeAt_correct divide k hk (History5.historyMap base (5*j))
    (History5.historyMap_injective base base_pool_nodup (5*j) (by omega)) raw [] (domain j hj)
  have historySame (port : Fin 10) :
      raw.basis (History5.historyMap base (5*j) port)=origin (History5.historyMap base (5*j) port) :=
    rawFrame.2.2 _ (History5.history_words_away base (base 2409) ctx.hn (ctx.hp _ (by simp))
      (5*j) (by omega) port).1
      (History5.history_words_away base (base 2409) ctx.hn (ctx.hp _ (by simp))
        (5*j) (by omega) port).2
  have rawSame (q : Nat) (hq : q<10) :
      raw.basis (MeasuredCodec5.label (History5.historyMap base (5*j)) q)=
        origin (MeasuredCodec5.label (History5.historyMap base (5*j)) q) := by
    simpa only [MeasuredCodec5.label,dif_pos hq] using historySame ⟨q,hq⟩
  have dis := rawStageCodeAt_disjoint divide j k hj hk origin ctx
  have before (q : Wire) (off : q∉wires (rawStageCodeAt divide k (History5.historyMap base (5*j)))) :
      state.basis q=raw.basis q := by
    rw [encoded]
    exact run_preserves_outside _ [] raw q off
  have valuesR : regValue (balancedSharedPorts base (base 2409)).r state.basis=
      regValue (balancedSharedPorts base (base 2409)).r raw.basis := by
    apply regValue_congr
    intro q hq
    exact before q (fun used => Finset.disjoint_left.mp dis used
      (List.mem_toFinset.mpr (List.mem_append.mpr (Or.inl hq))))
  have valuesY : regValue (balancedSharedPorts base (base 2409)).y state.basis=
      regValue (balancedSharedPorts base (base 2409)).y raw.basis := by
    apply regValue_congr
    intro q hq
    exact before q (fun used => Finset.disjoint_left.mp dis used
      (List.mem_toFinset.mpr (List.mem_append.mpr (Or.inr hq))))
  refine ⟨?_,?_,?_,valuesR.trans rawFrame.1,valuesY.trans rawFrame.2.1,?_⟩
  · have originalClean := Q6EndpointCell.clean_of_env base origin ctx.env ctx.parity
    intro q used
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
    have index := hi
    simp only [Q6EndpointCell.workIds,List.mem_append,List.mem_cons,List.not_mem_nil,
      List.mem_range'_1,or_false] at index
    have off := half_work_away (base i) (List.mem_map.mpr ⟨i,hi,rfl⟩)
    exact (before _ (rawStageCodeAt_free divide j k hj hk i (by omega) (by omega))).trans
      ((rawFrame.2.2 _ off.1 off.2).trans
        (originalClean _ (List.mem_map.mpr ⟨i,hi,rfl⟩)))
  · exact (before _ (rawStageCodeAt_free divide j k hj hk 2409 (by omega) (by omega))).trans
      ((rawFrame.2.2 _ half_flag_away.1 half_flag_away.2).trans ctx.hg0)
  · have away : base 2400∉(balancedSharedPorts base (base 2409)).r ∧
        base 2400∉(balancedSharedPorts base (base 2409)).y := by
      rw [balancedSharedPorts_r,balancedSharedPorts_y]
      exact ⟨OwnPlusHost.not_block 2400 2056 256 (by omega),
        OwnPlusHost.not_block 2400 770 256 (by omega)⟩
    exact (before _ (rawStageCodeAt_free divide j k hj hk 2400 (by omega) (by omega))).trans
      ((rawFrame.2.2 _ away.1 away.2).trans enabled)
  · intro logical physical used
    have bound := activeSlots_bound divide k hk (logical,physical) used
    have active := correct.2 logical physical used
    have a := active.1.trans (rawSame (2*logical) (by omega))
    have b := active.2.trans (rawSame (2*logical+1) (by omega))
    rw [encoded]
    simpa only [route_packet_label_g j physical bound.2,route_packet_label_s j physical bound.2,
      route_packet_label_g j logical bound.1,route_packet_label_s j logical bound.1] using And.intro a b

theorem raw_open_frame (wordR wordY : Fp → Nat) (divide : Bool) (j : Nat) (hj : j<102)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (X Y : Fp)
    (state : State) (records : List Bool)
    (input : CodeFrame wordR wordY (codeEncodeAt divide (History5.historyMap base (5*j))) origin X Y state) :
    (run (onPacket j rawOpen) records state).phase=state.phase ∧
      CodeFrame wordR wordY (rawStageCodeAt divide 0 (History5.historyMap base (5*j))) origin X Y
        (run (onPacket j rawOpen) records state) := by
  obtain ⟨raw,rawPhase,rawFrame,encoded⟩ := input
  have legal := route_raw_current_legal wordR wordY j hj origin ctx X Y raw rawFrame
  have injective := History5.historyMap_injective base base_pool_nodup (5*j) (by omega)
  have actual : run (onPacket j rawOpen) records state=
      run (rawStageCodeAt divide 0 (History5.historyMap base (5*j))) [] raw := by
    rw [encoded]
    exact rawOpenAt_run divide _ injective raw [] records [] legal
  have phase := (congrArg State.phase actual).trans
    (rawStageCodeAt_correct divide 0 (by decide) _ injective raw [] legal).1
  exact ⟨phase.trans rawPhase,raw,phase.symm,rawFrame,actual⟩

theorem raw_transition_frame (wordR wordY : Fp → Nat) (divide : Bool) (j k : Nat) (hj : j<102) (hk : k<2)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (X Y : Fp)
    (state : State) (records : List Bool)
    (input : CodeFrame wordR wordY (rawStageCodeAt divide k (History5.historyMap base (5*j))) origin X Y state) :
    (run (onPacket j (rawTransition divide k)) records state).phase=state.phase ∧
      CodeFrame wordR wordY (rawStageCodeAt divide (k+1) (History5.historyMap base (5*j))) origin X Y
        (run (onPacket j (rawTransition divide k)) records state) := by
  obtain ⟨raw,rawPhase,rawFrame,encoded⟩ := input
  have legal := route_raw_current_legal wordR wordY j hj origin ctx X Y raw rawFrame
  have injective := History5.historyMap_injective base base_pool_nodup (5*j) (by omega)
  have actual : run (onPacket j (rawTransition divide k)) records state=
      run (rawStageCodeAt divide (k+1) (History5.historyMap base (5*j))) [] raw := by
    rw [encoded]
    exact rawTransitionAt_run divide k hk _ injective raw [] records [] legal
  have phase := (congrArg State.phase actual).trans
    (rawStageCodeAt_correct divide (k+1) (by omega) _ injective raw [] legal).1
  exact ⟨phase.trans rawPhase,raw,phase.symm,rawFrame,actual⟩

theorem raw_close_frame (wordR wordY : Fp → Nat) (divide : Bool) (j : Nat) (hj : j<102)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (X Y : Fp)
    (state : State) (records : List Bool)
    (input : CodeFrame wordR wordY (rawStageCodeAt divide 2 (History5.historyMap base (5*j))) origin X Y state) :
    (run (onPacket j rawClose) records state).phase=state.phase ∧
      CodeFrame wordR wordY (codeEncodeAt (!divide) (History5.historyMap base (5*j))) origin X Y
        (run (onPacket j rawClose) records state) := by
  obtain ⟨raw,rawPhase,rawFrame,encoded⟩ := input
  have legal := route_raw_current_legal wordR wordY j hj origin ctx X Y raw rawFrame
  have injective := History5.historyMap_injective base base_pool_nodup (5*j) (by omega)
  have actual : run (onPacket j rawClose) records state=
      run (codeEncodeAt (!divide) (History5.historyMap base (5*j))) [] raw := by
    rw [encoded]
    exact rawCloseAt_run divide _ injective raw [] records [] legal
  have phase := (congrArg State.phase actual).trans
    (codeEncodeAt_correct (!divide) _ injective raw [] legal).1
  exact ⟨phase.trans rawPhase,raw,phase.symm,rawFrame,actual⟩

theorem raw_cell_frame (divide : Bool) (j k logical physical : Nat)
    (hj : j<102) (hk : k<3) (used : (logical,physical)∈activeSlots divide k)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400)=true) (X Y : Fp) (state : State) (records : List Bool)
    (input : CodeFrame P1Life.oddWord P1Life.oddWord (rawStageCodeAt divide k (History5.historyMap base (5*j))) origin X Y state) :
    let V := Q6EndpointCell.payload divide (origin (g j logical)) (origin (s j logical)) (X,Y)
    (run (rawCell divide j physical) records state).phase=state.phase ∧
      CodeFrame P1Life.oddWord P1Life.oddWord (rawStageCodeAt divide k (History5.historyMap base (5*j))) origin V.1 V.2
        (run (rawCell divide j physical) records state) := by
  have facts := raw_stage_frame_facts P1Life.oddWord P1Life.oddWord divide j k hj hk origin ctx enabled X Y state input
  have bounds := activeSlots_bound divide k hk (logical,physical) used
  have result := rawCellWith_frame _ divide _ _ (half_law divide) (half_support divide) j physical hj bounds.2 X Y state records
    facts.clean facts.enabled facts.flag facts.rValue facts.yValue
  have controls := facts.active logical physical used
  rw [controls.1,controls.2] at result
  refine ⟨result.1,?_⟩
  exact CodeFrame.arithmetic_step P1Life.oddWord P1Life.oddWord P1Life.oddWord P1Life.oddWord _ origin X Y _ _ state _
    (rawStageCodeAt_neutral divide k hk _) (rawStageCodeAt_disjoint divide j k hj hk origin ctx)
    input result.1 result.2

theorem rawBasePacket_frame (divide : Bool) (j : Nat) (hj : j<102)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400)=true) (X Y : Fp) :
    StateTriple
      (CodeFrame P1Life.oddWord P1Life.oddWord (codeEncodeAt divide (History5.historyMap base (5*j))) origin X Y)
      (rawBasePacket divide j)
      (fun state => let V := regularPayload divide j origin (X,Y)
        CodeFrame P1Life.oddWord P1Life.oddWord (codeEncodeAt (!divide) (History5.historyMap base (5*j))) origin V.1 V.2 state) := by
  let Frame (d : Bool) (k : Nat) (V : Fp×Fp) :=
    CodeFrame P1Life.oddWord P1Life.oddWord (rawStageCodeAt d k (History5.historyMap base (5*j))) origin V.1 V.2
  have opening (d : Bool) (V : Fp×Fp) : StateTriple
      (CodeFrame P1Life.oddWord P1Life.oddWord (codeEncodeAt d (History5.historyMap base (5*j))) origin V.1 V.2)
      (onPacket j rawOpen) (Frame d 0 V) := by
    intro state records input
    exact raw_open_frame P1Life.oddWord P1Life.oddWord d j hj origin ctx V.1 V.2 state records input
  have step (d : Bool) (k logical physical : Nat) (hk : k<3)
      (used : (logical,physical)∈activeSlots d k) (V : Fp×Fp) :
      StateTriple (Frame d k V) (rawCell d j physical)
        (Frame d k (regularStep d j origin logical V)) := by
    intro state records input
    exact raw_cell_frame d j k logical physical hj hk used origin ctx enabled
      V.1 V.2 state records input
  have transfer (d : Bool) (k : Nat) (hk : k<2) (V : Fp×Fp) :
      StateTriple (Frame d k V) (onPacket j (rawTransition d k)) (Frame d (k+1) V) := by
    intro state records input
    exact raw_transition_frame P1Life.oddWord P1Life.oddWord d j k hj hk origin ctx V.1 V.2 state records input
  have closing (d : Bool) (V : Fp×Fp) : StateTriple (Frame d 2 V)
      (onPacket j rawClose)
      (CodeFrame P1Life.oddWord P1Life.oddWord (codeEncodeAt (!d) (History5.historyMap base (5*j))) origin V.1 V.2) := by
    intro state records input
    exact raw_close_frame P1Life.oddWord P1Life.oddWord d j hj origin ctx V.1 V.2 state records input
  cases divide
  · let V1 := regularStep false j origin 4 (X,Y)
    let V2 := regularStep false j origin 3 V1
    let V3 := regularStep false j origin 2 V2
    let V4 := regularStep false j origin 1 V3
    let V5 := regularStep false j origin 0 V4
    have result := (opening false (X,Y)).seq
      ((step false 0 4 4 (by decide) (by decide) (X,Y)).seq
      ((transfer false 0 (by decide) V1).seq
      ((step false 1 3 3 (by decide) (by decide) V1).seq
      ((step false 1 2 4 (by decide) (by decide) V2).seq
      ((transfer false 1 (by decide) V3).seq
      ((step false 2 1 4 (by decide) (by decide) V3).seq
      ((step false 2 0 3 (by decide) (by decide) V4).seq (closing false V5))))))))
    simpa only [rawBasePacket,regularPayload,
      Bool.false_eq_true,if_false,if_true,List.append_assoc] using result
  · let V1 := regularStep true j origin 0 (X,Y)
    let V2 := regularStep true j origin 1 V1
    let V3 := regularStep true j origin 2 V2
    let V4 := regularStep true j origin 3 V3
    let V5 := regularStep true j origin 4 V4
    have result := (opening true (X,Y)).seq
      ((step true 0 0 3 (by decide) (by decide) (X,Y)).seq
      ((step true 0 1 4 (by decide) (by decide) V1).seq
      ((transfer true 0 (by decide) V2).seq
      ((step true 1 2 4 (by decide) (by decide) V2).seq
      ((step true 1 3 3 (by decide) (by decide) V3).seq
      ((transfer true 1 (by decide) V4).seq
      ((step true 2 4 4 (by decide) (by decide) V4).seq (closing true V5))))))))
    simpa only [rawBasePacket,regularPayload,
      if_true,if_false,List.append_assoc] using result

end ECDSAAdd.Entrant.RouteA.Rolling1588
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField
  OffsetBorrowedCanonical CompressedFieldSupport
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] wires

theorem rawHalfWindow_read_support (P : Program) (support : HalfSupport P) (j active : Nat)
    (hj : j<102) (ha : active<5) :
    wires (rawHalfWindow P j active)⊆FrontierReplay1591.readSites (5*j) := by
  let W := FrontierReplay1591.readSites (5*j)
  let rebound := renameProgram (Equiv.swap (base 719) (base 760)) P
  have raw : wires P⊆W := (body_ids_support P support).trans (route_fieldIds_read j)
  have carry719 : base 719∈W := route_id_read j 719 (by
    simp only [Q6EndpointCell.ids,List.mem_append,List.mem_cons,List.not_mem_nil,
      List.mem_range'_1,or_false]
    omega)
  have host760 : base 760∈W := route_id_read j 760 (by
    simp only [Q6EndpointCell.ids,List.mem_append,List.mem_cons,List.not_mem_nil,
      List.mem_range'_1,or_false]
    omega)
  have carry : packetCarry j∈W := route_id_read j (516+2*j) (by
    simp only [Q6EndpointCell.ids,List.mem_append,List.mem_cons,List.not_mem_nil,
      List.mem_range'_1,or_false]
    omega)
  have source := (route_history_read j active ha).1
  have rebind : wires rebound⊆W := route_rename_swap_support P
    (base 719) (base 760) W raw carry719 host760
  have loanBody : (wires rebound).image (Equiv.swap (packetCarry j) (g j active))⊆W := by
    rw [←renameProgram_support]
    exact route_rename_swap_support rebound (packetCarry j) (g j active)
      W rebind carry source
  intro q used
  rcases Finset.mem_union.mp
      (ControlLoan1589.loanWindow_support (g j active) (base 2409) (packetCarry j) rebound used)
      with edge|body
  · simp only [Finset.mem_insert,Finset.mem_singleton] at edge
    rcases edge with rfl|rfl
    · exact source
    · exact route_flag_read j
  · exact loanBody body

theorem rawCell_read_support (divide : Bool) (j active : Nat) (hj : j<102) (ha : active<5) :
    wires (rawCell divide j active)⊆FrontierReplay1591.readSites (5*j) := by
  let W := FrontierReplay1591.readSites (5*j)
  have swap : wires FrontierSW1591.swapBody⊆W := by
    have old : wires FrontierSW1591.swapBody⊆
        wires (Q6EndpointCell.body true base (base 2409) (base 2409)) := by
      simp only [FrontierSW1591.swapBody,Q6EndpointCell.body,if_true,wires_append,
        Q6EndpointCell.ports_r,Q6EndpointCell.ports_y]
      exact Finset.subset_union_right
    exact old.trans (Q6EndpointCell.body_support true base (base 2409) (base 2409) W
      (route_fieldIds_read j) (route_flag_read j))
  have selected := route_selected_read_support (s j active) (base 2409) FrontierSW1591.swapBody W
    (route_history_read j active ha).2 (route_flag_read j) swap
  have half := rawHalfWindow_read_support _ (half_support divide) j active hj ha
  cases divide <;> simp only [rawCell,rawCellWith,Bool.false_eq_true,if_false,if_true,wires_append,
    Finset.union_subset_iff] at half ⊢
  · exact ⟨selected,half⟩
  · exact ⟨half,selected⟩

theorem rawBasePacket_readSites_support (divide : Bool) (j : Nat) (hj : j<102) :
    wires (rawBasePacket divide j)⊆FrontierReplay1591.readSites (5*j) := by
  have opening := onPacket_read_support j rawOpen rawOpen_support
  have closing := onPacket_read_support j rawClose rawClose_support
  have transfer (d : Bool) (k : Nat) (hk : k<2) :=
    onPacket_read_support j (rawTransition d k) (rawTransition_support d k hk)
  have cellAt (d : Bool) (active : Nat) (ha : active<5) :=
    rawCell_read_support d j active hj ha
  cases divide
  · simp only [rawBasePacket,Bool.false_eq_true,if_false,wires_append,Finset.union_subset_iff]
    exact ⟨⟨opening,⟨⟨⟨⟨⟨⟨cellAt false 4 (by decide),transfer false 0 (by decide)⟩,
      cellAt false 3 (by decide)⟩,cellAt false 4 (by decide)⟩,transfer false 1 (by decide)⟩,
      cellAt false 4 (by decide)⟩,cellAt false 3 (by decide)⟩⟩,closing⟩
  · simp only [rawBasePacket,if_true,wires_append,Finset.union_subset_iff]
    exact ⟨⟨opening,⟨⟨⟨⟨⟨⟨cellAt true 3 (by decide),cellAt true 4 (by decide)⟩,
      transfer true 0 (by decide)⟩,cellAt true 4 (by decide)⟩,cellAt true 3 (by decide)⟩,
      transfer true 1 (by decide)⟩,cellAt true 4 (by decide)⟩⟩,closing⟩

theorem rawBasePacket_read_support (divide : Bool) (j : Nat) (hj : j<102) :
    wires (rawBasePacket divide j)⊆NewHistory5.groupReadSites base (base 2400)
      (base 2409) (base 2410) (5*j) ∪ {base 2312} :=
  (rawBasePacket_readSites_support divide j hj).trans (FrontierReplay1591.readSites_sub (5*j))

end ECDSAAdd.Entrant.RouteA.Rolling1588
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField OffsetBorrowedCanonical CompressedFieldSupport
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] run wires

theorem rawBasePacket_replay_frame (divide : Bool) (j : Nat) (hj : j<102)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400)=true) (X Y : Fp) :
    StateTriple
      (CodeFrame P1Life.oddWord P1Life.oddWord (codeEncodeAt divide (History5.historyMap base (5*j))) origin X Y)
      (rawBasePacket divide j)
      (fun state => let V := directionalPayload (!divide) (mixedTranscriptControls origin (base 2400) (Replay5.letters j)) (X,Y)
        CodeFrame P1Life.oddWord P1Life.oddWord (codeEncodeAt (!divide) (History5.historyMap base (5*j))) origin V.1 V.2 state) := by
  simpa only [regularPayload_eq divide j hj origin enabled] using
    rawBasePacket_frame divide j hj origin ctx enabled X Y

theorem rawBasePacket_cut_frame (divide : Bool) (j : Nat) (first : 1≤j) (hj : j<102)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400)=true) (X Y : Fp) :
    StateTriple (CutFrame P1Life.oddWord P1Life.oddWord (if divide then j else j+1) origin X Y) (rawBasePacket divide j)
      (fun state => let V := directionalPayload (!divide) (mixedTranscriptControls origin (base 2400) (Replay5.letters j)) (X,Y)
        CutFrame P1Life.oddWord P1Life.oddWord (if divide then j+1 else j) origin V.1 V.2 state) := by
  have nonzero : j≠0 := by omega
  cases divide
  · intro state records input
    apply cut_window_frame P1Life.oddWord P1Life.oddWord P1Life.oddWord P1Life.oddWord (j+1) j j hj origin X Y _ _ (rawBasePacket false j)
      (otherEncodeCut_step base j 102).symm
      (otherEncodeCut_body_disjoint (j+1) j hj origin ctx _
        (rawBasePacket_read_support false j hj)) _ state records input
    intro current tape frame
    have normalized : CodeFrame P1Life.oddWord P1Life.oddWord (codeEncodeAt false (History5.historyMap base (5*j)))
        origin X Y current := by
      simpa [encodeGroup,nonzero,show ¬j+1≤j from by omega] using frame
    simpa [encodeGroup,nonzero,show ¬j+1≤j from by omega] using
      rawBasePacket_replay_frame false j hj origin ctx enabled X Y current tape normalized
  · intro state records input
    apply cut_window_frame P1Life.oddWord P1Life.oddWord P1Life.oddWord P1Life.oddWord j (j+1) j hj origin X Y _ _ (rawBasePacket true j)
      (otherEncodeCut_step base j 102)
      (otherEncodeCut_body_disjoint j j hj origin ctx _
        (rawBasePacket_read_support true j hj)) _ state records input
    intro current tape frame
    have normalized : CodeFrame P1Life.oddWord P1Life.oddWord (codeEncodeAt true (History5.historyMap base (5*j)))
        origin X Y current := by
      simpa [encodeGroup,nonzero,show ¬j+1≤j from by omega] using frame
    simpa [encodeGroup,nonzero,show ¬j+1≤j from by omega] using
      rawBasePacket_replay_frame true j hj origin ctx enabled X Y current tape normalized

/-- The fully decoded packet has the frame law of the regular packet (`packet_cut_frame`). -/
theorem rawPacket_cut_frame (divide : Bool) (j : Nat) (first : 1≤j) (hj : j<102)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400)=true) (X Y : Fp) :
    StateTriple (CutFrame P1Life.oddWord P1Life.oddWord (if divide then j else j+1) origin X Y) (rawPacket divide j)
      (fun state => let V := directionalPayload (!divide) (mixedTranscriptControls origin (base 2400) (Replay5.letters j)) (X,Y)
        CutFrame P1Life.oddWord P1Life.oddWord (if divide then j+1 else j) origin V.1 V.2 state) := by
  intro state records input
  have raw := rawBasePacket_cut_frame divide j first hj origin ctx enabled X Y state records input
  have same := Replay5.placed_eq (Placement5.pi j) (rawBasePacket divide j)
    (fun q hq => Placement5.pi_outside j q hj hq) state records
    (cutFrame_zero_region P1Life.oddWord P1Life.oddWord _ origin ctx X Y state input)
    (cutFrame_zero_region P1Life.oddWord P1Life.oddWord _ origin ctx _ _ _ raw.2)
  change run (rawPacket divide j) records state=run (rawBasePacket divide j) records state at same
  rw [same]
  exact raw

end ECDSAAdd.Entrant.RouteA.Rolling1588
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed
open ECDSAAdd.Entrant.Rolling1588

theorem rawCellWith_measure (c : Stair44Resources.Cost) (divide : Bool) (P : Program) (j active hole : Nat) :
    c.measure (rawCellWith divide P j active)=c.measure (cellWith divide P j active hole) := by
  cases divide <;> simp only [rawCellWith,cellWith,rawHalfWindow,halfWindowWith,ControlLoan1589.loanWindow,
    c.append,c.rename,if_true,if_false,Bool.false_eq_true]

theorem rawCell_measure (c : Stair44Resources.Cost) (divide : Bool) (j active hole : Nat) :
    c.measure (rawCell divide j active)=c.measure (cell divide j active hole) := by
  have shape : cell divide j active hole=cellWith divide (P1Life.half (base 760) divide base (base 2409)) j active hole := by
    cases divide <;> rfl
  rw [shape]
  exact rawCellWith_measure c divide _ j active hole

/-- Every cost of a fully decoded packet is that of the regular packet minus the shortened
codec pair `d3short`/`e3short`. -/
theorem rawPacket_measure (c : Stair44Resources.Cost) (divide : Bool) (j : Nat) (regular : divide=true → j≠84) :
    c.measure (rawPacket divide j)+c.measure d3short+c.measure e3short=c.measure (packet divide j) := by
  have h3 := rawCell_measure c divide j 3 2
  have h4 := rawCell_measure c divide j 4 2
  cases divide
  · simp only [rawPacket,packet,c.rename,rawBasePacket,basePacket,onPacket,c.append,rawOpen,rawClose,
      rawTransition,bridge5,bridge7inv,stageOpen,stageClose,if_true,if_false,Bool.false_eq_true,
      show ¬(1:Nat)=0 from by decide] at h3 h4 ⊢
    omega
  · have nonterminal : j≠84 := regular rfl
    simp only [rawPacket,packet,c.rename,rawBasePacket,basePacket,onPacket,c.append,rawOpen,rawClose,
      rawTransition,bridge7,bridge5,stageOpen,stageClose,if_true,if_false,if_neg nonterminal,
      show ¬(1:Nat)=0 from by decide] at h3 h4 ⊢
    omega

theorem codec_short_counts :
    toffoliCount d3short+toffoliCount e3short=5 ∧ measurementCount d3short+measurementCount e3short=1 ∧
      Challenge.gateSlots d3short+Challenge.gateSlots e3short=223 := by
  decide +kernel

end ECDSAAdd.Entrant.RouteA.Rolling1588
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] wires

/-- `basePacket` without the terminal `dend` cell of the division packet 84 (all five cells regular). -/
def regularBasePacket (divide : Bool) (j : Nat) : Program :=
  onPacket j (dp ++ ParityCodec5New.untwist) ++
    (if divide then
      cell true j 3 2 ++ cell true j 4 2 ++ onPacket j bridge7 ++
      cell true j 4 2 ++ cell true j 3 2 ++ onPacket j bridge5 ++
      cell true j 4 2
    else
      cell false j 4 2 ++ onPacket j bridge5 ++
      cell false j 3 2 ++ cell false j 4 2 ++ onPacket j bridge7inv ++
      cell false j 4 2 ++ cell false j 3 2) ++
    onPacket j (ParityCodec5New.twist ++ ep)

theorem basePacket_regular (divide : Bool) (j : Nat) (regular : divide=true → j≠84) :
    basePacket divide j=regularBasePacket divide j := by
  cases divide
  · simp only [basePacket,regularBasePacket,Bool.false_eq_true,if_false]
  · simp only [basePacket,regularBasePacket,if_true,if_neg (regular rfl)]

theorem rawPacket_measure_regular (c : Stair44Resources.Cost) (divide : Bool) (j : Nat) :
    c.measure (rawPacket divide j)+c.measure d3short+c.measure e3short=
      c.measure (regularBasePacket divide j) := by
  have h3 := rawCell_measure c divide j 3 2
  have h4 := rawCell_measure c divide j 4 2
  cases divide
  · simp only [rawPacket,c.rename,rawBasePacket,regularBasePacket,onPacket,c.append,rawOpen,rawClose,
      rawTransition,bridge5,bridge7inv,stageOpen,stageClose,if_true,if_false,Bool.false_eq_true,
      show ¬(1:Nat)=0 from by decide] at h3 h4 ⊢
    omega
  · simp only [rawPacket,c.rename,rawBasePacket,regularBasePacket,onPacket,c.append,rawOpen,rawClose,
      rawTransition,bridge7,bridge5,stageOpen,stageClose,if_true,if_false,
      show ¬(1:Nat)=0 from by decide] at h3 h4 ⊢
    omega

theorem loanWindow_wires_mono (g f c h : Wire) (X Y : Program)
    (sub : (wires X).image (Equiv.swap c g)⊆insert h ((wires Y).image (Equiv.swap c g))) :
    wires (ControlLoan1589.loanWindow g f c X)⊆insert h (wires (ControlLoan1589.loanWindow g f c Y)) := by
  intro q hq
  simp only [ControlLoan1589.loanWindow,wires_append,renameProgram_support,Finset.mem_union] at hq ⊢
  rcases hq with (h1|h2)|h3
  · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl h1))))
  · rcases Finset.mem_insert.mp (sub h2) with e|m
    · exact Finset.mem_insert.mpr (Or.inl e)
    · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr m))))
  · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr h3))

theorem rawHalfWindow_wires (P : Program) (support : HalfSupport P) (j active : Nat)
    (hj : j<102) (ha : active<5) :
    wires (rawHalfWindow P j active)⊆insert (base 760) (wires (halfWindowWith P j active 2)) := by
  apply loanWindow_wires_mono
  intro q hq
  rw [renameProgram_support,Finset.image_image] at hq
  rw [renameProgram_support,Finset.image_image]
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  have c760 : packetCarry j≠base 760 := HostOB5.host_ne _ _ (by omega)
  have g760 : g j active≠base 760 := HostOB5.host_ne _ _ (by omega)
  by_cases e : p=base 719
  · subst e
    apply Finset.mem_insert.mpr
    left
    simp only [Function.comp_apply,Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne c760.symm g760.symm
  · have p760 : p≠base 760 := fun h => host760_free P support (h ▸ hp)
    have pHole : p≠s j 2 := by
      intro h
      apply body_history_free P support (1028+5*j+2) (Or.inr ⟨by omega,by omega⟩)
      rw [show base (1028+5*j+2)=s j 2 from rfl,← h]
      exact hp
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    refine ⟨p,hp,?_⟩
    simp only [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne e p760,
      Equiv.swap_apply_of_ne_of_ne e pHole]

theorem rawCell_wires (divide : Bool) (j active : Nat) (hj : j<102) (ha : active<5) :
    wires (rawCell divide j active)⊆insert (base 760) (wires (cell divide j active 2)) := by
  have shape : cell divide j active 2=cellWith divide (P1Life.half (base 760) divide base (base 2409)) j active 2 := by
    cases divide <;> rfl
  rw [shape]
  have half := rawHalfWindow_wires _ (half_support divide) j active hj ha
  intro q hq
  cases divide <;> simp only [rawCell,rawCellWith,cellWith,Bool.false_eq_true,if_false,if_true,
    wires_append,Finset.mem_union] at hq ⊢
  · rcases hq with h1|h2
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ h1)
    · rcases Finset.mem_insert.mp (half h2) with e|m
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ m)
  · rcases hq with h1|h2
    · rcases Finset.mem_insert.mp (half h1) with e|m
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ m)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ h2)

theorem onPacket_wires_mono (j : Nat) (P Q R : Program) (sub : wires P⊆wires Q∪wires R) :
    wires (onPacket j P)⊆wires (onPacket j Q)∪wires (onPacket j R) := by
  simp only [onPacket,renameProgram_support,← Finset.image_union]
  exact Finset.image_subset_image sub

theorem rawOpen_wires (divide : Bool) :
    wires rawOpen⊆wires (dp++ParityCodec5New.untwist)∪wires (if divide then bridge7 else bridge7inv) := by
  cases divide <;> decide +kernel
theorem rawClose_wires (divide : Bool) :
    wires rawClose⊆wires (ParityCodec5New.twist++ep)∪wires (if divide then bridge7 else bridge7inv) := by
  cases divide <;> decide +kernel
theorem rawBasePacket_wires (divide : Bool) (j : Nat) (hj : j<102) :
    wires (rawBasePacket divide j)⊆insert (base 760) (wires (regularBasePacket divide j)) := by
  have c3 := rawCell_wires divide j 3 hj (by decide)
  have c4 := rawCell_wires divide j 4 hj (by decide)
  have o := onPacket_wires_mono j _ _ _ (rawOpen_wires divide)
  have cl := onPacket_wires_mono j _ _ _ (rawClose_wires divide)
  have pure (P Q : Program) (h : wires P⊆wires Q) : wires (onPacket j P)⊆wires (onPacket j Q) := by
    simp only [onPacket,renameProgram_support]
    exact Finset.image_subset_image h
  cases divide
  · have t0 := pure (rawTransition false 0) bridge5 (by decide +kernel)
    have t1 := pure (rawTransition false 1) bridge7inv (by decide +kernel)
    simp only [Bool.false_eq_true,if_false] at o cl
    simp only [rawBasePacket,regularBasePacket,wires_append,Bool.false_eq_true,if_false]
    generalize wires (onPacket j rawOpen)=A0 at *
    generalize wires (onPacket j rawClose)=A1 at *
    generalize wires (onPacket j (rawTransition false 0))=A2 at *
    generalize wires (onPacket j (rawTransition false 1))=A3 at *
    generalize wires (rawCell false j 3)=A4 at *
    generalize wires (rawCell false j 4)=A5 at *
    generalize wires (onPacket j (dp++ParityCodec5New.untwist))=B0 at *
    generalize wires (onPacket j (ParityCodec5New.twist++ep))=B1 at *
    generalize wires (onPacket j bridge5)=B2 at *
    generalize wires (onPacket j bridge7inv)=B3 at *
    generalize wires (cell false j 3 2)=B4 at *
    generalize wires (cell false j 4 2)=B5 at *
    intro q hq
    have h0 := @o q
    have h1 := @cl q
    have h2 := @t0 q
    have h3 := @t1 q
    have h4 := @c3 q
    have h5 := @c4 q
    simp only [Finset.mem_union,Finset.mem_insert] at hq h0 h1 h2 h3 h4 h5 ⊢
    rcases hq with ((h|((((((h|h)|h)|h)|h)|h)|h))|h)
    all_goals first
      | exact (h0 h).elim (fun x => by simp only [x,true_or,or_true]) (fun x => by simp only [x,true_or,or_true])
      | exact (h1 h).elim (fun x => by simp only [x,true_or,or_true]) (fun x => by simp only [x,true_or,or_true])
      | exact (by simp only [h2 h,true_or,or_true])
      | exact (by simp only [h3 h,true_or,or_true])
      | exact (h4 h).elim (fun x => Or.inl x) (fun x => by simp only [x,true_or,or_true])
      | exact (h5 h).elim (fun x => Or.inl x) (fun x => by simp only [x,true_or,or_true])
  · have t0 := pure (rawTransition true 0) bridge7 (by decide +kernel)
    have t1 := pure (rawTransition true 1) bridge5 (by decide +kernel)
    simp only [if_true] at o cl
    simp only [rawBasePacket,regularBasePacket,wires_append,if_true]
    generalize wires (onPacket j rawOpen)=A0 at *
    generalize wires (onPacket j rawClose)=A1 at *
    generalize wires (onPacket j (rawTransition true 0))=A2 at *
    generalize wires (onPacket j (rawTransition true 1))=A3 at *
    generalize wires (rawCell true j 3)=A4 at *
    generalize wires (rawCell true j 4)=A5 at *
    generalize wires (onPacket j (dp++ParityCodec5New.untwist))=B0 at *
    generalize wires (onPacket j (ParityCodec5New.twist++ep))=B1 at *
    generalize wires (onPacket j bridge5)=B2 at *
    generalize wires (onPacket j bridge7)=B3 at *
    generalize wires (cell true j 3 2)=B4 at *
    generalize wires (cell true j 4 2)=B5 at *
    intro q hq
    have h0 := @o q
    have h1 := @cl q
    have h2 := @t0 q
    have h3 := @t1 q
    have h4 := @c3 q
    have h5 := @c4 q
    simp only [Finset.mem_union,Finset.mem_insert] at hq h0 h1 h2 h3 h4 h5 ⊢
    rcases hq with ((h|((((((h|h)|h)|h)|h)|h)|h))|h)
    all_goals first
      | exact (h0 h).elim (fun x => by simp only [x,true_or,or_true]) (fun x => by simp only [x,true_or,or_true])
      | exact (h1 h).elim (fun x => by simp only [x,true_or,or_true]) (fun x => by simp only [x,true_or,or_true])
      | exact (by simp only [h2 h,true_or,or_true])
      | exact (by simp only [h3 h,true_or,or_true])
      | exact (h4 h).elim (fun x => Or.inl x) (fun x => by simp only [x,true_or,or_true])
      | exact (h5 h).elim (fun x => Or.inl x) (fun x => by simp only [x,true_or,or_true])

theorem shifted_fixes_760 (j : Nat) (hj : j<102) : shifted (Placement5.pi j) (base 760)=base 760 := by
  rw [shifted_base,Placement5.pi_outside j 760 hj (by
    unfold Placement5.zeroRegion Placement5.workRegion Placement5.holeRegion; omega)]

theorem rawPacket_wires (divide : Bool) (j : Nat) (hj : j<102) :
    wires (rawPacket divide j)⊆insert (base 760)
      (wires (renameProgram (shifted (Placement5.pi j)) (regularBasePacket divide j))) := by
  intro q hq
  rw [rawPacket,renameProgram_support] at hq
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  rcases Finset.mem_insert.mp (rawBasePacket_wires divide j hj hp) with e|m
  · subst e
    apply Finset.mem_insert.mpr
    left
    exact shifted_fixes_760 j hj
  · exact Finset.mem_insert_of_mem (by rw [renameProgram_support]; exact Finset.mem_image_of_mem _ m)

end ECDSAAdd.Entrant.RouteA.Rolling1588
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField
open ECDSAAdd.Entrant.Rolling1588
attribute [local irreducible] wires

/-! The regular packets never touch the retired carry `base 760` (so the fully decoded packets
may host their carry there). -/

private theorem r760_rename_free (f : Wire→Wire) (hf : Function.Injective f)
    (P : Program) (a b : Wire) (mapped : f a=b) (free : a∉wires P) :
    b∉wires (renameProgram f P) := by
  rw [renameProgram_support]
  intro used
  obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp used
  exact free (hf (eq.trans mapped.symm) ▸ hq)

private theorem r760_selected_free (source flag q : Wire) (P : Program)
    (sourceAway : q≠source) (flagAway : q≠flag) (free : q∉wires P) :
    q∉wires (SW.selW source flag P) := by
  simpa [SW.selW,wires_append,wires,Instr.wires,correctionWires,
    sourceAway,flagAway] using free

private theorem r760_swap_free : base 760∉wires FrontierSW1591.swapBody := by
  intro used
  have member := swapRegisters_wires (base 2409) (balancedSharedPorts base (base 2409)).r
    (balancedSharedPorts base (base 2409)).y
    (by simp [balancedSharedPorts_r,balancedSharedPorts_y,wireBlock]) used
  simp only [List.mem_toFinset,List.mem_cons,List.mem_append,balancedSharedPorts_r,
    balancedSharedPorts_y,wireBlock,List.mem_map,List.mem_range'_1,base_injective.eq_iff] at member
  omega

private theorem r760_halfWindow_free (divide : Bool) (j active : Nat)
    (hj : j<102) (ha : active<5) : base 760∉wires (halfWindow divide j active 2) := by
  let P := P1Life.half (base 760) divide base (base 2409)
  let rebound := renameProgram (Equiv.swap (base 719) (s j 2)) P
  have fixHole : Equiv.swap (base 719) (s j 2) (base 760)=base 760 :=
    Equiv.swap_apply_of_ne_of_ne (HostOB5.host_ne _ _ (by omega)) (HostOB5.host_ne _ _ (by omega))
  have no760 : base 760∉wires rebound :=
    r760_rename_free _ (Equiv.swap (base 719) (s j 2)).injective P (base 760) (base 760)
      fixHole (host760_free P (half_support divide))
  have awayG : base 760≠g j active := HostOB5.host_ne _ _ (by omega)
  have awayC : base 760≠packetCarry j := HostOB5.host_ne _ _ (by omega)
  have fixed : Equiv.swap (packetCarry j) (g j active) (base 760)=base 760 :=
    Equiv.swap_apply_of_ne_of_ne awayC awayG
  have mid := r760_rename_free _ (Equiv.swap (packetCarry j) (g j active)).injective rebound
    (base 760) (base 760) fixed no760
  intro used
  rcases Finset.mem_union.mp
      (ControlLoan1589.loanWindow_support (g j active) (base 2409) (packetCarry j) rebound used)
      with edge|body
  · simp only [Finset.mem_insert,Finset.mem_singleton] at edge
    exact edge.elim awayG (by decide)
  · exact mid (by simpa only [renameProgram_support] using body)

private theorem r760_cell_free (divide : Bool) (j active : Nat)
    (hj : j<102) (ha : active<5) : base 760∉wires (cell divide j active 2) := by
  have half := r760_halfWindow_free divide j active hj ha
  have swap := r760_selected_free (s j active) (base 2409) (base 760) FrontierSW1591.swapBody
    (HostOB5.host_ne _ _ (by omega)) (by decide) r760_swap_free
  cases divide <;> simp only [cell,Bool.false_eq_true,if_false,if_true,wires_append,
    Finset.mem_union,not_or]
  · exact ⟨swap,half⟩
  · exact ⟨half,swap⟩

private theorem r760_onPacket_free (j : Nat) (hj : j<102) (P : Program)
    (support : wires P⊆Finset.range 10) : base 760∉wires (onPacket j P) := by
  rw [onPacket,renameProgram_support]
  intro used
  obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp used
  have bound := Finset.mem_range.mp (support hi)
  have site : MeasuredCodec5.label (History5.historyMap base (5*j)) i=
      History5.historyMap base (5*j) ⟨i,bound⟩ := by
    simp only [MeasuredCodec5.label,dif_pos bound]
  rw [site] at eq
  have same := base_injective (eq.trans (rfl : base 760=base 760))
  unfold History5.historyId at same
  split_ifs at same <;> omega

theorem regularBasePacket_760_free (divide : Bool) (j : Nat) (hj : j<102) :
    base 760∉wires (regularBasePacket divide j) := by
  have opening := r760_onPacket_free j hj (dp++ParityCodec5New.untwist) stageOpen_support
  have closing := r760_onPacket_free j hj (ParityCodec5New.twist++ep) stageClose_support
  have b7 := r760_onPacket_free j hj bridge7 (stageTransition_support true 0 (by decide))
  have b5 := r760_onPacket_free j hj bridge5 (stageTransition_support true 1 (by decide))
  have b7i := r760_onPacket_free j hj bridge7inv (stageTransition_support false 1 (by decide))
  have cellAt (k : Nat) (hk : k<5) := r760_cell_free divide j k hj hk
  cases divide <;> simp only [regularBasePacket,Bool.false_eq_true,if_false,if_true,wires_append,
    Finset.mem_union,not_or]
  all_goals repeat' apply And.intro
  all_goals first
    | exact opening
    | exact closing
    | exact b7
    | exact b5
    | exact b7i
    | exact cellAt 3 (by decide)
    | exact cellAt 4 (by decide)

theorem regularPacket_760_free (divide : Bool) (j : Nat) (hj : j<102) :
    base 760∉wires (renameProgram (shifted (Placement5.pi j)) (regularBasePacket divide j)) :=
  r760_rename_free _ (shifted (Placement5.pi j)).injective _ _ _
    (shifted_fixes_760 j hj) (regularBasePacket_760_free divide j hj)

end ECDSAAdd.Entrant.RouteA.Rolling1588
end

section
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.RouteA.Rolling1588
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 BalancedField
open ECDSAAdd.Entrant.Rolling1588

theorem rawHalfWindow_physical (P : Program) (hp : GatePhysical P)
    (j active : Nat) (hj : j<102) (ha : active<5) : GatePhysical (rawHalfWindow P j active) := by
  apply ControlLoan1589.loanWindow_physical
  · exact HostOB5.host_ne _ _ (by omega)
  · exact gatePhysical_rename _ (Equiv.swap (base 719) (base 760)).injective _ hp

theorem rawCell_physical (divide : Bool) (j active : Nat) (hj : j<102) (ha : active<5) :
    GatePhysical (rawCell divide j active) := by
  have half := rawHalfWindow_physical _ (route_body_physical divide) j active hj ha
  have swap := route_selected_physical (s j active) (base 2409) FrontierSW1591.swapBody
    (HostOB5.host_ne _ _ (by omega)) route_swap_physical
  cases divide <;> simp only [rawCell,rawCellWith,Bool.false_eq_true,if_false,if_true,gatePhysical_append]
  · exact ⟨swap,half⟩
  · exact ⟨half,swap⟩

theorem raw_codec_physical : GatePhysical rawOpen ∧ GatePhysical rawClose ∧
    ∀divide k,k<2→GatePhysical (rawTransition divide k) := by
  refine ⟨?_,?_,?_⟩
  · apply physicalGateCheck_correct
    decide +kernel
  · apply physicalGateCheck_correct
    decide +kernel
  · intro divide k hk
    apply physicalGateCheck_correct
    cases divide <;> interval_cases k <;> decide +kernel

theorem rawBasePacket_physical (divide : Bool) (j : Nat) (hj : j<102) :
    GatePhysical (rawBasePacket divide j) := by
  have opening := onPacket_physical j hj rawOpen rawOpen_support raw_codec_physical.1
  have closing := onPacket_physical j hj rawClose rawClose_support raw_codec_physical.2.1
  have transfer (d : Bool) (k : Nat) (hk : k<2) :=
    onPacket_physical j hj (rawTransition d k) (rawTransition_support d k hk)
      (raw_codec_physical.2.2 d k hk)
  have cellAt (k : Nat) (hk : k<5) := rawCell_physical divide j k hj hk
  cases divide <;> simp only [rawBasePacket,Bool.false_eq_true,if_false,if_true,gatePhysical_append]
  all_goals repeat' apply And.intro
  all_goals first
    | exact opening
    | exact closing
    | exact transfer false 0 (by decide)
    | exact transfer false 1 (by decide)
    | exact transfer true 0 (by decide)
    | exact transfer true 1 (by decide)
    | exact cellAt 3 (by decide)
    | exact cellAt 4 (by decide)

theorem rawPacket_physical (divide : Bool) (j : Nat) (hj : j<102) :
    GatePhysical (rawPacket divide j) :=
  gatePhysical_rename _ (shifted (Placement5.pi j)).injective _ (rawBasePacket_physical divide j hj)

/-- Renaming only reads the renaming on the program's own wires. -/
theorem renameProgram_congr_on (f g : Wire → Wire) (P : Program) (h : ∀q∈wires P,f q=g q) :
    renameProgram f P=renameProgram g P := by
  induction P with
  | nil => rfl
  | cons i P ih =>
    have tail : ∀q∈wires P,f q=g q := fun q hq => h q (by
      simp only [wires,Finset.mem_union]; exact Or.inr hq)
    have head : ∀q∈i.wires,f q=g q := fun q hq => h q (by
      simp only [wires,Finset.mem_union]; exact Or.inl hq)
    have rest := ih tail
    simp only [renameProgram,List.map_cons] at rest ⊢
    rw [rest]
    congr 1
    cases i with
    | X t => simp only [renameInstr,head t (by simp [Instr.wires])]
    | CX a b => simp only [renameInstr,head a (by simp [Instr.wires]),head b (by simp [Instr.wires])]
    | CCX a b c => simp only [renameInstr,head a (by simp [Instr.wires]),head b (by simp [Instr.wires]),
        head c (by simp [Instr.wires])]
    | measureX t c0 c1 =>
      have corr (cs : List Correction) (hc : ∀q∈correctionWires cs,f q=g q) :
          cs.map (renameCorrection f)=cs.map (renameCorrection g) := by
        induction cs with
        | nil => rfl
        | cons c cs ihc =>
          have hcs : ∀q∈correctionWires cs,f q=g q := fun q hq => hc q (by
            cases c <;> simp [correctionWires,hq])
          simp only [List.map_cons,ihc hcs]
          congr 1
          cases c with
          | Z a => simp only [renameCorrection,hc a (by simp [correctionWires])]
          | CZ a b => simp only [renameCorrection,hc a (by simp [correctionWires]),hc b (by simp [correctionWires])]
      simp only [renameInstr,head t (by simp [Instr.wires]),
        corr c0 (fun q hq => head q (by simp [Instr.wires,hq])),
        corr c1 (fun q hq => head q (by simp [Instr.wires,hq]))]

end ECDSAAdd.Entrant.RouteA.Rolling1588
end

-- ==== end RawPacket ====

-- ==== begin SquareOdd (Rossnkama 92e58eea), folded into MainQ1 ====
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Arithmetic.MappedCompressed

/-! Generic: renaming that may merge wires, as long as no gate writes a merged wire. -/
namespace ECDSAAdd.Entrant.SquareOdd
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false

/-- The wire an instruction writes (the measured wire for `measureX`). -/
def tgt : Instr → Wire
  | .X t => t
  | .CX _ t => t
  | .CCX _ _ t => t
  | .measureX t _ _ => t

theorem pullState_write_at (f : Wire → Wire) (t : Wire) (ht : ∀ q, f q = f t → q = t)
    (ph : Bool) (bits : BasisState) (v : Bool) :
    pullState f ⟨ph, writeBit bits (f t) v⟩ = ⟨ph, writeBit (fun j => bits (f j)) t v⟩ := by
  unfold pullState
  congr 1
  funext j
  simp only [writeBit, Function.update]
  by_cases h : j = t
  · subst h; simp
  · have hne : f j ≠ f t := fun e => h (ht j e)
    simp [h, hne]

theorem pullState_measure_at (f : Wire → Wire) (t : Wire) (ht : ∀ q, f q = f t → q = t)
    (c0 c1 : List Correction) (m : Bool) (s : State) :
    pullState f (measureAndCorrect (f t)
      (c0.map (renameCorrection f)) (c1.map (renameCorrection f)) m s) =
      measureAndCorrect t c0 c1 m (pullState f s) := by
  cases m <;> simp only [measureAndCorrect, Bool.false_eq_true, if_false, if_true]
  all_goals
    rw [pullState_correct, pullState_write_at f t ht]
    rfl

/-- Renaming may merge wires as long as every written wire has a singleton preimage. -/
theorem run_rename_at (f : Wire → Wire) (p : Program)
    (hp : ∀ i ∈ p, ∀ q, f q = f (tgt i) → q = tgt i) (m : List Bool) (s : State) :
    pullState f (run (renameProgram f p) m s) = run p m (pullState f s) := by
  induction p generalizing m s with
  | nil => rfl
  | cons i p ih =>
    have hi := hp i (by simp)
    have ht : ∀ j ∈ p, ∀ q, f q = f (tgt j) → q = tgt j := fun j hj => hp j (List.mem_cons_of_mem _ hj)
    cases i <;> simp only [tgt] at hi <;> simp only [renameProgram, List.map_cons, renameInstr, run]
    all_goals change pullState f (run (renameProgram f p) _ _) = _
    all_goals rw [ih ht]
    all_goals first
      | rw [pullState_write_at f _ hi]; rfl
      | rw [pullState_measure_at f _ hi]

theorem renameProgram_append' (f : Wire → Wire) (p q : Program) :
    renameProgram f (p ++ q) = renameProgram f p ++ renameProgram f q := by
  simp [renameProgram]

theorem rename_copyRegister (f : Wire → Wire) (c : Wire) (src dst : List Wire) :
    renameProgram f (copyRegister (some c) src dst) = copyRegister (some (f c)) (src.map f) (dst.map f) := by
  induction src generalizing dst with
  | nil => cases dst <;> rfl
  | cons a src ih =>
    cases dst with
    | nil => rfl
    | cons b dst =>
      simp only [copyRegister, List.map_cons, copyGate]
      rw [renameProgram_append', ← ih dst]
      rfl

theorem rename_eraseMask (f : Wire → Wire) (c : Wire) (src dst : List Wire) :
    renameProgram f (eraseMask c src dst) = eraseMask (f c) (src.map f) (dst.map f) := by
  induction src generalizing dst with
  | nil => cases dst <;> rfl
  | cons a src ih =>
    cases dst with
    | nil => rfl
    | cons b dst =>
      simp only [eraseMask, List.map_cons]
      change renameInstr f _ :: renameProgram f (eraseMask c src dst) = _
      rw [ih dst]
      rfl

theorem copyRegister_tgt (c : Wire) (src dst : List Wire) :
    ∀ i ∈ copyRegister (some c) src dst, tgt i ∈ dst := by
  induction src generalizing dst with
  | nil => cases dst <;> simp [copyRegister]
  | cons a src ih =>
    cases dst with
    | nil => simp [copyRegister]
    | cons b dst =>
      intro i hi
      simp only [copyRegister, copyGate, List.singleton_append, List.mem_cons] at hi
      rcases hi with rfl | hi
      · simp [tgt]
      · exact List.mem_cons_of_mem _ (ih dst i hi)

theorem eraseMask_tgt (c : Wire) (src dst : List Wire) :
    ∀ i ∈ eraseMask c src dst, tgt i ∈ dst := by
  induction src generalizing dst with
  | nil => cases dst <;> simp [eraseMask]
  | cons a src ih =>
    cases dst with
    | nil => simp [eraseMask]
    | cons b dst =>
      intro i hi
      simp only [eraseMask, List.mem_cons] at hi
      rcases hi with rfl | hi
      · simp [tgt]
      · exact List.mem_cons_of_mem _ (ih dst i hi)

/-- A program changes only the wires it writes. -/
theorem run_keeps_untargeted (p : Program) (m : List Bool) (s : State) (w : Wire)
    (hw : ∀ i ∈ p, tgt i ≠ w) : (run p m s).basis w = s.basis w := by
  induction p generalizing m s with
  | nil => rfl
  | cons i p ih =>
    have hi := hw i (by simp)
    have hp : ∀ j ∈ p, tgt j ≠ w := fun j hj => hw j (List.mem_cons_of_mem _ hj)
    have hne : w ≠ tgt i := Ne.symm hi
    cases i <;> simp only [tgt] at hne <;> simp only [run] <;> rw [ih _ _ hp] <;>
      simp [measureAndCorrect, writeBit, Function.update, hne]


/-! ## The aliased square core -/

open Secp256k1 Arithmetic.CuccaroStreamedSquareWideLayout ControlledPointLayout StairSquareContract
  StairSquareAssembly PDSplitLeafSquare
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open private withSplitPark_correct cfgA_geom cfgC_geom cfg128_zeros cfgC_zeros e0_dis_bodyA e0_dis_bodyC eU_zero_of_prod0 prod_eq_of_take256 state_eq_of_out parkHostsA8 parkHostsA8_length parkHostsA8_sub perm_fixes_allowed withSplitPark_support_aux rename_wires_pad from ECDSAAdd.Submission.Entrant.MainP1

/-- The square's input register with bit 0 read from the generic flag `G0`. -/
def srcA : List Wire := G0 :: K0.core.low.tail
/-- A fresh wire (no square wire is `≥ 20000`), used only in the proofs. -/
def tW : Wire := 30000
def srcT : List Wire := tW :: K0.core.low.tail
def cfgAo : SplitCfg := { cfgA with src := srcA }
def cfgAt : SplitCfg := { cfgA with src := srcT }
def parkA8 : List Wire := (ParkCopy.hosts E0).take 7 ++ [ControlLoan1589BFFold.eU K0]
theorem parkA8_eq : parkA8 = parkHostsA8 := rfl
/-- Branch A of the square, reading bit 0 of its input from `G0`. -/
def brAo : Program := withSplitPark cfgAo 120 parkA8 bodyA
def brAt : Program := withSplitPark cfgAt 120 parkA8 bodyA

theorem low_eq : K0.core.low = List.range' 258 128 := by decide +kernel
theorem G0_val : G0 = 4113 := by decide +kernel
theorem cfgAt_valid : CfgValid cfgAt :=
  ⟨cfgA_valid.hn, cfgA_valid.realNd, cfgA_valid.realLt, cfgA_valid.realAllowed, cfgA_valid.bankLen,
    cfgA_valid.dstLen, cfgA_valid.sLen, cfgA_valid.tLen, cfgA_valid.z4Len, cfgA_valid.carryLen,
    cfgA_valid.padLen, cfgA_valid.t1Len, cfgA_valid.t2Len, cfgA_valid.t5Len⟩

theorem cfgAo_valid : CfgValid cfgAo :=
  ⟨cfgA_valid.hn, cfgA_valid.realNd, cfgA_valid.realLt, cfgA_valid.realAllowed, cfgA_valid.bankLen,
    cfgA_valid.dstLen, cfgA_valid.sLen, cfgA_valid.tLen, cfgA_valid.z4Len, cfgA_valid.carryLen,
    cfgA_valid.padLen, cfgA_valid.t1Len, cfgA_valid.t2Len, cfgA_valid.t5Len⟩

theorem real_lt (q : Wire) (hq : q ∈ cfgA.realAll) : q < 20000 := cfgA_valid.realLt q hq
theorem tW_ne_of_lt (q : Wire) (hq : q < 20000) : q ≠ tW := by
  show q ≠ 30000
  intro h; rw [h] at hq; exact absurd hq (by decide)

theorem srcT_len : srcT.length = cfgA.n := by
  have h := (cfgA_geom).2.1
  change K0.core.low.length = 128 at h
  simp only [srcT, List.length_cons, List.length_tail, h]; rfl

theorem hosts10_lt : ∀ h ∈ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0), h < 20000 := by
  intro h hh
  rcases (cfgA_geom).2.2.2.1 h hh with hE | rfl
  · rw [E0_eq] at hE; simp only [E0F, List.mem_append, List.mem_range'_1] at hE
    rcases hE with (hE | hE) | hE <;> exact lt_of_lt_of_le hE.2 (by norm_num)
  · decide +kernel

theorem tW_notin_low : tW ∉ K0.core.low.tail := by rw [low_eq]; decide

theorem notin_srcT (q : Wire) (hq : q < 20000) (hl : q ∉ cfgA.src) : q ∉ srcT := by
  intro h
  rcases List.mem_cons.mp h with h | h
  · exact tW_ne_of_lt q hq h
  · exact hl (List.mem_of_mem_tail h)


theorem bank_real (q : Wire) (hq : q ∈ cfgA.bank) : q ∈ cfgA.realAll := by
  unfold SplitCfg.realAll; simp only [List.mem_cons, List.mem_append]; tauto
theorem dst_real (q : Wire) (hq : q ∈ cfgA.dst) : q ∈ cfgA.realAll := by
  unfold SplitCfg.realAll; simp only [List.mem_cons, List.mem_append]; tauto
theorem live_real (q : Wire) (hq : q ∈ cfgA.liveT) : q ∈ cfgA.realAll := by
  unfold SplitCfg.liveT at hq; unfold SplitCfg.realAll; simp only [List.mem_cons, List.mem_append] at hq ⊢; tauto
theorem sc_real (q : Wire) (hq : q ∈ cfgA.cleanScratch) : q ∈ cfgA.realAll := by
  unfold SplitCfg.cleanScratch at hq; unfold SplitCfg.realAll
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hq ⊢; tauto
theorem out_lt (q : Wire) (hq : q ∈ K0.core.out) : q < 20000 := by
  have e : K0.core.out = List.range' 2 256 := by decide +kernel
  rw [e, List.mem_range'_1] at hq
  exact lt_of_lt_of_le hq.2 (by norm_num)
theorem low_cons : K0.core.low = 258 :: List.range' 259 127 := by rw [low_eq]; rfl
theorem tW_notin_rest : tW ∉ List.range' 259 127 := by
  rw [List.mem_range'_1]; show ¬(259 ≤ 30000 ∧ 30000 < 259 + 127); omega
theorem G0_notin_rest : G0 ∉ List.range' 259 127 := by
  rw [List.mem_range'_1, G0_val]; omega

theorem cfgAt_geom :
    118 + (ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0)).length = cfgAt.n ∧
    cfgAt.src.length = cfgAt.n ∧
    (ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0)).Nodup ∧
    (∀ h ∈ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0), h ∈ E0 ∨ h = ControlLoan1589BFFold.eU K0) ∧
    (∀ h ∈ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0), h ∉ cfgAt.bank ∧ h ∉ cfgAt.src ∧ h ∉ cfgAt.dst ∧
      h ∉ K0.core.out ∧ h ≠ 4834 ∧ h ≠ 5093 ∧ h ≠ 4875 ∧ h ≠ 5478) ∧
    G0 ∉ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0) ∧
    (G0 :: cfgAt.src ++ cfgAt.bank).Nodup ∧
    (∀ q ∈ E0, q ∉ cfgAt.bank) ∧
    (∀ q ∈ cfgAt.workT, q ∈ K0.core.work) ∧
    (∀ q ∈ cfgAt.liveT, (q ∈ E0 ∨ q ∈ cfgAt.workT) ∧ q ∉ cfgAt.bank ∧ q ∉ cfgAt.src ∧ q ∉ K0.core.out) ∧
    (∀ q ∈ cfgAt.cleanScratch, (q ∈ K0.foldPad ∨ q ∈ K0.core.work) ∧ q ∉ cfgAt.bank ∧ q ∉ cfgAt.src ∧
      q ∉ K0.core.out ∧ q ∉ ParkCopy10.hosts10 E0 (ControlLoan1589BFFold.eU K0)) ∧
    (∀ q ∈ cfgAt.dst, q ∉ cfgAt.bank ∧ q ∉ cfgAt.src ∧ q ∉ K0.core.out) ∧
    (∀ q ∈ cfgAt.bank, q ∉ K0.core.out) ∧
    (∀ q ∈ cfgAt.src, q ∉ K0.core.out) ∧
    (G0 ∉ cfgAt.bank ∧ G0 ∉ cfgAt.dst ∧ G0 ∉ cfgAt.liveT ∧ G0 ∉ cfgAt.cleanScratch ∧ G0 ∉ K0.core.out) ∧
    LowZero18Square.cacheWire K0 cfgAt.dst = cfgAt.dst.headD 0 ∧
    (E0.getD 130 0 ∉ cfgAt.dst ∧ E0.getD 130 0 ∉ cfgAt.liveT ∧ E0.getD 131 0 ∉ cfgAt.dst ∧ E0.getD 131 0 ∉ cfgAt.liveT ∧
      ControlLoan1589BFFold.eU K0 ∉ cfgAt.dst ∧ ControlLoan1589BFFold.eU K0 ∉ cfgAt.liveT) ∧
    (cfgAt.T5.getD 0 0 = E0.getD 231 0 ∧ cfgAt.T5.getD 66 0 = E0.getD 298 0 ∧ cfgAt.T5.getD 67 0 = E0.getD 299 0) := by
  have g := cfgA_geom
  have srcSub : ∀ q ∈ cfgAt.src, q = tW ∨ q ∈ cfgA.src := by
    intro q hq; rcases List.mem_cons.mp hq with h | h
    · exact Or.inl h
    · exact Or.inr (List.mem_of_mem_tail h)
  refine ⟨g.1, srcT_len, g.2.2.1, g.2.2.2.1, ?_, g.2.2.2.2.2.1, ?_, g.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_,
    g.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro h hh
    have a := g.2.2.2.2.1 h hh
    exact ⟨a.1, notin_srcT h (hosts10_lt h hh) a.2.1, a.2.2⟩
  · have nd := g.2.2.2.2.2.2.1
    have hs : cfgAt.src = tW :: List.range' 259 127 := by
      show tW :: K0.core.low.tail = _; rw [low_cons]; rfl
    have hs0 : cfgA.src = 258 :: List.range' 259 127 := low_cons
    rw [hs]; rw [hs0] at nd
    have hb : tW ∉ cfgA.bank := fun h => tW_ne_of_lt tW (real_lt tW (bank_real tW h)) rfl
    simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at nd ⊢
    refine ⟨⟨?_, G0_notin_rest, nd.1.2.2⟩, ⟨tW_notin_rest, hb⟩, nd.2.2⟩
    rw [G0_val]; decide
  · intro q hq
    have a := g.2.2.2.2.2.2.2.2.2.1 q hq
    exact ⟨a.1, a.2.1, notin_srcT q (real_lt q (live_real q hq)) a.2.2.1, a.2.2.2⟩
  · intro q hq
    have a := g.2.2.2.2.2.2.2.2.2.2.1 q hq
    exact ⟨a.1, a.2.1, notin_srcT q (real_lt q (sc_real q hq)) a.2.2.1, a.2.2.2⟩
  · intro q hq
    have a := g.2.2.2.2.2.2.2.2.2.2.2.1 q hq
    exact ⟨a.1, notin_srcT q (real_lt q (dst_real q hq)) a.2.1, a.2.2⟩
  · intro q hq hout
    rcases srcSub q hq with rfl | h
    · exact tW_ne_of_lt tW (out_lt tW hout) rfl
    · exact g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q h hout

open private cfgA_fast cfgC_fast from ECDSAAdd.Submission.Entrant.OddField
attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
  Challenge.gateSlots GatePhysical LocalRebuild.improved

/-- Branch A on the fresh-wire configuration: the exact frame of `withSplitPark_correct`. -/
theorem brAt_frame (t : State) (m : List Bool) (pre : BranchPre t) :
    (run brAt m t).phase = t.phase ∧
    regValue K0.core.out (run brAt m t).basis =
      A161Low4Offsets.resAFlow ((if t.basis G0 then regValue srcT t.basis else 0) ^ 2)
        (regValue K0.core.out t.basis) (t.basis G0) ∧
    ∀ q, q ∉ K0.core.out → (run brAt m t).basis q = t.basis q := by
  have g := cfgAt_geom
  have h128 : regValue srcT t.basis < 2 ^ 128 := by
    have := regValue_lt srcT t.basis
    rwa [srcT_len] at this
  let M := if t.basis G0 then regValue srcT t.basis else 0
  let O := regValue K0.core.out t.basis
  let V := A161Low4Offsets.resAFlow (M ^ 2) O (t.basis G0)
  have hMlt : M < 2 ^ 128 := by dsimp only [M]; split_ifs <;> omega
  have hNew := withSplitPark_correct cfgAt cfgAt_valid 120 parkHostsA8 bodyA V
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
  exact ⟨hNew.1, hNew.2.1, hNew.2.2⟩

/-! ### Every wire of branch A is below `20000` -/

theorem allowed_lt : ∀ q ∈ allowedWires, q < 20000 := by
  have h : allowedWires.all (fun q => decide (q < 20000)) = true := by rw [allowedWires_eq]; decide +kernel
  intro q hq
  simpa using List.all_eq_true.mp h q hq

theorem G0_allowed : G0 ∈ allowedWires := by rw [allowedWires_eq, G0_val]; decide +kernel

theorem K0wires_lt : ∀ q ∈ G0 :: K0.wires ++ E0 ++ [D0], q < 20000 := by
  have h : (G0 :: K0.wires ++ E0 ++ [D0]).all (fun q => decide (q < 20000)) = true := by
    rw [K0_eq, E0_eq, G0_eq, D0_eq]; decide +kernel
  intro q hq
  simpa using List.all_eq_true.mp h q hq

theorem swap_lt (a b x : Wire) (ha : a < 20000) (hb : b < 20000) (hx : x < 20000) :
    Equiv.swap a b x < 20000 := by
  rw [Equiv.swap_apply_def]; split_ifs <;> assumption

theorem bodyA_body_lt :
    ∀ q ∈ wires (renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 bodyA)), q < 20000 := by
  have hFoldPerm : LowZero18Square.foldPerm K0 E0 = Equiv.swap 4834 5093 := by
    ext x; rw [StairSquareSites.LT48K.foldPerm_eq, Equiv.swap_apply_def]; rfl
  have hSqSwap : R2SqEp760.sqSwap K0 E0 = Equiv.swap 4875 5478 := by
    ext x; rw [StairSquareSites.LT48K.sqSwap_eq, Equiv.swap_apply_def]; rfl
  intro q hq
  rw [R2SqEp760.bodySwap, renameProgram_support, renameProgram_support, Finset.mem_image] at hq
  obtain ⟨y, hy, rfl⟩ := hq
  rw [Finset.mem_image] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  have hx' : x < 20000 := by
    rcases Finset.mem_insert.mp (bodyA_ok.support hx) with rfl | h
    · exact K0wires_lt _ (by simp)
    · exact K0wires_lt _ (by simp only [List.mem_toFinset] at h; simp [List.mem_cons] at h ⊢; tauto)
  rw [hFoldPerm, hSqSwap]
  exact swap_lt _ _ _ (by norm_num) (by norm_num) (swap_lt _ _ _ (by norm_num) (by norm_num) hx')

theorem srcA_allowed : ∀ q ∈ cfgAo.src, q ∈ allowedWires := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | h
  · exact G0_allowed
  · exact perm_fixes_allowed.2.2.2.1 q (List.mem_of_mem_tail h)

theorem brAo_lt : ∀ q ∈ wires brAo, q < 20000 := by
  have pa := perm_fixes_allowed
  have hsup := withSplitPark_support_aux cfgAo cfgAo_valid 120 parkHostsA8 bodyA srcA_allowed
    (fun q hq => pa.2.2.2.2.2.2.1 q (parkHostsA8_sub.subset hq)) pa.2.2.2.2.2.2.2.2.2.1
  intro q hq
  rcases Finset.mem_union.mp (hsup hq) with h | h
  · exact bodyA_body_lt q h
  · exact allowed_lt q (List.mem_toFinset.mp h)

/-! ### Branch A with bit 0 on `G0`: simulation of the fresh-wire branch -/

/-- Merge the fresh wire `tW` into `G0`. -/
def fA (q : Wire) : Wire := if q = tW then G0 else q

theorem G0_ne_tW : G0 ≠ tW := by rw [G0_val]; decide

theorem fA_ne (q : Wire) (h : q ≠ tW) : fA q = q := by unfold fA; exact if_neg h
theorem fA_G0 : fA G0 = G0 := fA_ne G0 G0_ne_tW
theorem fA_tW : fA tW = G0 := by unfold fA; exact if_pos rfl

theorem tgt_mem (i : Instr) : tgt i ∈ i.wires := by
  cases i <;> simp [tgt, Instr.wires]

theorem renameProgram_fix (f : Wire → Wire) (P : Program) (h : ∀ q ∈ wires P, f q = q) :
    renameProgram f P = P := by
  induction P with
  | nil => rfl
  | cons i P ih =>
    have hi : ∀ q ∈ i.wires, f q = q := fun q hq => h q (by simp [wires, hq])
    have hP : ∀ q ∈ wires P, f q = q := fun q hq => h q (by simp [wires, hq])
    have hc : ∀ cs : List Correction, (∀ q ∈ correctionWires cs, f q = q) → cs.map (renameCorrection f) = cs := by
      intro cs hcs
      induction cs with
      | nil => rfl
      | cons c cs ihc =>
        cases c with
        | Z t =>
          simp only [List.map_cons, renameCorrection]
          rw [hcs t (by simp [correctionWires]), ihc (fun q hq => hcs q (by simp [correctionWires, hq]))]
        | CZ a b =>
          simp only [List.map_cons, renameCorrection]
          rw [hcs a (by simp [correctionWires]), hcs b (by simp [correctionWires]),
            ihc (fun q hq => hcs q (by simp [correctionWires, hq]))]
    change renameInstr f i :: renameProgram f P = i :: P
    rw [ih hP]
    cases i with
    | X t => simp only [renameInstr]; rw [hi t (by simp [Instr.wires])]
    | CX c t => simp only [renameInstr]; rw [hi c (by simp [Instr.wires]), hi t (by simp [Instr.wires])]
    | CCX a b t =>
      simp only [renameInstr]
      rw [hi a (by simp [Instr.wires]), hi b (by simp [Instr.wires]), hi t (by simp [Instr.wires])]
    | measureX t c0 c1 =>
      simp only [renameInstr]
      rw [hi t (by simp [Instr.wires]), hc c0 (fun q hq => hi q (by simp [Instr.wires, hq])),
        hc c1 (fun q hq => hi q (by simp [Instr.wires, hq]))]

theorem tgt_mem_wires (P : Program) (i : Instr) (hi : i ∈ P) : tgt i ∈ wires P := by
  induction P with
  | nil => simp at hi
  | cons j P ih =>
    simp only [wires, Finset.mem_union]
    rcases List.mem_cons.mp hi with rfl | hj
    · exact Or.inl (tgt_mem i)
    · exact Or.inr (ih hj)

/-- A program that touches neither `tW` nor `G0` commutes with the merge. -/
theorem pull_fA_free (P : Program) (htW : tW ∉ wires P) (hG : G0 ∉ wires P) (m : List Bool) (s : State) :
    pullState fA (run P m s) = run P m (pullState fA s) := by
  have hfix : renameProgram fA P = P :=
    renameProgram_fix fA P (fun q hq => fA_ne q (fun e => htW (e ▸ hq)))
  have h := run_rename_at fA P (fun i hi q hq => by
    have ht := tgt_mem_wires P i hi
    have htne : tgt i ≠ tW := fun e => htW (e ▸ ht)
    rw [fA_ne _ htne] at hq
    by_cases hqt : q = tW
    · rw [hqt, fA_tW] at hq
      exact absurd (hq ▸ ht) hG
    · rw [fA_ne q hqt] at hq; exact hq) m s
  rw [hfix] at h
  exact h

/-- Targets inside a list that avoids `tW` and `G0` have a singleton preimage under the merge. -/
theorem fA_fiber (t : Wire) (ht : t ≠ tW) (hg : t ≠ G0) : ∀ q, fA q = fA t → q = t := by
  intro q hq
  rw [fA_ne t ht] at hq
  by_cases hqt : q = tW
  · rw [hqt, fA_tW] at hq; exact absurd hq.symm hg
  · rwa [fA_ne q hqt] at hq

theorem bank_lt (q : Wire) (hq : q ∈ cfgA.bank) : q < 20000 := real_lt q (bank_real q hq)
theorem G0_notin_bank : G0 ∉ cfgA.bank := (cfgA_geom).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1

theorem bank_fiber : ∀ i ∈ copyRegister (some G0) srcT cfgA.bank, ∀ q, fA q = fA (tgt i) → q = tgt i := by
  intro i hi
  have h := copyRegister_tgt G0 srcT cfgA.bank i hi
  exact fA_fiber _ (tW_ne_of_lt _ (bank_lt _ h)) (fun e => G0_notin_bank (e ▸ h))

theorem erase_fiber (src : List Wire) (k : Nat) :
    ∀ i ∈ eraseMask G0 src (cfgA.bank.take k), ∀ q, fA q = fA (tgt i) → q = tgt i := by
  intro i hi
  have h := List.mem_of_mem_take (eraseMask_tgt G0 src _ i hi)
  exact fA_fiber _ (tW_ne_of_lt _ (bank_lt _ h)) (fun e => G0_notin_bank (e ▸ h))

theorem map_fA_id (l : List Wire) (h : ∀ q ∈ l, q ≠ tW) : l.map fA = l :=
  (List.map_congr_left (fun q hq => fA_ne q (h q hq))).trans (List.map_id l)

theorem srcT_map : srcT.map fA = srcA := by
  have h : K0.core.low.tail.map fA = K0.core.low.tail := map_fA_id _ (fun q hq e => by
    rw [low_cons, List.tail_cons] at hq; exact tW_notin_rest (e ▸ hq))
  simp only [srcT, srcA, List.map_cons, fA_tW, h]

theorem bank_map : cfgA.bank.map fA = cfgA.bank :=
  map_fA_id _ (fun q hq => tW_ne_of_lt _ (bank_lt _ hq))

/-! ### The five pieces of branch A -/

def pAo : Program := copyRegister (some G0) srcA cfgA.bank
def pAt : Program := copyRegister (some G0) srcT cfgA.bank
def pE1o : Program := eraseMask G0 (srcA.take 120) (cfgA.bank.take 120)
def pE1t : Program := eraseMask G0 (srcT.take 120) (cfgA.bank.take 120)
def pEo : Program := eraseMask G0 srcA cfgA.bank
def pEt : Program := eraseMask G0 srcT cfgA.bank
def restA : Program :=
  ParkCopy.dummies parkHostsA8 ++ ParkCopy.move (cfgA.bank.drop 120) parkHostsA8 ++
  renameProgram (LowZero18Square.foldPerm K0 E0) (R2SqEp760.bodySwap K0 E0 bodyA) ++
  CachedSquareCopy.copy G0 (LowZero18Square.cacheWire K0 cfgA.dst) (srcA.take 120) (cfgA.bank.take 120) ++
  ParkCopy.move parkHostsA8 (cfgA.bank.drop 120) ++ cfgA.clear

theorem cached_head (c k a a' : Wire) (l d : List Wire) :
    CachedSquareCopy.copy c k (a :: l) d = CachedSquareCopy.copy c k (a' :: l) d := by
  cases d <;> rfl

theorem brAo_split : brAo = (((pAo ++ cfgA.make) ++ pE1o) ++ restA) ++ pEo := by
  simp only [brAo, withSplitPark, pAo, pE1o, restA, pEo, List.append_assoc]; rfl

theorem brAt_split : brAt = (((pAt ++ cfgA.make) ++ pE1t) ++ restA) ++ pEt := by
  have hc : CachedSquareCopy.copy G0 (LowZero18Square.cacheWire K0 cfgA.dst) (srcT.take 120) (cfgA.bank.take 120) =
      CachedSquareCopy.copy G0 (LowZero18Square.cacheWire K0 cfgA.dst) (srcA.take 120) (cfgA.bank.take 120) := by
    simp only [srcT, srcA, List.take_succ_cons]; exact cached_head _ _ _ _ _ _
  simp only [brAt, withSplitPark, pAt, pE1t, restA, pEt, List.append_assoc]
  rw [← hc]; rfl

theorem pAo_eq : pAo = renameProgram fA pAt := by
  rw [pAt, rename_copyRegister, fA_G0, srcT_map, bank_map]; rfl
theorem pE1o_eq : pE1o = renameProgram fA pE1t := by
  rw [pE1t, rename_eraseMask, fA_G0, List.map_take, List.map_take, srcT_map, bank_map]; rfl
theorem pEo_eq : pEo = renameProgram fA pEt := by
  rw [pEt, rename_eraseMask, fA_G0, srcT_map, bank_map]; rfl

theorem erase_fiber' (src dst : List Wire) (hd : ∀ q ∈ dst, q ∈ cfgA.bank) :
    ∀ i ∈ eraseMask G0 src dst, ∀ q, fA q = fA (tgt i) → q = tgt i := by
  intro i hi
  have h := hd _ (eraseMask_tgt G0 src dst i hi)
  exact fA_fiber _ (tW_ne_of_lt _ (bank_lt _ h)) (fun e => G0_notin_bank (e ▸ h))

theorem cin_mem : K0.core.cin ∈ K0.wires := by
  simp [CuccaroStreamedSquareWideLayout.wires, CuccaroStreamedSquareLayout.wires]

theorem G0_ne_cin : G0 ≠ K0.core.cin := fun h => (List.nodup_cons.mp controlND).1 (h ▸ cin_mem)

theorem real_split (c : SplitCfg) (x : Wire) (hx : x ∈ c.realAll) :
    x = K0.core.cin ∨ x ∈ c.bank ∨ x ∈ c.dst ∨ x ∈ c.liveT ∨ x ∈ c.cleanScratch := by
  unfold SplitCfg.realAll at hx
  unfold SplitCfg.liveT SplitCfg.cleanScratch
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx ⊢
  tauto

theorem G0_notin_real : G0 ∉ cfgA.realAll := by
  have g := (cfgA_geom).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro h
  rcases real_split cfgA G0 h with h | h | h | h | h
  · exact G0_ne_cin h
  · exact g.1 h
  · exact g.2.1 h
  · exact g.2.2.1 h
  · exact g.2.2.2.1 h

theorem make_free : tW ∉ wires cfgA.make ∧ G0 ∉ wires cfgA.make := by
  have hs := (cfg_support cfgA cfgA_valid).1
  exact ⟨fun h => tW_ne_of_lt tW (real_lt tW (List.mem_toFinset.mp (hs h))) rfl,
    fun h => G0_notin_real (List.mem_toFinset.mp (hs h))⟩

theorem restA_tW : tW ∉ wires restA := by
  intro h
  have hsub : wires restA ⊆ wires brAo := by
    rw [brAo_split]; intro q hq; simp only [wires_append, Finset.mem_union]; tauto
  exact tW_ne_of_lt tW (brAo_lt tW (hsub h)) rfl

/-! ### Simulation: branch A with bit 0 on `G0` runs the fresh-wire branch -/

theorem kseq2 (P P' Q Q' : Program) (hc : measurementCount P = measurementCount P') (m : List Bool)
    (s s' : State) :
    ∃ m1 m2, run (P ++ Q) m s = run Q m2 (run P m1 s) ∧ run (P' ++ Q') m s' = run Q' m2 (run P' m1 s') :=
  ⟨m.take (measurementCount P), m.drop (measurementCount P), run_append P Q m s, by rw [run_append, ← hc]⟩

theorem pullState_phase (f : Wire → Wire) (s : State) : (pullState f s).phase = s.phase := rfl
theorem pullState_basis (f : Wire → Wire) (s : State) (q : Wire) : (pullState f s).basis q = s.basis (f q) := rfl

theorem pull_fA_basis (s : State) (q : Wire) (hq : q ≠ tW) : (pullState fA s).basis q = s.basis q := by
  show s.basis (fA q) = s.basis q; rw [fA_ne q hq]

theorem K0mem_lt (q : Wire) (hq : q ∈ K0.wires) : q < 20000 := K0wires_lt q (by simp [hq])

theorem pre_congr (t t' : State) (hp : t'.phase = t.phase) (h : ∀ q, q < 20000 → t'.basis q = t.basis q)
    (pre : BranchPre t) : BranchPre t' := by
  have hK : ∀ q ∈ K0.wires, t'.basis q = t.basis q := fun q hq => h q (K0mem_lt q hq)
  have reg : ∀ R : List Wire, (∀ q ∈ R, q ∈ K0.wires) → regValue R t'.basis = regValue R t.basis :=
    fun R hR => regValue_congr _ _ _ (fun q hq => hK q (hR q hq))
  have W : ∀ q, q ∈ K0.core.out ∨ q ∈ K0.core.product ∨ q ∈ K0.foldPad ∨ q ∈ K0.core.work ∨
      q = K0.core.productHigh ∨ q = K0.core.outHigh ∨ q = K0.core.workHigh ∨ q = K0.core.cin ∨
      q = K0.core.normFlag ∨ q = K0.core.modFlag ∨ q = K0.core.sumCarry → q ∈ K0.wires := by
    intro q hq
    simp only [CuccaroStreamedSquareWideLayout.wires, CuccaroStreamedSquareLayout.wires,
      CuccaroStreamedSquareWideLayout.foldPad, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    tauto
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [reg _ (fun q hq => W q (by tauto))]; exact pre.outLt
  · rw [reg _ (fun q hq => W q (by tauto))]; exact pre.prod0
  · rw [reg _ (fun q hq => W q (by tauto))]; exact pre.clean.pad
  · rw [reg _ (fun q hq => W q (by tauto))]; exact pre.clean.work
  · rw [hK _ (W _ (by tauto))]; exact pre.clean.productHigh
  · rw [hK _ (W _ (by tauto))]; exact pre.clean.outHigh
  · rw [hK _ (W _ (by tauto))]; exact pre.clean.workHigh
  · rw [hK _ (W _ (by tauto))]; exact pre.clean.cin
  · rw [hK _ (W _ (by tauto))]; exact pre.clean.normFlag
  · rw [hK _ (W _ (by tauto))]; exact pre.clean.modFlag
  · rw [hK _ (W _ (by tauto))]; exact pre.sum0
  · rw [regValue_congr _ _ _ (fun q hq => h q (K0wires_lt q (by simp [hq])))]; exact pre.ext0
  · rw [h _ (K0wires_lt _ (by simp))]; exact pre.d0

theorem G0_notin_out : G0 ∉ K0.core.out := (cfgA_geom).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2

theorem brAo_sim (r : State) (m : List Bool) (pre : BranchPre r) :
    pullState fA (run brAo m r) = run brAt m (pullState fA r) := by
  have preU : BranchPre (pullState fA r) :=
    pre_congr r _ rfl (fun q hq => pull_fA_basis r q (tW_ne_of_lt q hq)) pre
  have fin := brAt_frame (pullState fA r) m preU
  have cA : measurementCount pAo = measurementCount pAt := by rw [pAo_eq]; exact (renameProgram_counts _ _).2
  have cE1 : measurementCount pE1o = measurementCount pE1t := by
    rw [pE1o_eq]; exact (renameProgram_counts _ _).2
  rw [brAo_split, brAt_split]
  rw [brAt_split] at fin
  obtain ⟨x4, m5, e5o, e5t⟩ := kseq2 (((pAo ++ cfgA.make) ++ pE1o) ++ restA) (((pAt ++ cfgA.make) ++ pE1t) ++ restA)
    pEo pEt (by simp only [measurementCount_append, cA, cE1]) m r (pullState fA r)
  obtain ⟨x3, m4, e4o, e4t⟩ := kseq2 ((pAo ++ cfgA.make) ++ pE1o) ((pAt ++ cfgA.make) ++ pE1t) restA restA
    (by simp only [measurementCount_append, cA, cE1]) x4 r (pullState fA r)
  obtain ⟨x2, m3, e3o, e3t⟩ := kseq2 (pAo ++ cfgA.make) (pAt ++ cfgA.make) pE1o pE1t
    (by simp only [measurementCount_append, cA]) x3 r (pullState fA r)
  obtain ⟨m1, m2, e2o, e2t⟩ := kseq2 pAo pAt cfgA.make cfgA.make cA x2 r (pullState fA r)
  rw [e5o, e4o, e3o, e2o, e5t, e4t, e3t, e2t]
  rw [e5t, e4t, e3t, e2t] at fin
  have h1 : pullState fA (run pAo m1 r) = run pAt m1 (pullState fA r) := by
    rw [pAo_eq]; exact run_rename_at fA pAt bank_fiber m1 r
  have h2 : pullState fA (run cfgA.make m2 (run pAo m1 r)) = run cfgA.make m2 (run pAt m1 (pullState fA r)) := by
    rw [← h1]; exact pull_fA_free _ make_free.1 make_free.2 m2 _
  have h3 : pullState fA (run pE1o m3 (run cfgA.make m2 (run pAo m1 r))) =
      run pE1t m3 (run cfgA.make m2 (run pAt m1 (pullState fA r))) := by
    rw [pE1o_eq, ← h2]
    exact run_rename_at fA pE1t (erase_fiber' _ _ (fun q hq => List.mem_of_mem_take hq)) m3 _
  -- `G0` after the first three pieces on the real side
  have gr3 : (run pE1o m3 (run cfgA.make m2 (run pAo m1 r))).basis G0 = r.basis G0 := by
    rw [run_keeps_untargeted pE1o m3 _ G0 (fun i hi e => G0_notin_bank (e ▸
        List.mem_of_mem_take (eraseMask_tgt G0 _ _ i hi))),
      run_preserves_outside _ _ _ G0 make_free.2,
      run_keeps_untargeted pAo m1 r G0 (fun i hi e => G0_notin_bank (e ▸ copyRegister_tgt G0 _ _ i hi))]
  generalize hr3 : run pE1o m3 (run cfgA.make m2 (run pAo m1 r)) = r3 at h3 gr3 ⊢
  generalize hu3 : run pE1t m3 (run cfgA.make m2 (run pAt m1 (pullState fA r))) = u3 at h3 fin ⊢
  -- the middle pieces run identically off `tW`
  have agree : (run restA m4 r3).phase = (run restA m4 u3).phase ∧
      ∀ q, q ≠ tW → (run restA m4 r3).basis q = (run restA m4 u3).basis q := by
    have eq : ∀ w, w ≠ tW → r3.basis w = u3.basis w := fun w hw => by
      rw [← h3, pull_fA_basis _ _ hw]
    have loc := pool_run_agrees restA (wires restA) (Finset.Subset.refl _) m4 r3 u3 (by rw [← h3, pullState_phase])
      (fun w hw => eq w (fun e => restA_tW (e ▸ hw)))
    refine ⟨loc.1, fun q hq => ?_⟩
    by_cases hw : q ∈ wires restA
    · exact loc.2 q hw
    · rw [run_preserves_outside _ _ _ _ hw, run_preserves_outside _ _ _ _ hw]; exact eq q hq
  have gu : (run restA m4 u3).basis G0 = (pullState fA r).basis G0 := by
    rw [← fin.2.2 G0 G0_notin_out]
    exact (run_keeps_untargeted pEt m5 _ G0 (fun i hi e => G0_notin_bank (e ▸ eraseMask_tgt G0 _ _ i hi))).symm
  have h4 : pullState fA (run restA m4 r3) = run restA m4 u3 := by
    apply State.extensionality
    · rw [pullState_phase]; exact agree.1
    · funext q
      by_cases hq : q = tW
      · subst hq
        rw [pullState_basis, fA_tW, agree.2 G0 G0_ne_tW, gu, pull_fA_basis _ _ G0_ne_tW, ← gr3,
          run_preserves_outside _ _ _ _ restA_tW, ← h3, pullState_basis, fA_tW]
      · rw [pullState_basis, fA_ne q hq]; exact agree.2 q hq
  rw [pEo_eq, ← h4]
  exact run_rename_at fA pEt (erase_fiber' _ _ (fun q hq => hq)) m5 _

theorem regValue_pull (f : Wire → Wire) (l : List Wire) (s : State) :
    regValue l (pullState f s).basis = regValue (l.map f) s.basis := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [regValue, List.foldr_cons, List.map_cons] at ih ⊢
    rw [ih]; rfl

theorem tW_notin_brAo : tW ∉ wires brAo := fun h => tW_ne_of_lt tW (brAo_lt tW h) rfl

/-- **Branch A with bit 0 on `G0`**: the frame of the stock branch with input
`if G0 then srcA else 0`, i.e. `G0 + 2 * low.tail` when generic. -/
theorem brAo_frame (r : State) (m : List Bool) (pre : BranchPre r) :
    (run brAo m r).phase = r.phase ∧
    regValue K0.core.out (run brAo m r).basis =
      A161Low4Offsets.resAFlow ((if r.basis G0 then regValue srcA r.basis else 0) ^ 2)
        (regValue K0.core.out r.basis) (r.basis G0) ∧
    ∀ q, q ∉ K0.core.out → (run brAo m r).basis q = r.basis q := by
  have sim := brAo_sim r m pre
  have preU : BranchPre (pullState fA r) :=
    pre_congr r _ rfl (fun q hq => pull_fA_basis r q (tW_ne_of_lt q hq)) pre
  have fin := brAt_frame (pullState fA r) m preU
  have outNe : ∀ q ∈ K0.core.out, q ≠ tW := fun q hq => tW_ne_of_lt q (out_lt q hq)
  have hG : (pullState fA r).basis G0 = r.basis G0 := pull_fA_basis r G0 G0_ne_tW
  have hO : regValue K0.core.out (pullState fA r).basis = regValue K0.core.out r.basis :=
    regValue_congr _ _ _ (fun q hq => pull_fA_basis r q (outNe q hq))
  have hS : regValue srcT (pullState fA r).basis = regValue srcA r.basis := by
    rw [regValue_pull, srcT_map]
  refine ⟨?_, ?_, ?_⟩
  · rw [← pullState_phase fA (run brAo m r), sim, fin.1, pullState_phase]
  · rw [← regValue_congr _ _ _ (fun q hq => pull_fA_basis (run brAo m r) q (outNe q hq)), sim, fin.2.1, hG, hO, hS]
  · intro q hq
    by_cases ht : q = tW
    · subst ht; exact run_preserves_outside _ _ _ _ tW_notin_brAo
    · rw [← pull_fA_basis (run brAo m r) q ht, sim, fin.2.2 q hq, pull_fA_basis r q ht]

/-! ## Branch C with bit 0 on `G0` -/

def sumSrcO : List Wire := srcA ++ [K0.core.pad.getD 0 0]
def gPrepO : Program := addInPlace sumSrcO K0.core.sum (OwnDiagAll12Square.sumBank K0) K0.core.cin
def gClearO : Program := subInPlace sumSrcO K0.core.sum (OwnDiagAll12Square.sumBank K0) K0.core.cin
/-- Branch C of the square, reading bit 0 of its input from `G0`. -/
def brCo : Program := gPrepO ++ withSplitPark cfgC 124 (ParkCopyS.hostsS E0) bodyC ++ gClearO

theorem srcA_len : srcA.length = 128 := by simp [srcA, low_cons]

theorem srcA_out (q : Wire) (hq : q ∈ srcA) : q ∉ K0.core.out := by
  rcases List.mem_cons.mp hq with rfl | h
  · exact G0_notin_out
  · exact (cfgA_geom).2.2.2.2.2.2.2.2.2.2.2.2.2.1 q (List.mem_of_mem_tail h)

theorem G0_notin_wires : G0 ∉ K0.wires := (List.nodup_cons.mp controlND).1

theorem sumO_nodup : (K0.core.cin :: (sumSrcO ++ K0.core.sum ++ OwnDiagAll12Square.sumBank K0)).Nodup := by
  have nd := OwnDiagAll12Square.sum_nodup K0 hwK ndK
  have hs : OwnDiagAll12Square.sumSrc K0 = 258 :: (List.range' 259 127 ++ [K0.core.pad.getD 0 0]) := by
    rw [OwnDiagAll12Square.sumSrc, low_cons]; rfl
  have ho : sumSrcO = G0 :: (List.range' 259 127 ++ [K0.core.pad.getD 0 0]) := by
    rw [sumSrcO, srcA, low_cons]; rfl
  rw [hs] at nd; rw [ho]
  simp only [List.cons_append, List.nodup_cons, List.mem_cons, not_or] at nd ⊢
  have memY : ∀ q ∈ K0.core.y, q ∈ K0.wires := fun q h => by
    simp [CuccaroStreamedSquareWideLayout.wires, CuccaroStreamedSquareLayout.wires, h]
  have memP : ∀ q ∈ K0.core.pad, q ∈ K0.wires := fun q h => by
    simp [CuccaroStreamedSquareWideLayout.wires, CuccaroStreamedSquareLayout.wires, h]
  have memK : ∀ q ∈ K0.core.work, q ∈ K0.wires := fun q h => by
    simp [CuccaroStreamedSquareWideLayout.wires, CuccaroStreamedSquareLayout.wires, h]
  have inW : ∀ q, q ∈ List.range' 259 127 ++ [K0.core.pad.getD 0 0] ++ K0.core.sum ++
      OwnDiagAll12Square.sumBank K0 → q ∈ K0.wires ∨ q ∈ K0.core.sum := by
    intro q hq
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with ((h | h) | h) | h
    · left; apply memY
      have hl : q ∈ K0.core.low := by rw [low_cons]; exact List.mem_cons_of_mem _ h
      exact List.mem_of_mem_take hl
    · left; rw [h]; exact memP _ (OwnDiagAll12Square.sumPad_mem K0 hwK)
    · right; exact h
    · left; exact memK _ (List.mem_of_mem_take h)
  refine ⟨⟨fun e => G0_ne_cin e.symm, nd.1.2⟩, ?_, nd.2.2⟩
  intro hG
  rcases inW G0 (by simpa [List.append_assoc] using hG) with h | h
  · exact G0_notin_wires h
  · rcases List.mem_cons.mp (OwnDiagAll12Square.sum_in K0 K0.core.cin G0 h) with e | h'
    · exact G0_ne_cin e
    · exact G0_notin_wires h'

theorem sumSrcO_len : sumSrcO.length = 129 := by simp [sumSrcO, srcA_len]

theorem sumSrcO_value (base : BasisState) (A : Nat) (hA : regValue srcA base = A)
    (hpad : regValue K0.core.pad base = 0) : regValue sumSrcO base = A := by
  have bit0 : base (K0.core.pad.getD 0 0) = false :=
    (regValue_zero _ _).mp hpad _ (OwnDiagAll12Square.sumPad_mem K0 hwK)
  rw [sumSrcO, regValue_append, hA]
  have hz : regValue [K0.core.pad.getD 0 0] base = 0 := by
    change (if base (K0.core.pad.getD 0 0) then 1 else 0) = 0
    rw [bit0]; rfl
  rw [hz, Nat.mul_zero, Nat.add_zero]

theorem gPrepO_frame (base : BasisState) (A B : Nat)
    (hA : regValue srcA base = A) (hbound : A + B < 2^129) (hpad : regValue K0.core.pad base = 0)
    (hcin : base K0.core.cin = false) (hwork : regValue K0.core.work base = 0) :
    Triple (SquareFrame K0.core.sum base B) gPrepO (SquareFrame K0.core.sum base (A + B)) := by
  have lens := OwnDiagAll12Square.sum_lengths K0 hwK
  have add := addInPlace_cin_frame K0.core.cin sumSrcO K0.core.sum (OwnDiagAll12Square.sumBank K0)
    sumO_nodup (sumSrcO_len.trans lens.2.1.symm) (by rw [lens.2.2, lens.2.1]) base false hcin
    (OwnDiagAll12Square.sumBank_zero K0 base hwork) B
  have val : (B + regValue sumSrcO base + false.toNat) % 2 ^ K0.core.sum.length = A + B := by
    rw [sumSrcO_value base A hA hpad, lens.2.1]
    simp only [Bool.toNat_false, Nat.add_zero]
    rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  rw [val] at add
  exact add

theorem gClearO_frame (base : BasisState) (A B : Nat)
    (hA : regValue srcA base = A) (hbound : A + B < 2^129) (hpad : regValue K0.core.pad base = 0)
    (hcin : base K0.core.cin = false) (hwork : regValue K0.core.work base = 0) :
    Triple (SquareFrame K0.core.sum base (A + B)) gClearO (SquareFrame K0.core.sum base B) := by
  have lens := OwnDiagAll12Square.sum_lengths K0 hwK
  have nd := sumO_nodup
  have dis (w : Wire) (hw' : w ∈ K0.core.cin :: (sumSrcO ++ OwnDiagAll12Square.sumBank K0)) : w ∉ K0.core.sum := by
    intro hdw
    have hn := List.nodup_iff_count.mp nd w
    have h1 := List.count_pos_iff.mpr hw'
    have h2 := List.count_pos_iff.mpr hdw
    simp only [List.count_cons, List.count_append] at hn h1
    omega
  intro s m h
  unfold gClearO
  have sv : regValue sumSrcO s.basis = A :=
    (regValue_congr _ _ _ (fun w hw' => h.2 w (dis w (by simp [hw'])))).trans
      (sumSrcO_value base A hA hpad)
  have kv : regValue (OwnDiagAll12Square.sumBank K0) s.basis = 0 :=
    (regValue_congr _ _ _ (fun w hw' => h.2 w (dis w (by simp [hw'])))).trans
      (OwnDiagAll12Square.sumBank_zero K0 base hwork)
  have cv : s.basis K0.core.cin = false := (h.2 _ (dis _ (by simp))).trans hcin
  have hx : sumSrcO.length = K0.core.sum.length := sumSrcO_len.trans lens.2.1.symm
  have hc : (OwnDiagAll12Square.sumBank K0).length + 1 = K0.core.sum.length := by rw [lens.2.2, lens.2.1]
  have spec := subInPlace_spec sumSrcO K0.core.sum (OwnDiagAll12Square.sumBank K0) K0.core.cin nd hx hc A (A + B) s m
    ⟨⟨⟨sv, h.1⟩, cv⟩, kv⟩
  have hv : regValue K0.core.sum (run (subInPlace sumSrcO K0.core.sum (OwnDiagAll12Square.sumBank K0) K0.core.cin) m s).basis =
      (A + B + 2^K0.core.sum.length - A) % 2^K0.core.sum.length := spec.2.1.1.2
  refine ⟨spec.1, ?_, ?_⟩
  · rw [hv, lens.2.1, show A + B + 2^129 - A = B + 2^129 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · intro w hw'
    exact (subInPlace_frame sumSrcO K0.core.sum (OwnDiagAll12Square.sumBank K0) K0.core.cin nd hx hc s m cv kv w hw').trans
      (h.2 w hw')

theorem brCo_frame (t : State) (m : List Bool) (pre : BranchPre t) :
    (run brCo m t).phase = t.phase ∧
    regValue K0.core.out (run brCo m t).basis =
      C163Low4Offsets.resCFlow (t.basis G0)
        ((if t.basis G0 then regValue srcA t.basis + regValue K0.core.sum t.basis else 0) ^ 2)
        (regValue K0.core.out t.basis) ∧
    ∀ q, q ∉ K0.core.out → (run brCo m t).basis q = t.basis q := by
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
  let midNew := withSplitPark cfgC 124 (ParkCopyS.hostsS E0) bodyC
  obtain ⟨r1, mC, eC⟩ := kseq (gPrepO ++ midNew) gClearO m t
  obtain ⟨mP, mM, eM⟩ := kseq gPrepO midNew r1 t
  have hbrC : run brCo m t = run gClearO mC (run midNew mM (run gPrepO mP t)) := by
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
  have used := withSplitPark_correct cfgC cfgC_valid 124 (ParkCopyS.hostsS E0) bodyC V
    g.1 (by decide) g.2.1 g.2.2.1 g.2.2.2.1
    (fun h hh => (g.2.2.2.2.1 h hh).1) (fun h hh => (g.2.2.2.2.1 h hh).2.1)
    (fun h hh => (g.2.2.2.2.1 h hh).2.2.1) (fun h hh => (g.2.2.2.2.1 h hh).2.2.2.1)
    g.2.2.2.2.2.1 (fun h hh => (g.2.2.2.2.1 h hh).2.2.2.2) g.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.1
    (fun q hq => Or.inl (g.2.2.2.2.2.2.2.2.1 q hq)) e0_dis_bodyC bodyC_avoids_workTC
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
      have hfr := bodyC_ok.frame t'.basis M hdstM hpc (fun hg => by rw [hG] at hg; simp [M, hg])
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

/-! ## The square core with bit 0 of its input on `G0` -/

def coreO : Program := coreN brCo brB brAo

/-- The square core with bit 0 of its input on `G0`: the stock core contract for the input
`Y = srcA + 2^128 * high` (bit 0 is the generic flag). -/
theorem coreO_correct (O : Nat) (hO : O < SquareReduction.p) (s : State) (records : List Bool)
    (ho : regValue K0.core.out s.basis = O)
    (hp0 : regValue K0.core.product s.basis = 0) (hs0 : s.basis K0.core.sumCarry = false)
    (hc : K0.PairClean s.basis) (hz : regValue E0 s.basis = 0) (hd0 : s.basis D0 = false) :
    (run coreO records s).phase = s.phase ∧
    regValue K0.core.out (run coreO records s).basis =
      SquareReduction.p - 1 -
        (((O + SquareReduction.p - (if s.basis G0 then
            (regValue srcA s.basis + 2^128 * regValue K0.core.high s.basis)^2 else 0) % SquareReduction.p) %
            SquareReduction.p +
          (if s.basis G0 then C163Low4Offsets.squareK else 0)) % SquareReduction.p) ∧
    ∀ q, q ∉ K0.core.out → (run coreO records s).basis q = s.basis q := by
  let Y := regValue srcA s.basis + 2^128 * regValue K0.core.high s.basis
  have hw := hwK
  have hn := controlND
  have he := hext
  have nd := (List.nodup_cons.mp hn).2
  have disInput := K0.measured_input_out_disjoint nd
  have disProduct := K0.product_out_disjoint nd
  have ctrlAway : G0 ∉ K0.core.out := by
    intro bad
    exact (List.nodup_cons.mp hn).1 (by
      simp [CuccaroStreamedSquareWideLayout.wires, CuccaroStreamedSquareLayout.wires, bad])
  let A := regValue srcA s.basis
  let B := regValue K0.core.high s.basis
  let enabled := s.basis G0
  let PA := (if enabled then A else 0)^2
  let PB := (if enabled then B else 0)^2
  let PC := (if enabled then A+B else 0)^2
  let OC := C163Low4Offsets.resCFlow enabled PC O
  let OB := ControlLoan1589BFFold.resBF PB OC enabled
  let OA := A161Low4Offsets.resAFlow PA OB enabled
  have lowAway (q : Wire) (hq : q ∈ K0.core.low) : q ∉ K0.core.out :=
    List.disjoint_left.mp disInput (List.mem_append_left _ (List.mem_of_mem_take hq))
  have highAway (q : Wire) (hq : q ∈ K0.core.high) : q ∉ K0.core.out :=
    List.disjoint_left.mp disInput
      (List.mem_append_left _ (List.mem_of_mem_drop (List.mem_of_mem_take hq)))
  have sumAway (q : Wire) (hq : q ∈ K0.core.sum) : q ∉ K0.core.out :=
    List.disjoint_left.mp (K0.measured_sum_disjoint nd).2 hq
  have sumB : regValue K0.core.sum s.basis = B := by
    simp [CuccaroStreamedSquareLayout.sum, regValue_append, regValue, hs0, B]
  have ab : A < 2^128 := by
    have h := regValue_lt srcA s.basis
    rwa [srcA_len] at h
  have bb : B < 2^128 := by
    simpa [B, K0.core.high_length hw.core] using regValue_lt K0.core.high s.basis
  have sumBound : A + B < 2^129 := by norm_num at ab bb ⊢; omega
  have low (X : Nat) (t : BasisState) (hf : SquareFrame K0.core.out s.basis X t) :
      regValue srcA t = A := regValue_congr _ _ _ (fun q hq => hf.2 q (srcA_out q hq))
  have high (X : Nat) (t : BasisState) (hf : SquareFrame K0.core.out s.basis X t) :
      regValue K0.core.high t = B := regValue_congr _ _ _ (fun q hq => hf.2 q (highAway q hq))
  have sum (X : Nat) (t : BasisState) (hf : SquareFrame K0.core.out s.basis X t) :
      regValue K0.core.sum t = B :=
    (regValue_congr _ _ _ (fun q hq => hf.2 q (sumAway q hq))).trans sumB
  have prod (X : Nat) (t : BasisState) (hf : SquareFrame K0.core.out s.basis X t) :
      regValue K0.core.product t = 0 :=
    (regValue_congr _ _ _ (fun q hq => hf.2 q (List.disjoint_left.mp disProduct hq))).trans hp0
  have extZ (X : Nat) (t : BasisState) (hf : SquareFrame K0.core.out s.basis X t) :
      regValue E0 t = 0 :=
    (regValue_congr _ _ _ (fun q hq => hf.2 q (ECDSAAdd.Entrant.ext_out K0 G0 E0 he q hq))).trans hz
  have dAway : D0 ∉ K0.core.out := fun bad => hdW (List.mem_cons_of_mem G0 (by
    simp [CuccaroStreamedSquareWideLayout.wires, CuccaroStreamedSquareLayout.wires, bad]))
  have sumOff : K0.core.sumCarry ∉ K0.core.out := (ParkCarryDevelop.sumCarry_off_regs K0 nd).1
  have dT (X : Nat) (t : BasisState) (hf : SquareFrame K0.core.out s.basis X t) : t D0 = false :=
    (hf.2 D0 dAway).trans hd0
  have pre (X : Nat) (hX : X < SquareReduction.p) (t : State)
      (hf : SquareFrame K0.core.out s.basis X t.basis) : BranchPre t :=
    ⟨by rw [hf.1]; exact hX, prod _ _ hf, K0.squareFrame_clean nd s.basis t.basis X hf hc,
      (hf.2 _ sumOff).trans hs0, extZ _ _ hf, dT _ _ hf⟩
  have stepC : Triple (SquareFrame K0.core.out s.basis O) brCo (SquareFrame K0.core.out s.basis OC) := by
    intro t m hf
    have h := brCo_frame t m (pre O hO t hf)
    rw [hf.2 G0 ctrlAway, low _ _ hf, sum _ _ hf, hf.1] at h
    exact ⟨h.1, h.2.1, fun q hq => (h.2.2 q hq).trans (hf.2 q hq)⟩
  have ocLt : OC < SquareReduction.p := by
    dsimp only [OC, C163Low4Offsets.resCFlow, C163Low4Body.resCFK]; exact ofCast_lt _ _
  have stepB : Triple (SquareFrame K0.core.out s.basis OC) brB (SquareFrame K0.core.out s.basis OB) := by
    intro t m hf
    have e := brB_run_eq t m (pre OC ocLt t hf)
    have h := recBrB_correct bodyB bodyB_ok B OC ocLt t m (high _ _ hf) hf.1 (prod _ _ hf)
      (K0.squareFrame_clean nd s.basis t.basis OC hf hc) ((hf.2 _ sumOff).trans hs0) (extZ _ _ hf)
    rw [← e, hf.2 G0 ctrlAway] at h
    exact ⟨h.1, h.2.1, fun q hq => (h.2.2 q hq).trans (hf.2 q hq)⟩
  have obLt : OB < SquareReduction.p := ofCast_lt _ _
  have stepA : Triple (SquareFrame K0.core.out s.basis OB) brAo (SquareFrame K0.core.out s.basis OA) := by
    intro t m hf
    have h := brAo_frame t m (pre OB obLt t hf)
    rw [hf.2 G0 ctrlAway, low _ _ hf, hf.1] at h
    exact ⟨h.1, h.2.1, fun q hq => (h.2.2 q hq).trans (hf.2 q hq)⟩
  have all := (stepC.seq stepB).seq stepA
  obtain ⟨phase, value, frame⟩ := all s records ⟨ho, fun _ _ => rfl⟩
  have split : A + 2^128 * B = Y := rfl
  have exactResult := C163Low4Offsets.complete_exact enabled A B O
  rw [split] at exactResult
  unfold subModValue at exactResult
  have oaLt : OA < SquareReduction.p := ofCast_lt _ _
  have reflected : OA = SquareReduction.p - 1 -
      (((O + SquareReduction.p - (if s.basis G0 then Y^2 else 0) % SquareReduction.p) %
          SquareReduction.p +
        (if s.basis G0 then C163Low4Offsets.squareK else 0)) % SquareReduction.p) := by
    change SquareReduction.p - 1 - OA =
      (((O + SquareReduction.p - (if s.basis G0 then Y^2 else 0) % SquareReduction.p) %
          SquareReduction.p +
        (if s.basis G0 then C163Low4Offsets.squareK else 0)) % SquareReduction.p) at exactResult
    omega
  exact ⟨phase, value.trans reflected, frame⟩


/-! ## Lifting to the dialog layout -/

/-- The core preconditions follow from a clean dialog pool (from `fastG_correct`). -/
theorem pool_pre (L : ControlledPointLayout) (hw : L.Widths) (hn : L.wires.Nodup) (s : State)
    (hc : regValue L.dialogPool s.basis = 0) :
    regValue L.dialogStreamedSquareWide.core.product s.basis = 0 ∧
    s.basis L.dialogStreamedSquareWide.core.sumCarry = false ∧
    L.dialogStreamedSquareWide.PairClean s.basis ∧
    regValue (OwnDiagAll12Square.kext L) s.basis = 0 ∧
    s.basis (L.core.poolWire 1540) = false := by
  let K := L.dialogStreamedSquareWide
  have auxZero (q : Wire)
      (hq : q ∈ K.core.product ++ K.core.pad ++ K.core.work ++
        [K.core.productHigh, K.core.outHigh, K.core.workHigh, K.core.cin,
          K.core.normFlag, K.core.modFlag, K.core.sumCarry] ++ K.overflowPad) :
      s.basis q = false := by
    change q ∈ L.dialogStreamedSquareWide.core.product ++
      L.dialogStreamedSquareWide.core.pad ++ L.dialogStreamedSquareWide.core.work ++
      [L.dialogStreamedSquareWide.core.productHigh, L.dialogStreamedSquareWide.core.outHigh,
        L.dialogStreamedSquareWide.core.workHigh, L.dialogStreamedSquareWide.core.cin,
        L.dialogStreamedSquareWide.core.normFlag, L.dialogStreamedSquareWide.core.modFlag,
        L.dialogStreamedSquareWide.core.sumCarry] ++ L.dialogStreamedSquareWide.overflowPad at hq
    rw [L.dialogStreamedSquareWide_pool hw] at hq
    exact (regValue_zero _ _).mp hc q (List.mem_of_mem_take hq)
  have prod0 : regValue K.core.product s.basis = 0 := by
    apply (regValue_zero _ _).mpr
    intro q hq
    exact auxZero q (by simp [hq])
  have clean : K.PairClean s.basis := by
    constructor
    · apply (regValue_zero _ _).mpr
      intro q hq
      simp only [CuccaroStreamedSquareWideLayout.foldPad, List.mem_append] at hq
      exact auxZero q (by simp; tauto)
    · apply (regValue_zero _ _).mpr
      intro q hq
      exact auxZero q (by simp [hq])
    all_goals exact auxZero _ (by simp)
  have sum0 : s.basis K.core.sumCarry = false := auxZero _ (by simp)
  have hp : SquareReduction.p = p := by
    norm_num [SquareReduction.p, SquareReduction.B, SquareReduction.c, p]
  have hz : regValue (OwnDiagAll12Square.kext L) s.basis = 0 :=
    (regValue_zero _ _).mpr
      (fun q hq => (regValue_zero _ _).mp hc q (OwnDiagAll12Square.kext_mem L hw q hq))
  exact ⟨prod0, sum0, clean, hz, (regValue_zero _ _).mp hc _ (B3CarryPort.pool1540_facts L hw hn).2.2⟩

/-- `fastG_correct` for the core with bit 0 of its input on `G0`. -/
theorem fastO_correct (X : Nat) (Bc : Bool) (hX : X < p)
    (s : State) (m : List Bool) (hb : s.basis L0.core.generic = Bc)
    (hx : regValue L0.point.x s.basis = X)
    (hc : regValue L0.dialogPool s.basis = 0) :
    (run coreO m s).phase = s.phase ∧
    regValue L0.point.x (run coreO m s).basis =
      p - 1 - (((X + p - (if Bc then (regValue srcA s.basis + 2^128 * regValue K0.core.high s.basis) *
          (regValue srcA s.basis + 2^128 * regValue K0.core.high s.basis) else 0) % p) % p +
        (if Bc then C163Low4Offsets.squareK else 0)) % p) ∧
    ∀ q, q ∉ L0.point.x → (run coreO m s).basis q = s.basis q := by
  have pp := pool_pre L0 hw0 hn0 s hc
  have hp : SquareReduction.p = p := by
    norm_num [SquareReduction.p, SquareReduction.B, SquareReduction.c, p]
  have kernel := coreO_correct X (by simpa only [hp] using hX) s m hx pp.1 pp.2.1 pp.2.2.1 pp.2.2.2.1 pp.2.2.2.2
  simpa only [hb, hp, pow_two] using kernel


/-! ## The register: fan-out of the sign and rotation of `point.y`

`point.y = [258, …, 513]` holds `oddWord (Y/2)`. The fan-out XORs the sign (wire 513) into
wires `258 … 512`, leaving `M` (`2M+1 = ±(2R+1)`) there. The core is renamed by the rotation
`258+j ↦ 257+j` (`258 ↦ 513`), so it sees bits `1 … 255` of its input on `M` and bit 0 on `G0`. -/

def rotF (q : ℕ) : ℕ := if 259 ≤ q ∧ q ≤ 513 then q - 1 else if q = 258 then 513 else q
def rotB (q : ℕ) : ℕ := if 258 ≤ q ∧ q ≤ 512 then q + 1 else if q = 513 then 258 else q
theorem rotB_rotF (q : ℕ) : rotB (rotF q) = q := by unfold rotF rotB; split_ifs <;> omega
theorem rotF_rotB (q : ℕ) : rotF (rotB q) = q := by unfold rotF rotB; split_ifs <;> omega
/-- Rotation of `point.y` by one place. -/
def rotY : Equiv.Perm Wire := ⟨rotF, rotB, rotB_rotF, rotF_rotB⟩

theorem rotY_apply (q : Wire) : rotY q = rotF q := rfl
theorem rotY_symm_apply (q : Wire) : rotY.symm q = rotB q := rfl
theorem rotF_fix (q : ℕ) (h : q < 258 ∨ 513 < q) : rotF q = q := by unfold rotF; split_ifs <;> omega
theorem rotB_fix (q : ℕ) (h : q < 258 ∨ 513 < q) : rotB q = q := by unfold rotB; split_ifs <;> omega

theorem y_eq : L0.point.y = List.range' 258 256 := by decide +kernel
theorem x_eq : L0.point.x = List.range' 2 256 := by decide +kernel
theorem high_eq : K0.core.high = List.range' 386 128 := by decide +kernel

theorem off_y (q : ℕ) (hq : q ∉ L0.point.y) : q < 258 ∨ 513 < q := by
  rw [y_eq, List.mem_range'_1] at hq; omega

theorem rotF_mid (a : ℕ) (h1 : 259 ≤ a) (h2 : a ≤ 513) : rotF a = a - 1 := by
  unfold rotF; exact if_pos ⟨h1, h2⟩

theorem map_rot (n a : ℕ) (h1 : 259 ≤ a) (h2 : a + n ≤ 514) :
    (List.range' a n).map rotY = List.range' (a - 1) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have e : a - 1 + 1 = a + 1 - 1 := by omega
    rw [List.range'_succ, List.range'_succ, List.map_cons, ih (a + 1) (by omega) (by omega), rotY_apply,
      rotF_mid a h1 (by omega), e]

/-- The 255 sign fan-out gates. -/
def fanY : Program := (List.range' 258 255).map (fun q => Instr.CX 513 q)

theorem fan_run (c : Wire) (l : List Wire) (hnd : l.Nodup) (hc : c ∉ l) (m : List Bool) (s : State) :
    run (l.map (fun q => Instr.CX c q)) m s =
      ⟨s.phase, fun q => if q ∈ l then (s.basis q ^^ s.basis c) else s.basis q⟩ := by
  induction l generalizing s with
  | nil => apply State.extensionality <;> simp [run]
  | cons a l ih =>
    have ha : a ∉ l := (List.nodup_cons.mp hnd).1
    have hca : c ≠ a := fun e => hc (by simp [e])
    have hcl : c ∉ l := fun h => hc (List.mem_cons_of_mem _ h)
    simp only [List.map_cons, run]
    rw [ih (List.nodup_cons.mp hnd).2 hcl]
    apply State.extensionality
    · rfl
    · funext q
      simp only [writeBit, Function.update, List.mem_cons]
      by_cases h1 : q = a
      · subst h1; simp [ha, hca]
      · by_cases h2 : q ∈ l <;> simp [h1, h2, hca]

theorem fan_nd : (List.range' 258 255).Nodup := List.nodup_range'
theorem fan_c : (513 : ℕ) ∉ List.range' 258 255 := by rw [List.mem_range'_1]; omega

theorem fanY_run (m : List Bool) (s : State) :
    run fanY m s = ⟨s.phase, fun q => if q ∈ List.range' 258 255 then (s.basis q ^^ s.basis 513) else s.basis q⟩ :=
  fan_run 513 _ fan_nd fan_c m s

theorem fanY_phase (m : List Bool) (s : State) : (run fanY m s).phase = s.phase := by
  rw [fanY_run]

theorem fanY_basis (m : List Bool) (s : State) (q : Wire) :
    (run fanY m s).basis q = if q ∈ List.range' 258 255 then (s.basis q ^^ s.basis 513) else s.basis q := by
  rw [fanY_run]

theorem fanY_twice (m1 m2 : List Bool) (s : State) : run fanY m2 (run fanY m1 s) = s := by
  rw [fanY_run, fanY_run]
  apply State.extensionality
  · rfl
  · funext q
    have h513 : (513 : Wire) ∉ List.range' 258 255 := fan_c
    by_cases hq : q ∈ List.range' 258 255 <;> simp [hq, h513]

theorem fanY_off (m : List Bool) (s : State) (q : Wire) (hq : q ∉ L0.point.y) :
    (run fanY m s).basis q = s.basis q := by
  rw [fanY_run]
  have hq' := off_y q hq
  have : q ∉ List.range' 258 255 := by rw [List.mem_range'_1]; omega
  simp [this]

theorem cx_counts (c : Wire) (l : List Wire) :
    toffoliCount (l.map (fun q => Instr.CX c q)) = 0 ∧ measurementCount (l.map (fun q => Instr.CX c q)) = 0 := by
  induction l with
  | nil => exact ⟨by simp [toffoliCount], by simp [measurementCount]⟩
  | cons a l ih => exact ⟨by simpa [toffoliCount] using ih.1, by simpa [measurementCount] using ih.2⟩

theorem fanY_counts : toffoliCount fanY = 0 ∧ measurementCount fanY = 0 := cx_counts 513 _

/-- Value of the low 255 bits after the fan-out, in terms of the whole word `w`. -/
theorem fan_value (m : List Bool) (s : State) :
    let w := regValue L0.point.y s.basis
    regValue (List.range' 258 255) (run fanY m s).basis = if 2^255 ≤ w then 2^256 - 1 - w else w := by
  intro w
  have split : regValue L0.point.y s.basis =
      regValue (List.range' 258 255) s.basis + 2^255 * (if s.basis 513 then 1 else 0) := by
    have e : List.range' 258 256 = List.range' 258 255 ++ [513] := by decide
    rw [y_eq, e, regValue_append]
    simp [regValue]
  have lo := regValue_lt (List.range' 258 255) s.basis
  simp only [List.length_range'] at lo
  rw [fanY_run]
  have hv : regValue (List.range' 258 255) (fun q => if q ∈ List.range' 258 255 then (s.basis q ^^ s.basis 513) else s.basis q) =
      regValue (List.range' 258 255) (fun q => s.basis q ^^ s.basis 513) :=
    regValue_congr _ _ _ (fun q hq => by simp [hq])
  change regValue (List.range' 258 255) (fun q => if q ∈ List.range' 258 255 then (s.basis q ^^ s.basis 513) else s.basis q) = _
  rw [hv]
  cases hb : s.basis 513
  · simp only [Bool.xor_false]
    have : w = regValue (List.range' 258 255) s.basis := by simp [w, split, hb]
    rw [this, if_neg (by omega)]
  · simp only [Bool.xor_true]
    rw [regValue_complement, List.length_range']
    have : w = regValue (List.range' 258 255) s.basis + 2^255 := by simp [w, split, hb]
    rw [this, if_pos (by omega)]
    omega

theorem srcA_lit : srcA = G0 :: List.range' 259 127 := by rw [srcA, low_cons]; rfl
theorem G0_far : (G0 : ℕ) < 258 ∨ 513 < (G0 : ℕ) := by rw [G0_val]; decide

/-- The core's input, read through the rotation, is `G0 + 2 * M` with `M` the low 255 bits. -/
theorem virtual_value (t1 : State) :
    regValue srcA (pullState rotY t1).basis + 2^128 * regValue K0.core.high (pullState rotY t1).basis =
      (if t1.basis G0 then 1 else 0) + 2 * regValue (List.range' 258 255) t1.basis := by
  rw [regValue_pull, regValue_pull, srcA_lit, high_eq, List.map_cons, map_rot 127 259 (by omega) (by omega),
    map_rot 128 386 (by omega) (by omega), rotY_apply, rotF_fix _ G0_far]
  have e : List.range' 258 255 = List.range' 258 127 ++ List.range' 385 128 := by decide
  rw [e, regValue_append, List.length_range']
  show (if t1.basis G0 then 1 else 0) + 2 * regValue (List.range' 258 127) t1.basis +
      2 ^ 128 * regValue (List.range' 385 128) t1.basis = _
  ring

def placedO : Program := SquareCarryLoan719BF.place L0 coreO
theorem placedO_def : placedO = SquareCarryLoan719BF.place L0 coreO := rfl
theorem placedN_def : placedN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA =
    SquareCarryLoan719BF.place L0 (coreN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA) := rfl

/-- The square with its input in odd-word form. -/
def program (k : Fp) : Program :=
  fanY ++ renameProgram rotY placedO ++ fanY ++ StairEntryRehost.routed (k - (C163Low4Offsets.delta : Fp))

theorem pull_pull (f g : Wire → Wire) (s : State) : pullState g (pullState f s) = pullState (f ∘ g) s := rfl

theorem run_rotY (P : Program) (m : List Bool) (s : State) :
    run (renameProgram rotY P) m s = pullState rotY.symm (run P m (pullState rotY s)) := by
  rw [← run_rename rotY rotY.injective P m s, pull_pull]
  have : (⇑rotY ∘ ⇑rotY.symm) = id := by funext q; simp
  rw [this]; rfl


/-! ## Counts: the same Toffolis and measurements as the stock square -/

open private addInPlace_slots_eq from ECDSAAdd.Submission.Entrant.OddField

def gA (q : Wire) : Wire := if q = tW then 258 else q
theorem gA_ne (q : Wire) (h : q ≠ tW) : gA q = q := by unfold gA; exact if_neg h
theorem gA_tW : gA tW = 258 := by unfold gA; exact if_pos rfl

theorem map_gA_id (l : List Wire) (h : ∀ q ∈ l, q ≠ tW) : l.map gA = l :=
  (List.map_congr_left (fun q hq => gA_ne q (h q hq))).trans (List.map_id l)

theorem rest_ne_tW : ∀ q ∈ List.range' 259 127, q ≠ tW := fun q hq e => tW_notin_rest (e ▸ hq)

theorem srcT_map_gA : srcT.map gA = K0.core.low := by
  rw [low_cons]
  simp only [srcT, List.map_cons, gA_tW, low_cons, List.tail_cons, map_gA_id _ rest_ne_tW]

theorem bank_map_gA : cfgA.bank.map gA = cfgA.bank :=
  map_gA_id _ (fun q hq => tW_ne_of_lt _ (bank_lt _ hq))

theorem G0_gA : gA G0 = G0 := gA_ne G0 G0_ne_tW

theorem brA_split : PDSplitLeafSquare.brA =
    (((copyRegister (some G0) K0.core.low cfgA.bank ++ cfgA.make) ++
      eraseMask G0 (K0.core.low.take 120) (cfgA.bank.take 120)) ++ restA) ++ eraseMask G0 K0.core.low cfgA.bank := by
  have hc : CachedSquareCopy.copy G0 (LowZero18Square.cacheWire K0 cfgA.dst) (K0.core.low.take 120) (cfgA.bank.take 120) =
      CachedSquareCopy.copy G0 (LowZero18Square.cacheWire K0 cfgA.dst) (srcA.take 120) (cfgA.bank.take 120) := by
    rw [low_cons]; simp only [srcA, low_cons, List.tail_cons, List.take_succ_cons]; exact cached_head _ _ _ _ _ _
  simp only [PDSplitLeafSquare.brA, withSplitPark, restA, List.append_assoc]
  rw [← hc]; rfl

theorem make_fix (f : Wire → Wire) (hf : ∀ q, q ≠ tW → f q = q) : renameProgram f cfgA.make = cfgA.make :=
  renameProgram_fix f _ (fun q hq => hf q (fun e => make_free.1 (e ▸ hq)))
theorem restA_fix (f : Wire → Wire) (hf : ∀ q, q ≠ tW → f q = q) : renameProgram f restA = restA :=
  renameProgram_fix f _ (fun q hq => hf q (fun e => restA_tW (e ▸ hq)))

theorem brA_eq : PDSplitLeafSquare.brA = renameProgram gA brAt := by
  rw [brA_split, brAt_split]
  simp only [renameProgram_append', make_fix gA gA_ne, restA_fix gA gA_ne, pAt, pE1t, pEt,
    rename_copyRegister, rename_eraseMask, G0_gA, List.map_take, srcT_map_gA, bank_map_gA]

theorem brAo_eq : brAo = renameProgram fA brAt := by
  rw [brAo_split, brAt_split]
  simp only [renameProgram_append', make_fix fA fA_ne, restA_fix fA fA_ne, ← pAo_eq, ← pE1o_eq, ← pEo_eq]

theorem brAo_counts : toffoliCount brAo = toffoliCount PDSplitLeafSquare.brA ∧
    measurementCount brAo = measurementCount PDSplitLeafSquare.brA ∧
    Challenge.gateSlots brAo = Challenge.gateSlots PDSplitLeafSquare.brA := by
  rw [brAo_eq, brA_eq]
  exact ⟨by rw [(renameProgram_counts _ _).1, (renameProgram_counts _ _).1],
    by rw [(renameProgram_counts _ _).2, (renameProgram_counts _ _).2],
    by rw [Baselines.rename_gateSlots, Baselines.rename_gateSlots]⟩

theorem sumSrc_len : (OwnDiagAll12Square.sumSrc K0).length = 129 := (OwnDiagAll12Square.sum_lengths K0 hwK).1

theorem gPrep_counts : toffoliCount gPrepO = toffoliCount (OwnDiagAll12Square.gPrep K0) ∧
    measurementCount gPrepO = measurementCount (OwnDiagAll12Square.gPrep K0) ∧
    Challenge.gateSlots gPrepO = Challenge.gateSlots (OwnDiagAll12Square.gPrep K0) := by
  have lens := OwnDiagAll12Square.sum_lengths K0 hwK
  have a := addInPlace_counts sumSrcO K0.core.sum (OwnDiagAll12Square.sumBank K0) K0.core.cin
    (sumSrcO_len.trans lens.2.1.symm) (by rw [lens.2.2, lens.2.1])
  have b := addInPlace_counts (OwnDiagAll12Square.sumSrc K0) K0.core.sum (OwnDiagAll12Square.sumBank K0) K0.core.cin
    (lens.1.trans lens.2.1.symm) (by rw [lens.2.2, lens.2.1])
  have sa := addInPlace_slots_eq sumSrcO K0.core.sum (OwnDiagAll12Square.sumBank K0) K0.core.cin
    (sumSrcO_len.trans lens.2.1.symm) (by rw [sumSrcO_len, lens.2.2]) (by rw [sumSrcO_len]; omega)
  have sb := addInPlace_slots_eq (OwnDiagAll12Square.sumSrc K0) K0.core.sum (OwnDiagAll12Square.sumBank K0) K0.core.cin
    (lens.1.trans lens.2.1.symm) (by rw [lens.1, lens.2.2]) (by rw [lens.1]; omega)
  refine ⟨?_, ?_, ?_⟩
  · show toffoliCount (addInPlace _ _ _ _) = toffoliCount (addInPlace _ _ _ _); rw [a.1, b.1]
  · show measurementCount (addInPlace _ _ _ _) = measurementCount (addInPlace _ _ _ _); rw [a.2, b.2]
  · show Challenge.gateSlots (addInPlace _ _ _ _) = Challenge.gateSlots (addInPlace _ _ _ _)
    rw [sa, sb, sumSrcO_len, lens.1]

theorem gClear_counts : toffoliCount gClearO = toffoliCount (OwnDiagAll12Square.gClear K0) ∧
    measurementCount gClearO = measurementCount (OwnDiagAll12Square.gClear K0) ∧
    Challenge.gateSlots gClearO = Challenge.gateSlots (OwnDiagAll12Square.gClear K0) := by
  have lens := OwnDiagAll12Square.sum_lengths K0 hwK
  have a := subInPlace_counts sumSrcO K0.core.sum (OwnDiagAll12Square.sumBank K0) K0.core.cin
    (sumSrcO_len.trans lens.2.1.symm) (by rw [lens.2.2, lens.2.1])
  have b := subInPlace_counts (OwnDiagAll12Square.sumSrc K0) K0.core.sum (OwnDiagAll12Square.sumBank K0) K0.core.cin
    (lens.1.trans lens.2.1.symm) (by rw [lens.2.2, lens.2.1])
  have sa := addInPlace_slots_eq sumSrcO K0.core.sum (OwnDiagAll12Square.sumBank K0) K0.core.cin
    (sumSrcO_len.trans lens.2.1.symm) (by rw [sumSrcO_len, lens.2.2]) (by rw [sumSrcO_len]; omega)
  have sb := addInPlace_slots_eq (OwnDiagAll12Square.sumSrc K0) K0.core.sum (OwnDiagAll12Square.sumBank K0) K0.core.cin
    (lens.1.trans lens.2.1.symm) (by rw [lens.1, lens.2.2]) (by rw [lens.1]; omega)
  refine ⟨?_, ?_, ?_⟩
  · show toffoliCount (subInPlace _ _ _ _) = toffoliCount (subInPlace _ _ _ _); rw [a.1, b.1]
  · show measurementCount (subInPlace _ _ _ _) = measurementCount (subInPlace _ _ _ _); rw [a.2, b.2]
  · show Challenge.gateSlots (subInPlace _ _ _ _) = Challenge.gateSlots (subInPlace _ _ _ _)
    simp only [subInPlace, Challenge.gateSlots_append, sa, sb, sumSrcO_len, lens.1]

theorem brCo_counts : toffoliCount brCo = toffoliCount PDSplitLeafSquare.brC ∧
    measurementCount brCo = measurementCount PDSplitLeafSquare.brC ∧
    Challenge.gateSlots brCo = Challenge.gateSlots PDSplitLeafSquare.brC := by
  have hC : PDSplitLeafSquare.brC = OwnDiagAll12Square.gPrep K0 ++ withSplitPark cfgC 124 (ParkCopyS.hostsS E0) bodyC ++
      OwnDiagAll12Square.gClear K0 := rfl
  rw [hC, brCo]
  refine ⟨?_, ?_, ?_⟩
  · simp only [toffoliCount_append, gPrep_counts.1, gClear_counts.1]
  · simp only [measurementCount_append, gPrep_counts.2.1, gClear_counts.2.1]
  · simp only [Challenge.gateSlots_append, gPrep_counts.2.2, gClear_counts.2.2]

theorem place_counts (P : Program) : toffoliCount (SquareCarryLoan719BF.place L0 P) = toffoliCount P ∧
    measurementCount (SquareCarryLoan719BF.place L0 P) = measurementCount P ∧
    Challenge.gateSlots (SquareCarryLoan719BF.place L0 P) = Challenge.gateSlots P := by
  simp only [SquareCarryLoan719BF.place, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2,
    Baselines.rename_gateSlots]
  exact ⟨trivial, trivial, trivial⟩

theorem placedO_counts : toffoliCount placedO =
      toffoliCount (placedN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA) ∧
    measurementCount placedO =
      measurementCount (placedN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA) ∧
    Challenge.gateSlots placedO =
      Challenge.gateSlots (placedN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA) := by
  have a := place_counts coreO
  have b := place_counts (coreN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA)
  have hp : placedN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA =
    SquareCarryLoan719BF.place L0 (coreN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA) := rfl
  rw [placedO, hp, a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2, coreO, coreN, coreN]
  exact ⟨by simp only [toffoliCount_append, brCo_counts.1, brAo_counts.1],
    by simp only [measurementCount_append, brCo_counts.2.1, brAo_counts.2.1],
    by simp only [Challenge.gateSlots_append, brCo_counts.2.2, brAo_counts.2.2]⟩

/-! ## The square with its input in odd-word form -/

theorem run_mc0 (P : Program) (h : measurementCount P = 0) (m m' : List Bool) (s : State) :
    run P m s = run P m' s := by
  rw [← run_take P m s, ← run_take P m' s, h]; rfl

theorem run_take' (P : Program) (m : List Bool) (s : State) (k : Nat) (hk : k = measurementCount P) :
    run P (m.take k) s = run P m s := by rw [hk]; exact run_take P m s

theorem x_not_y (q : ℕ) (hq : q ∈ L0.point.x) : q ∉ L0.point.y := by
  rw [x_eq, List.mem_range'_1] at hq; rw [y_eq, List.mem_range'_1]; omega

theorem pool_off (q : Wire) (hq : q ∈ L0.dialogPool) : q ∉ L0.point.x ∧ q ∉ L0.point.y :=
  (E1QubitPlacement.lay L0 hw0 hn0 q).2.1 hq

theorem G0_off_y : G0 ∉ L0.point.y := ((E1QubitPlacement.lay L0 hw0 hn0 _).2.2 rfl).2

theorem rot_off (q : Wire) (hq : q ∉ L0.point.y) : rotY q = q ∧ rotY.symm q = q :=
  ⟨by rw [rotY_apply]; exact rotF_fix q (off_y q hq), by rw [rotY_symm_apply]; exact rotB_fix q (off_y q hq)⟩

theorem rot_y (q : Wire) (hq : q ∈ L0.point.y) : rotY.symm q ∈ L0.point.y := by
  rw [rotY_symm_apply]; rw [y_eq, List.mem_range'_1] at hq ⊢; unfold rotB; split_ifs <;> omega

section MainRun
attribute [local irreducible] fanY placedO coreO placedN coreN StairEntryRehost.routed PDSplitLeafSquare.brA
  PDSplitLeafSquare.brB PDSplitLeafSquare.brC brAo brCo SquareCarryLoan719BF.place

/-- **The square, input in odd-word form** (the shape of `SqOddContract.SquareOddNC`), given the
two side facts `halg` (the odd-word algebra) and `hTy` (the routed tail avoids `point.y`). -/
theorem program_run (k : Fp)
    (halg : ∀ Y : Fp, (1 + 2 * (if 2 ^ 255 ≤ EntryFuseOdd.oddWord (Y / 2) then
      2 ^ 256 - 1 - EntryFuseOdd.oddWord (Y / 2) else EntryFuseOdd.oddWord (Y / 2))) ^ 2 % p = Y.val ^ 2 % p)
    (hTy : ∀ q ∈ wires (StairEntryRehost.routed (k - (C163Low4Offsets.delta : Fp))), q ∉ L0.point.y)
    (hmc : measurementCount placedO =
      measurementCount (placedN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA))
    (X Y : Fp) (G : Bool) (origin : BasisState) (s t : State) (m : List Bool)
    (v : PointDialogValues L0 X Y G origin s.basis) (hph : t.phase = s.phase)
    (hag : ∀ q, q ∉ L0.point.y → t.basis q = s.basis q)
    (hy : regValue L0.point.y t.basis = EntryFuseOdd.oddWord (Y / 2)) :
    (run (program k) m t).phase = (run (Stair44Square.program k) m s).phase ∧
    regValue L0.point.y (run (program k) m t).basis = EntryFuseOdd.oddWord (Y / 2) ∧
    ∀ q, q ∉ L0.point.y → (run (program k) m t).basis q = (run (Stair44Square.program k) m s).basis q := by
  let T := StairEntryRehost.routed (k - (C163Low4Offsets.delta : Fp))
  let core := coreN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA
  let n := measurementCount placedO
  have hn : measurementCount (fanY ++ renameProgram rotY placedO ++ fanY) = n := by
    rw [measurementCount_append, measurementCount_append, fanY_counts.2, (renameProgram_counts rotY placedO).2,
      Nat.zero_add, Nat.add_zero]
  have hold : Stair44Square.program k = placedN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA ++ T := rfl
  have hnew : program k = (fanY ++ renameProgram rotY placedO ++ fanY) ++ T := rfl
  have hrunOld : run (placedN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA ++ T) m s =
      run T (m.drop n) (run (placedN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA) (m.take n) s) := by
    rw [run_append, ← hmc]
  have hrunNew : run ((fanY ++ renameProgram rotY placedO ++ fanY) ++ T) m t =
      run T (m.drop n) (run (fanY ++ renameProgram rotY placedO ++ fanY) (m.take n) t) := by
    rw [run_append, hn]
  rw [hold, hnew, hrunOld, hrunNew]
  -- the new run up to the tail
  let mt := m.take n
  have e1 : run (fanY ++ renameProgram rotY placedO ++ fanY) mt t =
      run fanY [] (run (renameProgram rotY placedO) mt (run fanY [] t)) := by
    rw [run_append, run_mc0 fanY fanY_counts.2 _ [], run_append, run_mc0 fanY fanY_counts.2 _ [],
      fanY_counts.2, List.drop_zero,
      run_take' (renameProgram rotY placedO) mt _ (measurementCount (fanY ++ renameProgram rotY placedO))
        (by rw [measurementCount_append, fanY_counts.2, Nat.zero_add]), List.take_zero]
  rw [e1]
  generalize ht1 : run fanY [] t = t1
  have t1_off : ∀ q, q ∉ L0.point.y → t1.basis q = s.basis q := fun q hq => by
    rw [← ht1, fanY_off _ _ _ hq, hag q hq]
  have t1_ph : t1.phase = s.phase := by rw [← ht1, fanY_phase]; exact hph
  rw [run_rotY]
  -- the core on the rotated state
  generalize hW : pullState rotY t1 = w0
  have w0_off : ∀ q, q ∉ L0.point.y → w0.basis q = s.basis q := fun q hq => by
    rw [← hW, pullState_basis, (rot_off q hq).1, t1_off q hq]
  have w0_ph : w0.phase = s.phase := by rw [← hW, pullState_phase, t1_ph]
  have w0_clean : regValue L0.dialogPool w0.basis = 0 :=
    (regValue_congr _ _ _ (fun q hq => w0_off q (pool_off q hq).2)).trans v.clean
  have w0_x : regValue L0.point.x w0.basis = X.val :=
    (regValue_congr _ _ _ (fun q hq => w0_off q (x_not_y q hq))).trans v.x
  have w0_g : w0.basis L0.core.generic = G := (w0_off _ G0_off_y).trans v.generic
  have fN := fastO_correct X.val G X.isLt w0 mt w0_g w0_x w0_clean
  have pN : run placedO mt w0 = run coreO mt w0 := by
    rw [placedO_def]
    exact ReflectionE1Square.place_run_eq L0 hw0 coreO w0 mt w0_clean
      ((regValue_congr _ _ _ (fun q hq => fN.2.2 q (pool_off q hq).1)).trans w0_clean)
  -- the stock core on the canonical state
  have fO := fastG_correct L0 hw0 hn0 core Stair44Square.coreOK X.val Y.val G X.isLt s mt v.generic v.x v.y v.clean
  have pO : run (placedN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA) mt s = run core mt s := by
    rw [placedN_def]
    exact ReflectionE1Square.place_run_eq L0 hw0 core s mt v.clean
      ((regValue_congr _ _ _ (fun q hq => fO.2.2 q (pool_off q hq).1)).trans v.clean)
  rw [pN, pO]
  -- both cores write the same value into `point.x`
  have ax : regValue L0.point.x (run coreO mt w0).basis = regValue L0.point.x (run core mt s).basis := by
    rw [fN.2.1, fO.2.1]
    cases G
    · simp
    · simp only [if_true]
      have hv := virtual_value t1
      rw [hW] at hv
      have hG1 : t1.basis G0 = true := (t1_off _ G0_off_y).trans v.generic
      have hM := fan_value [] t
      rw [ht1, hy] at hM
      have hsq : (regValue srcA w0.basis + 2^128 * regValue K0.core.high w0.basis) *
          (regValue srcA w0.basis + 2^128 * regValue K0.core.high w0.basis) % p = Y.val * Y.val % p := by
        rw [hv, hG1, hM, if_pos rfl, ← pow_two, ← pow_two]; exact halg Y
      rw [hsq]
  -- the states before the tail
  have oN := fN.2.2
  have oO := fO.2.2
  have phN := fN.1
  have phO := fO.1
  generalize hcN : run coreO mt w0 = cN at ax oN phN
  generalize hcO : run core mt s = cO at ax oO phO
  have zA : (run fanY [] (pullState rotY.symm cN)).phase = cO.phase := by
    rw [fanY_phase, pullState_phase, phN, w0_ph, phO]
  have zB : ∀ q, q ∉ L0.point.y → (run fanY [] (pullState rotY.symm cN)).basis q = cO.basis q := by
    intro q hq
    rw [fanY_off _ _ _ hq, pullState_basis, (rot_off q hq).2]
    by_cases hx : q ∈ L0.point.x
    · exact (regValue_eq_iff _ _ _).mp ax q hx
    · rw [oN q hx, oO q hx, w0_off q hq]
  have uY : ∀ q, q ∈ L0.point.y → (pullState rotY.symm cN).basis q = t1.basis q := by
    intro q hq
    have hr := rot_y q hq
    rw [pullState_basis, oN _ (fun hx => x_not_y _ hx hr), ← hW, pullState_basis, Equiv.apply_symm_apply]
  have zC : ∀ q, q ∈ L0.point.y → (run fanY [] (pullState rotY.symm cN)).basis q = t.basis q := by
    intro q hq
    have h513 : (513 : Wire) ∈ L0.point.y := by rw [y_eq, List.mem_range'_1]; omega
    have e : (run fanY [] (pullState rotY.symm cN)).basis q = (run fanY [] t1).basis q := by
      rw [fanY_basis, fanY_basis, uY q hq, uY 513 h513]
    rw [e, ← ht1, fanY_twice]
  -- the tail avoids `point.y`
  generalize hz : run fanY [] (pullState rotY.symm cN) = z at zA zB zC
  have loc := pool_run_agrees T (wires T) (Finset.Subset.refl _) (m.drop n) z cO zA
    (fun w hw => zB w (hTy w hw))
  refine ⟨loc.1, ?_, ?_⟩
  · rw [regValue_congr L0.point.y _ t.basis (fun q hq => by
      rw [run_preserves_outside _ _ _ _ (fun hw => hTy q hw hq)]; exact zC q hq)]
    exact hy
  · intro q hq
    by_cases hw : q ∈ wires T
    · exact loc.2 q hw
    · rw [run_preserves_outside _ _ _ _ hw, run_preserves_outside _ _ _ _ hw]; exact zB q hq

end MainRun

/-! ## Wires, sites and physical validity of the new square -/

theorem wires_fanY : ∀ x ∈ wires fanY, x ∈ L0.point.y := by
  have h : ∀ l : List Wire, (∀ q ∈ l, q ∈ L0.point.y) → (513 : Wire) ∈ L0.point.y →
      ∀ x ∈ wires (l.map (fun q => Instr.CX 513 q)), x ∈ L0.point.y := by
    intro l hl h513 x hx
    induction l with
    | nil => simp [wires] at hx
    | cons a l ih =>
      simp only [List.map_cons, wires, Finset.mem_union, Instr.wires, Finset.mem_insert,
        Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl) | hx
      · exact h513
      · exact hl _ (by simp)
      · exact ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hx
  apply h
  · intro q hq; rw [y_eq, List.mem_range'_1] at *; omega
  · rw [y_eq, List.mem_range'_1]; omega

theorem wires_brAo : ∀ x ∈ wires brAo, x ∈ wires PDSplitLeafSquare.brA ∨ x = G0 := by
  intro x hx
  rw [brAo_eq, renameProgram_support, Finset.mem_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  by_cases h : y = tW
  · right; rw [h, fA_tW]
  · left; rw [fA_ne y h, brA_eq, renameProgram_support, Finset.mem_image]; exact ⟨y, hy, gA_ne y h⟩

theorem sumSrcO_sub : ∀ x ∈ sumSrcO, x ∈ OwnDiagAll12Square.sumSrc K0 ∨ x = G0 := by
  intro x hx
  rw [sumSrcO, srcA_lit, List.cons_append, List.mem_cons] at hx
  rcases hx with h | h
  · exact Or.inr h
  · left; rw [OwnDiagAll12Square.sumSrc, low_cons, List.cons_append]; exact List.mem_cons_of_mem _ h

theorem wires_brCo : ∀ x ∈ wires brCo, x ∈ wires PDSplitLeafSquare.brC ∨ x = G0 := by
  have lens := OwnDiagAll12Square.sum_lengths K0 hwK
  have hx1 : sumSrcO.length = K0.core.sum.length := sumSrcO_len.trans lens.2.1.symm
  have hx2 : (OwnDiagAll12Square.sumSrc K0).length = K0.core.sum.length := lens.1.trans lens.2.1.symm
  have hc : (OwnDiagAll12Square.sumBank K0).length + 1 = K0.core.sum.length := by rw [lens.2.2, lens.2.1]
  have hC : PDSplitLeafSquare.brC = OwnDiagAll12Square.gPrep K0 ++ withSplitPark cfgC 124 (ParkCopyS.hostsS E0) bodyC ++
      OwnDiagAll12Square.gClear K0 := rfl
  have key : ∀ x ∈ (K0.core.cin :: (sumSrcO ++ K0.core.sum ++ OwnDiagAll12Square.sumBank K0)),
      x ∈ (K0.core.cin :: (OwnDiagAll12Square.sumSrc K0 ++ K0.core.sum ++ OwnDiagAll12Square.sumBank K0)) ∨ x = G0 := by
    intro x hx
    simp only [List.mem_cons, List.mem_append] at hx ⊢
    rcases hx with h | (h | h) | h
    · exact Or.inl (Or.inl h)
    · rcases sumSrcO_sub x h with h' | h'
      · exact Or.inl (Or.inr (Or.inl (Or.inl h')))
      · exact Or.inr h'
    · exact Or.inl (Or.inr (Or.inl (Or.inr h)))
    · exact Or.inl (Or.inr (Or.inr h))
  intro x hx
  rw [brCo, wires_append, wires_append, Finset.mem_union, Finset.mem_union] at hx
  rw [hC, wires_append, wires_append, Finset.mem_union, Finset.mem_union]
  rcases hx with (h | h) | h
  · rw [gPrepO, addInPlace_wires _ _ _ _ hx1 hc, List.mem_toFinset] at h
    rcases key x h with h' | h'
    · left; left; left; rw [OwnDiagAll12Square.gPrep, addInPlace_wires _ _ _ _ hx2 hc, List.mem_toFinset]; exact h'
    · exact Or.inr h'
  · exact Or.inl (Or.inl (Or.inr h))
  · rw [gClearO, subInPlace_wires _ _ _ _ hx1 hc, List.mem_toFinset] at h
    rcases key x h with h' | h'
    · left; right; rw [OwnDiagAll12Square.gClear, subInPlace_wires _ _ _ _ hx2 hc, List.mem_toFinset]; exact h'
    · exact Or.inr h'

theorem wires_coreO : ∀ x ∈ wires coreO,
    x ∈ wires (coreN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA) ∨ x = G0 := by
  intro x hx
  simp only [coreO, coreN, wires_append, Finset.mem_union] at hx ⊢
  rcases hx with (h | h) | h
  · rcases wires_brCo x h with h' | h'
    · exact Or.inl (Or.inl (Or.inl h'))
    · exact Or.inr h'
  · exact Or.inl (Or.inl (Or.inr h))
  · rcases wires_brAo x h with h' | h'
    · exact Or.inl (Or.inr h')
    · exact Or.inr h'

theorem placeFn_G0 : placeFn G0 = G0 := by rw [StairSquareSites.LT48K.placeFn_eq, G0_val]; decide +kernel

theorem wires_placedO : ∀ x ∈ wires placedO,
    x ∈ wires (placedN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA) ∨ x = G0 := by
  intro x hx
  rw [placedO, placed_wires, Finset.mem_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rcases wires_coreO y hy with h | rfl
  · left; unfold placedN; rw [placed_wires, Finset.mem_image]; exact ⟨y, h, rfl⟩
  · right; exact placeFn_G0

/-- Every wire of the new square is a wire of the stock square, of `point.y`, or `G0`. -/
theorem wires_program (k : Fp) : ∀ x ∈ wires (program k),
    x ∈ wires (Stair44Square.program k) ∨ x ∈ L0.point.y ∨ x = G0 := by
  have hold : Stair44Square.program k = placedN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA ++
      StairEntryRehost.routed (k - (C163Low4Offsets.delta : Fp)) := rfl
  intro x hx
  rw [program, wires_append, wires_append, wires_append, Finset.mem_union, Finset.mem_union, Finset.mem_union] at hx
  rw [hold, wires_append, Finset.mem_union]
  rcases hx with ((h | h) | h) | h
  · exact Or.inr (Or.inl (wires_fanY x h))
  · rw [renameProgram_support, Finset.mem_image] at h
    obtain ⟨y, hy, rfl⟩ := h
    by_cases hyy : y ∈ L0.point.y
    · right; left; rw [rotY_apply]
      have := hyy; rw [y_eq, List.mem_range'_1] at this ⊢; unfold rotF; split_ifs <;> omega
    · rw [(rot_off y hyy).1]
      rcases wires_placedO y hy with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr (Or.inr h')
  · exact Or.inr (Or.inl (wires_fanY x h))
  · exact Or.inl (Or.inr h)

theorem fanY_physical : GatePhysical fanY := by
  unfold GatePhysical
  intro i hi
  simp only [fanY, List.mem_map] at hi
  obtain ⟨q, hq, rfl⟩ := hi
  show (513 : Wire) ≠ q
  intro e; rw [← e] at hq; exact fan_c hq

theorem srcA_bank_nodup : (srcA ++ cfgA.bank).Nodup := by
  have nd := (cfgA_geom).2.2.2.2.2.2.1
  change (G0 :: K0.core.low ++ cfgA.bank).Nodup at nd
  rw [low_cons] at nd
  rw [srcA_lit]
  simp only [List.cons_append, List.nodup_cons, List.mem_cons, List.mem_append, not_or] at nd ⊢
  exact ⟨⟨nd.1.2.1, nd.1.2.2⟩, nd.2.2⟩

theorem brAo_physical : GatePhysical brAo := by
  have hA := PDSplitLeafSquare.brA_physical
  rw [brA_split, gatePhysical_append, gatePhysical_append, gatePhysical_append, gatePhysical_append] at hA
  rw [brAo_split, gatePhysical_append, gatePhysical_append, gatePhysical_append, gatePhysical_append]
  refine ⟨⟨⟨⟨?_, hA.1.1.1.2⟩, eraseMask_physical _ _ _⟩, hA.1.2⟩, eraseMask_physical _ _ _⟩
  exact copyRegister_physical (some G0) srcA cfgA.bank srcA_bank_nodup
    (fun c hc => by cases Option.some.inj hc; exact G0_notin_bank)

theorem brCo_physical : GatePhysical brCo := by
  have hC := PDSplitLeafSquare.brC_physical
  have hCe : PDSplitLeafSquare.brC = OwnDiagAll12Square.gPrep K0 ++ withSplitPark cfgC 124 (ParkCopyS.hostsS E0) bodyC ++
      OwnDiagAll12Square.gClear K0 := rfl
  rw [hCe, gatePhysical_append, gatePhysical_append] at hC
  have nd : (K0.core.cin :: sumSrcO ++ K0.core.sum ++ OwnDiagAll12Square.sumBank K0).Nodup := by
    simpa [List.append_assoc] using sumO_nodup
  rw [brCo, gatePhysical_append, gatePhysical_append]
  exact ⟨⟨addInPlace_physical _ _ _ _ nd, hC.1.2⟩, subInPlace_physical _ _ _ _ nd⟩

theorem placedO_physical : GatePhysical placedO := by
  rw [placedO, R2SqEp760.place_physical_iff, coreO, coreN, gatePhysical_append, gatePhysical_append]
  exact ⟨⟨brCo_physical, PDSplitLeafSquare.brB_physical⟩, brAo_physical⟩

theorem program_physical (k : Fp) : GatePhysical (program k) := by
  have old := Stair44Square.physical k
  have hold : Stair44Square.program k = placedN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA ++
      StairEntryRehost.routed (k - (C163Low4Offsets.delta : Fp)) := rfl
  rw [hold, gatePhysical_append] at old
  rw [program, gatePhysical_append, gatePhysical_append, gatePhysical_append]
  exact ⟨⟨⟨fanY_physical, gatePhysical_rename _ rotY.injective _ placedO_physical⟩, fanY_physical⟩, old.2⟩



theorem yG_good : ∀ q ∈ G0 :: L0.point.y, Stair44TailBounds.good (StairPlaceFast.ugB q) = true := by
  have h : (G0 :: L0.point.y).all (fun q => Stair44TailBounds.good (StairPlaceFast.ugB q)) = true := by
    rw [y_eq, G0_val]; decide +kernel
  exact fun q hq => List.all_eq_true.mp h q hq

/-- The new square sits on sites of the stock square, `point.y` and `G0` only. -/
theorem program_sites (k : Fp) : StairSiteAvoidance.PieceOK Stair44Release.holes StairSiteAvoidance.UG (program k) := by
  have old := Stair44Release.squareSites k
  have hsub : ∀ q ∈ Stair44Release.holes, q ∈ Stair44Square.hs := by
    change ∀ q ∈ StairPhysicalInventory.physicalHoles, _
    rw [StairPhysicalLayout.physicalHoles_eq_nat, Stair44Square.hs_eq]
    decide +kernel
  have extra (q : Wire) (hq : q ∈ G0 :: L0.point.y) :
      (StairSiteAvoidance.UG q ∈ StairHoleSupport.recordArena ∧ StairSiteAvoidance.UG q ∉ StairHoleSupport.oldHoles) ∧
        StairSiteAvoidance.UG q ∉ Stair44Release.holes := by
    have g := ECDSAAdd.Entrant.Stair44Square.good_sites _ (yG_good q hq)
    have maps : StairSiteAvoidance.UG q = StairPlaceFast.ugB q := StairPlaceFast.ug_eqB q
    rw [maps]
    exact ⟨⟨g.1, g.2.1⟩, fun h => g.2.2 (hsub _ h)⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases wires_program k x hx with h | h | h
    · exact old.1 x h
    · exact (extra x (List.mem_cons_of_mem _ h)).1
    · exact (extra x (by rw [h]; exact List.mem_cons_self)).1
  · rcases wires_program k x hx with h | h | h
    · exact old.2 x h
    · exact (extra x (List.mem_cons_of_mem _ h)).2
    · exact (extra x (by rw [h]; exact List.mem_cons_self)).2

/-- Same Toffoli and measurement counts as the stock square; 510 more gate slots (the fan-outs). -/
theorem program_counts (k : Fp) :
    toffoliCount (program k) = toffoliCount (Stair44Square.program k) ∧
    measurementCount (program k) = measurementCount (Stair44Square.program k) ∧
    Challenge.gateSlots (program k) = Challenge.gateSlots (Stair44Square.program k) + 510 := by
  have hold : Stair44Square.program k = placedN PDSplitLeafSquare.brC PDSplitLeafSquare.brB PDSplitLeafSquare.brA ++
      StairEntryRehost.routed (k - (C163Low4Offsets.delta : Fp)) := rfl
  have fs : Challenge.gateSlots fanY = 255 := by
    show Challenge.gateSlots ((List.range' 258 255).map (fun q => Instr.CX 513 q)) = 255
    have h : ∀ l : List Wire, Challenge.gateSlots (l.map (fun q => Instr.CX 513 q)) = l.length := by
      intro l; induction l with
      | nil => simp [Baselines.gateSlots_nil]
      | cons a l ih => simp only [List.map_cons, Baselines.gateSlots_cons, Challenge.instructionSlots, ih,
          List.length_cons]; omega
    rw [h, List.length_range']
  have pc := placedO_counts
  rw [program, hold]
  refine ⟨?_, ?_, ?_⟩
  · rw [toffoliCount_append, toffoliCount_append, toffoliCount_append, toffoliCount_append, fanY_counts.1,
      (renameProgram_counts rotY placedO).1, pc.1]; omega
  · rw [measurementCount_append, measurementCount_append, measurementCount_append, measurementCount_append,
      fanY_counts.2, (renameProgram_counts rotY placedO).2, pc.2.1]; omega
  · rw [Challenge.gateSlots_append, Challenge.gateSlots_append, Challenge.gateSlots_append,
      Challenge.gateSlots_append, fs, Baselines.rename_gateSlots, pc.2.2]; omega

/-! ## One repeated control (`CCX G0 G0 _`), removed by the entry's normalization -/

theorem rc_append (p q : Program) :
    Baselines.repeatedControls (p ++ q) = Baselines.repeatedControls p + Baselines.repeatedControls q := by
  induction p with
  | nil => simp [Baselines.repeatedControls]
  | cons i p ih =>
    cases i <;> (simp only [List.cons_append, Baselines.repeatedControls, ih]; try omega)

theorem rc_rename (f : Wire → Wire) (p : Program) :
    Baselines.repeatedControls p ≤ Baselines.repeatedControls (renameProgram f p) := by
  induction p with
  | nil => exact Nat.le_refl _
  | cons i p ih =>
    have e : renameProgram f (i :: p) = renameInstr f i :: renameProgram f p := rfl
    rw [e]
    cases i with
    | CCX a b t =>
      simp only [renameInstr, Baselines.repeatedControls]
      by_cases h : a = b
      · subst h; simp only [if_true]; omega
      · simp only [h, if_false]; split <;> omega
    | X t => simpa only [renameInstr, Baselines.repeatedControls] using ih
    | CX c t => simpa only [renameInstr, Baselines.repeatedControls] using ih
    | measureX t c0 c1 => simpa only [renameInstr, Baselines.repeatedControls] using ih

theorem rc_place (L : ControlledPointLayout) (P : Program) :
    Baselines.repeatedControls P ≤ Baselines.repeatedControls (SquareCarryLoan719BF.place L P) := by
  dsimp only [SquareCarryLoan719BF.place]
  repeat refine le_trans ?_ (rc_rename _ _)
  exact le_refl _

theorem pAo_rc : 1 ≤ Baselines.repeatedControls pAo := by
  obtain ⟨b, bs, hb⟩ : ∃ b bs, cfgA.bank = b :: bs := by
    cases h : cfgA.bank with
    | nil =>
      have h1 := cfgA_valid.bankLen
      have h2 : cfgA.n = 128 := rfl
      rw [h, h2] at h1; simp at h1
    | cons b bs => exact ⟨b, bs, rfl⟩
  rw [pAo, srcA_lit, hb]
  simp only [copyRegister, copyGate, List.singleton_append, Baselines.repeatedControls, if_true]
  omega

theorem program_rc (k : Fp) : 1 ≤ Baselines.repeatedControls (program k) := by
  have a := pAo_rc
  have hb : Baselines.repeatedControls pAo ≤ Baselines.repeatedControls brAo := by
    rw [brAo_split, rc_append, rc_append, rc_append, rc_append]; omega
  have hc : Baselines.repeatedControls brAo ≤ Baselines.repeatedControls coreO := by
    rw [coreO, coreN, rc_append, rc_append]; omega
  have hp : Baselines.repeatedControls coreO ≤ Baselines.repeatedControls placedO := by
    rw [placedO_def]; exact rc_place L0 coreO
  have hr := rc_rename rotY placedO
  rw [program, rc_append, rc_append, rc_append]
  omega

end ECDSAAdd.Entrant.SquareOdd

-- ==== end SquareOdd ====

-- ==== begin SqOddContract (Rossnkama 92e58eea), folded into MainQ1 ====

/-!
# Odd-word interfaces around the square (converters `canon760OddLoan` / `center760OddLoan` removed)

The division kernel used to end with `canon760OddLoan` (odd word -> canonical value) and the
multiplication kernel used to start with `center760OddLoan` (canonical value -> odd word).  With both
deleted, the slope `λ` stays in odd-word form `oddWord (λ / 2)` on the numerator register from the end
of the division to the start of the multiplication, and the square reads it in that form.

* `EntryCorrectOddNC`  : the division kernel's contract (output in odd-word form).
* `SquareOddNC` : the square variant's contract (input in odd-word form, restored).
* `ExitMatchesOddNC`   : the multiplication kernel's contract (input in odd-word form).
* `PointDialogValuesOdd` : `PointDialogValues` with `y` in odd-word form (outer chain).
-/

section

namespace ECDSAAdd.Entrant.SqOddContract
open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField
open MappedCompressed.LaneA FrontierEntry1591Callers StairSemanticFinal

set_option linter.unusedVariables false in
/-- Division kernel without `canon760OddLoan`: as `OddOuterBridge.EntryCorrectOdd`, but the
    numerator register ends holding `oddWord ((Y / x) / 2)` instead of `(Y / x).val`; every other
    wire (work wires included) ends equal to the canonical source `s`. -/
def EntryCorrectOddNC (K : Program) : Prop :=
  ∀ (hn : (skywalkSharedWires base).Nodup) (hlo : History5.HistoryAbove base)
    (ho : ∀ q ∈ [base 2400, base 2409, base 2410], q ∉ skywalkSharedWires base)
    (hf : MixedTranscriptReplayLayout base (base 2400) (base 2409) (base 2410) (mixedTranscriptTape base))
    (x : Nat) (Y : Fp) (hx0 : 0 < x) (hx : x < p) (s t : State) (m : List Bool)
    (hin : SkywalkArithmeticInput base x Y.val s.basis)
    (hg0 : s.basis (base 2409) = false) (hs0 : s.basis (base 2410) = false)
    (phase : t.phase = s.phase)
    (same : ∀ q, q ∉ wireBlock base 2056 256 → t.basis q = s.basis q)
    (value : regValue (wireBlock base 2056 256) t.basis = EntryFuseOdd.oddWord (Y / 2)),
    let out := run K m t
    out.phase = s.phase ∧
      regValue (wireBlock base 2056 256) out.basis =
        EntryFuseOdd.oddWord (skywalkArithmeticResult true x Y / 2) ∧
      ∀ q, q ∉ wireBlock base 2056 256 → out.basis q = s.basis q

set_option linter.unusedVariables false in
/-- Multiplication kernel without `center760OddLoan`: as `OddOuterBridge.ExitMatchesOdd`, but it
    starts from `t`, which equals the canonical source `s` except on the numerator register, where
    it holds `oddWord (Y / 2)`.  The reference stays the stock `kernelX k` run from `s`. -/
def ExitMatchesOddNC (K : Program) (k : Nat) : Prop :=
  ∀ (hn : (skywalkSharedWires base).Nodup) (hlo : History5.HistoryAbove base)
    (ho : ∀ q ∈ [base 2400, base 2409, base 2410], q ∉ skywalkSharedWires base)
    (hf : MixedTranscriptReplayLayout base (base 2400) (base 2409) (base 2410) (mixedTranscriptTape base))
    (x : Nat) (Y : Fp) (hx0 : 0 < x) (hx : x < p) (s t : State) (m : List Bool)
    (input : SkywalkArithmeticInput base x Y.val s.basis)
    (hg0 : s.basis (base 2409) = false) (hs0 : s.basis (base 2410) = false)
    (phase : t.phase = s.phase)
    (same : ∀ q, q ∉ wireBlock base 2056 256 → t.basis q = s.basis q)
    (value : regValue (wireBlock base 2056 256) t.basis = EntryFuseOdd.oddWord (Y / 2)),
    let out := run K m t
    let ref := ParityEven.put (run (ParityXExitInverse23Kernel.kernelX k) m s)
                 ParityXExitInverse23Kernel.pkP (s.basis (base 2400) && decide (k < x))
    out.phase = ref.phase ∧
      regValue (wireBlock base 2056 256) out.basis = EntryFuseOdd.oddWord (Y * (x : Fp) / 2) ∧
      ∀ q, q ∉ wireBlock base 2056 256 → out.basis q = ref.basis q

/-- Square variant reading `λ` as `oddWord (λ / 2)` on `point.y`: from `t`, which equals the stock
    state `s` (values `X, Y = λ, G`) except on `point.y`, it ends equal to the stock square
    `Stair44Square.program k` run from `s` on every wire outside `point.y`, and `point.y` still holds
    `oddWord (Y / 2)`. -/
def SquareOddNC (P : Program) (k : Fp) : Prop :=
  ∀ (X Y : Fp) (G : Bool) (origin : BasisState) (s t : State) (m : List Bool),
    PointDialogValues Baselines.layout X Y G origin s.basis →
    t.phase = s.phase →
    (∀ q, q ∉ Baselines.layout.point.y → t.basis q = s.basis q) →
    regValue Baselines.layout.point.y t.basis = EntryFuseOdd.oddWord (Y / 2) →
    (run P m t).phase = (run (Stair44Square.program k) m s).phase ∧
      regValue Baselines.layout.point.y (run P m t).basis = EntryFuseOdd.oddWord (Y / 2) ∧
      ∀ q, q ∉ Baselines.layout.point.y →
        (run P m t).basis q = (run (Stair44Square.program k) m s).basis q

/-- `PointDialogValues` with the `y` coordinate held as `oddWord (Y / 2)`. -/
structure PointDialogValuesOdd (L : ControlledPointLayout) (X Y : Fp) (G : Bool)
    (origin s : BasisState) : Prop where
  x : regValue L.point.x s = X.val
  y : regValue L.point.y s = EntryFuseOdd.oddWord (Y / 2)
  generic : s L.core.generic = G
  clean : regValue L.dialogPool s = 0
  rest : ∀ q, q ∉ L.point.x ++ L.point.y → s q = origin q

end ECDSAAdd.Entrant.SqOddContract

end

section

namespace ECDSAAdd.Entrant.SqOddContract
open ECDSAAdd Arithmetic Secp256k1 ControlledPointLayout MappedCompressed CompressedPointDialog
  CompressedAllocation CompressedFieldSupport DirectSkywalk E1QubitPlacement E1ReflectedPlacement
  StairSquareHolesCore StairEntryRehost
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private def e1BY (q : Nat) : Nat :=
  StairPlaceFast.swB 1558 736 (StairPlaceFast.swB 1557 738 (StairPlaceFast.swB 1042 737
    (StairPlaceFast.swB 1813 527 (StairPlaceFast.swB 738 740 (StairPlaceFast.swB 737 739
      (StairPlaceFast.swB 527 741 q))))))

private theorem e1Y_eq (q : Wire) : E1QubitPlacement.sig (E1QubitPlacement.rho q) = e1BY q := by
  unfold E1QubitPlacement.sig E1QubitPlacement.phaseHost E1QubitPlacement.nativeSwap
    E1QubitPlacement.rho e1BY
  simp only [Equiv.trans_apply, StairPlaceFast.swap_eq_sw, StairPlaceFast.swB_eq]
  rfl

private def pmBY (q : Nat) : Nat :=
  StairPlaceFast.pwB (StairPlaceFast.swB 785 1813 (e1BY q) - 16)

private theorem pmapRY_fast (q : Wire) : pmapR Baselines.layout q = pmBY q := by
  show wireFn2 Baselines.layout (E1QubitPlacement.sig (E1QubitPlacement.rho q)) = _
  rw [StairPlaceFast.wireFn2_eqB, e1Y_eq]
  rfl

/-- Outside `Baselines.layout.point.y = [258, 514)`. -/
def offY (q : Nat) : Bool := Nat.blt q 258 || Nat.ble 514 q

private def fastPrefixY (x : Wire) := StairPlaceFast.swB 4840 4627 (pmBY x)
private def fastSuffixY (x : Wire) := StairPlaceFast.swB 4835 4373 (StairPlaceFast.swB 4836 4374
  (StairPlaceFast.swB 4837 4375 (StairPlaceFast.swB 4838 4376 (StairPlaceFast.swB 4839 4377 (pmBY x)))))
private theorem prefixY_eq (x : Wire) : compareWire x = fastPrefixY x := by
  have eq : StairSquareEntryR.entryPairs = [(4840,4627)] := by decide +kernel
  simp only [compareWire,eq,permutation,Equiv.trans_apply,Equiv.refl_apply,fastPrefixY,
    StairPlaceFast.swB_eq,StairPlaceFast.swap_eq_sw,pmapRY_fast]
private theorem suffixY_eq (x : Wire) : suffixWire x = fastSuffixY x := by
  simp only [suffixWire,moves_eq,physicalMoves,permutation,Equiv.trans_apply,Equiv.refl_apply,fastSuffixY,
    StairPlaceFast.swB_eq,StairPlaceFast.swap_eq_sw,pmapRY_fast]
private theorem prefix_offY : (compareLabels base (base 2400)).all
    (fun x => offY (fastPrefixY x)) = true := by decide +kernel
private theorem suffix_offY : (E1Reflected.Square31.mS5 base (base 2400)).all
    (fun x => offY (fastSuffixY x)) = true := by decide +kernel

theorem offY_sound (q : Wire) (h : offY q = true) : q ∉ Baselines.layout.point.y := by
  have hy : Baselines.layout.point.y = List.range' 258 256 := by decide +kernel
  rw [hy, List.mem_range']
  simp only [offY, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  omega

/-- The square's routed tail never touches `point.y` (the `hTy` premise of the square simulation). -/
theorem routed_avoids_y (k : Fp) : ∀ q ∈ wires (StairEntryRehost.routed k), q ∉ Baselines.layout.point.y := by
  intro q hq
  apply offY_sound
  have h := List.mem_toFinset.mp (uses_labels k hq)
  simp only [labels,List.mem_append,List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with ((⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)|rfl|rfl)
  · rw [prefixY_eq]; exact List.all_eq_true.mp prefix_offY x hx
  · rw [suffixY_eq]; exact List.all_eq_true.mp suffix_offY x hx
  · decide +kernel
  · decide +kernel

end ECDSAAdd.Entrant.SqOddContract

end

section

namespace ECDSAAdd.Entrant.SqOddContract
open ECDSAAdd Arithmetic Secp256k1

/-- The square of the folded odd word: with `w = oddWord (Y / 2)` (two's complement `R`,
    `2R + 1 = Y`), `M = (w ≥ 2^255 ? 2^256 - 1 - w : w)` and `N = 1 + 2M = |2R + 1|`, so
    `N^2 = Y^2 (mod p)`. -/
theorem oddWord_square (Y : Fp) :
    (1 + 2 * (if 2 ^ 255 ≤ EntryFuseOdd.oddWord (Y / 2) then 2 ^ 256 - 1 - EntryFuseOdd.oddWord (Y / 2)
      else EntryFuseOdd.oddWord (Y / 2))) ^ 2 % p = Y.val ^ 2 % p := by
  letI : NeZero p := ⟨p_prime.ne_zero⟩
  have hc := BalancedField.constants
  have hb := BalancedField.centerFp_bounds (Y / 2)
  have hcast := BalancedField.centerFp_cast (Y / 2)
  unfold BalancedField.Centered at hb
  generalize hz : BalancedField.centerFp (Y / 2) = z at hb hcast
  have hw : (EntryFuseOdd.oddWord (Y / 2) : Int) =
      (if z < 0 then z + BalancedField.q else z - BalancedField.q - 1) % ((2 ^ 256 : Nat) : Int) := by
    unfold EntryFuseOdd.oddWord EntryFuseOdd.oddRep BalancedField.encodeWord
    rw [hz, Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
  generalize EntryFuseOdd.oddWord (Y / 2) = w at hw ⊢
  have h255 : ((2 ^ 255 : Nat) : Int) = 57896044618658097711785492504343953926634992332820282019728792003956564819968 := by
    norm_num
  have h256 : ((2 ^ 256 : Nat) : Int) = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
    norm_num
  rw [h255] at hc
  rw [h256] at hw
  -- the integer value of `N`
  have hN : ((1 + 2 * (if 2 ^ 255 ≤ w then 2 ^ 256 - 1 - w else w) : Nat) : Int) =
      (if z < 0 then 2 * z + (p : Int) else (p : Int) - 2 * z) := by
    have e255 : (2 : Nat) ^ 255 = 57896044618658097711785492504343953926634992332820282019728792003956564819968 := by
      norm_num
    have e256 : (2 : Nat) ^ 256 = 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
      norm_num
    rw [e255, e256]
    by_cases hneg : z < 0
    · rw [if_pos hneg] at hw ⊢
      have hw' : (w : Int) = z + BalancedField.q := by omega
      have hlt : ¬ (57896044618658097711785492504343953926634992332820282019728792003956564819968 ≤ w) := by
        omega
      rw [if_neg hlt]
      push_cast
      omega
    · rw [if_neg hneg] at hw ⊢
      have hw' : (w : Int) = z - BalancedField.q - 1 + 115792089237316195423570985008687907853269984665640564039457584007913129639936 := by
        omega
      have hge : 57896044618658097711785492504343953926634992332820282019728792003956564819968 ≤ w := by
        omega
      rw [if_pos hge]
      have hsub : ((115792089237316195423570985008687907853269984665640564039457584007913129639936 - 1 - w : Nat) : Int) =
          115792089237316195423570985008687907853269984665640564039457584007913129639936 - 1 - (w : Int) := by
        have : w ≤ 115792089237316195423570985008687907853269984665640564039457584007913129639936 - 1 := by omega
        omega
      push_cast [hsub]
      omega
  -- `(N : Fp) = ± Y`
  generalize hM : (1 + 2 * (if 2 ^ 255 ≤ w then 2 ^ 256 - 1 - w else w)) = N at hN ⊢
  have hp0 : ((p : Nat) : Fp) = 0 := ZMod.natCast_self p
  have hY : (2 : Fp) * (z : Fp) = Y := by
    rw [hcast, ← mul_div_assoc, mul_div_cancel_left₀ _ (by decide : (2 : Fp) ≠ 0)]
  have hNF : (N : Fp) = Y ∨ (N : Fp) = -Y := by
    have h1 : ((N : Int) : Fp) = (N : Fp) := by simp
    rw [← h1, hN]
    split_ifs
    · left; push_cast; rw [hp0, add_zero, hY]
    · right; push_cast; rw [hp0, zero_sub, hY]
  rw [← ZMod.val_natCast (n := p) (N ^ 2), ← ZMod.val_natCast (n := p) (Y.val ^ 2)]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val]
  rcases hNF with h | h <;> rw [h]
  ring

end ECDSAAdd.Entrant.SqOddContract

end

-- ==== end SqOddContract ====

end

section

open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Arithmetic.MappedCompressed

section

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldCosts
open Arithmetic MappedCompressed Stair44Resources StairConcreteAssembly StairArchiveInactive
open StairArchiveRelease StairArchiveNativeCut StairArchiveTen StairArchiveGates
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
attribute [local irreducible] toffoliCount measurementCount StairGroups.packet
  StairArchiveInactive.packet fieldHook

def distributed (d : Bool) (j n : Nat) :=
  PacketSequence.program d (StairArchiveInactive.packet d) j n
theorem ren (f : Wire → Wire) (a b : Program) : renameProgram f (a++b)=renameProgram f a++renameProgram f b := List.map_append
theorem distribute (d : Bool) (j n : Nat) :
    StairHostsSchedule.hostedGroup hostPlan d 0 j n = distributed d j n := by
  change StairLoan.rebindMany StairSchedule.exclusiveRoles (StairPhysicalLayout.hosts 87)
    (renameProgram (OB5.sig 511) (PacketSequence.program d (StairGroups.packet d 0) j n)) = _
  simp only [hosts_eq,distributed,renameProgram_comp]
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    cases d <;> simp only [PacketSequence.program,if_true,if_false,Bool.false_eq_true,
      ren,ih,StairArchiveInactive.packet,hosts_eq,renameProgram_comp]

def group (d : Bool) (j n : Nat) := StairHostsSchedule.hostedGroup hostPlan d 0 j n

def ordered (d : Bool) (a b : Program) := if d then a++b else b++a


/-- oddten: packets `1..84` of both kernels run the odd-word cell (`dstart` / `dend` on the division kernel,
`mend` / `mstart` on the multiplication kernel), inside the archive ten-blocks too; packets `85..84` run the
record packets. -/
def oddPk (d : Bool) (k : Nat) : Program :=
  if 1≤k ∧ k<84 then RouteA.Rolling1588.packet d k
  else if k=84 then OddFullPass.P1LifeLoan.packet d 0 84
  else ECDSAAdd.Entrant.Rolling1588.packet d k

/-- packet `k` of the field group, hosted like the record packets. -/
def opk (d : Bool) (k : Nat) : Program :=
  StairLoan.rebindMany StairSchedule.exclusiveRoles (StairPhysicalLayout.hosts 87)
    (renameProgram (OB5.sig 511) (oddPk d k))

def ogroup (d : Bool) (j n : Nat) : Program := PacketSequence.program d (opk d) j n

/-- Swap of the retired carry `base 760` with the archive tag `base 720`. -/
def rawSwap : Equiv.Perm Wire := Equiv.swap (base 760) (base 720)

/-- Field-body packet `k` (`10 ≤ k ≤ 84`) with its five trits decoded once
(`RouteA.Rolling1588.rawPacket`), hosted like `opk`: its half-window carry sits on the archive tag
`base 720`, which is clean between the archive ten-blocks. Other packets stay `opk`. -/
def rpk (d : Bool) (k : Nat) : Program :=
  if 10≤k ∧ k≤84 then
    renameProgram rawSwap (StairLoan.rebindMany StairSchedule.exclusiveRoles (StairPhysicalLayout.hosts 87)
      (renameProgram (OB5.sig 511) (RouteA.Rolling1588.rawPacket d k)))
  else opk d k

/-- A native leg of the field body built from `rpk`. -/
def rgroup (d : Bool) (j n : Nat) : Program := PacketSequence.program d (rpk d) j n
def ofirst (j : Nat) (rev : Bool) := opk (!rev) (if rev then j+1 else j)
def osecond (j : Nat) (rev : Bool) := opk (!rev) (if rev then j else j+1)
/-- dadon's archive ten-block around the field group's own packets `j`, `j+1`. -/
def oten (j : Nat) (rev : Bool) :=
  fieldHook j (enter rev) ++ (ofirst j rev ++ (fieldHook j (shift rev) ++
    (osecond j rev ++ fieldHook j (leave rev))))

/-- Swap replacing `base 720` with `sLetter 435` (`rest87_A[6]`) as the 1-bit archive tag. -/
def tagSwap : Equiv.Perm Wire :=
  Equiv.swap (base 720) (StairPhysicalLayout.sLetter 435)

/-- The 7 wires of `rest87_A` (checkpoint bit-length register at `B = 87`, value `< 87`). -/
def rest87A : List Wire :=
  [ StairPhysicalLayout.sLetter 425, StairPhysicalLayout.sLetter 426
  , StairPhysicalLayout.sLetter 428, StairPhysicalLayout.sLetter 430
  , StairPhysicalLayout.sLetter 431, StairPhysicalLayout.sLetter 433
  , StairPhysicalLayout.sLetter 435 ]

/-- The 7 payload wires `Prefix1590.payload0 1..7` (value in `TagPack1542.used7`). -/
def p0Sites : List Wire :=
  (List.finRange 7).map (fun i => Prefix1590.payload0 ⟨i.val + 1, by omega⟩)

/-- The 8 payload wires of packet `k` (`1 ≤ k ≤ 9`) in field-tail coordinates. -/
def pkSitesOf (k : Nat) : List Wire :=
  (List.finRange 8).map (fun i =>
    StairArchiveInactive.host (OB5.sig 511 (History5.historyMap base (5 * k) (NewHistory5.payloadPort i))))

/-- The 72 payload wires of packets `1..9`. -/
def pkSites : List Wire :=
  (List.range' 1 9).flatMap pkSitesOf

/-- The 19 clean ancillas from `ArchiveFieldScratch.indices.map hole`. -/
def ancSites : List Wire :=
  (ArchiveFieldScratch.indices.map ArchiveFieldScratch.hole).take 19

/-- The 105-wire placement table for `TagPack1542` (`0..6 ↦ rest87A`, `7..13 ↦ p0Sites`,
    `14..85 ↦ pkSites`, `86..104 ↦ ancSites`). -/
def tagSites : List Wire :=
  rest87A ++ p0Sites ++ pkSites ++ ancSites

def tagPort (q : Nat) : Wire :=
  tagSites[q]?.getD q

def packTag : Program :=
  renameProgram tagPort TagPack1542.packTagProg

def unpackTag : Program :=
  renameProgram tagPort TagPack1542.unpackTagProg

theorem tagSites_length : tagSites.length = 105 := by decide +kernel

theorem tagSites_nodup : tagSites.Nodup := StairLoan.nodup_of_mask _ (by decide +kernel)

theorem tagPort_inj : ∀ a ∈ Finset.range 105, ∀ b ∈ Finset.range 105, tagPort a = tagPort b → a = b := by
  intro a ha b hb eq
  have ha' : a < tagSites.length := by rw [tagSites_length]; exact Finset.mem_range.mp ha
  have hb' : b < tagSites.length := by rw [tagSites_length]; exact Finset.mem_range.mp hb
  simp only [tagPort, List.getElem?_eq_getElem ha', List.getElem?_eq_getElem hb', Option.getD_some] at eq
  exact (List.Nodup.getElem_inj_iff tagSites_nodup).mp eq

theorem packTag_counts :
    toffoliCount packTag = 84 ∧ measurementCount packTag = 33 ∧ Challenge.gateSlots packTag = 457 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [packTag, (renameProgram_counts _ _).1, TagPack1542.packTagProg_toffoliCount]
  · rw [packTag, (renameProgram_counts _ _).2, TagPack1542.packTagProg_measurementCount]
  · rw [packTag, Baselines.rename_gateSlots, TagPack1542.packTagProg_gateSlots]

theorem unpackTag_counts :
    toffoliCount unpackTag = 85 ∧ measurementCount unpackTag = 32 ∧ Challenge.gateSlots unpackTag = 456 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [unpackTag, (renameProgram_counts _ _).1, TagPack1542.unpackTagProg_toffoliCount]
  · rw [unpackTag, (renameProgram_counts _ _).2, TagPack1542.unpackTagProg_measurementCount]
  · rw [unpackTag, Baselines.rename_gateSlots, TagPack1542.unpackTagProg_gateSlots]

/-- Inner body of the field group (packets `10..84` + 22 archive ten-blocks). -/
def group84Body (d : Bool) : Program :=
  ordered d (oten 10 (!d)) (ordered d (rgroup d 12 1) (ordered d (oten 13 (!d)) (ordered d (rgroup d 15 1) (ordered d (oten 16 (!d)) (ordered d (rgroup d 18 1) (ordered d (oten 19 (!d)) (ordered d (rgroup d 21 1) (ordered d (oten 22 (!d)) (ordered d (rgroup d 24 1) (ordered d (oten 25 (!d)) (ordered d (rgroup d 27 1) (ordered d (oten 28 (!d)) (ordered d (rgroup d 30 1) (ordered d (oten 31 (!d)) (ordered d (rgroup d 33 2) (ordered d (oten 35 (!d)) (ordered d (rgroup d 37 2) (ordered d (oten 39 (!d)) (ordered d (rgroup d 41 2) (ordered d (oten 43 (!d)) (ordered d (rgroup d 45 2) (ordered d (oten 47 (!d)) (ordered d (rgroup d 49 2) (ordered d (oten 51 (!d)) (ordered d (rgroup d 53 2) (ordered d (oten 55 (!d)) (ordered d (rgroup d 57 2) (ordered d (oten 59 (!d)) (ordered d (rgroup d 61 2) (ordered d (oten 63 (!d)) (ordered d (rgroup d 65 2) (ordered d (oten 67 (!d)) (ordered d (rgroup d 69 2) (ordered d (oten 71 (!d)) (ordered d (rgroup d 73 1) (ordered d (oten 74 (!d)) (ordered d (rgroup d 76 1) (ordered d (oten 77 (!d)) (ordered d (rgroup d 79 1) (ordered d (oten 80 (!d)) (ordered d (rgroup d 82 1) ((oten 83 (!d))))))))))))))))))))))))))))))))))))))))))))

/-- Unbracketed 1543-tag field group (kept for reference in `WindowFieldJourney`). -/
def group84Raw (d : Bool) : Program :=
  ordered d (ogroup d 1 9) (group84Body d)

/-- The 1542-qubit field group: `group84Body d` has its archive tag `base 720` swapped onto
    `sLetter 435` (`rest87A[6]`), bracketed by `packTag` (84 T, 33 M) and `unpackTag` (85 T, 32 M). -/
def group84 (d : Bool) : Program :=
  ordered d (ogroup d 1 9) (packTag ++ renameProgram tagSwap (group84Body d) ++ unpackTag)

theorem oddPk_mid (d : Bool) (k : Nat) (h1 : 1≤k) (h2 : k<84) : oddPk d k=RouteA.Rolling1588.packet d k := by
  unfold oddPk; rw [if_pos ⟨h1,h2⟩]
theorem oddPk_end (d : Bool) :
    oddPk d 84=OddFullPass.P1LifeLoan.packet d 0 84 := by
  unfold oddPk; rw [if_neg (by decide),if_pos rfl]
theorem oddPk_std (d : Bool) (k : Nat) (h : 84<k) : oddPk d k=ECDSAAdd.Entrant.Rolling1588.packet d k := by
  unfold oddPk; rw [if_neg (by omega),if_neg (by omega)]

/-- every packet of the family uses only wires of the record packet at its place (no new wire). -/
theorem oddPk_sub (d : Bool) (k : Nat) : wires (oddPk d k) ⊆ wires (ECDSAAdd.Entrant.Rolling1588.packet d k) := by
  by_cases h12 : 1≤k ∧ k<84
  · rw [oddPk_mid d k h12.1 h12.2]
    cases d
    · exact StairLoanGroupSupport.c45_oddPacket_sub_false k
    · exact StairLoanGroupSupport.c45_oddPacket_sub k
  by_cases h3 : k=84
  · subst h3
    rw [oddPk_end]
    have h0 := OddFullPass.P1LifeLoan.packet_wires_sub d 0 84 (by decide)
    simpa only [StairGroups.packet_zero] using h0
  · intro q hq
    unfold oddPk at hq
    rwa [if_neg h12,if_neg h3] at hq

/-- the odd packets are physical. -/
theorem oddPk_physical (d : Bool) (k : Nat) (hlo : 1≤k) (hk : k≤84) : GatePhysical (oddPk d k) := by
  by_cases h2 : k<84
  · rw [oddPk_mid d k hlo h2]
    exact RouteA.Rolling1588.packet_physical d k (by omega)
  · have h3 : k=84 := by omega
    subst h3
    rw [oddPk_end]
    exact OddFullPass.P1LifeLoan.packet_physical d 0 84 (by decide)

theorem ot_opk_sub (d : Bool) (k : Nat) : wires (opk d k) ⊆ wires (StairArchiveInactive.packet d k) := by
  simp only [opk,StairArchiveInactive.packet,StairArchiveInactive.hosts_eq,StairGroups.packet_zero]
  exact StairLoanGroupSupport.rename_sub _ _ _ (StairLoanGroupSupport.rename_sub _ _ _ (oddPk_sub d k))

theorem ot_opk_std (d : Bool) (k : Nat) (h : 84<k) : opk d k=StairArchiveInactive.packet d k := by
  simp only [opk,StairArchiveInactive.packet,StairGroups.packet_zero,oddPk_std d k h]

theorem ot_group_eq (d : Bool) (j n : Nat) : group d j n=StairLoan.rebindMany StairSchedule.exclusiveRoles
    (StairPhysicalLayout.hosts 87) (renameProgram (OB5.sig 511) (PacketSequence.program d (StairGroups.packet d 0) j n)) :=
  rfl

theorem ot_ogroup_sub (d : Bool) (j n : Nat) : wires (ogroup d j n) ⊆ wires (group d j n) := by
  rw [group,distribute]
  exact StairLoanGroupSupport.sequence_sub d _ _ (fun k => ot_opk_sub d k) j n

theorem ot_oten_sub (j : Nat) (rev : Bool) : wires (oten j rev) ⊆ wires (ten j rev) := by
  simp only [oten,ten,ofirst,osecond,StairArchiveTen.first,StairArchiveTen.second]
  exact StairLoanGroupSupport.append_sub _ _ _ _ (Finset.Subset.refl _)
    (StairLoanGroupSupport.append_sub _ _ _ _ (ot_opk_sub _ _)
      (StairLoanGroupSupport.append_sub _ _ _ _ (Finset.Subset.refl _)
        (StairLoanGroupSupport.append_sub _ _ _ _ (ot_opk_sub _ _) (Finset.Subset.refl _))))
-- oddten:end WDEF

/-- the tape of the reference run is the actual tape (no cell any more). -/
def cellTape (_d : Bool) (m : List Bool) : List Bool := m




theorem ord (c : Cost) (d : Bool) (a b : Program) :
    c.measure (ordered d a b)=c.measure a+c.measure b := by
  cases d <;> simp [ordered,c.append,Nat.add_comm]

/-- every cost measure of a hosted record group is that of the record group. -/
theorem group_measure (c : Cost) (d : Bool) (j n : Nat) :
    c.measure (group d j n) = c.measure (ECDSAAdd.Entrant.Rolling1588.groups d j n) := by
  rw [group, distribute]
  unfold distributed ECDSAAdd.Entrant.Rolling1588.groups
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    cases d <;> simp only [PacketSequence.program, if_true, if_false, Bool.false_eq_true, c.append, ih,
      StairArchiveInactive.packet, StairArchiveInactive.hosts_eq, c.rename, StairGroups.packet_zero]

attribute [local irreducible] opk

theorem opk_measure (c : Cost) (d : Bool) (k : Nat) : c.measure (opk d k)=c.measure (oddPk d k) := by
  simp only [opk,StairArchiveInactive.hosts_eq,c.rename]

theorem ogroup_measure (c : Cost) (d : Bool) (j n : Nat) :
    c.measure (ogroup d j n)=c.measure (PacketSequence.program d (oddPk d) j n) := by
  unfold ogroup
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    cases d <;> simp only [PacketSequence.program,if_true,if_false,Bool.false_eq_true,c.append,ih,opk_measure]

private theorem gsplit (c : Cost) (d : Bool) (p : Nat→Program) (j n k : Nat) :
    c.measure (PacketSequence.program d p j (n+k))=
      c.measure (PacketSequence.program d p j n)+c.measure (PacketSequence.program d p (j+n) k) := by
  cases d
  · rw [RouteA.Rolling1588.odd45_program_false_add,c.append]; omega
  · rw [RouteA.Rolling1588.odd45_program_true_add,c.append]

private theorem oneP (c : Cost) (d : Bool) (p : Nat→Program) (j : Nat) :
    c.measure (PacketSequence.program d p j 1)=c.measure (p j) := by
  cases d <;> simp only [PacketSequence.program,if_true,if_false,Bool.false_eq_true,List.append_nil,List.nil_append]

private theorem oseq_congr (d : Bool) (p q : Nat→Program) :
    ∀ (n j : Nat), (∀ k, j≤k → k<j+n → p k=q k) →
      PacketSequence.program d p j n=PacketSequence.program d q j n
  | 0, _, _ => rfl
  | n+1, j, h => by
    have hj := h j (Nat.le_refl j) (by omega)
    have rest := oseq_congr d p q n (j+1) (fun k a b => h k (by omega) (by omega))
    cases d <;> simp only [PacketSequence.program,if_true,if_false,Bool.false_eq_true,hj,rest]

private theorem opartition (c : Cost) (d : Bool) :
    c.measure (ogroup d 1 84) = c.measure (ogroup d 1 9)+c.measure (ogroup d 10 2)+c.measure (ogroup d 12 1)+c.measure (ogroup d 13 2)+c.measure (ogroup d 15 1)+c.measure (ogroup d 16 2)+c.measure (ogroup d 18 1)+c.measure (ogroup d 19 2)+c.measure (ogroup d 21 1)+c.measure (ogroup d 22 2)+c.measure (ogroup d 24 1)+c.measure (ogroup d 25 2)+c.measure (ogroup d 27 1)+c.measure (ogroup d 28 2)+c.measure (ogroup d 30 1)+c.measure (ogroup d 31 2)+c.measure (ogroup d 33 2)+c.measure (ogroup d 35 2)+c.measure (ogroup d 37 2)+c.measure (ogroup d 39 2)+c.measure (ogroup d 41 2)+c.measure (ogroup d 43 2)+c.measure (ogroup d 45 2)+c.measure (ogroup d 47 2)+c.measure (ogroup d 49 2)+c.measure (ogroup d 51 2)+c.measure (ogroup d 53 2)+c.measure (ogroup d 55 2)+c.measure (ogroup d 57 2)+c.measure (ogroup d 59 2)+c.measure (ogroup d 61 2)+c.measure (ogroup d 63 2)+c.measure (ogroup d 65 2)+c.measure (ogroup d 67 2)+c.measure (ogroup d 69 2)+c.measure (ogroup d 71 2)+c.measure (ogroup d 73 1)+c.measure (ogroup d 74 2)+c.measure (ogroup d 76 1)+c.measure (ogroup d 77 2)+c.measure (ogroup d 79 1)+c.measure (ogroup d 80 2)+c.measure (ogroup d 82 1)+c.measure (ogroup d 83 2) := by
  have p0 := gsplit c d (opk d) 1 9 75
  have p1 := gsplit c d (opk d) 10 2 73
  have p2 := gsplit c d (opk d) 12 1 72
  have p3 := gsplit c d (opk d) 13 2 70
  have p4 := gsplit c d (opk d) 15 1 69
  have p5 := gsplit c d (opk d) 16 2 67
  have p6 := gsplit c d (opk d) 18 1 66
  have p7 := gsplit c d (opk d) 19 2 64
  have p8 := gsplit c d (opk d) 21 1 63
  have p9 := gsplit c d (opk d) 22 2 61
  have p10 := gsplit c d (opk d) 24 1 60
  have p11 := gsplit c d (opk d) 25 2 58
  have p12 := gsplit c d (opk d) 27 1 57
  have p13 := gsplit c d (opk d) 28 2 55
  have p14 := gsplit c d (opk d) 30 1 54
  have p15 := gsplit c d (opk d) 31 2 52
  have p16 := gsplit c d (opk d) 33 2 50
  have p17 := gsplit c d (opk d) 35 2 48
  have p18 := gsplit c d (opk d) 37 2 46
  have p19 := gsplit c d (opk d) 39 2 44
  have p20 := gsplit c d (opk d) 41 2 42
  have p21 := gsplit c d (opk d) 43 2 40
  have p22 := gsplit c d (opk d) 45 2 38
  have p23 := gsplit c d (opk d) 47 2 36
  have p24 := gsplit c d (opk d) 49 2 34
  have p25 := gsplit c d (opk d) 51 2 32
  have p26 := gsplit c d (opk d) 53 2 30
  have p27 := gsplit c d (opk d) 55 2 28
  have p28 := gsplit c d (opk d) 57 2 26
  have p29 := gsplit c d (opk d) 59 2 24
  have p30 := gsplit c d (opk d) 61 2 22
  have p31 := gsplit c d (opk d) 63 2 20
  have p32 := gsplit c d (opk d) 65 2 18
  have p33 := gsplit c d (opk d) 67 2 16
  have p34 := gsplit c d (opk d) 69 2 14
  have p35 := gsplit c d (opk d) 71 2 12
  have p36 := gsplit c d (opk d) 73 1 11
  have p37 := gsplit c d (opk d) 74 2 9
  have p38 := gsplit c d (opk d) 76 1 8
  have p39 := gsplit c d (opk d) 77 2 6
  have p40 := gsplit c d (opk d) 79 1 5
  have p41 := gsplit c d (opk d) 80 2 3
  have p42 := gsplit c d (opk d) 82 1 2
  simp only [ogroup]
  norm_num only [] at p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20 p21 p22 p23 p24 p25 p26 p27 p28 p29 p30 p31 p32 p33 p34 p35 p36 p37 p38 p39 p40 p41 p42
  omega


theorem ooverhead (j : Nat) (d : Bool) :
    toffoliCount (oten j (!d)) = toffoliCount (ogroup d j 2)+(if d then 105 else 101) ∧
    measurementCount (oten j (!d)) = measurementCount (ogroup d j 2)+(if d then 106 else 101) := by
  cases d <;>
    simp only [ogroup,PacketSequence.program,Bool.not_true,Bool.not_false,oten,ofirst,osecond,
      enter,shift,leave,fieldHook,program,if_true,if_false,Bool.false_eq_true,List.nil_append,
      List.append_nil,toffoliCount_append,measurementCount_append,(renameProgram_counts _ _).1,
      (renameProgram_counts _ _).2,ReducedWindowArchives.enter0_counts.2.1,ReducedWindowArchives.switch0_counts.2.1,ReducedWindowArchives.leave0_counts.2.1,
      ReducedWindowArchives.enter1_counts.2.1,ReducedWindowArchives.switch1_counts.2.1,ReducedWindowArchives.leave1_counts.2.1,ReducedWindowArchives.enter0_counts.2.2.1,
      ReducedWindowArchives.switch0_counts.2.2.1,ReducedWindowArchives.leave0_counts.2.2.1,ReducedWindowArchives.enter1_counts.2.2.1,
      ReducedWindowArchives.switch1_counts.2.2.1,ReducedWindowArchives.leave1_counts.2.2.1] <;> constructor <;> omega

private theorem ofield_pieces (c : Cost) (d : Bool) :
    c.measure (ogroup d 1 84)=c.measure (RouteA.Rolling1588.groups d 1 83)+
      c.measure (oddPk d 84) := by
  rw [ogroup_measure]
  have b := gsplit c d (oddPk d) 1 83 1
  have p3 := oneP c d (oddPk d) 84
  have p2 := congrArg c.measure (oseq_congr d (oddPk d) (RouteA.Rolling1588.packet d) 83 1
    (fun k l u => oddPk_mid d k l (by omega)))
  norm_num only [] at b
  unfold RouteA.Rolling1588.groups
  omega

private theorem rfield_pieces (c : Cost) (d : Bool) :
    c.measure (group d 1 84)=c.measure (ECDSAAdd.Entrant.Rolling1588.groups d 1 83)+
      c.measure (ECDSAAdd.Entrant.Rolling1588.packet d 84) := by
  rw [group_measure]
  unfold ECDSAAdd.Entrant.Rolling1588.groups
  have b := gsplit c d (ECDSAAdd.Entrant.Rolling1588.packet d) 1 83 1
  have p3 := oneP c d (ECDSAAdd.Entrant.Rolling1588.packet d) 84
  norm_num only [] at b
  omega

/-- the hosted odd field packets 1..84 save 1260 T / 1680 M against the record packets 1..84. -/
theorem ofield_counts (d : Bool) :
    toffoliCount (ogroup d 1 84)+1260=toffoliCount (group d 1 84) ∧
    measurementCount (ogroup d 1 84)+1680=measurementCount (group d 1 84) := by
  have o1 := ofield_pieces tc d
  have o2 := ofield_pieces mc d
  have r1 := rfield_pieces tc d
  have r2 := rfield_pieces mc d
  rw [show tc.measure=toffoliCount from rfl] at o1 r1
  rw [show mc.measure=measurementCount from rfl] at o2 r2
  have g := RouteA.Rolling1588.groups_count_delta d 1 83 (by decide)
  rw [if_neg (by cases d <;> decide)] at g
  have h84 := OddFullPass.P1LifeLoan.packet_counts d 0 84 (by decide)
  rw [StairGroups.packet_zero] at h84
  rw [oddPk_end] at o1 o2
  simp only [show FoldLoanTop.saving 0 = 0 from rfl] at h84
  norm_num only at h84
  simp only [if_true,if_false] at h84
  exact ⟨by omega,by omega⟩

theorem half760OddLoan_zero_eq (d : Bool) :
    OddFullPass.P1LifeLoan.half760OddLoan 0 d = P1Life.half (base 760) d base (base 2409) := by
  cases d <;> simp only [OddFullPass.P1LifeLoan.half760OddLoan,P1Life.half,
    OddFullPass.P1LifeLoan.forwardLoan,P1Life.forward,
    OddFullPass.P1LifeLoan.inverseLoan,P1Life.inverse,
    OddFullPass.P1LifeLoan.p1Seed,P1Life.p1Seed,
    OddFullPass.P1LifeLoan.rawAddLoan,P1Life.rawAdd,
    OddFullPass.P1LifeLoan.foldLoan,FoldLoanTop.choose_zero,FoldLoanTop.stock,P1Life.fold,
    OddFullPass.P1LifeLoan.rawSubLoan,P1Life.rawSub,
    OddFullPass.P1LifeLoan.unfoldLoan,P1Life.unfoldStep,
    OddFullPass.P1LifeLoan.compareBlockLoan,P1Life.compare,
    OddFullPass.P1LifeLoan.short_zero,OddFullPass.P1LifeLoan.previousShort,P1Life.shortConstAdd,
    OddFullPass.P1LifeLoan.orMajor,P1Life.orMajor,
    OddFullPass.P1LifeLoan.orErase,P1Life.orErase,
    OddFullPass.P1LifeLoan.prepareCompare,P1Life.prepareCompare,
    OddFullPass.P1LifeLoan.exposure,P1Life.exposure,
    StairLoan.addPrefixLoan_zero,StairLoan.mappedAddLoan_zero,
    StairLoan.addTopLoan_zero,StairLoan.mappedSubLoan_zero,
    StairLoan.compareLoan_zero,StairLoan.literalConstAddLoan_zero,
    show (0 : Nat) < 6 by decide,if_true,if_false,Bool.false_eq_true]

/-- gate slots of the hosted odd field packets against the record packets 1..84. -/
theorem ofield_slots (d : Bool) :
    slots.measure (ogroup d 1 84)+(if d then 14280 else 11760)=
      slots.measure (group d 1 84)+(if d then 0 else 0) := by
  have o := ofield_pieces slots d
  have r := rfield_pieces slots d
  rw [show slots.measure=Challenge.gateSlots from rfl] at o r ⊢
  have g := RouteA.Rolling1588.groups_slot_delta d 1 83 (by decide)
  rw [if_neg (by cases d <;> decide)] at g
  have h0eq := half760OddLoan_zero_eq d
  have h84sl : Challenge.gateSlots (OddFullPass.P1LifeLoan.packet d 0 84) + 5 * RouteA.Rolling1588.halfSlotSaving d =
      Challenge.gateSlots (ECDSAAdd.Entrant.Rolling1588.packet d 84) := by
    have h32 := RouteA.Rolling1588.cell_slot_delta d 84 3 2
    have h42 := RouteA.Rolling1588.cell_slot_delta d 84 4 2
    have hcEq : ∀ a b, OddFullPass.P1LifeLoan.cell d 0 84 a b = RouteA.Rolling1588.cell d 84 a b := by
      intro a b; cases d <;> simp only [OddFullPass.P1LifeLoan.cell,RouteA.Rolling1588.cell,
        OddFullPass.P1LifeLoan.halfWindow,RouteA.Rolling1588.halfWindow,RouteA.Rolling1588.halfWindowWith,
        Bool.false_eq_true,if_false,if_true,h0eq]
    cases d <;> simp only [OddFullPass.P1LifeLoan.packet,ECDSAAdd.Entrant.Rolling1588.packet,
      OddFullPass.P1LifeLoan.basePacket,ECDSAAdd.Entrant.Rolling1588.basePacket,
      Bool.false_eq_true,if_false,if_true,Baselines.rename_gateSlots,Challenge.gateSlots_append,hcEq] at h32 h42 ⊢ <;> omega
  rw [oddPk_end] at o
  cases d <;> simp only [RouteA.Rolling1588.halfSlotSaving,Bool.false_eq_true,if_false,if_true] at g h84sl o ⊢ <;> omega

section
attribute [local irreducible] rpk rgroup ogroup

theorem rpk_low (d : Bool) (k : Nat) (h : k<10 ∨ 84<k) : rpk d k=opk d k := by
  unfold rpk; rw [if_neg (by omega)]

theorem rgroup_low (d : Bool) : rgroup d 1 9=ogroup d 1 9 := by
  unfold rgroup ogroup
  exact oseq_congr d _ _ 9 1 (fun k _ u => rpk_low d k (by omega))

theorem oddPk_regular (d : Bool) (k : Nat) (h1 : 1≤k) (h2 : k≤84) :
    oddPk d k=renameProgram (shifted (Placement5.pi k)) (RouteA.Rolling1588.regularBasePacket d k) := by
  rcases (show k<84 ∨ k=84 by omega) with h|h
  · rw [oddPk_mid d k h1 h,RouteA.Rolling1588.packet,
      RouteA.Rolling1588.basePacket_regular d k (fun _ => by omega)]
  · subst h
    rw [oddPk_end,OddFullPass.P1LifeLoan.packet]
    have h0eq := half760OddLoan_zero_eq d
    have hcEq : ∀ a b, OddFullPass.P1LifeLoan.cell d 0 84 a b=RouteA.Rolling1588.cell d 84 a b := by
      intro a b
      cases d <;> simp only [OddFullPass.P1LifeLoan.cell,RouteA.Rolling1588.cell,
        OddFullPass.P1LifeLoan.halfWindow,RouteA.Rolling1588.halfWindow,RouteA.Rolling1588.halfWindowWith,
        Bool.false_eq_true,if_false,if_true,h0eq]
    cases d <;> simp only [OddFullPass.P1LifeLoan.basePacket,RouteA.Rolling1588.regularBasePacket,
      Bool.false_eq_true,if_false,if_true,hcEq]

theorem rpk_measure (c : Cost) (d : Bool) (k : Nat) (h1 : 10≤k) (h2 : k≤84) :
    c.measure (rpk d k)+(c.measure Rolling1588.d3short+c.measure Rolling1588.e3short)=c.measure (opk d k) := by
  have raw := RouteA.Rolling1588.rawPacket_measure_regular c d k
  have o : c.measure (opk d k)=c.measure (oddPk d k) := by
    simp only [opk,StairArchiveInactive.hosts_eq,c.rename]
  rw [o,oddPk_regular d k (by omega) h2,c.rename]
  rw [rpk,if_pos ⟨h1,h2⟩,c.rename,StairArchiveInactive.hosts_eq,c.rename,c.rename]
  omega

private theorem twoP (c : Cost) (d : Bool) (p : Nat→Program) (j : Nat) :
    c.measure (PacketSequence.program d p j 2)=c.measure (p j)+c.measure (p (j+1)) := by
  cases d
  · simp only [PacketSequence.program,Bool.false_eq_true,if_false,List.nil_append,c.append]
    omega
  · simp only [PacketSequence.program,if_true,List.append_nil,c.append]

theorem rgroup_measure1 (c : Cost) (d : Bool) (j : Nat) (h1 : 10≤j) (h2 : j≤84) :
    c.measure (rgroup d j 1)+(c.measure Rolling1588.d3short+c.measure Rolling1588.e3short)=c.measure (ogroup d j 1) := by
  rw [rgroup,ogroup,oneP,oneP]
  exact rpk_measure c d j h1 h2

theorem rgroup_measure2 (c : Cost) (d : Bool) (j : Nat) (h1 : 10≤j) (h2 : j≤83) :
    c.measure (rgroup d j 2)+2*(c.measure Rolling1588.d3short+c.measure Rolling1588.e3short)=c.measure (ogroup d j 2) := by
  have a := rpk_measure c d j h1 (by omega)
  have b := rpk_measure c d (j+1) (by omega) (by omega)
  rw [rgroup,ogroup,twoP,twoP]
  omega

/-- The field body's 31 native packets are fully decoded: each saves the shortened codec pair
`d3short`/`e3short` against `ogroup`. -/
private theorem osolve (c : Cost) (d : Bool) (delta : Nat)
    (h : ∀j,c.measure (oten j (!d))=c.measure (ogroup d j 2)+delta) :
    c.measure (group84 d)+31*(c.measure Rolling1588.d3short+c.measure Rolling1588.e3short)=
      c.measure (ogroup d 1 84)+22*delta+c.measure packTag+c.measure unpackTag := by
  simp only [group84,group84Body,ord,c.append,c.rename,h,opartition,
    ← rgroup_measure1 c d 12 (by decide) (by decide),
    ← rgroup_measure1 c d 15 (by decide) (by decide),
    ← rgroup_measure1 c d 18 (by decide) (by decide),
    ← rgroup_measure1 c d 21 (by decide) (by decide),
    ← rgroup_measure1 c d 24 (by decide) (by decide),
    ← rgroup_measure1 c d 27 (by decide) (by decide),
    ← rgroup_measure1 c d 30 (by decide) (by decide),
    ← rgroup_measure1 c d 73 (by decide) (by decide),
    ← rgroup_measure1 c d 76 (by decide) (by decide),
    ← rgroup_measure1 c d 79 (by decide) (by decide),
    ← rgroup_measure1 c d 82 (by decide) (by decide),
    ← rgroup_measure2 c d 33 (by decide) (by decide),
    ← rgroup_measure2 c d 37 (by decide) (by decide),
    ← rgroup_measure2 c d 41 (by decide) (by decide),
    ← rgroup_measure2 c d 45 (by decide) (by decide),
    ← rgroup_measure2 c d 49 (by decide) (by decide),
    ← rgroup_measure2 c d 53 (by decide) (by decide),
    ← rgroup_measure2 c d 57 (by decide) (by decide),
    ← rgroup_measure2 c d 61 (by decide) (by decide),
    ← rgroup_measure2 c d 65 (by decide) (by decide),
    ← rgroup_measure2 c d 69 (by decide) (by decide)]
  omega

end

section
attribute [local irreducible] wires renameProgram

theorem opk_hosted (d : Bool) (k : Nat) :
    opk d k=renameProgram (fun q => StairArchiveInactive.host (OB5.sig 511 q)) (oddPk d k) := by
  rw [opk,StairArchiveInactive.hosts_eq,renameProgram_comp]
  rfl

theorem rpk_hosted (d : Bool) (k : Nat) (h1 : 10≤k) (h2 : k≤84) :
    rpk d k=renameProgram (fun q => rawSwap (StairArchiveInactive.host (OB5.sig 511 q)))
      (RouteA.Rolling1588.rawPacket d k) := by
  rw [rpk,if_pos ⟨h1,h2⟩,StairArchiveInactive.hosts_eq,renameProgram_comp,renameProgram_comp]
  rfl

theorem host_760 : StairArchiveInactive.host (OB5.sig 511 (base 760))=base 760 := by decide +kernel

theorem opk_avoid720 (d : Bool) (k : Nat) (lo : 1≤k) (hi : k≤84) : base 720∉wires (opk d k) := by
  intro hw
  have yes := StairArchiveInactive.original d k (by omega) (ot_opk_sub d k hw)
  have chk : (List.range' 1 84).all (fun k => !(StairArchiveInactive.cover k).contains
      (StairArchiveInactive.preimage k (base 720)))=true := by decide +kernel
  have no := List.all_eq_true.mp chk k (List.mem_range'_1.mpr ⟨lo,by omega⟩)
  simp [yes] at no

theorem opk_avoid760 (d : Bool) (k : Nat) (lo : 1≤k) (hi : k≤84) : base 760∉wires (opk d k) := by
  rw [opk_hosted,renameProgram_support]
  intro used
  obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp used
  have inj : Function.Injective (fun q => StairArchiveInactive.host (OB5.sig 511 q)) :=
    StairArchiveInactive.host.injective.comp (OB5.sig_injective 511 (by decide))
  have same : q=base 760 := inj (eq.trans host_760.symm)
  rw [same,oddPk_regular d k lo hi] at hq
  exact RouteA.Rolling1588.regularPacket_760_free d k (by omega) hq

/-- A fully decoded packet uses the wires of the regular packet plus the archive tag. -/
theorem rpk_sub (d : Bool) (k : Nat) : wires (rpk d k)⊆insert (base 720) (wires (opk d k)) := by
  by_cases range : 10≤k ∧ k≤84
  · rw [rpk_hosted d k range.1 range.2,renameProgram_support]
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    have sub := RouteA.Rolling1588.rawPacket_wires d k (by omega) hp
    rw [← oddPk_regular d k (by omega) range.2] at sub
    rcases Finset.mem_insert.mp sub with e|member
    · subst e
      apply Finset.mem_insert.mpr
      left
      simp only [host_760,rawSwap,Equiv.swap_apply_left]
    · apply Finset.mem_insert_of_mem
      have hw : StairArchiveInactive.host (OB5.sig 511 p)∈wires (opk d k) := by
        rw [opk_hosted,renameProgram_support]; exact Finset.mem_image_of_mem _ member
      have fix : rawSwap (StairArchiveInactive.host (OB5.sig 511 p))=StairArchiveInactive.host (OB5.sig 511 p) :=
        Equiv.swap_apply_of_ne_of_ne (fun e => opk_avoid760 d k (by omega) range.2 (e ▸ hw))
          (fun e => opk_avoid720 d k (by omega) range.2 (e ▸ hw))
      simpa only [fix] using hw
  · rw [rpk,if_neg range]
    exact Finset.subset_insert _ _

theorem rgroup_sub (d : Bool) (j n : Nat) : wires (rgroup d j n)⊆insert (base 720) (wires (ogroup d j n)) := by
  unfold rgroup ogroup
  induction n generalizing j with
  | zero => simp [PacketSequence.program,wires]
  | succ n ih =>
    have head := rpk_sub d j
    have tail := ih (j+1)
    intro q hq
    cases d <;> simp only [PacketSequence.program,Bool.false_eq_true,if_false,if_true,wires_append,
      Finset.mem_union] at hq ⊢
    · rcases hq with h|h
      · rcases Finset.mem_insert.mp (tail h) with e|m
        · exact Finset.mem_insert.mpr (Or.inl e)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ m)
      · rcases Finset.mem_insert.mp (head h) with e|m
        · exact Finset.mem_insert.mpr (Or.inl e)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ m)
    · rcases hq with h|h
      · rcases Finset.mem_insert.mp (head h) with e|m
        · exact Finset.mem_insert.mpr (Or.inl e)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ m)
      · rcases Finset.mem_insert.mp (tail h) with e|m
        · exact Finset.mem_insert.mpr (Or.inl e)
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ m)

theorem rgroup_avoids (d : Bool) (w : Wire) (j n : Nat) (h720 : w≠base 720) (hw : w∉wires (ogroup d j n)) :
    w∉wires (rgroup d j n) := by
  intro used
  rcases Finset.mem_insert.mp (rgroup_sub d j n used) with e|m
  · exact h720 e
  · exact hw m

end

/-- the field group (odd cell on packets 1..84, ten-blocks + packTag/unpackTag included) against the record packets 1..84. -/
theorem group_cost (d : Bool) :
    toffoliCount (group84 d)+0=toffoliCount (group d 1 84)+(if d then 1064 else 976) ∧
    measurementCount (group84 d)+0=measurementCount (group d 1 84)+(if d then 686 else 576) := by
  have t := osolve tc d (if d then 105 else 101) (fun j => (ooverhead j d).1)
  have m := osolve mc d (if d then 106 else 101) (fun j => (ooverhead j d).2)
  have f := ofield_counts d
  have hp := packTag_counts
  have hu := unpackTag_counts
  have cs := RouteA.Rolling1588.codec_short_counts
  rw [show tc.measure = toffoliCount from rfl] at t
  rw [show mc.measure = measurementCount from rfl] at m
  cases d <;> simp only [if_true,if_false,Bool.false_eq_true] at t m ⊢ <;> exact ⟨by omega, by omega⟩

/-- Static syntax counts include both correction lists of every measurement. -/
theorem group_slots (d : Bool) :
    slots.measure (group84 d)+(if d then 21193 else 18673)=
      slots.measure (group d 1 84)+22*(if d then 5322 else 6122)+913 := by
  have hc := ofield_slots d
  have h (j : Nat) : slots.measure (oten j (!d)) =
      slots.measure (ogroup d j 2)+(if d then 5322 else 6122) := by
    rw [show slots.measure=Challenge.gateSlots from rfl]
    cases d <;>
      simp only [ogroup,PacketSequence.program,Bool.not_true,Bool.not_false,oten,ofirst,osecond,
        enter,shift,leave,fieldHook,program,if_true,if_false,Bool.false_eq_true,List.nil_append,
        List.append_nil,Challenge.gateSlots_append,Baselines.rename_gateSlots,ReducedWindowArchives.enter0_counts.2.2.2,
        ReducedWindowArchives.switch0_counts.2.2.2,ReducedWindowArchives.leave0_counts.2.2.2,ReducedWindowArchives.enter1_counts.2.2.2,ReducedWindowArchives.switch1_counts.2.2.2,ReducedWindowArchives.leave1_counts.2.2.2] <;> omega
  have w := osolve slots d (if d then 5322 else 6122) h
  have hp := packTag_counts.2.2
  have hu := unpackTag_counts.2.2
  have cs := RouteA.Rolling1588.codec_short_counts.2.2
  rw [show slots.measure = Challenge.gateSlots from rfl] at w hc ⊢
  cases d <;> simp only [if_true,if_false,Bool.false_eq_true] at hc w ⊢ <;> omega

theorem group_cost_div :
    toffoliCount (group84 true) = toffoliCount (group true 1 84)+1064 ∧
    measurementCount (group84 true) = measurementCount (group true 1 84)+686 := by
  have t := (group_cost true).1
  have m := (group_cost true).2
  simp only [if_true] at t m
  exact ⟨by omega,by omega⟩

theorem group_cost_mul :
    toffoliCount (group84 false) = toffoliCount (group false 1 84)+976 ∧
    measurementCount (group84 false) = measurementCount (group false 1 84)+576 := by
  have t := (group_cost false).1
  have m := (group_cost false).2
  simp only [Bool.false_eq_true,if_false] at t m
  exact ⟨by omega,by omega⟩
-- oddten:end WCOST


-- Static syntax counts include both correction lists of every measurement.
end ECDSAAdd.Entrant.StairPacket.WindowFieldCosts

end
section

namespace ECDSAAdd.Entrant.StairPacket.WindowBankCheck
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
theorem wl35 : (slots 35).map (fun q => OB5.sig 511 (StairArchiveInactive.host.symm q)) =
    cellsW 35 := by
  decide +kernel
theorem wl39 : (slots 39).map (fun q => OB5.sig 511 (StairArchiveInactive.host.symm q)) =
    cellsW 39 := by
  decide +kernel
theorem wl47 : (slots 47).map (fun q => OB5.sig 511 (StairArchiveInactive.host.symm q)) =
    cellsW 47 := by
  decide +kernel
theorem wl51 : (slots 51).map (fun q => OB5.sig 511 (StairArchiveInactive.host.symm q)) =
    cellsW 51 := by
  decide +kernel
theorem wl59 : (slots 59).map (fun q => OB5.sig 511 (StairArchiveInactive.host.symm q)) =
    cellsW 59 := by
  decide +kernel
theorem wl63 : (slots 63).map (fun q => OB5.sig 511 (StairArchiveInactive.host.symm q)) =
    cellsW 63 := by
  decide +kernel
theorem h35_1 : part 35 1 7 = true := by
  rw [part_eq_W 35 1 7 _ wl35]
  exact partW_cells 35 1 7 (by decide) (by decide) (by decide)
theorem h35_8 : part 35 8 7 = true := by
  rw [part_eq_W 35 8 7 _ wl35]
  exact partW_cells 35 8 7 (by decide) (by decide) (by decide)
theorem h35_15 : part 35 15 7 = true := by
  rw [part_eq_W 35 15 7 _ wl35]
  exact partW_cells 35 15 7 (by decide) (by decide) (by decide)
theorem h35_22 : part 35 22 7 = true := by
  rw [part_eq_W 35 22 7 _ wl35]
  exact partW_cells 35 22 7 (by decide) (by decide) (by decide)
theorem h35_29 : part 35 29 7 = true := by
  rw [part_eq_W 35 29 7 _ wl35]
  exact partW_cells 35 29 7 (by decide) (by decide) (by decide)
theorem h35_36 : part 35 36 7 = true := by
  rw [part_eq_W 35 36 7 _ wl35]
  exact partW_cells 35 36 7 (by decide) (by decide) (by decide)
theorem h35_43 : part 35 43 7 = true := by
  rw [part_eq_W 35 43 7 _ wl35]
  exact partW_cells 35 43 7 (by decide) (by decide) (by decide)
theorem h35_50 : part 35 50 7 = true := by
  rw [part_eq_W 35 50 7 _ wl35]
  exact partW_cells 35 50 7 (by decide) (by decide) (by decide)
theorem h35_57 : part 35 57 7 = true := by
  rw [part_eq_W 35 57 7 _ wl35]
  exact partW_cells 35 57 7 (by decide) (by decide) (by decide)
theorem h35_64 : part 35 64 7 = true := by
  rw [part_eq_W 35 64 7 _ wl35]
  exact partW_cells 35 64 7 (by decide) (by decide) (by decide)
theorem h35_71 : part 35 71 7 = true := by
  rw [part_eq_W 35 71 7 _ wl35]
  exact partW_cells 35 71 7 (by decide) (by decide) (by decide)
theorem h35_78 : part 35 78 7 = true := by
  rw [part_eq_W 35 78 7 _ wl35]
  exact partW_cells 35 78 7 (by decide) (by decide) (by decide)
theorem h39_1 : part 39 1 7 = true := by
  rw [part_eq_W 39 1 7 _ wl39]
  exact partW_cells 39 1 7 (by decide) (by decide) (by decide)
theorem h39_8 : part 39 8 7 = true := by
  rw [part_eq_W 39 8 7 _ wl39]
  exact partW_cells 39 8 7 (by decide) (by decide) (by decide)
theorem h39_15 : part 39 15 7 = true := by
  rw [part_eq_W 39 15 7 _ wl39]
  exact partW_cells 39 15 7 (by decide) (by decide) (by decide)
theorem h39_22 : part 39 22 7 = true := by
  rw [part_eq_W 39 22 7 _ wl39]
  exact partW_cells 39 22 7 (by decide) (by decide) (by decide)
theorem h39_29 : part 39 29 7 = true := by
  rw [part_eq_W 39 29 7 _ wl39]
  exact partW_cells 39 29 7 (by decide) (by decide) (by decide)
theorem h39_36 : part 39 36 7 = true := by
  rw [part_eq_W 39 36 7 _ wl39]
  exact partW_cells 39 36 7 (by decide) (by decide) (by decide)
theorem h39_43 : part 39 43 7 = true := by
  rw [part_eq_W 39 43 7 _ wl39]
  exact partW_cells 39 43 7 (by decide) (by decide) (by decide)
theorem h39_50 : part 39 50 7 = true := by
  rw [part_eq_W 39 50 7 _ wl39]
  exact partW_cells 39 50 7 (by decide) (by decide) (by decide)
theorem h39_57 : part 39 57 7 = true := by
  rw [part_eq_W 39 57 7 _ wl39]
  exact partW_cells 39 57 7 (by decide) (by decide) (by decide)
theorem h39_64 : part 39 64 7 = true := by
  rw [part_eq_W 39 64 7 _ wl39]
  exact partW_cells 39 64 7 (by decide) (by decide) (by decide)
theorem h39_71 : part 39 71 7 = true := by
  rw [part_eq_W 39 71 7 _ wl39]
  exact partW_cells 39 71 7 (by decide) (by decide) (by decide)
theorem h39_78 : part 39 78 7 = true := by
  rw [part_eq_W 39 78 7 _ wl39]
  exact partW_cells 39 78 7 (by decide) (by decide) (by decide)
theorem h47_1 : part 47 1 7 = true := by
  rw [part_eq_W 47 1 7 _ wl47]
  exact partW_cells 47 1 7 (by decide) (by decide) (by decide)
theorem h47_8 : part 47 8 7 = true := by
  rw [part_eq_W 47 8 7 _ wl47]
  exact partW_cells 47 8 7 (by decide) (by decide) (by decide)
theorem h47_15 : part 47 15 7 = true := by
  rw [part_eq_W 47 15 7 _ wl47]
  exact partW_cells 47 15 7 (by decide) (by decide) (by decide)
theorem h47_22 : part 47 22 7 = true := by
  rw [part_eq_W 47 22 7 _ wl47]
  exact partW_cells 47 22 7 (by decide) (by decide) (by decide)
theorem h47_29 : part 47 29 7 = true := by
  rw [part_eq_W 47 29 7 _ wl47]
  exact partW_cells 47 29 7 (by decide) (by decide) (by decide)
theorem h47_36 : part 47 36 7 = true := by
  rw [part_eq_W 47 36 7 _ wl47]
  exact partW_cells 47 36 7 (by decide) (by decide) (by decide)
theorem h47_43 : part 47 43 7 = true := by
  rw [part_eq_W 47 43 7 _ wl47]
  exact partW_cells 47 43 7 (by decide) (by decide) (by decide)
theorem h47_50 : part 47 50 7 = true := by
  rw [part_eq_W 47 50 7 _ wl47]
  exact partW_cells 47 50 7 (by decide) (by decide) (by decide)
theorem h47_57 : part 47 57 7 = true := by
  rw [part_eq_W 47 57 7 _ wl47]
  exact partW_cells 47 57 7 (by decide) (by decide) (by decide)
theorem h47_64 : part 47 64 7 = true := by
  rw [part_eq_W 47 64 7 _ wl47]
  exact partW_cells 47 64 7 (by decide) (by decide) (by decide)
theorem h47_71 : part 47 71 7 = true := by
  rw [part_eq_W 47 71 7 _ wl47]
  exact partW_cells 47 71 7 (by decide) (by decide) (by decide)
theorem h47_78 : part 47 78 7 = true := by
  rw [part_eq_W 47 78 7 _ wl47]
  exact partW_cells 47 78 7 (by decide) (by decide) (by decide)
theorem h51_1 : part 51 1 7 = true := by
  rw [part_eq_W 51 1 7 _ wl51]
  exact partW_cells 51 1 7 (by decide) (by decide) (by decide)
theorem h51_8 : part 51 8 7 = true := by
  rw [part_eq_W 51 8 7 _ wl51]
  exact partW_cells 51 8 7 (by decide) (by decide) (by decide)
theorem h51_15 : part 51 15 7 = true := by
  rw [part_eq_W 51 15 7 _ wl51]
  exact partW_cells 51 15 7 (by decide) (by decide) (by decide)
theorem h51_22 : part 51 22 7 = true := by
  rw [part_eq_W 51 22 7 _ wl51]
  exact partW_cells 51 22 7 (by decide) (by decide) (by decide)
theorem h51_29 : part 51 29 7 = true := by
  rw [part_eq_W 51 29 7 _ wl51]
  exact partW_cells 51 29 7 (by decide) (by decide) (by decide)
theorem h51_36 : part 51 36 7 = true := by
  rw [part_eq_W 51 36 7 _ wl51]
  exact partW_cells 51 36 7 (by decide) (by decide) (by decide)
theorem h51_43 : part 51 43 7 = true := by
  rw [part_eq_W 51 43 7 _ wl51]
  exact partW_cells 51 43 7 (by decide) (by decide) (by decide)
theorem h51_50 : part 51 50 7 = true := by
  rw [part_eq_W 51 50 7 _ wl51]
  exact partW_cells 51 50 7 (by decide) (by decide) (by decide)
theorem h51_57 : part 51 57 7 = true := by
  rw [part_eq_W 51 57 7 _ wl51]
  exact partW_cells 51 57 7 (by decide) (by decide) (by decide)
theorem h51_64 : part 51 64 7 = true := by
  rw [part_eq_W 51 64 7 _ wl51]
  exact partW_cells 51 64 7 (by decide) (by decide) (by decide)
theorem h51_71 : part 51 71 7 = true := by
  rw [part_eq_W 51 71 7 _ wl51]
  exact partW_cells 51 71 7 (by decide) (by decide) (by decide)
theorem h51_78 : part 51 78 7 = true := by
  rw [part_eq_W 51 78 7 _ wl51]
  exact partW_cells 51 78 7 (by decide) (by decide) (by decide)
theorem h59_1 : part 59 1 7 = true := by
  rw [part_eq_W 59 1 7 _ wl59]
  exact partW_cells 59 1 7 (by decide) (by decide) (by decide)
theorem h59_8 : part 59 8 7 = true := by
  rw [part_eq_W 59 8 7 _ wl59]
  exact partW_cells 59 8 7 (by decide) (by decide) (by decide)
theorem h59_15 : part 59 15 7 = true := by
  rw [part_eq_W 59 15 7 _ wl59]
  exact partW_cells 59 15 7 (by decide) (by decide) (by decide)
theorem h59_22 : part 59 22 7 = true := by
  rw [part_eq_W 59 22 7 _ wl59]
  exact partW_cells 59 22 7 (by decide) (by decide) (by decide)
theorem h59_29 : part 59 29 7 = true := by
  rw [part_eq_W 59 29 7 _ wl59]
  exact partW_cells 59 29 7 (by decide) (by decide) (by decide)
theorem h59_36 : part 59 36 7 = true := by
  rw [part_eq_W 59 36 7 _ wl59]
  exact partW_cells 59 36 7 (by decide) (by decide) (by decide)
theorem h59_43 : part 59 43 7 = true := by
  rw [part_eq_W 59 43 7 _ wl59]
  exact partW_cells 59 43 7 (by decide) (by decide) (by decide)
theorem h59_50 : part 59 50 7 = true := by
  rw [part_eq_W 59 50 7 _ wl59]
  exact partW_cells 59 50 7 (by decide) (by decide) (by decide)
theorem h59_57 : part 59 57 7 = true := by
  rw [part_eq_W 59 57 7 _ wl59]
  exact partW_cells 59 57 7 (by decide) (by decide) (by decide)
theorem h59_64 : part 59 64 7 = true := by
  rw [part_eq_W 59 64 7 _ wl59]
  exact partW_cells 59 64 7 (by decide) (by decide) (by decide)
theorem h59_71 : part 59 71 7 = true := by
  rw [part_eq_W 59 71 7 _ wl59]
  exact partW_cells 59 71 7 (by decide) (by decide) (by decide)
theorem h59_78 : part 59 78 7 = true := by
  rw [part_eq_W 59 78 7 _ wl59]
  exact partW_cells 59 78 7 (by decide) (by decide) (by decide)
theorem h63_1 : part 63 1 7 = true := by
  rw [part_eq_W 63 1 7 _ wl63]
  exact partW_cells 63 1 7 (by decide) (by decide) (by decide)
theorem h63_8 : part 63 8 7 = true := by
  rw [part_eq_W 63 8 7 _ wl63]
  exact partW_cells 63 8 7 (by decide) (by decide) (by decide)
theorem h63_15 : part 63 15 7 = true := by
  rw [part_eq_W 63 15 7 _ wl63]
  exact partW_cells 63 15 7 (by decide) (by decide) (by decide)
theorem h63_22 : part 63 22 7 = true := by
  rw [part_eq_W 63 22 7 _ wl63]
  exact partW_cells 63 22 7 (by decide) (by decide) (by decide)
theorem h63_29 : part 63 29 7 = true := by
  rw [part_eq_W 63 29 7 _ wl63]
  exact partW_cells 63 29 7 (by decide) (by decide) (by decide)
theorem h63_36 : part 63 36 7 = true := by
  rw [part_eq_W 63 36 7 _ wl63]
  exact partW_cells 63 36 7 (by decide) (by decide) (by decide)
theorem h63_43 : part 63 43 7 = true := by
  rw [part_eq_W 63 43 7 _ wl63]
  exact partW_cells 63 43 7 (by decide) (by decide) (by decide)
theorem h63_50 : part 63 50 7 = true := by
  rw [part_eq_W 63 50 7 _ wl63]
  exact partW_cells 63 50 7 (by decide) (by decide) (by decide)
theorem h63_57 : part 63 57 7 = true := by
  rw [part_eq_W 63 57 7 _ wl63]
  exact partW_cells 63 57 7 (by decide) (by decide) (by decide)
theorem h63_64 : part 63 64 7 = true := by
  rw [part_eq_W 63 64 7 _ wl63]
  exact partW_cells 63 64 7 (by decide) (by decide) (by decide)
theorem h63_71 : part 63 71 7 = true := by
  rw [part_eq_W 63 71 7 _ wl63]
  exact partW_cells 63 71 7 (by decide) (by decide) (by decide)
theorem h63_78 : part 63 78 7 = true := by
  rw [part_eq_W 63 78 7 _ wl63]
  exact partW_cells 63 78 7 (by decide) (by decide) (by decide)
end ECDSAAdd.Entrant.StairPacket.WindowBankCheck

end


section


section

namespace ECDSAAdd.Entrant.StairPacket.WindowBankCheck
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
end ECDSAAdd.Entrant.StairPacket.WindowBankCheck

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowBankCheck
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
theorem h43_1 : part 43 1 7 = true := by
  rw [part_eq_W 43 1 7 _ wl43]
  exact partW_cells 43 1 7 (by decide) (by decide) (by decide)
theorem h43_8 : part 43 8 7 = true := by
  rw [part_eq_W 43 8 7 _ wl43]
  exact partW_cells 43 8 7 (by decide) (by decide) (by decide)
theorem h43_15 : part 43 15 7 = true := by
  rw [part_eq_W 43 15 7 _ wl43]
  exact partW_cells 43 15 7 (by decide) (by decide) (by decide)
theorem h43_22 : part 43 22 7 = true := by
  rw [part_eq_W 43 22 7 _ wl43]
  exact partW_cells 43 22 7 (by decide) (by decide) (by decide)
theorem h43_29 : part 43 29 7 = true := by
  rw [part_eq_W 43 29 7 _ wl43]
  exact partW_cells 43 29 7 (by decide) (by decide) (by decide)
theorem h43_36 : part 43 36 7 = true := by
  rw [part_eq_W 43 36 7 _ wl43]
  exact partW_cells 43 36 7 (by decide) (by decide) (by decide)
theorem h43_43 : part 43 43 7 = true := by
  rw [part_eq_W 43 43 7 _ wl43]
  exact partW_cells 43 43 7 (by decide) (by decide) (by decide)
theorem h43_50 : part 43 50 7 = true := by
  rw [part_eq_W 43 50 7 _ wl43]
  exact partW_cells 43 50 7 (by decide) (by decide) (by decide)
theorem h43_57 : part 43 57 7 = true := by
  rw [part_eq_W 43 57 7 _ wl43]
  exact partW_cells 43 57 7 (by decide) (by decide) (by decide)
theorem h43_64 : part 43 64 7 = true := by
  rw [part_eq_W 43 64 7 _ wl43]
  exact partW_cells 43 64 7 (by decide) (by decide) (by decide)
theorem h43_71 : part 43 71 7 = true := by
  rw [part_eq_W 43 71 7 _ wl43]
  exact partW_cells 43 71 7 (by decide) (by decide) (by decide)
theorem h43_78 : part 43 78 7 = true := by
  rw [part_eq_W 43 78 7 _ wl43]
  exact partW_cells 43 78 7 (by decide) (by decide) (by decide)
end ECDSAAdd.Entrant.StairPacket.WindowBankCheck

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowBankCheck
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
end ECDSAAdd.Entrant.StairPacket.WindowBankCheck

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowBankCheck
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
end ECDSAAdd.Entrant.StairPacket.WindowBankCheck

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowBankCheck
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
end ECDSAAdd.Entrant.StairPacket.WindowBankCheck

end

end
section

namespace ECDSAAdd.Entrant.StairPacket.WindowBankCheck
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
theorem h55_1 : part 55 1 7 = true := by
  rw [part_eq_W 55 1 7 _ wl55]
  exact partW_cells 55 1 7 (by decide) (by decide) (by decide)
theorem h55_8 : part 55 8 7 = true := by
  rw [part_eq_W 55 8 7 _ wl55]
  exact partW_cells 55 8 7 (by decide) (by decide) (by decide)
theorem h55_15 : part 55 15 7 = true := by
  rw [part_eq_W 55 15 7 _ wl55]
  exact partW_cells 55 15 7 (by decide) (by decide) (by decide)
theorem h55_22 : part 55 22 7 = true := by
  rw [part_eq_W 55 22 7 _ wl55]
  exact partW_cells 55 22 7 (by decide) (by decide) (by decide)
theorem h55_29 : part 55 29 7 = true := by
  rw [part_eq_W 55 29 7 _ wl55]
  exact partW_cells 55 29 7 (by decide) (by decide) (by decide)
theorem h55_36 : part 55 36 7 = true := by
  rw [part_eq_W 55 36 7 _ wl55]
  exact partW_cells 55 36 7 (by decide) (by decide) (by decide)
theorem h55_43 : part 55 43 7 = true := by
  rw [part_eq_W 55 43 7 _ wl55]
  exact partW_cells 55 43 7 (by decide) (by decide) (by decide)
theorem h55_50 : part 55 50 7 = true := by
  rw [part_eq_W 55 50 7 _ wl55]
  exact partW_cells 55 50 7 (by decide) (by decide) (by decide)
theorem h55_57 : part 55 57 7 = true := by
  rw [part_eq_W 55 57 7 _ wl55]
  exact partW_cells 55 57 7 (by decide) (by decide) (by decide)
theorem h55_64 : part 55 64 7 = true := by
  rw [part_eq_W 55 64 7 _ wl55]
  exact partW_cells 55 64 7 (by decide) (by decide) (by decide)
theorem h55_71 : part 55 71 7 = true := by
  rw [part_eq_W 55 71 7 _ wl55]
  exact partW_cells 55 71 7 (by decide) (by decide) (by decide)
theorem h55_78 : part 55 78 7 = true := by
  rw [part_eq_W 55 78 7 _ wl55]
  exact partW_cells 55 78 7 (by decide) (by decide) (by decide)
end ECDSAAdd.Entrant.StairPacket.WindowBankCheck

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowBankCheck
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
end ECDSAAdd.Entrant.StairPacket.WindowBankCheck

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowBankCheck
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
end ECDSAAdd.Entrant.StairPacket.WindowBankCheck

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowBankCheck
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
end ECDSAAdd.Entrant.StairPacket.WindowBankCheck

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowBankCheck
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
theorem h67_1 : part 67 1 7 = true := by
  rw [part_eq_W 67 1 7 _ wl67]
  exact partW_cells 67 1 7 (by decide) (by decide) (by decide)
theorem h67_8 : part 67 8 7 = true := by
  rw [part_eq_W 67 8 7 _ wl67]
  exact partW_cells 67 8 7 (by decide) (by decide) (by decide)
theorem h67_15 : part 67 15 7 = true := by
  rw [part_eq_W 67 15 7 _ wl67]
  exact partW_cells 67 15 7 (by decide) (by decide) (by decide)
theorem h67_22 : part 67 22 7 = true := by
  rw [part_eq_W 67 22 7 _ wl67]
  exact partW_cells 67 22 7 (by decide) (by decide) (by decide)
theorem h67_29 : part 67 29 7 = true := by
  rw [part_eq_W 67 29 7 _ wl67]
  exact partW_cells 67 29 7 (by decide) (by decide) (by decide)
theorem h67_36 : part 67 36 7 = true := by
  rw [part_eq_W 67 36 7 _ wl67]
  exact partW_cells 67 36 7 (by decide) (by decide) (by decide)
theorem h67_43 : part 67 43 7 = true := by
  rw [part_eq_W 67 43 7 _ wl67]
  exact partW_cells 67 43 7 (by decide) (by decide) (by decide)
theorem h67_50 : part 67 50 7 = true := by
  rw [part_eq_W 67 50 7 _ wl67]
  exact partW_cells 67 50 7 (by decide) (by decide) (by decide)
theorem h67_57 : part 67 57 7 = true := by
  rw [part_eq_W 67 57 7 _ wl67]
  exact partW_cells 67 57 7 (by decide) (by decide) (by decide)
theorem h67_64 : part 67 64 7 = true := by
  rw [part_eq_W 67 64 7 _ wl67]
  exact partW_cells 67 64 7 (by decide) (by decide) (by decide)
theorem h67_71 : part 67 71 7 = true := by
  rw [part_eq_W 67 71 7 _ wl67]
  exact partW_cells 67 71 7 (by decide) (by decide) (by decide)
theorem h67_78 : part 67 78 7 = true := by
  rw [part_eq_W 67 78 7 _ wl67]
  exact partW_cells 67 78 7 (by decide) (by decide) (by decide)
end ECDSAAdd.Entrant.StairPacket.WindowBankCheck

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowBankCheck
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
theorem h71_1 : part 71 1 7 = true := by
  rw [part_eq_W 71 1 7 _ wl71]
  exact partW_cells 71 1 7 (by decide) (by decide) (by decide)
theorem h71_8 : part 71 8 7 = true := by
  rw [part_eq_W 71 8 7 _ wl71]
  exact partW_cells 71 8 7 (by decide) (by decide) (by decide)
theorem h71_15 : part 71 15 7 = true := by
  rw [part_eq_W 71 15 7 _ wl71]
  exact partW_cells 71 15 7 (by decide) (by decide) (by decide)
theorem h71_22 : part 71 22 7 = true := by
  rw [part_eq_W 71 22 7 _ wl71]
  exact partW_cells 71 22 7 (by decide) (by decide) (by decide)
theorem h71_29 : part 71 29 7 = true := by
  rw [part_eq_W 71 29 7 _ wl71]
  exact partW_cells 71 29 7 (by decide) (by decide) (by decide)
theorem h71_36 : part 71 36 7 = true := by
  rw [part_eq_W 71 36 7 _ wl71]
  exact partW_cells 71 36 7 (by decide) (by decide) (by decide)
theorem h71_43 : part 71 43 7 = true := by
  rw [part_eq_W 71 43 7 _ wl71]
  exact partW_cells 71 43 7 (by decide) (by decide) (by decide)
theorem h71_50 : part 71 50 7 = true := by
  rw [part_eq_W 71 50 7 _ wl71]
  exact partW_cells 71 50 7 (by decide) (by decide) (by decide)
theorem h71_57 : part 71 57 7 = true := by
  rw [part_eq_W 71 57 7 _ wl71]
  exact partW_cells 71 57 7 (by decide) (by decide) (by decide)
theorem h71_64 : part 71 64 7 = true := by
  rw [part_eq_W 71 64 7 _ wl71]
  exact partW_cells 71 64 7 (by decide) (by decide) (by decide)
theorem h71_71 : part 71 71 7 = true := by
  rw [part_eq_W 71 71 7 _ wl71]
  exact partW_cells 71 71 7 (by decide) (by decide) (by decide)
theorem h71_78 : part 71 78 7 = true := by
  rw [part_eq_W 71 78 7 _ wl71]
  exact partW_cells 71 78 7 (by decide) (by decide) (by decide)
end ECDSAAdd.Entrant.StairPacket.WindowBankCheck

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowBankCheck
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
theorem h74_1 : part 74 1 7 = true := by
  rw [part_eq_W 74 1 7 _ wl74]
  exact partW_cells 74 1 7 (by decide) (by decide) (by decide)
theorem h74_8 : part 74 8 7 = true := by
  rw [part_eq_W 74 8 7 _ wl74]
  exact partW_cells 74 8 7 (by decide) (by decide) (by decide)
theorem h74_15 : part 74 15 7 = true := by
  rw [part_eq_W 74 15 7 _ wl74]
  exact partW_cells 74 15 7 (by decide) (by decide) (by decide)
theorem h74_22 : part 74 22 7 = true := by
  rw [part_eq_W 74 22 7 _ wl74]
  exact partW_cells 74 22 7 (by decide) (by decide) (by decide)
theorem h74_29 : part 74 29 7 = true := by
  rw [part_eq_W 74 29 7 _ wl74]
  exact partW_cells 74 29 7 (by decide) (by decide) (by decide)
theorem h74_36 : part 74 36 7 = true := by
  rw [part_eq_W 74 36 7 _ wl74]
  exact partW_cells 74 36 7 (by decide) (by decide) (by decide)
theorem h74_43 : part 74 43 7 = true := by
  rw [part_eq_W 74 43 7 _ wl74]
  exact partW_cells 74 43 7 (by decide) (by decide) (by decide)
theorem h74_50 : part 74 50 7 = true := by
  rw [part_eq_W 74 50 7 _ wl74]
  exact partW_cells 74 50 7 (by decide) (by decide) (by decide)
theorem h74_57 : part 74 57 7 = true := by
  rw [part_eq_W 74 57 7 _ wl74]
  exact partW_cells 74 57 7 (by decide) (by decide) (by decide)
theorem h74_64 : part 74 64 7 = true := by
  rw [part_eq_W 74 64 7 _ wl74]
  exact partW_cells 74 64 7 (by decide) (by decide) (by decide)
theorem h74_71 : part 74 71 7 = true := by
  rw [part_eq_W 74 71 7 _ wl74]
  exact partW_cells 74 71 7 (by decide) (by decide) (by decide)
theorem h74_78 : part 74 78 7 = true := by
  rw [part_eq_W 74 78 7 _ wl74]
  exact partW_cells 74 78 7 (by decide) (by decide) (by decide)
end ECDSAAdd.Entrant.StairPacket.WindowBankCheck

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowBankCheck
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
theorem h77_1 : part 77 1 7 = true := by
  rw [part_eq_W 77 1 7 _ wl77]
  exact partW_cells 77 1 7 (by decide) (by decide) (by decide)
theorem h77_8 : part 77 8 7 = true := by
  rw [part_eq_W 77 8 7 _ wl77]
  exact partW_cells 77 8 7 (by decide) (by decide) (by decide)
theorem h77_15 : part 77 15 7 = true := by
  rw [part_eq_W 77 15 7 _ wl77]
  exact partW_cells 77 15 7 (by decide) (by decide) (by decide)
theorem h77_22 : part 77 22 7 = true := by
  rw [part_eq_W 77 22 7 _ wl77]
  exact partW_cells 77 22 7 (by decide) (by decide) (by decide)
theorem h77_29 : part 77 29 7 = true := by
  rw [part_eq_W 77 29 7 _ wl77]
  exact partW_cells 77 29 7 (by decide) (by decide) (by decide)
theorem h77_36 : part 77 36 7 = true := by
  rw [part_eq_W 77 36 7 _ wl77]
  exact partW_cells 77 36 7 (by decide) (by decide) (by decide)
theorem h77_43 : part 77 43 7 = true := by
  rw [part_eq_W 77 43 7 _ wl77]
  exact partW_cells 77 43 7 (by decide) (by decide) (by decide)
theorem h77_50 : part 77 50 7 = true := by
  rw [part_eq_W 77 50 7 _ wl77]
  exact partW_cells 77 50 7 (by decide) (by decide) (by decide)
theorem h77_57 : part 77 57 7 = true := by
  rw [part_eq_W 77 57 7 _ wl77]
  exact partW_cells 77 57 7 (by decide) (by decide) (by decide)
theorem h77_64 : part 77 64 7 = true := by
  rw [part_eq_W 77 64 7 _ wl77]
  exact partW_cells 77 64 7 (by decide) (by decide) (by decide)
theorem h77_71 : part 77 71 7 = true := by
  rw [part_eq_W 77 71 7 _ wl77]
  exact partW_cells 77 71 7 (by decide) (by decide) (by decide)
theorem h77_78 : part 77 78 7 = true := by
  rw [part_eq_W 77 78 7 _ wl77]
  exact partW_cells 77 78 7 (by decide) (by decide) (by decide)
theorem h80_1 : part 80 1 7 = true := by
  rw [part_eq_W 80 1 7 _ wl80]
  exact partW_cells 80 1 7 (by decide) (by decide) (by decide)
theorem h80_8 : part 80 8 7 = true := by
  rw [part_eq_W 80 8 7 _ wl80]
  exact partW_cells 80 8 7 (by decide) (by decide) (by decide)
theorem h80_15 : part 80 15 7 = true := by
  rw [part_eq_W 80 15 7 _ wl80]
  exact partW_cells 80 15 7 (by decide) (by decide) (by decide)
theorem h80_22 : part 80 22 7 = true := by
  rw [part_eq_W 80 22 7 _ wl80]
  exact partW_cells 80 22 7 (by decide) (by decide) (by decide)
theorem h80_29 : part 80 29 7 = true := by
  rw [part_eq_W 80 29 7 _ wl80]
  exact partW_cells 80 29 7 (by decide) (by decide) (by decide)
theorem h80_36 : part 80 36 7 = true := by
  rw [part_eq_W 80 36 7 _ wl80]
  exact partW_cells 80 36 7 (by decide) (by decide) (by decide)
theorem h80_43 : part 80 43 7 = true := by
  rw [part_eq_W 80 43 7 _ wl80]
  exact partW_cells 80 43 7 (by decide) (by decide) (by decide)
theorem h80_50 : part 80 50 7 = true := by
  rw [part_eq_W 80 50 7 _ wl80]
  exact partW_cells 80 50 7 (by decide) (by decide) (by decide)
theorem h80_57 : part 80 57 7 = true := by
  rw [part_eq_W 80 57 7 _ wl80]
  exact partW_cells 80 57 7 (by decide) (by decide) (by decide)
theorem h80_64 : part 80 64 7 = true := by
  rw [part_eq_W 80 64 7 _ wl80]
  exact partW_cells 80 64 7 (by decide) (by decide) (by decide)
theorem h80_71 : part 80 71 7 = true := by
  rw [part_eq_W 80 71 7 _ wl80]
  exact partW_cells 80 71 7 (by decide) (by decide) (by decide)
theorem h80_78 : part 80 78 7 = true := by
  rw [part_eq_W 80 78 7 _ wl80]
  exact partW_cells 80 78 7 (by decide) (by decide) (by decide)
theorem h83_1 : part 83 1 7 = true := by
  rw [part_eq_W 83 1 7 _ wl83]
  exact partW_cells 83 1 7 (by decide) (by decide) (by decide)
theorem h83_8 : part 83 8 7 = true := by
  rw [part_eq_W 83 8 7 _ wl83]
  exact partW_cells 83 8 7 (by decide) (by decide) (by decide)
theorem h83_15 : part 83 15 7 = true := by
  rw [part_eq_W 83 15 7 _ wl83]
  exact partW_cells 83 15 7 (by decide) (by decide) (by decide)
theorem h83_22 : part 83 22 7 = true := by
  rw [part_eq_W 83 22 7 _ wl83]
  exact partW_cells 83 22 7 (by decide) (by decide) (by decide)
theorem h83_29 : part 83 29 7 = true := by
  rw [part_eq_W 83 29 7 _ wl83]
  exact partW_cells 83 29 7 (by decide) (by decide) (by decide)
theorem h83_36 : part 83 36 7 = true := by
  rw [part_eq_W 83 36 7 _ wl83]
  exact partW_cells 83 36 7 (by decide) (by decide) (by decide)
theorem h83_43 : part 83 43 7 = true := by
  rw [part_eq_W 83 43 7 _ wl83]
  exact partW_cells 83 43 7 (by decide) (by decide) (by decide)
theorem h83_50 : part 83 50 7 = true := by
  rw [part_eq_W 83 50 7 _ wl83]
  exact partW_cells 83 50 7 (by decide) (by decide) (by decide)
theorem h83_57 : part 83 57 7 = true := by
  rw [part_eq_W 83 57 7 _ wl83]
  exact partW_cells 83 57 7 (by decide) (by decide) (by decide)
theorem h83_64 : part 83 64 7 = true := by
  rw [part_eq_W 83 64 7 _ wl83]
  exact partW_cells 83 64 7 (by decide) (by decide) (by decide)
theorem h83_71 : part 83 71 7 = true := by
  rw [part_eq_W 83 71 7 _ wl83]
  exact partW_cells 83 71 7 (by decide) (by decide) (by decide)
theorem h83_78 : part 83 78 7 = true := by
  rw [part_eq_W 83 78 7 _ wl83]
  exact partW_cells 83 78 7 (by decide) (by decide) (by decide)
end ECDSAAdd.Entrant.StairPacket.WindowBankCheck

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowBankCheck
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
theorem h10_1 : part 10 1 7 = true := by
  rw [part_eq_W 10 1 7 _ wl10]
  exact partW_cells 10 1 7 (by decide) (by decide) (by decide)
theorem h10_8 : part 10 8 7 = true := by
  rw [part_eq_W 10 8 7 _ wl10]
  exact partW_cells 10 8 7 (by decide) (by decide) (by decide)
theorem h10_15 : part 10 15 7 = true := by
  rw [part_eq_W 10 15 7 _ wl10]
  exact partW_cells 10 15 7 (by decide) (by decide) (by decide)
theorem h10_22 : part 10 22 7 = true := by
  rw [part_eq_W 10 22 7 _ wl10]
  exact partW_cells 10 22 7 (by decide) (by decide) (by decide)
theorem h10_29 : part 10 29 7 = true := by
  rw [part_eq_W 10 29 7 _ wl10]
  exact partW_cells 10 29 7 (by decide) (by decide) (by decide)
theorem h10_36 : part 10 36 7 = true := by
  rw [part_eq_W 10 36 7 _ wl10]
  exact partW_cells 10 36 7 (by decide) (by decide) (by decide)
theorem h10_43 : part 10 43 7 = true := by
  rw [part_eq_W 10 43 7 _ wl10]
  exact partW_cells 10 43 7 (by decide) (by decide) (by decide)
theorem h10_50 : part 10 50 7 = true := by
  rw [part_eq_W 10 50 7 _ wl10]
  exact partW_cells 10 50 7 (by decide) (by decide) (by decide)
theorem h10_57 : part 10 57 7 = true := by
  rw [part_eq_W 10 57 7 _ wl10]
  exact partW_cells 10 57 7 (by decide) (by decide) (by decide)
theorem h10_64 : part 10 64 7 = true := by
  rw [part_eq_W 10 64 7 _ wl10]
  exact partW_cells 10 64 7 (by decide) (by decide) (by decide)
theorem h10_71 : part 10 71 7 = true := by
  rw [part_eq_W 10 71 7 _ wl10]
  exact partW_cells 10 71 7 (by decide) (by decide) (by decide)
theorem h10_78 : part 10 78 7 = true := by
  rw [part_eq_W 10 78 7 _ wl10]
  exact partW_cells 10 78 7 (by decide) (by decide) (by decide)
end ECDSAAdd.Entrant.StairPacket.WindowBankCheck

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowBankCheck
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
theorem h13_1 : part 13 1 7 = true := by
  rw [part_eq_W 13 1 7 _ wl13]
  exact partW_cells 13 1 7 (by decide) (by decide) (by decide)
theorem h13_8 : part 13 8 7 = true := by
  rw [part_eq_W 13 8 7 _ wl13]
  exact partW_cells 13 8 7 (by decide) (by decide) (by decide)
theorem h13_15 : part 13 15 7 = true := by
  rw [part_eq_W 13 15 7 _ wl13]
  exact partW_cells 13 15 7 (by decide) (by decide) (by decide)
theorem h13_22 : part 13 22 7 = true := by
  rw [part_eq_W 13 22 7 _ wl13]
  exact partW_cells 13 22 7 (by decide) (by decide) (by decide)
theorem h13_29 : part 13 29 7 = true := by
  rw [part_eq_W 13 29 7 _ wl13]
  exact partW_cells 13 29 7 (by decide) (by decide) (by decide)
theorem h13_36 : part 13 36 7 = true := by
  rw [part_eq_W 13 36 7 _ wl13]
  exact partW_cells 13 36 7 (by decide) (by decide) (by decide)
theorem h13_43 : part 13 43 7 = true := by
  rw [part_eq_W 13 43 7 _ wl13]
  exact partW_cells 13 43 7 (by decide) (by decide) (by decide)
theorem h13_50 : part 13 50 7 = true := by
  rw [part_eq_W 13 50 7 _ wl13]
  exact partW_cells 13 50 7 (by decide) (by decide) (by decide)
theorem h13_57 : part 13 57 7 = true := by
  rw [part_eq_W 13 57 7 _ wl13]
  exact partW_cells 13 57 7 (by decide) (by decide) (by decide)
theorem h13_64 : part 13 64 7 = true := by
  rw [part_eq_W 13 64 7 _ wl13]
  exact partW_cells 13 64 7 (by decide) (by decide) (by decide)
theorem h13_71 : part 13 71 7 = true := by
  rw [part_eq_W 13 71 7 _ wl13]
  exact partW_cells 13 71 7 (by decide) (by decide) (by decide)
theorem h13_78 : part 13 78 7 = true := by
  rw [part_eq_W 13 78 7 _ wl13]
  exact partW_cells 13 78 7 (by decide) (by decide) (by decide)
end ECDSAAdd.Entrant.StairPacket.WindowBankCheck

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowBankCheck
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
theorem h16_1 : part 16 1 7 = true := by
  rw [part_eq_W 16 1 7 _ wl16]
  exact partW_cells 16 1 7 (by decide) (by decide) (by decide)
theorem h16_8 : part 16 8 7 = true := by
  rw [part_eq_W 16 8 7 _ wl16]
  exact partW_cells 16 8 7 (by decide) (by decide) (by decide)
theorem h16_15 : part 16 15 7 = true := by
  rw [part_eq_W 16 15 7 _ wl16]
  exact partW_cells 16 15 7 (by decide) (by decide) (by decide)
theorem h16_22 : part 16 22 7 = true := by
  rw [part_eq_W 16 22 7 _ wl16]
  exact partW_cells 16 22 7 (by decide) (by decide) (by decide)
theorem h16_29 : part 16 29 7 = true := by
  rw [part_eq_W 16 29 7 _ wl16]
  exact partW_cells 16 29 7 (by decide) (by decide) (by decide)
theorem h16_36 : part 16 36 7 = true := by
  rw [part_eq_W 16 36 7 _ wl16]
  exact partW_cells 16 36 7 (by decide) (by decide) (by decide)
theorem h16_43 : part 16 43 7 = true := by
  rw [part_eq_W 16 43 7 _ wl16]
  exact partW_cells 16 43 7 (by decide) (by decide) (by decide)
theorem h16_50 : part 16 50 7 = true := by
  rw [part_eq_W 16 50 7 _ wl16]
  exact partW_cells 16 50 7 (by decide) (by decide) (by decide)
theorem h16_57 : part 16 57 7 = true := by
  rw [part_eq_W 16 57 7 _ wl16]
  exact partW_cells 16 57 7 (by decide) (by decide) (by decide)
theorem h16_64 : part 16 64 7 = true := by
  rw [part_eq_W 16 64 7 _ wl16]
  exact partW_cells 16 64 7 (by decide) (by decide) (by decide)
theorem h16_71 : part 16 71 7 = true := by
  rw [part_eq_W 16 71 7 _ wl16]
  exact partW_cells 16 71 7 (by decide) (by decide) (by decide)
theorem h16_78 : part 16 78 7 = true := by
  rw [part_eq_W 16 78 7 _ wl16]
  exact partW_cells 16 78 7 (by decide) (by decide) (by decide)
end ECDSAAdd.Entrant.StairPacket.WindowBankCheck

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowBankCheck
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
theorem h19_1 : part 19 1 7 = true := by
  rw [part_eq_W 19 1 7 _ wl19]
  exact partW_cells 19 1 7 (by decide) (by decide) (by decide)
theorem h19_8 : part 19 8 7 = true := by
  rw [part_eq_W 19 8 7 _ wl19]
  exact partW_cells 19 8 7 (by decide) (by decide) (by decide)
theorem h19_15 : part 19 15 7 = true := by
  rw [part_eq_W 19 15 7 _ wl19]
  exact partW_cells 19 15 7 (by decide) (by decide) (by decide)
theorem h19_22 : part 19 22 7 = true := by
  rw [part_eq_W 19 22 7 _ wl19]
  exact partW_cells 19 22 7 (by decide) (by decide) (by decide)
theorem h19_29 : part 19 29 7 = true := by
  rw [part_eq_W 19 29 7 _ wl19]
  exact partW_cells 19 29 7 (by decide) (by decide) (by decide)
theorem h19_36 : part 19 36 7 = true := by
  rw [part_eq_W 19 36 7 _ wl19]
  exact partW_cells 19 36 7 (by decide) (by decide) (by decide)
theorem h19_43 : part 19 43 7 = true := by
  rw [part_eq_W 19 43 7 _ wl19]
  exact partW_cells 19 43 7 (by decide) (by decide) (by decide)
theorem h19_50 : part 19 50 7 = true := by
  rw [part_eq_W 19 50 7 _ wl19]
  exact partW_cells 19 50 7 (by decide) (by decide) (by decide)
theorem h19_57 : part 19 57 7 = true := by
  rw [part_eq_W 19 57 7 _ wl19]
  exact partW_cells 19 57 7 (by decide) (by decide) (by decide)
theorem h19_64 : part 19 64 7 = true := by
  rw [part_eq_W 19 64 7 _ wl19]
  exact partW_cells 19 64 7 (by decide) (by decide) (by decide)
theorem h19_71 : part 19 71 7 = true := by
  rw [part_eq_W 19 71 7 _ wl19]
  exact partW_cells 19 71 7 (by decide) (by decide) (by decide)
theorem h19_78 : part 19 78 7 = true := by
  rw [part_eq_W 19 78 7 _ wl19]
  exact partW_cells 19 78 7 (by decide) (by decide) (by decide)
end ECDSAAdd.Entrant.StairPacket.WindowBankCheck

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowBankCheck
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
theorem h22_1 : part 22 1 7 = true := by
  rw [part_eq_W 22 1 7 _ wl22]
  exact partW_cells 22 1 7 (by decide) (by decide) (by decide)
theorem h22_8 : part 22 8 7 = true := by
  rw [part_eq_W 22 8 7 _ wl22]
  exact partW_cells 22 8 7 (by decide) (by decide) (by decide)
theorem h22_15 : part 22 15 7 = true := by
  rw [part_eq_W 22 15 7 _ wl22]
  exact partW_cells 22 15 7 (by decide) (by decide) (by decide)
theorem h22_22 : part 22 22 7 = true := by
  rw [part_eq_W 22 22 7 _ wl22]
  exact partW_cells 22 22 7 (by decide) (by decide) (by decide)
theorem h22_29 : part 22 29 7 = true := by
  rw [part_eq_W 22 29 7 _ wl22]
  exact partW_cells 22 29 7 (by decide) (by decide) (by decide)
theorem h22_36 : part 22 36 7 = true := by
  rw [part_eq_W 22 36 7 _ wl22]
  exact partW_cells 22 36 7 (by decide) (by decide) (by decide)
theorem h22_43 : part 22 43 7 = true := by
  rw [part_eq_W 22 43 7 _ wl22]
  exact partW_cells 22 43 7 (by decide) (by decide) (by decide)
theorem h22_50 : part 22 50 7 = true := by
  rw [part_eq_W 22 50 7 _ wl22]
  exact partW_cells 22 50 7 (by decide) (by decide) (by decide)
theorem h22_57 : part 22 57 7 = true := by
  rw [part_eq_W 22 57 7 _ wl22]
  exact partW_cells 22 57 7 (by decide) (by decide) (by decide)
theorem h22_64 : part 22 64 7 = true := by
  rw [part_eq_W 22 64 7 _ wl22]
  exact partW_cells 22 64 7 (by decide) (by decide) (by decide)
theorem h22_71 : part 22 71 7 = true := by
  rw [part_eq_W 22 71 7 _ wl22]
  exact partW_cells 22 71 7 (by decide) (by decide) (by decide)
theorem h22_78 : part 22 78 7 = true := by
  rw [part_eq_W 22 78 7 _ wl22]
  exact partW_cells 22 78 7 (by decide) (by decide) (by decide)
end ECDSAAdd.Entrant.StairPacket.WindowBankCheck

end

end


end
-- ==== end: declarations continued from module MainP1 ====

section

open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Arithmetic.MappedCompressed



section

namespace ECDSAAdd.Arithmetic.BoundaryCommute

/-- Basis write targets. Corrections read wires and change phase. -/
def basisWrites : Program → Finset Wire
  | [] => ∅
  | .X t :: p | .CX _ t :: p | .CCX _ _ t :: p
  | .measureX t _ _ :: p => insert t (basisWrites p)

theorem run_preserves_outside_basisWrites (p : Program) (m : List Bool)
    (s : State) (a : Wire) (outside : a ∉ basisWrites p) :
    (run p m s).basis a = s.basis a := by
  induction p generalizing m s with
  | nil => rfl
  | cons i p ih =>
    cases i <;> simp only [basisWrites, Finset.mem_insert, not_or] at outside
    all_goals rw [run, ih _ _ outside.2]
    case measureX =>
      simp only [measureAndCorrect, correct_basis, writeBit, Function.update_of_ne outside.1]
    all_goals simp only [writeBit, Function.update_of_ne outside.1]

/-- Commute two blocks that preserve each other's read wires. Each block keeps
its own measurement records, including records used by phase corrections. -/
theorem run_commute_of_read_only (p q : Program) (mp mq : List Bool) (s : State)
    (pRead : ∀ u a, a ∈ wires p → (run q mq u).basis a = u.basis a)
    (qRead : ∀ u a, a ∈ wires q → (run p mp u).basis a = u.basis a) :
    run p mp (run q mq s) = run q mq (run p mp s) := by
  have hp := run_local_increment p (run q mq s) s mp (pRead s)
  have hq := run_local_increment q (run p mp s) s mq (qRead s)
  apply State.extensionality
  · have phase (a b c d e : Bool) (h1 : (a ^^ b) = (c ^^ d))
        (h2 : (e ^^ c) = (b ^^ d)) : a = e := by
      cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all
    exact phase _ _ _ _ _ hp.1 hq.1
  · funext a
    by_cases ha : a ∈ wires p
    · exact (hp.2 a ha).trans (pRead (run p mp s) a ha).symm
    · rw [run_preserves_outside p mp (run q mq s) a ha]
      by_cases hb : a ∈ wires q
      · exact (hq.2 a hb).symm
      · rw [run_preserves_outside q mq (run p mp s) a hb,
          run_preserves_outside q mq s a hb,
          run_preserves_outside p mp s a ha]

/-- Move the record-free exchange past the measured block on the same tape. -/
theorem run_append_commute_zero (p q : Program) (tape : List Bool) (s : State)
    (zero : measurementCount p = 0)
    (pRead : ∀ u a, a ∈ wires p → (run q tape u).basis a = u.basis a)
    (qRead : ∀ u a, a ∈ wires q → (run p [] u).basis a = u.basis a) :
    run (p ++ q) tape s = run (q ++ p) tape s := by
  calc
    run (p ++ q) tape s = run q tape (run p [] s) := by
      rw [run_append, zero, List.take_zero, List.drop_zero]
    _ = run p [] (run q tape s) := (run_commute_of_read_only p q [] tape s pRead qRead).symm
    _ = run (q ++ p) tape s := by
      rw [run_append, run_take]
      simpa only [zero, List.take_zero] using
        run_take p (tape.drop (measurementCount q)) (run q tape s)

theorem run_append_commute_of_writes (p q : Program) (tape : List Bool) (s : State)
    (zero : measurementCount p = 0)
    (pRead : Disjoint (wires p) (basisWrites q))
    (qRead : Disjoint (wires q) (basisWrites p)) :
    run (p ++ q) tape s = run (q ++ p) tape s :=
  run_append_commute_zero p q tape s zero
    (fun u a ha => run_preserves_outside_basisWrites q tape u a
      (fun h => Finset.disjoint_left.mp pRead ha h))
    (fun u a ha => run_preserves_outside_basisWrites p [] u a
      (fun h => Finset.disjoint_left.mp qRead ha h))

end ECDSAAdd.Arithmetic.BoundaryCommute

namespace ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Challenge
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow15End ECDSAAdd.Entrant.StairPacket.Shadow15End.EnterJ15E
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow425
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

/-! ### Local programs

Wires `0..8` stand for: `0` the enter's swap control (`s+15`), `1` the first routed tick's route
control (`a0`), `2,3` and `4,5` the two top rail pairs the enter exchanges, `6` the enter's parity
cell and `7,8` the enter's last exchanged pair. The enter ends with a Fredkin on `(2,3)` and a
controlled move on `(4,5)`, both under `0`; the first tick's route then exchanges the same two pairs
under `1`. Composing the two exchanges is one exchange under `0 ⊕ 1`. -/

def tailF : Program :=
  [.CX 2 3, .CCX 0 3 2, .CX 2 3, .CCX 0 5 4, .CX 4 5, .CX 4 6, .CX 5 6, .CX 7 8, .CX 8 7]
def routeT : Program :=
  [.CX 3 2, .CX 5 4, .CCX 1 2 3, .CCX 1 4 5, .CX 3 2, .CX 5 4]
def newF : Program :=
  [.CX 0 1, .CX 2 3, .CCX 1 3 2, .CX 2 3, .CCX 1 5 4, .CX 4 5, .CX 0 1,
   .CX 4 6, .CX 5 6, .CX 7 8, .CX 8 7]
def tailR : Program :=
  [.CX 8 7, .CX 7 8, .CX 5 6, .CX 4 6, .CX 4 5, .measureX 4 [] [.CZ 0 5],
   .CX 2 3, .CCX 0 3 2, .CX 2 3]
def newR : Program :=
  [.CX 0 1, .CX 8 7, .CX 7 8, .CX 5 6, .CX 4 6, .CX 4 5, .measureX 4 [] [.CZ 1 5],
   .CX 2 3, .CCX 1 3 2, .CX 2 3, .CX 0 1]

def tapes : List (List Bool) := [[], [false], [true]]

theorem fwd_sim : ∀ (x : Fin 512) (ph : Bool),
    MeasuredCodec5.sim newF [] ph x.val = MeasuredCodec5.sim (tailF ++ routeT) [] ph x.val := by
  decide +kernel

theorem rev_sim : ∀ (x : Fin 512) (ph : Bool) (k : Fin 3),
    MeasuredCodec5.sim newR (tapes.getD k.val []) ph x.val =
      MeasuredCodec5.sim (routeT ++ tailR) (tapes.getD k.val []) ph x.val := by
  decide +kernel

theorem mc_newF : measurementCount newF = 0 := by decide
theorem mc_tailF : measurementCount tailF = 0 := by decide
theorem mc_routeT : measurementCount routeT = 0 := by decide
theorem mc_newR : measurementCount newR = 1 := by decide
theorem mc_tailR : measurementCount tailR = 1 := by decide
theorem tc_newF : toffoliCount newF = 2 := by decide
theorem tc_tailF : toffoliCount tailF = 2 := by decide
theorem tc_routeT : toffoliCount routeT = 2 := by decide
theorem tc_newR : toffoliCount newR = 1 := by decide
theorem tc_tailR : toffoliCount tailR = 1 := by decide
theorem gs_F : gateSlots newF ≤ gateSlots tailF + gateSlots routeT := by decide
theorem gs_R : gateSlots newR ≤ gateSlots routeT + gateSlots tailR := by decide
theorem w_newF : wires newF = Finset.range 9 := by decide
theorem w_oldF : wires (tailF ++ routeT) = Finset.range 9 := by decide
theorem w_newR : wires newR = Finset.range 9 := by decide
theorem w_oldR : wires (routeT ++ tailR) = Finset.range 9 := by decide

/-! ### Lifting a local equality to renamed programs -/

theorem packBits_lt : ∀ bs : List Bool, CodecBitSliceVerify.packBits bs < 2 ^ bs.length
  | [] => by simp [CodecBitSliceVerify.packBits]
  | b :: bs => by
    have ih := packBits_lt bs
    simp only [CodecBitSliceVerify.packBits, List.length_cons, pow_succ]
    cases b <;> simp [Nat.bit] <;> omega

def pk (u : State) (f : Wire → Wire) : Nat :=
  CodecBitSliceVerify.packBits ((List.range 9).map fun i => u.basis (f i))

theorem pk_lt (u : State) (f : Wire → Wire) : pk u f < 512 := by
  have h := packBits_lt ((List.range 9).map fun i => u.basis (f i))
  simpa [pk] using h

theorem pk_bit (u : State) (f : Wire → Wire) (i : Nat) (hi : i < 9) :
    (pk u f).testBit i = u.basis (f i) := by
  rw [pk, CodecBitSliceVerify.pack_testBit]
  simp [List.getElem?_map, List.getElem?_range hi]

theorem rename_eq (f : Wire → Wire) (S : Finset Wire)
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

def Inj9 (f : Wire → Wire) : Prop := ∀ a b : Fin 9, f a.val = f b.val → a = b

theorem inj9 {f : Wire → Wire} (h : Inj9 f) :
    ∀ a ∈ Finset.range 9, ∀ b ∈ Finset.range 9, f a = f b → a = b := fun a ha b hb e =>
  congrArg Fin.val (h ⟨a, Finset.mem_range.mp ha⟩ ⟨b, Finset.mem_range.mp hb⟩ e)

/-- Run a local program from the `bitsOf` image of the ported bits. -/
theorem local_run (f : Wire → Wire) (u : State) (p q : Program) (mp mq : List Bool)
    (hf : Inj9 f) (hp : wires p ⊆ Finset.range 9) (hq : wires q ⊆ Finset.range 9)
    (hsim : MeasuredCodec5.sim p mp u.phase (pk u f) = MeasuredCodec5.sim q mq u.phase (pk u f)) :
    run (renameProgram f p) mp u = run (renameProgram f q) mq u := by
  let t : State := ⟨u.phase, MeasuredCodec5.bitsOf (pk u f)⟩
  have hreads : ∀ a ∈ Finset.range 9, t.basis a = u.basis (f a) := fun a ha =>
    pk_bit u f a (Finset.mem_range.mp ha)
  have hloc : run p mp t = run q mq t := by
    simp only [t, MeasuredCodec5.run_sim, hsim]
  exact rename_eq f (Finset.range 9) (inj9 hf) p q hp hq mp mq t u rfl hreads hloc

theorem fwd_local (f : Wire → Wire) (hf : Inj9 f) (m : List Bool) (u : State) :
    run (renameProgram f newF) m u = run (renameProgram f (tailF ++ routeT)) m u := by
  have hm1 : measurementCount (renameProgram f newF) = 0 := by
    rw [(renameProgram_counts _ _).2]; exact mc_newF
  have hm2 : measurementCount (renameProgram f (tailF ++ routeT)) = 0 := by
    rw [(renameProgram_counts _ _).2, measurementCount_append, mc_tailF, mc_routeT]
  rw [← run_take _ m u, hm1, ← run_take (renameProgram f (tailF ++ routeT)) m u, hm2, List.take_zero]
  exact local_run f u _ _ [] [] hf w_newF.le w_oldF.le (fwd_sim ⟨pk u f, pk_lt u f⟩ u.phase)

theorem rev_local (f : Wire → Wire) (hf : Inj9 f) (m : List Bool) (u : State) :
    run (renameProgram f newR) m u = run (renameProgram f (routeT ++ tailR)) m u := by
  have hm1 : measurementCount (renameProgram f newR) = 1 := by
    rw [(renameProgram_counts _ _).2]; exact mc_newR
  have hm2 : measurementCount (renameProgram f (routeT ++ tailR)) = 1 := by
    rw [(renameProgram_counts _ _).2, measurementCount_append, mc_routeT, mc_tailR]
  rw [← run_take _ m u, hm1, ← run_take (renameProgram f (routeT ++ tailR)) m u, hm2]
  have hk : ∃ k : Fin 3, m.take 1 = tapes.getD k.val [] := by
    rcases m with _ | ⟨b, m⟩
    · exact ⟨⟨0, by decide⟩, rfl⟩
    · cases b
      · exact ⟨⟨1, by decide⟩, rfl⟩
      · exact ⟨⟨2, by decide⟩, rfl⟩
  obtain ⟨k, hk⟩ := hk
  rw [hk]
  exact local_run f u _ _ _ _ hf w_newR.le w_oldR.le (rev_sim ⟨pk u f, pk_lt u f⟩ u.phase k)

/-! ### Splicing the merged exchange into a block boundary -/

theorem mfa (p q : Program) (hp : measurementCount p = 0) (m : List Bool) (s : State) :
    run (p ++ q) m s = run q m (run p [] s) := by
  rw [run_append, hp, List.take_zero, List.drop_zero]

theorem seg {α : Type} (l : List α) (a k b : Nat) (h : a + k = b) :
    (l.drop a).take k ++ l.drop b = l.drop a := by
  have e := List.take_append_drop k (l.drop a)
  rw [List.drop_drop] at e
  rw [← h]; exact e

theorem comm (p q : Program) (hd : Disjoint (wires p) (wires q)) (s : State) :
    run q [] (run p [] s) = run p [] (run q [] s) :=
  (run_disjoint_commute q p hd.symm [] [] s)

/-- Forward boundary: the enter's last nine gates `Tl` and the first tick's route exchanges `T1,T2,T3`
of the two top pairs fold into `N`. -/
theorem fwd_core (A Tl C1 T1 C2 T2 C3 T3 Rest N : Program)
    (mTl : measurementCount Tl = 0) (mC1 : measurementCount C1 = 0) (mT1 : measurementCount T1 = 0)
    (mC2 : measurementCount C2 = 0) (mT2 : measurementCount T2 = 0) (mC3 : measurementCount C3 = 0)
    (mT3 : measurementCount T3 = 0) (mN : measurementCount N = 0)
    (d1 : Disjoint (wires T1) (wires C2)) (d2 : Disjoint (wires (T1 ++ T2)) (wires C3))
    (d3 : Disjoint (wires Tl) (wires (C1 ++ C2 ++ C3)))
    (loc : ∀ m u, run N m u = run (Tl ++ (T1 ++ T2 ++ T3)) m u) (m : List Bool) (s : State) :
    run (A ++ (C1 ++ C2 ++ C3 ++ N ++ Rest)) m s =
      run ((A ++ Tl) ++ (C1 ++ (T1 ++ (C2 ++ (T2 ++ (C3 ++ (T3 ++ Rest))))))) m s := by
  rw [List.append_assoc A Tl]
  rw [run_append A, run_append A]
  generalize run A (m.take (measurementCount A)) s = t
  generalize m.drop (measurementCount A) = m'
  have m12 : measurementCount (T1 ++ T2) = 0 := by rw [measurementCount_append, mT1, mT2]
  have mT : measurementCount (T1 ++ T2 ++ T3) = 0 := by rw [measurementCount_append, m12, mT3]
  have mC : measurementCount (C1 ++ C2 ++ C3) = 0 := by
    rw [measurementCount_append, measurementCount_append, mC1, mC2, mC3]
  -- left side
  have hl : run (C1 ++ C2 ++ C3 ++ N ++ Rest) m' t = run Rest m' (run N [] (run (C1 ++ C2 ++ C3) [] t)) := by
    rw [mfa _ _ (by rw [measurementCount_append, mC, mN]), mfa _ _ mC]
  -- right side
  have hr : run (Tl ++ (C1 ++ (T1 ++ (C2 ++ (T2 ++ (C3 ++ (T3 ++ Rest))))))) m' t =
      run Rest m' (run T3 [] (run C3 [] (run T2 [] (run C2 [] (run T1 [] (run C1 [] (run Tl [] t))))))) := by
    rw [mfa _ _ mTl, mfa _ _ mC1, mfa _ _ mT1, mfa _ _ mC2, mfa _ _ mT2, mfa _ _ mC3, mfa _ _ mT3]
  rw [hl, hr]
  congr 1
  -- commute T1 past C2
  rw [comm T1 C2 d1]
  -- commute (T1 ++ T2) past C3
  have e2 : run C3 [] (run T2 [] (run T1 [] (run C2 [] (run C1 [] (run Tl [] t))))) =
      run T2 [] (run T1 [] (run C3 [] (run C2 [] (run C1 [] (run Tl [] t))))) := by
    have h := comm (T1 ++ T2) C3 d2 (run C2 [] (run C1 [] (run Tl [] t)))
    rw [mfa _ _ mT1] at h
    rw [h]
    rw [show run T1 [] (run C3 [] (run C2 [] (run C1 [] (run Tl [] t)))) =
        run T1 [] (run C3 [] (run C2 [] (run C1 [] (run Tl [] t)))) from rfl]
    have h2 := mfa T1 (T2 ++ []) mT1 [] (run C3 [] (run C2 [] (run C1 [] (run Tl [] t))))
    simp only [List.append_nil] at h2
    rw [← h2]
  rw [e2]
  -- commute Tl past C1 ++ C2 ++ C3
  have e3 : run C3 [] (run C2 [] (run C1 [] (run Tl [] t))) = run Tl [] (run (C1 ++ C2 ++ C3) [] t) := by
    have h := comm Tl (C1 ++ C2 ++ C3) d3 t
    rw [mfa _ _ (by rw [measurementCount_append, mC1, mC2]), mfa _ _ mC1] at h
    exact h
  rw [e3]
  have e4 : run T3 [] (run T2 [] (run T1 [] (run Tl [] (run (C1 ++ C2 ++ C3) [] t)))) =
      run (Tl ++ (T1 ++ T2 ++ T3)) [] (run (C1 ++ C2 ++ C3) [] t) := by
    rw [mfa _ _ mTl, mfa _ _ m12, mfa _ _ mT1]
  rw [e4, loc]

/-- Reverse boundary: the first untick's route exchanges `T1,T2,T3` and the inverse enter's first nine
gates `Tl` fold into `N`. -/
theorem rev_core (P C1 T1 C2 T2 C3 T3 Tl B N : Program)
    (mC1 : measurementCount C1 = 0) (mT1 : measurementCount T1 = 0)
    (mC2 : measurementCount C2 = 0) (mT2 : measurementCount T2 = 0) (mC3 : measurementCount C3 = 0)
    (mT3 : measurementCount T3 = 0) (mN : measurementCount N = measurementCount Tl)
    (d1 : Disjoint (wires T1) (wires C2)) (d2 : Disjoint (wires (T1 ++ T2)) (wires C3))
    (loc : ∀ m u, run N m u = run ((T1 ++ T2 ++ T3) ++ Tl) m u) (m : List Bool) (s : State) :
    run ((P ++ (C1 ++ C2 ++ C3)) ++ (N ++ B)) m s =
      run ((P ++ (C1 ++ (T1 ++ (C2 ++ (T2 ++ (C3 ++ T3)))))) ++ (Tl ++ B)) m s := by
  rw [List.append_assoc P, List.append_assoc P]
  rw [run_append P, run_append P]
  generalize run P (m.take (measurementCount P)) s = t
  generalize m.drop (measurementCount P) = m'
  have m12 : measurementCount (T1 ++ T2) = 0 := by rw [measurementCount_append, mT1, mT2]
  have mT : measurementCount (T1 ++ T2 ++ T3) = 0 := by rw [measurementCount_append, m12, mT3]
  have mC : measurementCount (C1 ++ C2 ++ C3) = 0 := by
    rw [measurementCount_append, measurementCount_append, mC1, mC2, mC3]
  have hl : run ((C1 ++ C2 ++ C3) ++ (N ++ B)) m' t = run (N ++ B) m' (run (C1 ++ C2 ++ C3) [] t) :=
    mfa _ _ mC m' t
  have hr : run ((C1 ++ (T1 ++ (C2 ++ (T2 ++ (C3 ++ T3))))) ++ (Tl ++ B)) m' t =
      run (Tl ++ B) m' (run T3 [] (run C3 [] (run T2 [] (run C2 [] (run T1 [] (run C1 [] t)))))) := by
    simp only [List.append_assoc]
    rw [mfa _ _ mC1, mfa _ _ mT1, mfa _ _ mC2, mfa _ _ mT2, mfa _ _ mC3, mfa _ _ mT3]
  rw [hl, hr]
  rw [comm T1 C2 d1]
  have e2 : run C3 [] (run T2 [] (run T1 [] (run C2 [] (run C1 [] t)))) =
      run T2 [] (run T1 [] (run C3 [] (run C2 [] (run C1 [] t)))) := by
    have h := comm (T1 ++ T2) C3 d2 (run C2 [] (run C1 [] t))
    rw [mfa _ _ mT1] at h
    rw [h]
    have h2 := mfa T1 (T2 ++ []) mT1 [] (run C3 [] (run C2 [] (run C1 [] t)))
    simp only [List.append_nil] at h2
    rw [← h2]
  rw [e2]
  have e3 : run C3 [] (run C2 [] (run C1 [] t)) = run (C1 ++ C2 ++ C3) [] t := by
    rw [mfa _ _ (by rw [measurementCount_append, mC1, mC2]), mfa _ _ mC1]
  rw [e3]
  generalize run (C1 ++ C2 ++ C3) [] t = z
  have e4 : run T3 [] (run T2 [] (run T1 [] z)) = run (T1 ++ T2 ++ T3) [] z := by
    rw [mfa _ _ m12, mfa _ _ mT1]
  rw [e4, ← mfa _ _ mT m' z, ← List.append_assoc, run_append N B, run_append (T1 ++ T2 ++ T3 ++ Tl) B,
    measurementCount_append, mT, Nat.zero_add, mN, loc]

/-! ### A resource-tracking equivalence -/

structure Rel (k : Nat) (P Q : Program) : Prop where
  run_eq : ∀ m s, run P m s = run Q m s
  mc_eq : measurementCount P = measurementCount Q
  tc_eq : toffoliCount P + k = toffoliCount Q
  wires_sub : wires P ⊆ wires Q
  slots_le : gateSlots P ≤ gateSlots Q
  phys : GatePhysical Q → GatePhysical P

theorem Rel.refl (P : Program) : Rel 0 P P :=
  ⟨fun _ _ => rfl, rfl, rfl, Finset.Subset.refl _, le_refl _, id⟩

theorem Rel.app {a b : Nat} {P Q P' Q' : Program} (h1 : Rel a P Q) (h2 : Rel b P' Q') :
    Rel (a + b) (P ++ P') (Q ++ Q') where
  run_eq m s := by rw [run_append, run_append, h1.mc_eq, h1.run_eq, h2.run_eq]
  mc_eq := by rw [measurementCount_append, measurementCount_append, h1.mc_eq, h2.mc_eq]
  tc_eq := by
    have := h1.tc_eq; have := h2.tc_eq
    rw [toffoliCount_append, toffoliCount_append]; omega
  wires_sub := by
    rw [wires_append, wires_append]; exact Finset.union_subset_union h1.wires_sub h2.wires_sub
  slots_le := by
    rw [gateSlots_append, gateSlots_append]; exact Nat.add_le_add h1.slots_le h2.slots_le
  phys h := by
    rw [gatePhysical_append] at h ⊢; exact ⟨h1.phys h.1, h2.phys h.2⟩

def avoidB (E M : Program) : Bool :=
  (MixedFredCut425.wl E).all (fun q => !((MixedFredCut425.wl M).contains q))

theorem disj_of (E M : Program) (h : avoidB E M = true) : Disjoint (wires E) (wires M) :=
  Finset.disjoint_left.mpr (MixedFredCut425.avoid_of_check E M h)

instance (f : Wire → Wire) : Decidable (Inj9 f) := by unfold Inj9; infer_instance

theorem phys_of_all (p : Program) (h : p.all physicalGateCheck = true) : GatePhysical p :=
  physicalGateCheck_correct p h

theorem phys_sub {P Q : Program} (h : ∀ i ∈ P, i ∈ Q) (hq : GatePhysical Q) : GatePhysical P :=
  fun i hi => hq i (h i hi)

theorem mem_take {α : Type} {l : List α} {k : Nat} {x : α} (h : x ∈ l.take k) : x ∈ l :=
  List.mem_of_mem_take h
theorem mem_drop {α : Type} {l : List α} {k : Nat} {x : α} (h : x ∈ l.drop k) : x ∈ l :=
  List.mem_of_mem_drop h

theorem wires_mem_sub {P Q : Program} (h : ∀ i ∈ P, i ∈ Q) : wires P ⊆ wires Q := by
  intro q hq
  induction P with
  | nil => simp [wires] at hq
  | cons i p ih =>
    simp only [wires, Finset.mem_union] at hq
    rcases hq with hq | hq
    · have hi := h i (by simp)
      clear ih h
      induction Q with
      | nil => simp at hi
      | cons j Q ihQ =>
        simp only [wires, Finset.mem_union]
        rcases List.mem_cons.mp hi with rfl | hi
        · exact Or.inl hq
        · exact Or.inr (ihQ hi)
    · exact ih (fun j hj => h j (by simp [hj])) hq

/-! ### Forward boundary on concrete pieces -/

def topF (R : Program) (n : Nat) : Program :=
  (R.drop (n - 2)).take 2 ++ (R.drop (2 * n - 2)).take 2 ++ (R.drop (3 * n - 2)).take 2

def restF (R : Program) (n : Nat) : Program :=
  R.take (n - 2) ++ (R.drop n).take (n - 2) ++ (R.drop (2 * n)).take (n - 2)

def goodF (E R : Program) (n : Nat) (f : Wire → Wire) : Bool :=
  decide (2 ≤ n) && decide (Inj9 f) &&
  (E.drop (E.length - 9) == renameProgram f tailF) && (topF R n == renameProgram f routeT) &&
  avoidB ((R.drop (n - 2)).take 2) ((R.drop n).take (n - 2)) &&
  avoidB ((R.drop (n - 2)).take 2 ++ (R.drop (2 * n - 2)).take 2) ((R.drop (2 * n)).take (n - 2)) &&
  avoidB (renameProgram f tailF) (restF R n) &&
  (measurementCount (restF R n) == 0) && (renameProgram f newF).all physicalGateCheck

def enterM (E : Program) : Program := E.take (E.length - 9)
def routedM (R : Program) (n : Nat) (f : Wire → Wire) : Program :=
  restF R n ++ renameProgram f newF ++ R.drop (3 * n)

theorem rename_app (f : Wire → Wire) (p q : Program) :
    renameProgram f (p ++ q) = renameProgram f p ++ renameProgram f q := List.map_append

theorem fwd_pair (E R : Program) (n : Nat) (f : Wire → Wire) (h : goodF E R n f = true) :
    Rel 2 (enterM E ++ routedM R n f) (E ++ R) := by
  simp only [goodF, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hf⟩, hE⟩, hT⟩, a1⟩, a2⟩, a3⟩, mR⟩, ph⟩ := h
  -- parts
  set C1 := R.take (n - 2)
  set T1 := (R.drop (n - 2)).take 2
  set C2 := (R.drop n).take (n - 2)
  set T2 := (R.drop (2 * n - 2)).take 2
  set C3 := (R.drop (2 * n)).take (n - 2)
  set T3 := (R.drop (3 * n - 2)).take 2
  set Rest := R.drop (3 * n)
  set A := E.take (E.length - 9)
  set Tl := E.drop (E.length - 9)
  set N := renameProgram f newF
  have dR : R = C1 ++ (T1 ++ (C2 ++ (T2 ++ (C3 ++ (T3 ++ Rest))))) := by
    have s6 := seg R (3 * n - 2) 2 (3 * n) (by omega)
    have s5 := seg R (2 * n) (n - 2) (3 * n - 2) (by omega)
    have s4 := seg R (2 * n - 2) 2 (2 * n) (by omega)
    have s3 := seg R n (n - 2) (2 * n - 2) (by omega)
    have s2 := seg R (n - 2) 2 n (by omega)
    rw [s6, s5, s4, s3, s2]
    exact (List.take_append_drop _ _).symm
  have dE : E = A ++ Tl := (List.take_append_drop _ _).symm
  have hTop : T1 ++ T2 ++ T3 = renameProgram f routeT := hT
  have hRest : restF R n = C1 ++ C2 ++ C3 := rfl
  have mTop : measurementCount (T1 ++ T2 ++ T3) = 0 := by
    rw [hTop, (renameProgram_counts _ _).2]; exact mc_routeT
  have mRest : measurementCount (C1 ++ C2 ++ C3) = 0 := by rw [← hRest]; exact mR
  simp only [measurementCount_append] at mTop mRest
  have mTl : measurementCount Tl = 0 := by rw [hE, (renameProgram_counts _ _).2]; exact mc_tailF
  have mN : measurementCount N = 0 := by rw [(renameProgram_counts _ _).2]; exact mc_newF
  have loc : ∀ m u, run N m u = run (Tl ++ (T1 ++ T2 ++ T3)) m u := by
    intro m u; rw [hE, hTop, ← rename_app]; exact fwd_local f hf m u
  have d3 : Disjoint (wires Tl) (wires (C1 ++ C2 ++ C3)) := by
    rw [hE, ← hRest]; exact disj_of _ _ a3
  have tTl : toffoliCount Tl = 2 := by rw [hE, (renameProgram_counts _ _).1]; exact tc_tailF
  have tTop : toffoliCount (T1 ++ T2 ++ T3) = 2 := by
    rw [hTop, (renameProgram_counts _ _).1]; exact tc_routeT
  have tN : toffoliCount N = 2 := by rw [(renameProgram_counts _ _).1]; exact tc_newF
  have new_eq : enterM E ++ routedM R n f = A ++ (C1 ++ C2 ++ C3 ++ N ++ Rest) := by
    simp only [enterM, routedM, hRest]; rfl
  rw [new_eq]
  conv => rhs; rw [dE, dR]
  constructor
  · intro m s
    exact fwd_core A Tl C1 T1 C2 T2 C3 T3 Rest N mTl (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) mN (disj_of _ _ a1) (disj_of _ _ a2) d3 loc m s
  · simp only [measurementCount_append]; omega
  · simp only [toffoliCount_append] at tTop ⊢; omega
  · have wN : wires N ⊆ wires Tl ∪ wires (T1 ++ T2 ++ T3) := by
      rw [← wires_append, hE, hTop, ← rename_app, renameProgram_support, renameProgram_support,
        w_newF, w_oldF]
    intro q hq
    have wN' : q ∈ wires N → q ∈ wires Tl ∨ q ∈ wires T1 ∨ q ∈ wires T2 ∨ q ∈ wires T3 := by
      intro h; have := wN h; simp only [wires_append, Finset.mem_union] at this; tauto
    simp only [wires_append, Finset.mem_union] at hq ⊢
    tauto
  · have gN : gateSlots N ≤ gateSlots Tl + gateSlots (T1 ++ T2 ++ T3) := by
      rw [hE, hTop, Baselines.rename_gateSlots, Baselines.rename_gateSlots, Baselines.rename_gateSlots]; exact gs_F
    simp only [gateSlots_append] at gN ⊢; omega
  · intro hold
    have pN : GatePhysical N := phys_of_all _ ph
    simp only [gatePhysical_append] at hold ⊢
    tauto

/-! ### Reverse boundary on concrete pieces -/

def topR (U : Program) (n : Nat) : Program :=
  (U.drop (U.length - 2 * n - 2)).take 2 ++ (U.drop (U.length - n - 2)).take 2 ++ U.drop (U.length - 2)

def restR (U : Program) (n : Nat) : Program :=
  (U.drop (U.length - 3 * n)).take (n - 2) ++ (U.drop (U.length - 2 * n)).take (n - 2) ++
    (U.drop (U.length - n)).take (n - 2)

def goodR (U Ei : Program) (n : Nat) (f : Wire → Wire) : Bool :=
  decide (2 ≤ n) && decide (3 * n ≤ U.length) && decide (Inj9 f) &&
  (Ei.take 9 == renameProgram f tailR) && (topR U n == renameProgram f routeT) &&
  avoidB ((U.drop (U.length - 2 * n - 2)).take 2) ((U.drop (U.length - 2 * n)).take (n - 2)) &&
  avoidB ((U.drop (U.length - 2 * n - 2)).take 2 ++ (U.drop (U.length - n - 2)).take 2)
    ((U.drop (U.length - n)).take (n - 2)) &&
  (measurementCount (restR U n) == 0) && (renameProgram f newR).all physicalGateCheck

def unroutedM (U : Program) (n : Nat) : Program := U.take (U.length - 3 * n) ++ restR U n
def enterInvM (Ei : Program) (f : Wire → Wire) : Program := renameProgram f newR ++ Ei.drop 9

theorem rev_pair (U Ei : Program) (n : Nat) (f : Wire → Wire) (h : goodR U Ei n f = true) :
    Rel 2 (unroutedM U n ++ enterInvM Ei f) (U ++ Ei) := by
  simp only [goodR, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hn, hL⟩, hf⟩, hE⟩, hT⟩, a1⟩, a2⟩, mR⟩, ph⟩ := h
  set L := U.length
  set P := U.take (L - 3 * n)
  set C1 := (U.drop (L - 3 * n)).take (n - 2)
  set T1 := (U.drop (L - 2 * n - 2)).take 2
  set C2 := (U.drop (L - 2 * n)).take (n - 2)
  set T2 := (U.drop (L - n - 2)).take 2
  set C3 := (U.drop (L - n)).take (n - 2)
  set T3 := U.drop (L - 2)
  set Tl := Ei.take 9
  set B := Ei.drop 9
  set N := renameProgram f newR
  have dU : U = P ++ (C1 ++ (T1 ++ (C2 ++ (T2 ++ (C3 ++ T3))))) := by
    have s5 := seg U (L - n) (n - 2) (L - 2) (by omega)
    have s4 := seg U (L - n - 2) 2 (L - n) (by omega)
    have s3 := seg U (L - 2 * n) (n - 2) (L - n - 2) (by omega)
    have s2 := seg U (L - 2 * n - 2) 2 (L - 2 * n) (by omega)
    have s1 := seg U (L - 3 * n) (n - 2) (L - 2 * n - 2) (by omega)
    rw [s5, s4, s3, s2, s1]
    exact (List.take_append_drop _ _).symm
  have dE : Ei = Tl ++ B := (List.take_append_drop _ _).symm
  have hTop : T1 ++ T2 ++ T3 = renameProgram f routeT := hT
  have hRest : restR U n = C1 ++ C2 ++ C3 := rfl
  have mTop : measurementCount (T1 ++ T2 ++ T3) = 0 := by
    rw [hTop, (renameProgram_counts _ _).2]; exact mc_routeT
  have mRest : measurementCount (C1 ++ C2 ++ C3) = 0 := by rw [← hRest]; exact mR
  simp only [measurementCount_append] at mTop mRest
  have mTl : measurementCount Tl = 1 := by rw [hE, (renameProgram_counts _ _).2]; exact mc_tailR
  have mN : measurementCount N = 1 := by rw [(renameProgram_counts _ _).2]; exact mc_newR
  have loc : ∀ m u, run N m u = run ((T1 ++ T2 ++ T3) ++ Tl) m u := by
    intro m u; rw [hE, hTop, ← rename_app]; exact rev_local f hf m u
  have tTl : toffoliCount Tl = 1 := by rw [hE, (renameProgram_counts _ _).1]; exact tc_tailR
  have tTop : toffoliCount (T1 ++ T2 ++ T3) = 2 := by
    rw [hTop, (renameProgram_counts _ _).1]; exact tc_routeT
  have tN : toffoliCount N = 1 := by rw [(renameProgram_counts _ _).1]; exact tc_newR
  have new_eq : unroutedM U n ++ enterInvM Ei f = (P ++ (C1 ++ C2 ++ C3)) ++ (N ++ B) := by
    simp only [unroutedM, enterInvM, hRest]; rfl
  rw [new_eq]
  conv => rhs; rw [dU, dE]
  constructor
  · intro m s
    exact rev_core P C1 T1 C2 T2 C3 T3 Tl B N (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by rw [mN, mTl]) (disj_of _ _ a1) (disj_of _ _ a2) loc m s
  · simp only [measurementCount_append]; omega
  · simp only [toffoliCount_append] at tTop ⊢; omega
  · have wN : wires N ⊆ wires (T1 ++ T2 ++ T3) ∪ wires Tl := by
      rw [← wires_append, hE, hTop, ← rename_app, renameProgram_support, renameProgram_support,
        w_newR, w_oldR]
    intro q hq
    have wN' : q ∈ wires N → q ∈ wires Tl ∨ q ∈ wires T1 ∨ q ∈ wires T2 ∨ q ∈ wires T3 := by
      intro h; have := wN h; simp only [wires_append, Finset.mem_union] at this; tauto
    simp only [wires_append, Finset.mem_union] at hq ⊢
    tauto
  · have gN : gateSlots N ≤ gateSlots (T1 ++ T2 ++ T3) + gateSlots Tl := by
      rw [hE, hTop, Baselines.rename_gateSlots, Baselines.rename_gateSlots, Baselines.rename_gateSlots]; exact gs_R
    simp only [gateSlots_append] at gN ⊢; omega
  · intro hold
    have pN : GatePhysical N := phys_of_all _ ph
    simp only [gatePhysical_append] at hold ⊢
    tauto

/-! ### Block data -/



def port15 (j : Fin 26) (q : Wire) : Wire :=
  let s := start j
  let h := Shadow7.sbP s
  [s + 15, s + 16, s + h + 31, h + 801, s + h + 32, h + 802, h + 1579, h + 803, h + 1576].getD q 0

def nP15 (j : Fin 26) : Nat := Shadow7.sbP (start j) + 16

def port20 (j : Fin 10) (q : Wire) : Wire :=
  let s := start20 j
  let h := sbP20 s + 5
  [s + 15, s + 16, s + h + 31, h + 801, s + h + 32, h + 802, h + 1579, h + 803, h + 1576].getD q 0

def nP20 (j : Fin 10) : Nat := sbP20 (start20 j) + 21

def port15E (j : Fin 5) (q : Wire) : Wire :=
  let s := start15E j
  let h := sb15E s
  [s + 15, s + 16, s + h + 31, h + 801, s + h + 32, h + 802, h + 1579, h + 803, h + 1576].getD q 0

def nP15E (j : Fin 5) : Nat := sb15E (start15E j) + 16

theorem drop_suf {α : Type} (P S : List α) (i : Nat) : (P ++ S).drop (P.length + i) = S.drop i := by
  have h : (P ++ S).drop P.length = S := List.drop_left' rfl
  rw [← List.drop_drop, h]

theorem dt_pre {α : Type} (S X : List α) (a k : Nat) (h : a + k ≤ S.length) :
    ((S ++ X).drop a).take k = (S.drop a).take k := by
  have h1 : a ≤ S.length := by omega
  have e1 : (S ++ X).drop a = S.drop a ++ X := List.drop_append_of_le_length h1
  have h2 : k ≤ (S.drop a).length := by rw [List.length_drop]; omega
  have e2 : (S.drop a ++ X).take k = (S.drop a).take k := List.take_append_of_le_length h2
  rw [e1, e2]

theorem goodR_suffix (P S Ei : Program) (n : Nat) (f : Wire → Wire) (hn : 2 ≤ n) (hS : S.length = 3 * n) :
    goodR (P ++ S) Ei n f = goodR S Ei n f := by
  have e0 : (P ++ S).length = P.length + S.length := by simp only [List.length_append]
  have h1 : (P ++ S).drop ((P ++ S).length - 2 * n - 2) = S.drop (S.length - 2 * n - 2) := by
    rw [e0, show P.length + S.length - 2 * n - 2 = P.length + (S.length - 2 * n - 2) by omega, drop_suf]
  have h2 : (P ++ S).drop ((P ++ S).length - n - 2) = S.drop (S.length - n - 2) := by
    rw [e0, show P.length + S.length - n - 2 = P.length + (S.length - n - 2) by omega, drop_suf]
  have h3 : (P ++ S).drop ((P ++ S).length - 2) = S.drop (S.length - 2) := by
    rw [e0, show P.length + S.length - 2 = P.length + (S.length - 2) by omega, drop_suf]
  have h4 : (P ++ S).drop ((P ++ S).length - 3 * n) = S.drop (S.length - 3 * n) := by
    rw [e0, show P.length + S.length - 3 * n = P.length + (S.length - 3 * n) by omega, drop_suf]
  have h5 : (P ++ S).drop ((P ++ S).length - 2 * n) = S.drop (S.length - 2 * n) := by
    rw [e0, show P.length + S.length - 2 * n = P.length + (S.length - 2 * n) by omega, drop_suf]
  have h6 : (P ++ S).drop ((P ++ S).length - n) = S.drop (S.length - n) := by
    rw [e0, show P.length + S.length - n = P.length + (S.length - n) by omega, drop_suf]
  have dP : decide (3 * n ≤ (P ++ S).length) = true := decide_eq_true (by rw [e0]; omega)
  have dS : decide (3 * n ≤ S.length) = true := decide_eq_true (by omega)
  unfold goodR topR restR
  rw [dP, dS, h1, h2, h3, h4, h5, h6]

theorem goodF_prefix (E S X : Program) (n : Nat) (f : Wire → Wire) (hn : 2 ≤ n) (hS : S.length = 3 * n) :
    goodF E (S ++ X) n f = goodF E S n f := by
  have t1 := dt_pre S X (n - 2) 2 (by omega)
  have t2 := dt_pre S X (2 * n - 2) 2 (by omega)
  have t3 := dt_pre S X (3 * n - 2) 2 (by omega)
  have t4 := dt_pre S X n (n - 2) (by omega)
  have t5 := dt_pre S X (2 * n) (n - 2) (by omega)
  have t6 : (S ++ X).take (n - 2) = S.take (n - 2) :=
    List.take_append_of_le_length (show n - 2 ≤ S.length by omega)
  unfold goodF topF restF
  rw [t1, t2, t3, t4, t5, t6]

def sw15 (j : Fin 26) : Program :=
  renameProgram (ECDSAAdd.Entrant.StairPacket.net j 0)
    (swapRegisters (ECDSAAdd.Entrant.IntegerPacket.ports (Shadow7.shape j) 0).a0
      (ECDSAAdd.Entrant.IntegerPacket.ports (Shadow7.shape j) 0).ah
      (ECDSAAdd.Entrant.IntegerPacket.ports (Shadow7.shape j) 0).bh)

def sw20 (j : Fin 10) : Program :=
  renameProgram (net20 j 0)
    (swapRegisters (ECDSAAdd.Entrant.IntegerPacket.ports (shape20 j) 0).a0
      (ECDSAAdd.Entrant.IntegerPacket.ports (shape20 j) 0).ah
      (ECDSAAdd.Entrant.IntegerPacket.ports (shape20 j) 0).bh)

def sw15E (j : Fin 5) : Program :=
  renameProgram (net15E j 0)
    (swapRegisters (ECDSAAdd.Entrant.IntegerPacket.ports (shape15E j) 0).a0
      (ECDSAAdd.Entrant.IntegerPacket.ports (shape15E j) 0).ah
      (ECDSAAdd.Entrant.IntegerPacket.ports (shape15E j) 0).bh)

theorem untick_split (L : SkywalkIntegerLayout) (k : Nat) :
    ∃ X : Program, ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick L k = X ++ swapRegisters L.a0 L.ah L.bh :=
  ⟨_, rfl⟩

theorem tick_split (L : SkywalkIntegerLayout) :
    skywalkIntegerTick L = swapRegisters L.a0 L.ah L.bh ++
      ([Instr.CX L.a0 L.b0] ++ (skywalkSignedHalf L.aSign L.ext ++
        (signedRecord L.ext L.bSign L.history L.half L.b L.carry ++ [Instr.CX L.previous L.a0]))) := by
  simp only [skywalkIntegerTick, skywalkRoute, List.append_assoc]

theorem unrouted15_split (j : Fin 26) : ∃ P : Program, Shadow7.unrouted j 0 1 = P ++ sw15 j := by
  obtain ⟨X, hX⟩ := untick_split (ECDSAAdd.Entrant.IntegerPacket.ports (Shadow7.shape j) 0)
    (ECDSAAdd.Entrant.IntegerPacket.ports (Shadow7.shape j) 0).half.length
  have h : Shadow7.unrouted j 0 1 = renameProgram (ECDSAAdd.Entrant.StairPacket.net j 0)
      (ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick (ECDSAAdd.Entrant.IntegerPacket.ports (Shadow7.shape j) 0)
        (ECDSAAdd.Entrant.IntegerPacket.ports (Shadow7.shape j) 0).half.length) := rfl
  exact ⟨renameProgram (ECDSAAdd.Entrant.StairPacket.net j 0) X,
    h.trans ((congrArg (renameProgram (ECDSAAdd.Entrant.StairPacket.net j 0)) hX).trans (rename_app _ _ _))⟩

theorem unrouted20_split (j : Fin 10) : ∃ P : Program, unrouted20 j 0 1 = P ++ sw20 j := by
  obtain ⟨X, hX⟩ := untick_split (ECDSAAdd.Entrant.IntegerPacket.ports (shape20 j) 0)
    (ECDSAAdd.Entrant.IntegerPacket.ports (shape20 j) 0).half.length
  have h : unrouted20 j 0 1 = renameProgram (net20 j 0)
      (ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick (ECDSAAdd.Entrant.IntegerPacket.ports (shape20 j) 0)
        (ECDSAAdd.Entrant.IntegerPacket.ports (shape20 j) 0).half.length) := rfl
  exact ⟨renameProgram (net20 j 0) X,
    h.trans ((congrArg (renameProgram (net20 j 0)) hX).trans (rename_app _ _ _))⟩

theorem unrouted15E_split (j : Fin 5) : ∃ P : Program, unrouted15E j 0 1 = P ++ sw15E j := by
  obtain ⟨X, hX⟩ := untick_split (ECDSAAdd.Entrant.IntegerPacket.ports (shape15E j) 0)
    (ECDSAAdd.Entrant.IntegerPacket.ports (shape15E j) 0).half.length
  have h : unrouted15E j 0 1 = renameProgram (net15E j 0)
      (ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick (ECDSAAdd.Entrant.IntegerPacket.ports (shape15E j) 0)
        (ECDSAAdd.Entrant.IntegerPacket.ports (shape15E j) 0).half.length) := rfl
  exact ⟨renameProgram (net15E j 0) X,
    h.trans ((congrArg (renameProgram (net15E j 0)) hX).trans (rename_app _ _ _))⟩

theorem routed15_split (j : Fin 26) : ∃ Q : Program, Shadow7.routed j 0 1 = sw15 j ++ Q := by
  have h : Shadow7.routed j 0 1 = renameProgram (ECDSAAdd.Entrant.StairPacket.net j 0)
      (skywalkIntegerTick (ECDSAAdd.Entrant.IntegerPacket.ports (Shadow7.shape j) 0)) ++ [] := rfl
  exact ⟨_, h.trans ((List.append_nil _).trans
    ((congrArg (renameProgram (ECDSAAdd.Entrant.StairPacket.net j 0)) (tick_split _)).trans (rename_app _ _ _)))⟩

theorem routed20_split (j : Fin 10) : ∃ Q : Program, routed20 j 0 1 = sw20 j ++ Q := by
  have h : routed20 j 0 1 = renameProgram (net20 j 0)
      (skywalkIntegerTick (ECDSAAdd.Entrant.IntegerPacket.ports (shape20 j) 0)) ++ [] := rfl
  exact ⟨_, h.trans ((List.append_nil _).trans
    ((congrArg (renameProgram (net20 j 0)) (tick_split _)).trans (rename_app _ _ _)))⟩

theorem routed15E_split (j : Fin 5) : ∃ Q : Program, routed15E j 0 1 = sw15E j ++ Q := by
  have h : routed15E j 0 1 = renameProgram (net15E j 0)
      (skywalkIntegerTick (ECDSAAdd.Entrant.IntegerPacket.ports (shape15E j) 0)) ++ [] := rfl
  exact ⟨_, h.trans ((List.append_nil _).trans
    ((congrArg (renameProgram (net15E j 0)) (tick_split _)).trans (rename_app _ _ _)))⟩

def good15 (j : Fin 26) : Bool :=
  goodF (MixedFredCut425.enter15C j) (sw15 j) (nP15 j) (port15 j) &&
  goodR (sw15 j) (MixedFredCut425.enterInv15C j) (nP15 j) (port15 j) && ((sw15 j).length == 3 * nP15 j)

def good20 (j : Fin 10) : Bool :=
  goodF (MixedFredCut425.enter20C j) (sw20 j) (nP20 j) (port20 j) &&
  goodR (sw20 j) (MixedFredCut425.enterInv20C j) (nP20 j) (port20 j) && ((sw20 j).length == 3 * nP20 j)

def good15E (j : Fin 5) : Bool :=
  goodF (MixedFredCut425.enter15EC j) (sw15E j) (nP15E j) (port15E j) &&
  goodR (sw15E j) (MixedFredCut425.enterInv15EC j) (nP15E j) (port15E j) && ((sw15E j).length == 3 * nP15E j)

theorem g15_0 : good15 ⟨0, by decide⟩ = true := by decide +kernel
theorem g15_1 : good15 ⟨1, by decide⟩ = true := by decide +kernel
theorem g15_2 : good15 ⟨2, by decide⟩ = true := by decide +kernel
theorem g15_3 : good15 ⟨3, by decide⟩ = true := by decide +kernel
theorem g15_4 : good15 ⟨4, by decide⟩ = true := by decide +kernel
theorem g15_5 : good15 ⟨5, by decide⟩ = true := by decide +kernel
theorem g15_6 : good15 ⟨6, by decide⟩ = true := by decide +kernel
theorem g15_7 : good15 ⟨7, by decide⟩ = true := by decide +kernel

theorem g20_0 : good20 ⟨0, by decide⟩ = true := by decide +kernel
theorem g20_1 : good20 ⟨1, by decide⟩ = true := by decide +kernel
theorem g20_2 : good20 ⟨2, by decide⟩ = true := by decide +kernel
theorem g20_3 : good20 ⟨3, by decide⟩ = true := by decide +kernel
theorem g20_4 : good20 ⟨4, by decide⟩ = true := by decide +kernel
theorem g20_5 : good20 ⟨5, by decide⟩ = true := by decide +kernel
theorem g20_6 : good20 ⟨6, by decide⟩ = true := by decide +kernel
theorem g20_7 : good20 ⟨7, by decide⟩ = true := by decide +kernel
theorem g20_8 : good20 ⟨8, by decide⟩ = true := by decide +kernel
theorem g20_9 : good20 ⟨9, by decide⟩ = true := by decide +kernel

theorem g15E_0 : good15E ⟨0, by decide⟩ = true := by decide +kernel
theorem g15E_1 : good15E ⟨1, by decide⟩ = true := by decide +kernel
theorem g15E_2 : good15E ⟨2, by decide⟩ = true := by decide +kernel
theorem g15E_3 : good15E ⟨3, by decide⟩ = true := by decide +kernel
theorem g15E_4 : good15E ⟨4, by decide⟩ = true := by decide +kernel

theorem g15 (j : Fin 26) (h : j.val ≤ 7) : good15 j = true := by
  obtain ⟨v, hv⟩ := j; simp only at h
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [g15_0, g15_1, g15_2, g15_3, g15_4, g15_5, g15_6, g15_7]

theorem g20 (j : Fin 10) : good20 j = true := by
  obtain ⟨v, hv⟩ := j
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 ∨ v = 7 ∨ v = 8 ∨ v = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [g20_0, g20_1, g20_2, g20_3, g20_4, g20_5, g20_6, g20_7, g20_8, g20_9]

theorem g15E (j : Fin 5) : good15E j = true := by
  fin_cases j
  exacts [g15E_0, g15E_1, g15E_2, g15E_3, g15E_4]

theorem Rel.cast {a b : Nat} {P Q : Program} (h : Rel a P Q) (e : a = b) : Rel b P Q :=
  e ▸ h

def LRel (k : Nat) (ps qs : List Program) : Prop := Rel k ps.flatten qs.flatten

theorem LRel.cast {a b : Nat} {ps qs : List Program} (h : LRel a ps qs) (e : a = b) : LRel b ps qs :=
  e ▸ h
theorem LRel.refl (ps : List Program) : LRel 0 ps ps := Rel.refl _
theorem LRel.keep {k : Nat} (p : Program) {ps qs : List Program} (h : LRel k ps qs) :
    LRel k (p :: ps) (p :: qs) := by
  simpa only [LRel, List.flatten_cons, Nat.zero_add] using Rel.app (Rel.refl p) h
theorem LRel.pair {k k' : Nat} (a b c e : Program) {ps qs : List Program} (hp : Rel k' (a ++ b) (c ++ e))
    (h : LRel k ps qs) : LRel (k' + k) (a :: b :: ps) (c :: e :: qs) := by
  simpa only [LRel, List.flatten_cons, List.append_assoc] using Rel.app hp h
theorem LRel.app {a b : Nat} {ps qs ps' qs' : List Program} (h1 : LRel a ps qs) (h2 : LRel b ps' qs') :
    LRel (a + b) (ps ++ ps') (qs ++ qs') := by
  simpa only [LRel, List.flatten_append] using Rel.app h1 h2
theorem LRel.flatMap {α : Type} (xs : List α) (f g : α → List Program) (k : Nat)
    (h : ∀ x ∈ xs, LRel k (f x) (g x)) : LRel (k * xs.length) (xs.flatMap f) (xs.flatMap g) := by
  induction xs with
  | nil => simpa using LRel.refl []
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_cons]
    exact (LRel.app (h x (by simp)) (ih fun y hy => h y (by simp [hy]))).cast (by rw [Nat.mul_succ, Nat.add_comm])

abbrev e15 (j : Fin 26) := enterM (MixedFredCut425.enter15C j)
abbrev r15 (j : Fin 26) := routedM (Shadow7.routed j 0 1) (nP15 j) (port15 j)
abbrev u15 (j : Fin 26) := unroutedM (Shadow7.unrouted j 0 1) (nP15 j)
abbrev i15 (j : Fin 26) := enterInvM (MixedFredCut425.enterInv15C j) (port15 j)

abbrev e20 (j : Fin 10) := enterM (MixedFredCut425.enter20C j)
abbrev r20 (j : Fin 10) := routedM (routed20 j 0 1) (nP20 j) (port20 j)
abbrev u20 (j : Fin 10) := unroutedM (unrouted20 j 0 1) (nP20 j)
abbrev i20 (j : Fin 10) := enterInvM (MixedFredCut425.enterInv20C j) (port20 j)

abbrev e15E (j : Fin 5) := enterM (MixedFredCut425.enter15EC j)
abbrev r15E (j : Fin 5) := routedM (routed15E j 0 1) (nP15E j) (port15E j)
abbrev u15E (j : Fin 5) := unroutedM (unrouted15E j 0 1) (nP15E j)
abbrev i15E (j : Fin 5) := enterInvM (MixedFredCut425.enterInv15EC j) (port15E j)

theorem pairF15 (j : Fin 26) (h : j.val ≤ 7) :
    Rel 2 (e15 j ++ r15 j) (MixedFredCut425.enter15C j ++ Shadow7.routed j 0 1) := by
  have hg := g15 j h
  simp only [good15, Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨Q, hQ⟩ := routed15_split j
  have h1 : goodF (MixedFredCut425.enter15C j) (Shadow7.routed j 0 1) (nP15 j) (port15 j) = true := by
    rw [hQ, goodF_prefix _ _ _ _ _ (by unfold nP15; omega) hg.2]; exact hg.1.1
  exact fwd_pair _ _ _ _ h1

theorem pairR15 (j : Fin 26) (h : j.val ≤ 7) :
    Rel 2 (u15 j ++ i15 j) (Shadow7.unrouted j 0 1 ++ MixedFredCut425.enterInv15C j) := by
  have hg := g15 j h
  simp only [good15, Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨P, hP⟩ := unrouted15_split j
  have h1 : goodR (Shadow7.unrouted j 0 1) (MixedFredCut425.enterInv15C j) (nP15 j) (port15 j) = true := by
    rw [hP, goodR_suffix _ _ _ _ _ (by unfold nP15; omega) hg.2]; exact hg.1.2
  exact rev_pair _ _ _ _ h1

theorem pairF20 (j : Fin 10) :
    Rel 2 (e20 j ++ r20 j) (MixedFredCut425.enter20C j ++ routed20 j 0 1) := by
  have hg := g20 j
  simp only [good20, Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨Q, hQ⟩ := routed20_split j
  have h1 : goodF (MixedFredCut425.enter20C j) (routed20 j 0 1) (nP20 j) (port20 j) = true := by
    rw [hQ, goodF_prefix _ _ _ _ _ (by unfold nP20; omega) hg.2]; exact hg.1.1
  exact fwd_pair _ _ _ _ h1

theorem pairR20 (j : Fin 10) :
    Rel 2 (u20 j ++ i20 j) (unrouted20 j 0 1 ++ MixedFredCut425.enterInv20C j) := by
  have hg := g20 j
  simp only [good20, Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨P, hP⟩ := unrouted20_split j
  have h1 : goodR (unrouted20 j 0 1) (MixedFredCut425.enterInv20C j) (nP20 j) (port20 j) = true := by
    rw [hP, goodR_suffix _ _ _ _ _ (by unfold nP20; omega) hg.2]; exact hg.1.2
  exact rev_pair _ _ _ _ h1

theorem pairF15E (j : Fin 5) :
    Rel 2 (e15E j ++ r15E j) (MixedFredCut425.enter15EC j ++ routed15E j 0 1) := by
  have hg := g15E j
  simp only [good15E, Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨Q, hQ⟩ := routed15E_split j
  have h1 : goodF (MixedFredCut425.enter15EC j) (routed15E j 0 1) (nP15E j) (port15E j) = true := by
    rw [hQ, goodF_prefix _ _ _ _ _ (by unfold nP15E; omega) hg.2]; exact hg.1.1
  exact fwd_pair _ _ _ _ h1

theorem pairR15E (j : Fin 5) :
    Rel 2 (u15E j ++ i15E j) (unrouted15E j 0 1 ++ MixedFredCut425.enterInv15EC j) := by
  have hg := g15E j
  simp only [good15E, Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨P, hP⟩ := unrouted15E_split j
  have h1 : goodR (unrouted15E j 0 1) (MixedFredCut425.enterInv15EC j) (nP15E j) (port15E j) = true := by
    rw [hP, goodR_suffix _ _ _ _ _ (by unfold nP15E; omega) hg.2]; exact hg.1.2
  exact rev_pair _ _ _ _ h1


def tgt : Instr → Wire
  | .X t => t
  | .CX _ t => t
  | .CCX _ _ t => t
  | .measureX t _ _ => t

def isGate : Instr → Bool
  | .measureX _ _ _ => false
  | _ => true

def NonInt (i j : Instr) : Prop :=
  isGate i = true ∧ isGate j = true ∧ tgt i ∉ j.wires ∧ tgt j ∉ i.wires

theorem swap2 (i j : Instr) (h : NonInt i j) (m : List Bool) (s : State) :
    run [i, j] m s = run [j, i] m s := by
  obtain ⟨gi, gj, hij, hji⟩ := h
  cases i <;> cases j <;> simp_all [isGate, tgt, Instr.wires, run, writeBit] <;>
  · funext q
    simp only [Function.update_apply]
    split_ifs <;> simp_all

def Eqv (P Q : Program) : Prop := ∀ m s, run P m s = run Q m s

theorem Eqv.refl (P : Program) : Eqv P P := fun _ _ => rfl
theorem Eqv.symm {P Q : Program} (h : Eqv P Q) : Eqv Q P := fun m s => (h m s).symm
theorem Eqv.trans {P Q R : Program} (h1 : Eqv P Q) (h2 : Eqv Q R) : Eqv P R :=
  fun m s => (h1 m s).trans (h2 m s)

def GateOnly (P : Program) : Prop := ∀ i ∈ P, isGate i = true

theorem gate_mc {P : Program} (h : GateOnly P) : measurementCount P = 0 := by
  induction P with
  | nil => rfl
  | cons i p ih =>
    have hi := h i (by simp)
    have hp : GateOnly p := fun j hj => h j (by simp [hj])
    cases i <;> simp_all [isGate, measurementCount]

theorem run_gates (P Q : Program) (g : GateOnly P) (m : List Bool) (s : State) :
    run (P ++ Q) m s = run Q m (run P [] s) := by
  rw [run_append, gate_mc g, List.take_zero, List.drop_zero]

theorem gate_cons {i : Instr} {p : Program} (h : GateOnly (i :: p)) : isGate i = true ∧ GateOnly p :=
  ⟨h i (by simp), fun j hj => h j (by simp [hj])⟩

theorem gate_app {P Q : Program} : GateOnly (P ++ Q) ↔ GateOnly P ∧ GateOnly Q := by
  simp only [GateOnly, List.mem_append]
  constructor
  · intro h; exact ⟨fun i hi => h i (Or.inl hi), fun i hi => h i (Or.inr hi)⟩
  · intro h i hi; rcases hi with hi | hi; exacts [h.1 i hi, h.2 i hi]

theorem Eqv.app {P P' Q Q' : Program} (hP : Eqv P P') (hQ : Eqv Q Q')
    (gP : GateOnly P) (gP' : GateOnly P') : Eqv (P ++ Q) (P' ++ Q') := by
  intro m s
  rw [run_gates _ _ gP, run_gates _ _ gP', hP, hQ]

theorem Eqv.appR {P Q Q' : Program} (hQ : Eqv Q Q') : Eqv (P ++ Q) (P ++ Q') := by
  intro m s; rw [run_append, run_append, hQ]

theorem Eqv.appL {P P' Q : Program} (hP : Eqv P P') (gP : GateOnly P) (gP' : GateOnly P') :
    Eqv (P ++ Q) (P' ++ Q) := Eqv.app hP (Eqv.refl Q) gP gP'

theorem commP1 (i : Instr) (q : Program) (h : ∀ j ∈ q, NonInt i j) : Eqv (i :: q) (q ++ [i]) := by
  induction q with
  | nil => exact Eqv.refl _
  | cons j q ih =>
    have hij := h j (by simp)
    have rest := ih (fun k hk => h k (by simp [hk]))
    have gi : GateOnly [i] := by intro k hk; simp at hk; subst hk; exact hij.1
    have gj : GateOnly [j] := by intro k hk; simp at hk; subst hk; exact hij.2.1
    have gij : GateOnly [i, j] := by intro k hk; simp at hk; rcases hk with rfl | rfl; exacts [hij.1, hij.2.1]
    have gji : GateOnly [j, i] := by intro k hk; simp at hk; rcases hk with rfl | rfl; exacts [hij.2.1, hij.1]
    intro m s
    have e1 := run_gates [i, j] q gij m s
    have e2 := run_gates [j, i] q gji m s
    have e3 := run_gates [j] (i :: q) gj m s
    have e4 := run_gates [j] (q ++ [i]) gj m s
    simp only [List.cons_append, List.nil_append] at e1 e2 e3 e4
    rw [e1, swap2 i j hij, ← e2, e3, rest m, ← e4]
    rfl

theorem commP (p q : Program) (gp : GateOnly p) (gq : GateOnly q)
    (h : ∀ i ∈ p, ∀ j ∈ q, NonInt i j) : Eqv (p ++ q) (q ++ p) := by
  induction p with
  | nil => simp only [List.nil_append, List.append_nil]; exact Eqv.refl _
  | cons i p ih =>
    obtain ⟨gi, gp'⟩ := gate_cons gp
    have hi : ∀ j ∈ q, NonInt i j := h i (by simp)
    have rest := ih gp' (fun k hk j hj => h k (by simp [hk]) j hj)
    have gI : GateOnly [i] := by intro k hk; simp at hk; subst hk; exact gi
    have step1 : Eqv ([i] ++ (p ++ q)) ([i] ++ (q ++ p)) := Eqv.appR rest
    have step2 : Eqv ((i :: q) ++ p) ((q ++ [i]) ++ p) :=
      Eqv.appL (commP1 i q hi) (by intro k hk; simp at hk; rcases hk with rfl | hk; exacts [gi, gq k hk])
        (by intro k hk; simp at hk; rcases hk with hk | rfl; exacts [gq k hk, gi])
    have e1 : (i :: p) ++ q = [i] ++ (p ++ q) := rfl
    have e2 : [i] ++ (q ++ p) = (i :: q) ++ p := rfl
    have e3 : (q ++ [i]) ++ p = q ++ (i :: p) := by simp
    rw [e1]
    exact step1.trans (e2 ▸ (e3 ▸ step2))


def fE (c : Wire) (ps : List (Wire × Wire)) : Program :=
  ps.flatMap fun p => [.CX p.1 p.2, .CCX c p.2 p.1, .CX p.1 p.2]

def fR (c : Wire) (p : Wire × Wire) : Program := [.CX p.2 p.1, .CCX c p.1 p.2, .CX p.2 p.1]

set_option maxHeartbeats 1000000 in
theorem local4 (c1 c2 a b : Wire) (h12 : c1 ≠ c2) (h1a : c1 ≠ a) (h1b : c1 ≠ b) (h2a : c2 ≠ a)
    (h2b : c2 ≠ b) (hab : a ≠ b) :
    Eqv (fE c1 [(a, b)] ++ fR c2 (a, b)) ([.CX c1 c2] ++ fE c2 [(a, b)] ++ [.CX c1 c2]) := by
  intro m s
  simp only [fE, fR, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, run, writeBit]
  congr 1
  funext q
  simp only [Function.update_apply, h12, h1a, h1b, h2a, h2b, hab, h12.symm, h1a.symm, h1b.symm,
    h2a.symm, h2b.symm, hab.symm, if_true, if_false]
  by_cases e2 : q = c2
  · subst e2; simp [h12.symm, h2a, h2b]
  by_cases ea : q = a
  · subst ea; simp [e2, h1a.symm, h2a.symm, hab]; cases s.basis c1 <;> cases s.basis q <;> cases s.basis b <;> cases s.basis c2 <;> simp
  by_cases eb : q = b
  · subst eb; simp [e2, ea, h1b.symm, h2b.symm, hab.symm]; cases s.basis c1 <;> cases s.basis q <;> cases s.basis a <;> cases s.basis c2 <;> simp
  simp [e2, ea, eb]


/-! ### Pair lists -/

def pw (ps : List (Wire × Wire)) : List Wire := ps.flatMap fun p => [p.1, p.2]

/-- Controls `cs` and pair wires all distinct. -/
def Good (cs : List Wire) (ps : List (Wire × Wire)) : Prop := (cs ++ pw ps).Nodup

def passT (c : Wire) (ps : List (Wire × Wire)) : Program :=
  ps.map (fun p => Instr.CX p.2 p.1) ++ ps.map (fun p => Instr.CCX c p.1 p.2) ++
    ps.map (fun p => Instr.CX p.2 p.1)

theorem good_tail {cs : List Wire} {p : Wire × Wire} {ps : List (Wire × Wire)}
    (h : Good cs (p :: ps)) : Good cs ps := by
  unfold Good pw at *
  simp only [List.flatMap_cons] at h
  exact h.sublist (List.Sublist.append_left (List.sublist_append_right _ _) cs)

theorem good_head {cs : List Wire} {p : Wire × Wire} {ps : List (Wire × Wire)}
    (h : Good cs (p :: ps)) :
    p.1 ≠ p.2 ∧ p.1 ∉ cs ∧ p.2 ∉ cs ∧ p.1 ∉ pw ps ∧ p.2 ∉ pw ps := by
  unfold Good pw at h
  simp only [List.flatMap_cons, List.cons_append, List.nil_append] at h
  rw [List.nodup_append] at h
  obtain ⟨_, h2, hd⟩ := h
  rw [List.nodup_cons, List.nodup_cons] at h2
  obtain ⟨n1, n2, _⟩ := h2
  simp only [List.mem_cons, not_or] at n1
  refine ⟨n1.1, ?_, ?_, n1.2, n2⟩
  · intro hm; exact hd _ hm _ (by simp) rfl
  · intro hm; exact hd _ hm _ (by simp) rfl

theorem mem_pw {q : Wire × Wire} {ps : List (Wire × Wire)} (h : q ∈ ps) :
    q.1 ∈ pw ps ∧ q.2 ∈ pw ps := by
  unfold pw; constructor <;> exact List.mem_flatMap.mpr ⟨q, h, by simp⟩

theorem gate_map {α : Type} (f : α → Instr) (xs : List α) (h : ∀ x, isGate (f x) = true) :
    GateOnly (xs.map f) := by
  intro i hi; obtain ⟨x, _, rfl⟩ := List.mem_map.mp hi; exact h x

theorem gate_cs (c : Wire) (p : Wire × Wire) : GateOnly (fR c p) := by
  intro i hi; simp [fR] at hi; rcases hi with rfl | rfl | rfl <;> rfl
theorem gate_ce (c : Wire) (ps : List (Wire × Wire)) : GateOnly (fE c ps) := by
  intro i hi; simp only [fE, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hi
  obtain ⟨p, _, hi⟩ := hi; rcases hi with rfl | rfl | rfl <;> rfl
theorem gate_csl (c : Wire) (ps : List (Wire × Wire)) : GateOnly (ps.flatMap (fR c)) := by
  intro i hi; simp only [List.mem_flatMap] at hi
  obtain ⟨p, _, hi⟩ := hi; exact gate_cs c p i hi

theorem gate_passT (c : Wire) (ps : List (Wire × Wire)) : GateOnly (passT c ps) := by
  unfold passT
  rw [gate_app, gate_app]
  exact ⟨⟨gate_map _ _ (fun _ => rfl), gate_map _ _ (fun _ => rfl)⟩, gate_map _ _ (fun _ => rfl)⟩

theorem passT_seq (c : Wire) (ps : List (Wire × Wire)) (h : Good [c] ps) :
    Eqv (passT c ps) (ps.flatMap (fR c)) := by
  induction ps with
  | nil => exact Eqv.refl _
  | cons p ps ih =>
    obtain ⟨h12, h1c, h2c, h1p, h2p⟩ := good_head h
    have ht := good_tail h
    have rest := ih ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1c h2c
    have hc : c ∉ pw ps := by
      unfold Good at ht; intro hm; simp only [List.singleton_append, List.nodup_cons] at ht; exact ht.1 hm
    set X := ps.map (fun p => Instr.CX p.2 p.1)
    set Y := ps.map (fun p => Instr.CCX c p.1 p.2)
    set Z := ps.map (fun p => Instr.CX p.2 p.1)
    have eP : passT c (p :: ps) = Instr.CX p.2 p.1 :: (X ++ (Instr.CCX c p.1 p.2 :: (Y ++ (Instr.CX p.2 p.1 :: Z)))) := by
      simp [passT, X, Y, Z]
    have gX : GateOnly X := gate_map _ _ (fun _ => rfl)
    have gY : GateOnly Y := gate_map _ _ (fun _ => rfl)
    have gZ : GateOnly Z := gate_map _ _ (fun _ => rfl)
    -- y past X
    have c1 : Eqv (X ++ [Instr.CCX c p.1 p.2]) ([Instr.CCX c p.1 p.2] ++ X) := by
      apply commP _ _ gX (by intro k hk; simp at hk; subst hk; rfl)
      intro i hi j hj
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hi
      simp only [List.mem_singleton] at hj; subst hj
      have mq := mem_pw hq
      refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only [tgt, Instr.wires, Finset.mem_insert, Finset.mem_singleton, not_or]
      · exact ⟨fun e => hc (e ▸ mq.1), fun e => h1p (e ▸ mq.1), fun e => h2p (e ▸ mq.1)⟩
      · exact ⟨fun e => h2p (e ▸ mq.2), fun e => h2p (e ▸ mq.1)⟩
    -- z past X ++ Y
    have c2 : Eqv ((X ++ Y) ++ [Instr.CX p.2 p.1]) ([Instr.CX p.2 p.1] ++ (X ++ Y)) := by
      apply commP _ _ (gate_app.mpr ⟨gX, gY⟩) (by intro k hk; simp at hk; subst hk; rfl)
      intro i hi j hj
      simp only [List.mem_singleton] at hj; subst hj
      rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hi
        have mq := mem_pw hq
        refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only [tgt, Instr.wires, Finset.mem_insert, Finset.mem_singleton, not_or]
        · exact ⟨fun e => h2p (e ▸ mq.1), fun e => h1p (e ▸ mq.1)⟩
        · exact ⟨fun e => h1p (e ▸ mq.2), fun e => h1p (e ▸ mq.1)⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hi
        have mq := mem_pw hq
        refine ⟨rfl, rfl, ?_, ?_⟩ <;> simp only [tgt, Instr.wires, Finset.mem_insert, Finset.mem_singleton, not_or]
        · exact ⟨fun e => h2p (e ▸ mq.2), fun e => h1p (e ▸ mq.2)⟩
        · exact ⟨fun e => h1c (e ▸ rfl), fun e => h1p (e ▸ mq.1), fun e => h1p (e ▸ mq.2)⟩
    rw [eP]
    have target : (p :: ps).flatMap (fR c) =
        [Instr.CX p.2 p.1, Instr.CCX c p.1 p.2, Instr.CX p.2 p.1] ++ ps.flatMap (fR c) := by simp [fR]
    rw [target]
    have gy : GateOnly [Instr.CCX c p.1 p.2] := by intro k hk; simp at hk; subst hk; rfl
    have gz : GateOnly [Instr.CX p.2 p.1] := by intro k hk; simp at hk; subst hk; rfl
    refine Eqv.trans (Q := [Instr.CX p.2 p.1] ++ (([Instr.CCX c p.1 p.2] ++ X) ++ (Y ++ (Instr.CX p.2 p.1 :: Z)))) ?_ ?_
    · have h := Eqv.appR (P := [Instr.CX p.2 p.1]) (Eqv.appL (Q := Y ++ (Instr.CX p.2 p.1 :: Z)) c1
        (gate_app.mpr ⟨gX, gy⟩) (gate_app.mpr ⟨gy, gX⟩))
      have e : Instr.CX p.2 p.1 :: (X ++ (Instr.CCX c p.1 p.2 :: (Y ++ (Instr.CX p.2 p.1 :: Z)))) =
          [Instr.CX p.2 p.1] ++ ((X ++ [Instr.CCX c p.1 p.2]) ++ (Y ++ (Instr.CX p.2 p.1 :: Z))) := by simp
      rw [e]; exact h
    · refine Eqv.trans (Q := [Instr.CX p.2 p.1, Instr.CCX c p.1 p.2] ++ (([Instr.CX p.2 p.1] ++ (X ++ Y)) ++ Z)) ?_ ?_
      · have h := Eqv.appR (P := [Instr.CX p.2 p.1, Instr.CCX c p.1 p.2]) (Eqv.appL (Q := Z) c2
          (gate_app.mpr ⟨gate_app.mpr ⟨gX, gY⟩, gz⟩) (gate_app.mpr ⟨gz, gate_app.mpr ⟨gX, gY⟩⟩))
        have e1 : [Instr.CX p.2 p.1] ++ (([Instr.CCX c p.1 p.2] ++ X) ++ (Y ++ (Instr.CX p.2 p.1 :: Z))) =
            [Instr.CX p.2 p.1, Instr.CCX c p.1 p.2] ++ (((X ++ Y) ++ [Instr.CX p.2 p.1]) ++ Z) := by simp
        rw [e1]; exact h
      · have e2 : [Instr.CX p.2 p.1, Instr.CCX c p.1 p.2] ++ (([Instr.CX p.2 p.1] ++ (X ++ Y)) ++ Z) =
            [Instr.CX p.2 p.1, Instr.CCX c p.1 p.2, Instr.CX p.2 p.1] ++ passT c ps := by
          simp [passT, X, Y, Z]
        rw [e2]; exact Eqv.appR rest


set_option maxHeartbeats 1000000 in
theorem local4r (c1 c2 a b : Wire) (h12 : c1 ≠ c2) (h1a : c1 ≠ a) (h1b : c1 ≠ b) (h2a : c2 ≠ a)
    (h2b : c2 ≠ b) (hab : a ≠ b) :
    Eqv (fR c2 (a, b) ++ fE c1 [(a, b)]) ([.CX c1 c2] ++ fE c2 [(a, b)] ++ [.CX c1 c2]) := by
  intro m s
  simp only [fE, fR, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, run, writeBit]
  congr 1
  funext q
  simp only [Function.update_apply, h12, h1a, h1b, h2a, h2b, hab, h12.symm, h1a.symm, h1b.symm,
    h2a.symm, h2b.symm, hab.symm, if_true, if_false]
  by_cases e2 : q = c2
  · subst e2; simp [h12.symm, h2a, h2b]
  by_cases ea : q = a
  · subst ea; simp [e2, h1a.symm, h2a.symm, hab]; cases s.basis c1 <;> cases s.basis q <;> cases s.basis b <;> cases s.basis c2 <;> simp
  by_cases eb : q = b
  · subst eb; simp [e2, ea, h1b.symm, h2b.symm, hab.symm]; cases s.basis c1 <;> cases s.basis q <;> cases s.basis a <;> cases s.basis c2 <;> simp
  simp [e2, ea, eb]

set_option maxHeartbeats 1000000 in
theorem cxcx (a b : Wire) (hab : a ≠ b) : Eqv [.CX a b, .CX a b] [] := by
  intro m s
  simp only [run, writeBit]
  congr 1
  funext q
  simp only [Function.update_apply]
  by_cases e : q = b
  · subst e; simp [hab]
  · simp [e]

set_option maxHeartbeats 1000000 in
theorem wswap (c a b x : Wire) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) (hcx : c ≠ x) (hax : a ≠ x)
    (hbx : b ≠ x) : Eqv (fR c (a, b) ++ [.CX a x, .CX b x]) ([.CX a x, .CX b x] ++ fR c (a, b)) := by
  intro m s
  simp only [fR, List.cons_append, List.nil_append, run, writeBit]
  congr 1
  funext q
  simp only [Function.update_apply, hca, hcb, hab, hcx, hax, hbx, hca.symm, hcb.symm, hab.symm,
    hcx.symm, hax.symm, hbx.symm, if_true, if_false]
  by_cases ex : q = x
  · subst ex; simp [hax.symm, hbx.symm]; cases s.basis c <;> cases s.basis a <;> cases s.basis b <;> simp
  by_cases ea : q = a
  · subst ea; simp [ex, hab]
  by_cases eb : q = b
  · subst eb; simp [ex, ea]
  simp [ex, ea, eb]


theorem fE_cons (c : Wire) (p : Wire × Wire) (ps : List (Wire × Wire)) :
    fE c (p :: ps) = fE c [p] ++ fE c ps := by simp [fE]

/-- Facts about two controls and the pairs of a good list. -/
theorem good2 {c1 c2 : Wire} {p : Wire × Wire} {ps : List (Wire × Wire)} (h : Good [c1, c2] (p :: ps)) :
    c1 ≠ c2 ∧ c1 ≠ p.1 ∧ c1 ≠ p.2 ∧ c2 ≠ p.1 ∧ c2 ≠ p.2 ∧ p.1 ≠ p.2 ∧
    c1 ∉ pw ps ∧ c2 ∉ pw ps ∧ p.1 ∉ pw ps ∧ p.2 ∉ pw ps := by
  obtain ⟨h12, h1c, h2c, h1p, h2p⟩ := good_head h
  have ht := good_tail h
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1c h2c
  unfold Good at ht h
  simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or] at ht h
  exact ⟨h.1.1, fun e => h1c.1 e.symm, fun e => h2c.1 e.symm, fun e => h1c.2 e.symm,
    fun e => h2c.2 e.symm, h12, ht.1.2, ht.2.1, h1p, h2p⟩

theorem nonint_fE_fR {c1 c2 : Wire} {p : Wire × Wire} {ps : List (Wire × Wire)}
    (h : Good [c1, c2] (p :: ps)) : ∀ i ∈ fE c1 ps, ∀ j ∈ fR c2 p, NonInt i j := by
  obtain ⟨h12, h1a, h1b, h2a, h2b, hab, h1p, h2p, hap, hbp⟩ := good2 h
  intro i hi j hj
  simp only [fE, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hi
  obtain ⟨q, hq, hi⟩ := hi
  have mq := mem_pw hq
  simp only [fR, List.mem_cons, List.not_mem_nil, or_false] at hj
  have q1a : q.1 ≠ p.1 := fun e => hap (e ▸ mq.1)
  have q1b : q.1 ≠ p.2 := fun e => hbp (e ▸ mq.1)
  have q2a : q.2 ≠ p.1 := fun e => hap (e ▸ mq.2)
  have q2b : q.2 ≠ p.2 := fun e => hbp (e ▸ mq.2)
  have q1c : q.1 ≠ c2 := fun e => h2p (e ▸ mq.1)
  have q2c : q.2 ≠ c2 := fun e => h2p (e ▸ mq.2)
  have q1d : q.1 ≠ c1 := fun e => h1p (e ▸ mq.1)
  have q2d : q.2 ≠ c1 := fun e => h1p (e ▸ mq.2)
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    refine ⟨rfl, rfl, ?_, ?_⟩ <;>
    simp only [tgt, Instr.wires, Finset.mem_insert, Finset.mem_singleton, not_or] <;>
    first
    | exact ⟨q2b, q2a⟩ | exact ⟨q1b, q1a⟩ | exact ⟨q2c, q2a, q2b⟩ | exact ⟨q1c, q1a, q1b⟩
    | exact ⟨Ne.symm q1a, Ne.symm q2a⟩ | exact ⟨Ne.symm q1b, Ne.symm q2b⟩
    | exact ⟨h1a, Ne.symm q2a, Ne.symm q1a⟩ | exact ⟨h1b, Ne.symm q2b, Ne.symm q1b⟩
    | exact ⟨Ne.symm h1a, Ne.symm q2a, Ne.symm q1a⟩ | exact ⟨Ne.symm h1b, Ne.symm q2b, Ne.symm q1b⟩


theorem merge_fwd (c1 c2 : Wire) (ps : List (Wire × Wire)) (h : Good [c1, c2] ps) :
    Eqv (fE c1 ps ++ ps.flatMap (fR c2)) ([.CX c1 c2] ++ fE c2 ps ++ [.CX c1 c2]) := by
  induction ps with
  | nil =>
    have h12 : c1 ≠ c2 := by unfold Good at h; simp at h; exact h.1.1
    simp only [fE, List.flatMap_nil, List.append_nil, List.nil_append, List.singleton_append]
    exact (cxcx c1 c2 h12).symm
  | cons p ps ih =>
    obtain ⟨h12, h1a, h1b, h2a, h2b, hab, _, _, _, _⟩ := good2 h
    have rest := ih (good_tail h)
    have cm := commP (fE c1 ps) (fR c2 p) (gate_ce c1 ps) (gate_cs c2 p) (nonint_fE_fR h)
    have loc := local4 c1 c2 p.1 p.2 h12 h1a h1b h2a h2b hab
    have gC : GateOnly [Instr.CX c1 c2] := by intro k hk; simp at hk; subst hk; rfl
    -- reorder
    have s1 : Eqv (fE c1 (p :: ps) ++ (p :: ps).flatMap (fR c2))
        ((fE c1 [p] ++ fR c2 p) ++ (fE c1 ps ++ ps.flatMap (fR c2))) := by
      have e1 : fE c1 (p :: ps) ++ (p :: ps).flatMap (fR c2) =
          fE c1 [p] ++ ((fE c1 ps ++ fR c2 p) ++ ps.flatMap (fR c2)) := by simp [fE]
      have e2 : (fE c1 [p] ++ fR c2 p) ++ (fE c1 ps ++ ps.flatMap (fR c2)) =
          fE c1 [p] ++ ((fR c2 p ++ fE c1 ps) ++ ps.flatMap (fR c2)) := by simp
      rw [e1, e2]
      exact Eqv.appR (Eqv.appL cm (gate_app.mpr ⟨gate_ce _ _, gate_cs _ _⟩)
        (gate_app.mpr ⟨gate_cs _ _, gate_ce _ _⟩))
    refine s1.trans ?_
    have hp : (p.1, p.2) = p := rfl
    rw [hp] at loc
    have s2 := Eqv.app loc rest (gate_app.mpr ⟨gate_ce _ _, gate_cs _ _⟩)
      (gate_app.mpr ⟨gate_app.mpr ⟨gC, gate_ce _ _⟩, gC⟩)
    refine s2.trans ?_
    have e3 : [Instr.CX c1 c2] ++ fE c2 [p] ++ [Instr.CX c1 c2] ++ ([Instr.CX c1 c2] ++ fE c2 ps ++ [Instr.CX c1 c2]) =
        ([Instr.CX c1 c2] ++ fE c2 [p]) ++ ([Instr.CX c1 c2, Instr.CX c1 c2] ++ (fE c2 ps ++ [Instr.CX c1 c2])) := by simp
    have e4 : [Instr.CX c1 c2] ++ fE c2 (p :: ps) ++ [Instr.CX c1 c2] =
        ([Instr.CX c1 c2] ++ fE c2 [p]) ++ ([] ++ (fE c2 ps ++ [Instr.CX c1 c2])) := by simp [fE]
    rw [e3, e4]
    exact Eqv.appR (Eqv.appL (cxcx c1 c2 h12) (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> rfl)
      (by intro k hk; simp at hk))


theorem nonint_fR_fE {c1 c2 : Wire} {p : Wire × Wire} {ps : List (Wire × Wire)}
    (h : Good [c1, c2] (p :: ps)) : ∀ i ∈ ps.flatMap (fR c2), ∀ j ∈ fE c1 [p], NonInt i j := by
  obtain ⟨h12, h1a, h1b, h2a, h2b, hab, h1p, h2p, hap, hbp⟩ := good2 h
  intro i hi j hj
  simp only [List.mem_flatMap] at hi
  obtain ⟨q, hq, hi⟩ := hi
  have mq := mem_pw hq
  simp only [fR, List.mem_cons, List.not_mem_nil, or_false] at hi
  simp only [fE, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hj
  have q1a : q.1 ≠ p.1 := fun e => hap (e ▸ mq.1)
  have q1b : q.1 ≠ p.2 := fun e => hbp (e ▸ mq.1)
  have q2a : q.2 ≠ p.1 := fun e => hap (e ▸ mq.2)
  have q2b : q.2 ≠ p.2 := fun e => hbp (e ▸ mq.2)
  have q1c : q.1 ≠ c2 := fun e => h2p (e ▸ mq.1)
  have q2c : q.2 ≠ c2 := fun e => h2p (e ▸ mq.2)
  have q1d : q.1 ≠ c1 := fun e => h1p (e ▸ mq.1)
  have q2d : q.2 ≠ c1 := fun e => h1p (e ▸ mq.2)
  have := q1a.symm; have := q1b.symm; have := q2a.symm; have := q2b.symm; have := q1c.symm
  have := q2c.symm; have := q1d.symm; have := q2d.symm; have := h12.symm; have := h1a.symm
  have := h1b.symm; have := h2a.symm; have := h2b.symm; have := hab.symm
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    refine ⟨rfl, rfl, ?_, ?_⟩ <;>
    simp only [tgt, Instr.wires, Finset.mem_insert, Finset.mem_singleton, not_or] <;>
    tauto


theorem merge_rev (c1 c2 : Wire) (ps : List (Wire × Wire)) (h : Good [c1, c2] ps) :
    Eqv (ps.flatMap (fR c2) ++ fE c1 ps) ([.CX c1 c2] ++ fE c2 ps ++ [.CX c1 c2]) := by
  induction ps with
  | nil =>
    have h12 : c1 ≠ c2 := by unfold Good at h; simp at h; exact h.1.1
    simp only [fE, List.flatMap_nil, List.append_nil, List.nil_append, List.singleton_append]
    exact (cxcx c1 c2 h12).symm
  | cons p ps ih =>
    obtain ⟨h12, h1a, h1b, h2a, h2b, hab, _, _, _, _⟩ := good2 h
    have rest := ih (good_tail h)
    have cm := commP (ps.flatMap (fR c2)) (fE c1 [p]) (gate_csl c2 ps) (gate_ce c1 [p]) (nonint_fR_fE h)
    have loc := local4r c1 c2 p.1 p.2 h12 h1a h1b h2a h2b hab
    have gC : GateOnly [Instr.CX c1 c2] := by intro k hk; simp at hk; subst hk; rfl
    have s1 : Eqv ((p :: ps).flatMap (fR c2) ++ fE c1 (p :: ps))
        ((fR c2 p ++ fE c1 [p]) ++ (ps.flatMap (fR c2) ++ fE c1 ps)) := by
      have e1 : (p :: ps).flatMap (fR c2) ++ fE c1 (p :: ps) =
          fR c2 p ++ ((ps.flatMap (fR c2) ++ fE c1 [p]) ++ fE c1 ps) := by simp [fE]
      have e2 : (fR c2 p ++ fE c1 [p]) ++ (ps.flatMap (fR c2) ++ fE c1 ps) =
          fR c2 p ++ ((fE c1 [p] ++ ps.flatMap (fR c2)) ++ fE c1 ps) := by simp
      rw [e1, e2]
      exact Eqv.appR (Eqv.appL cm (gate_app.mpr ⟨gate_csl _ _, gate_ce _ _⟩)
        (gate_app.mpr ⟨gate_ce _ _, gate_csl _ _⟩))
    refine s1.trans ?_
    have hp : (p.1, p.2) = p := rfl
    rw [hp] at loc
    have s2 := Eqv.app loc rest (gate_app.mpr ⟨gate_cs _ _, gate_ce _ _⟩)
      (gate_app.mpr ⟨gate_app.mpr ⟨gC, gate_ce _ _⟩, gC⟩)
    refine s2.trans ?_
    have e3 : [Instr.CX c1 c2] ++ fE c2 [p] ++ [Instr.CX c1 c2] ++ ([Instr.CX c1 c2] ++ fE c2 ps ++ [Instr.CX c1 c2]) =
        ([Instr.CX c1 c2] ++ fE c2 [p]) ++ ([Instr.CX c1 c2, Instr.CX c1 c2] ++ (fE c2 ps ++ [Instr.CX c1 c2])) := by simp
    have e4 : [Instr.CX c1 c2] ++ fE c2 (p :: ps) ++ [Instr.CX c1 c2] =
        ([Instr.CX c1 c2] ++ fE c2 [p]) ++ ([] ++ (fE c2 ps ++ [Instr.CX c1 c2])) := by simp [fE]
    rw [e3, e4]
    exact Eqv.appR (Eqv.appL (cxcx c1 c2 h12) (by intro k hk; simp at hk; rcases hk with rfl | rfl <;> rfl)
      (by intro k hk; simp at hk))


theorem good1 {c : Wire} {p : Wire × Wire} {ps : List (Wire × Wire)} (h : Good [c] (p :: ps)) :
    c ≠ p.1 ∧ c ≠ p.2 ∧ p.1 ≠ p.2 ∧ c ∉ pw ps ∧ p.1 ∉ pw ps ∧ p.2 ∉ pw ps := by
  obtain ⟨h12, h1c, h2c, h1p, h2p⟩ := good_head h
  have ht := good_tail h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1c h2c
  unfold Good at ht
  simp only [List.cons_append, List.nil_append, List.nodup_cons] at ht
  exact ⟨fun e => h1c e.symm, fun e => h2c e.symm, h12, ht.1, h1p, h2p⟩

theorem nonint_fE_fE {c : Wire} {p : Wire × Wire} {ps : List (Wire × Wire)}
    (h : Good [c] (p :: ps)) : ∀ i ∈ fE c ps, ∀ j ∈ fE c [p], NonInt i j := by
  obtain ⟨h1a, h1b, hab, h1p, hap, hbp⟩ := good1 h
  intro i hi j hj
  simp only [fE, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hi
  obtain ⟨q, hq, hi⟩ := hi
  have mq := mem_pw hq
  simp only [fE, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hj
  have q1a : q.1 ≠ p.1 := fun e => hap (e ▸ mq.1)
  have q1b : q.1 ≠ p.2 := fun e => hbp (e ▸ mq.1)
  have q2a : q.2 ≠ p.1 := fun e => hap (e ▸ mq.2)
  have q2b : q.2 ≠ p.2 := fun e => hbp (e ▸ mq.2)
  have q1d : q.1 ≠ c := fun e => h1p (e ▸ mq.1)
  have q2d : q.2 ≠ c := fun e => h1p (e ▸ mq.2)
  have := q1a.symm; have := q1b.symm; have := q2a.symm; have := q2b.symm
  have := q1d.symm; have := q2d.symm; have := h1a.symm; have := h1b.symm; have := hab.symm
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
    refine ⟨rfl, rfl, ?_, ?_⟩ <;>
    simp only [tgt, Instr.wires, Finset.mem_insert, Finset.mem_singleton, not_or] <;>
    tauto

theorem fE_rev (c : Wire) (ps : List (Wire × Wire)) (h : Good [c] ps) :
    Eqv (fE c ps.reverse) (fE c ps) := by
  induction ps with
  | nil => exact Eqv.refl _
  | cons p ps ih =>
    have rest := ih (good_tail h)
    have e1 : fE c (p :: ps).reverse = fE c ps.reverse ++ fE c [p] := by simp [fE]
    have e2 : fE c (p :: ps) = fE c [p] ++ fE c ps := by simp [fE]
    rw [e1, e2]
    exact (Eqv.appL rest (gate_ce _ _) (gate_ce _ _)).trans
      (commP _ _ (gate_ce _ _) (gate_ce _ _) (nonint_fE_fE h))

/-! ### Exit-425 orient cancel (`d = true`): generic same-control swap cancellation -/

set_option maxHeartbeats 1000000 in
/-- Two controlled swaps of the same pair under the same control cancel. -/
theorem cswap_cancel (c a b : Wire) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    Eqv (fE c [(a, b)] ++ fR c (a, b)) [] := by
  intro m s
  simp only [fE, fR, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, run, writeBit]
  congr 1
  funext q
  simp only [Function.update_apply, hca, hcb, hab, hca.symm, hcb.symm, hab.symm, if_true, if_false]
  by_cases ea : q = a
  · subst ea; simp [hab]; cases s.basis c <;> cases s.basis q <;> cases s.basis b <;> simp
  by_cases eb : q = b
  · subst eb; simp [ea, hab.symm]; cases s.basis c <;> cases s.basis q <;> cases s.basis a <;> simp
  simp [ea, eb]

set_option maxHeartbeats 1000000 in
theorem cswap_cancel' (c a b : Wire) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) :
    Eqv (fR c (a, b) ++ fE c [(a, b)]) [] := by
  intro m s
  simp only [fE, fR, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, run, writeBit]
  congr 1
  funext q
  simp only [Function.update_apply, hca, hcb, hab, hca.symm, hcb.symm, hab.symm, if_true, if_false]
  by_cases ea : q = a
  · subst ea; simp [hab]; cases s.basis c <;> cases s.basis q <;> cases s.basis b <;> simp
  by_cases eb : q = b
  · subst eb; simp [ea, hab.symm]; cases s.basis c <;> cases s.basis q <;> cases s.basis a <;> simp
  simp [ea, eb]

set_option maxHeartbeats 1000000 in
/-- The parity copy `b ⊕ a → x` commutes with the swap of `a, b` (order `b` first). -/
theorem wswapX (c a b x : Wire) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) (hcx : c ≠ x) (hax : a ≠ x)
    (hbx : b ≠ x) : Eqv ([.CX b x, .CX a x] ++ fR c (a, b)) (fR c (a, b) ++ [.CX b x, .CX a x]) := by
  intro m s
  simp only [fR, List.cons_append, List.nil_append, run, writeBit]
  congr 1
  funext q
  simp only [Function.update_apply, hca, hcb, hab, hcx, hax, hbx, hca.symm, hcb.symm, hab.symm,
    hcx.symm, hax.symm, hbx.symm, if_true, if_false]
  by_cases ex : q = x
  · subst ex; simp [hax.symm, hbx.symm]; cases s.basis c <;> cases s.basis a <;> cases s.basis b <;> simp
  by_cases ea : q = a
  · subst ea; simp [ex, hab]
  by_cases eb : q = b
  · subst eb; simp [ex, ea]
  simp [ex, ea, eb]

theorem cancel_rev (c : Wire) (ps : List (Wire × Wire)) (h : Good [c] ps) :
    Eqv (fE c ps.reverse ++ ps.flatMap (fR c)) [] := by
  induction ps with
  | nil => exact Eqv.refl _
  | cons p ps ih =>
    obtain ⟨hca, hcb, hab, _, _, _⟩ := good1 h
    have rest := ih (good_tail h)
    have cs := cswap_cancel c p.1 p.2 hca hcb hab
    have hp : (p.1, p.2) = p := rfl
    rw [hp] at cs
    have e1 : fE c (p :: ps).reverse ++ (p :: ps).flatMap (fR c) =
        fE c ps.reverse ++ ((fE c [p] ++ fR c p) ++ ps.flatMap (fR c)) := by simp [fE]
    rw [e1]
    have s1 : Eqv (fE c ps.reverse ++ ((fE c [p] ++ fR c p) ++ ps.flatMap (fR c)))
        (fE c ps.reverse ++ ([] ++ ps.flatMap (fR c))) :=
      Eqv.appR (Eqv.appL cs (gate_app.mpr ⟨gate_ce _ _, gate_cs _ _⟩) (by intro k hk; simp at hk))
    simpa using s1.trans rest

theorem cancel_fwd (c : Wire) (ps : List (Wire × Wire)) (h : Good [c] ps) :
    Eqv (ps.flatMap (fR c) ++ fE c ps.reverse) [] := by
  induction ps with
  | nil => exact Eqv.refl _
  | cons p ps ih =>
    obtain ⟨hca, hcb, hab, _, _, _⟩ := good1 h
    have rest := ih (good_tail h)
    have cs := cswap_cancel' c p.1 p.2 hca hcb hab
    have hp : (p.1, p.2) = p := rfl
    rw [hp] at cs
    have e1 : (p :: ps).flatMap (fR c) ++ fE c (p :: ps).reverse =
        fR c p ++ ((ps.flatMap (fR c) ++ fE c ps.reverse) ++ fE c [p]) := by simp [fE]
    rw [e1]
    have s1 : Eqv (fR c p ++ ((ps.flatMap (fR c) ++ fE c ps.reverse) ++ fE c [p]))
        (fR c p ++ ([] ++ fE c [p])) :=
      Eqv.appR (Eqv.appL rest (gate_app.mpr ⟨gate_csl _ _, gate_ce _ _⟩) (by intro k hk; simp at hk))
    simpa using s1.trans cs


/-! ### The window exit portal and the stock tick at 420 -/

def nonIntB (i j : Instr) : Bool :=
  isGate i && isGate j && !((MixedFredCut425.iwl j).contains (tgt i)) && !((MixedFredCut425.iwl i).contains (tgt j))

theorem mem_iwl_gate (i : Instr) (hi : isGate i = true) (q : Wire) : q ∈ i.wires ↔ q ∈ MixedFredCut425.iwl i := by
  cases i <;> simp_all [isGate, Instr.wires, MixedFredCut425.iwl]

theorem nonIntB_sound (i j : Instr) (h : nonIntB i j = true) : NonInt i j := by
  simp only [nonIntB, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨gi, gj⟩, h1⟩, h2⟩ := h
  refine ⟨gi, gj, ?_, ?_⟩
  · rw [mem_iwl_gate j gj]; intro hm; simp at h1; exact h1 hm
  · rw [mem_iwl_gate i gi]; intro hm; simp at h2; exact h2 hm

def allNI (p q : Program) : Bool := p.all fun i => q.all fun j => nonIntB i j

theorem allNI_sound (p q : Program) (h : allNI p q = true) : ∀ i ∈ p, ∀ j ∈ q, NonInt i j := by
  intro i hi j hj
  exact nonIntB_sound i j (List.all_eq_true.mp (List.all_eq_true.mp h i hi) j hj)



/-! ### Exit-425 portal + tick merge (for `d = false`, saving 36+8=44 T fwd, 37+8=45 T rev) -/

def sharedF : List (Wire × Wire) := (List.range 36).map fun k => (492 + k, 837 + k)
def otherF : List (Wire × Wire) := (List.range 50).map fun k => (442 + k, 787 + k)
def topP : Wire × Wire := (528, 873)
def Wx : Program := [.CX 873 1615, .CX 528 1615]
def Wr : Program := [.CX 528 1615, .CX 873 1615]

def tlF : Program := fE 440 (topP :: sharedF.reverse) ++ Wx
def rtF : Program := passT 441 (otherF ++ sharedF)
def nmF : Program :=
  otherF.flatMap (fR 441) ++ (fE 440 [topP] ++ (([.CX 440 441] ++ fE 441 sharedF ++ [.CX 440 441]) ++ Wx))

def rtR : Program := passT 441 (otherF ++ sharedF ++ [topP])
def tlR : Program := Wr ++ fE 440 (sharedF ++ [topP])
def nmR : Program :=
  otherF.flatMap (fR 441) ++ (Wr ++ ([.CX 440 441] ++ fE 441 (sharedF ++ [topP]) ++ [.CX 440 441]))

theorem pf1 : (MixedFredCut425.portalInvC 425).drop ((MixedFredCut425.portalInvC 425).length - 113) = tlF := by
  decide +kernel
theorem pf2 : EndTick425.physP.take (3 * 86) = rtF := by decide +kernel
theorem pr1 : EndTick425.physQ.drop (EndTick425.physQ.length - 3 * 87) = rtR := by
  decide +kernel
theorem pr2 : (MixedFredCut425.portalC 425).take 113 = tlR := by decide +kernel

theorem goods : Good [441] (otherF ++ sharedF) ∧ Good [440] sharedF ∧ Good [440, 441] sharedF ∧
    Good [441] (otherF ++ sharedF ++ [topP]) ∧ Good [440, 441] (sharedF ++ [topP]) := by
  unfold Good; decide +kernel

theorem mid_fwd : Eqv (tlF ++ rtF) nmF := by
  obtain ⟨g1, g2, g3, _, _⟩ := goods
  have hs := passT_seq 441 _ g1
  rw [List.flatMap_append] at hs
  set O := otherF.flatMap (fR 441)
  set S := sharedF.flatMap (fR 441)
  have gO : GateOnly O := gate_csl _ _
  have gS : GateOnly S := gate_csl _ _
  have gW : GateOnly Wx := by intro k hk; simp [Wx] at hk; rcases hk with rfl | rfl <;> rfl
  have gT : GateOnly tlF := gate_app.mpr ⟨gate_ce _ _, gW⟩
  have cTO : Eqv (tlF ++ O) (O ++ tlF) := commP _ _ gT gO (allNI_sound _ _ (by decide +kernel))
  have cWS : Eqv (Wx ++ S) (S ++ Wx) := commP _ _ gW gS (allNI_sound _ _ (by decide +kernel))
  have rv := fE_rev 440 sharedF g2
  have mg := merge_fwd 440 441 sharedF g3
  refine (Eqv.appR (P := tlF) hs).trans ?_
  have e1 : tlF ++ (O ++ S) = (tlF ++ O) ++ S := by simp
  rw [e1]
  refine (Eqv.appL cTO (gate_app.mpr ⟨gT, gO⟩) (gate_app.mpr ⟨gO, gT⟩)).trans ?_
  have e2 : (O ++ tlF) ++ S = O ++ (fE 440 [topP] ++ (fE 440 sharedF.reverse ++ (Wx ++ S))) := by
    simp [tlF, fE]
  rw [e2]
  refine (Eqv.appR (Eqv.appR (Eqv.appR cWS))).trans ?_
  have e3 : O ++ (fE 440 [topP] ++ (fE 440 sharedF.reverse ++ (S ++ Wx))) =
      O ++ (fE 440 [topP] ++ ((fE 440 sharedF.reverse ++ S) ++ Wx)) := by simp
  rw [e3]
  refine (Eqv.appR (Eqv.appR (Eqv.appL (Eqv.appL rv (gate_ce _ _) (gate_ce _ _))
    (gate_app.mpr ⟨gate_ce _ _, gS⟩) (gate_app.mpr ⟨gate_ce _ _, gS⟩)))).trans ?_
  have gC : GateOnly [Instr.CX 440 441] := by intro k hk; simp at hk; subst hk; rfl
  exact Eqv.appR (Eqv.appR (Eqv.appL mg (gate_app.mpr ⟨gate_ce _ _, gS⟩)
    (gate_app.mpr ⟨gate_app.mpr ⟨gC, gate_ce _ _⟩, gC⟩)))

theorem mid_rev : Eqv (rtR ++ tlR) nmR := by
  obtain ⟨_, _, _, g4, g5⟩ := goods
  have hs := passT_seq 441 _ g4
  rw [List.flatMap_append, List.flatMap_append] at hs
  set O := otherF.flatMap (fR 441)
  set S := sharedF.flatMap (fR 441)
  have gO : GateOnly O := gate_csl _ _
  have gS : GateOnly S := gate_csl _ _
  have gW : GateOnly Wr := by intro k hk; simp [Wr] at hk; rcases hk with rfl | rfl <;> rfl
  have gtop : GateOnly ([topP].flatMap (fR 441)) := gate_csl _ _
  have cSW : Eqv (S ++ Wr) (Wr ++ S) := commP _ _ gS gW (allNI_sound _ _ (by decide +kernel))
  have wt : Eqv ([topP].flatMap (fR 441) ++ Wr) (Wr ++ [topP].flatMap (fR 441)) := by
    have := wswap 441 528 873 1615 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    simpa [topP, Wr, List.flatMap] using this
  have mg := merge_rev 440 441 (sharedF ++ [topP]) g5
  rw [List.flatMap_append] at mg
  refine (Eqv.appL hs (gate_passT _ _) (gate_app.mpr ⟨gate_app.mpr ⟨gO, gS⟩, gtop⟩)).trans ?_
  have e1 : (O ++ S ++ [topP].flatMap (fR 441)) ++ tlR =
      O ++ (S ++ (([topP].flatMap (fR 441) ++ Wr) ++ fE 440 (sharedF ++ [topP]))) := by simp [tlR]
  rw [e1]
  refine (Eqv.appR (Eqv.appR (Eqv.appL wt (gate_app.mpr ⟨gtop, gW⟩) (gate_app.mpr ⟨gW, gtop⟩)))).trans ?_
  have e2 : O ++ (S ++ ((Wr ++ [topP].flatMap (fR 441)) ++ fE 440 (sharedF ++ [topP]))) =
      O ++ ((S ++ Wr) ++ ([topP].flatMap (fR 441) ++ fE 440 (sharedF ++ [topP]))) := by simp
  rw [e2]
  refine (Eqv.appR (Eqv.appL cSW (gate_app.mpr ⟨gS, gW⟩) (gate_app.mpr ⟨gW, gS⟩))).trans ?_
  have e3 : O ++ ((Wr ++ S) ++ ([topP].flatMap (fR 441) ++ fE 440 (sharedF ++ [topP]))) =
      O ++ (Wr ++ ((S ++ [topP].flatMap (fR 441)) ++ fE 440 (sharedF ++ [topP]))) := by simp
  rw [e3]
  exact Eqv.appR (Eqv.appR mg)

def portalInvM : Program :=
  (MixedFredCut425.portalInvC 425).take ((MixedFredCut425.portalInvC 425).length - 113)
def tickWM : Program := nmF ++ EndTick425.physP.drop (3 * 86)
def recvWM : Program :=
  EndTick425.physQ.take (EndTick425.physQ.length - 3 * 87) ++ otherF.flatMap (fR 441)
def portalCM : Program :=
  (Wr ++ ([.CX 440 441] ++ fE 441 (sharedF ++ [topP]) ++ [.CX 440 441])) ++ (MixedFredCut425.portalC 425).drop 113

theorem midF_rel : Rel 36 nmF (tlF ++ rtF) where
  run_eq m s := (mid_fwd m s).symm
  mc_eq := by decide +kernel
  tc_eq := by decide +kernel
  wires_sub := MixedFredCut425.sub_of_check _ _ (by decide +kernel)
  slots_le := by decide +kernel
  phys _ := physicalGateCheck_correct _ (by decide +kernel)

theorem midR_rel : Rel 37 nmR (rtR ++ tlR) where
  run_eq m s := (mid_rev m s).symm
  mc_eq := by decide +kernel
  tc_eq := by decide +kernel
  wires_sub := MixedFredCut425.sub_of_check _ _ (by decide +kernel)
  slots_le := by decide +kernel
  phys _ := physicalGateCheck_correct _ (by decide +kernel)

theorem portalF_rel :
    Rel 36 (portalInvM ++ tickWM) (MixedFredCut425.portalInvC 425 ++ EndTick425.physP) := by
  have dP : MixedFredCut425.portalInvC 425 = portalInvM ++ tlF := by
    rw [← pf1]; exact (List.take_append_drop _ _).symm
  have dR : EndTick425.physP = rtF ++ EndTick425.physP.drop (3 * 86) := by
    rw [← pf2]; exact (List.take_append_drop _ _).symm
  have h := Rel.app (Rel.refl portalInvM) (Rel.app midF_rel (Rel.refl (EndTick425.physP.drop (3 * 86))))
  have h1 : portalInvM ++ (nmF ++ EndTick425.physP.drop (3 * 86)) = portalInvM ++ tickWM := by simp [tickWM]
  have h2 : portalInvM ++ ((tlF ++ rtF) ++ EndTick425.physP.drop (3 * 86)) =
      MixedFredCut425.portalInvC 425 ++ EndTick425.physP := by
    conv_rhs => rw [dP, dR]
    simp [List.append_assoc]
  rw [h1, h2] at h; simpa using h

theorem portalR_rel :
    Rel 37 (recvWM ++ portalCM) (EndTick425.physQ ++ MixedFredCut425.portalC 425) := by
  have dR : EndTick425.physQ = EndTick425.physQ.take (EndTick425.physQ.length - 3 * 87) ++ rtR := by
    rw [← pr1]; exact (List.take_append_drop _ _).symm
  have dP : MixedFredCut425.portalC 425 = tlR ++ (MixedFredCut425.portalC 425).drop 113 := by
    rw [← pr2]; exact (List.take_append_drop _ _).symm
  have h := Rel.app (Rel.refl (EndTick425.physQ.take (EndTick425.physQ.length - 3 * 87)))
    (Rel.app midR_rel (Rel.refl ((MixedFredCut425.portalC 425).drop 113)))
  have h1 : EndTick425.physQ.take (EndTick425.physQ.length - 3 * 87) ++
      (nmR ++ (MixedFredCut425.portalC 425).drop 113) = recvWM ++ portalCM := by
    simp [recvWM, portalCM, nmR, List.append_assoc]
  have h2 : EndTick425.physQ.take (EndTick425.physQ.length - 3 * 87) ++
      ((rtR ++ tlR) ++ (MixedFredCut425.portalC 425).drop 113) =
      EndTick425.physQ ++ MixedFredCut425.portalC 425 := by
    conv_rhs => rw [dR, dP]
    simp [List.append_assoc]
  rw [h1, h2] at h; simpa using h

/-! Layer-1 merged walk lists (`forwardLCM` / `reverseLCM`) -/

def block15FM (d : Bool) (i j : Fin 26) : List Program :=
  [e15 j, r15 j, MixedWindow.packW d (start j) (start j - 10),
   Shadow7.archiveLoadP i d, Shadow7.routed j 1 14, MixedFredCut425.leave15C j]

def block20FM (d : Bool) (j : Fin 10) : List Program :=
  let s := start20 j
  if h : j.val = 0 then
    [e20 j, r20 j, MixedWindow.packW d 165 155, archiveLoad150To20 d, routed20 j 1 19, MixedFredCut425.leave20C j]
  else
    [e20 j, r20 j, MixedWindow.packW d s (s - 15), MixedWindow.packW d s (s - 10),
     archiveLoadP20 ⟨j.val - 1, by omega⟩ d, routed20 j 1 19, MixedFredCut425.leave20C j]

def block15EFM (d : Bool) (i : Fin 4) (j : Fin 5) : List Program :=
  [e15E j, r15E j, MixedWindow.packW d (start15E j) (start15E j - 10),
   archiveLoadP15E i d, routed15E j 1 14, MixedFredCut425.leave15EC j]

def exitTailFM (d : Bool) : List Program :=
  if d then
    [ParkEndpoint425.parkP425, MixedFredCut425.portalInvC 425, EndOrient425.physP,
     MixedWindow.packW true 425 415, Shadow7.exitLoadP 425 true]
  else
    [ParkEndpoint425.parkP425, portalInvM, tickWM,
     MixedWindow.packW false 425 415, Shadow7.exitLoadP 425 false]

def forwardLCM (d : Bool) : List Program :=
  [MixedFredCut425.portalC 45, e15 MixedWindow.j0, r15 MixedWindow.j0, MixedWindow.packW d 45 45,
   Shadow7.routed MixedWindow.j0 1 14, MixedFredCut425.leave15C MixedWindow.j0] ++
  (MixedWindow.prefixPairs.flatMap fun p => block15FM d p.1 p.2) ++
  [e15 MixedWindow.j7, r15 MixedWindow.j7, MixedWindow.packW d 150 140,
   Shadow7.archiveLoadP MixedWindow.j6 d, Shadow7.routed MixedWindow.j7 1 14, MixedFredCut425.leave150C] ++
  ((List.finRange 10).flatMap (block20FM d)) ++
  [e15E e0, r15E e0, MixedWindow.packW d 365 350, MixedWindow.packW d 365 355,
   archiveLoadP20 k9 d, routed15E e0 1 14, MixedFredCut425.leave15EC e0] ++
  (suffix15EPairs.flatMap fun p => block15EFM d p.1 p.2) ++
  exitTailFM d

theorem block15F_rel (d : Bool) (i j : Fin 26) (h : j.val ≤ 7) :
    LRel 2 (block15FM d i j) (MixedFredCut425.block15FC d i j) :=
  (LRel.pair _ _ _ _ (pairF15 j h) (LRel.refl _)).cast rfl

theorem block20F_rel (d : Bool) (j : Fin 10) : LRel 2 (block20FM d j) (MixedFredCut425.block20FC d j) := by
  by_cases h : j.val = 0
  · simp only [block20FM, MixedFredCut425.block20FC, h, ↓reduceDIte]
    exact (LRel.pair _ _ _ _ (pairF20 j) (LRel.refl _)).cast rfl
  · simp only [block20FM, MixedFredCut425.block20FC, h, ↓reduceDIte]
    exact (LRel.pair _ _ _ _ (pairF20 j) (LRel.refl _)).cast rfl

theorem block15EF_rel (d : Bool) (i : Fin 4) (j : Fin 5) :
    LRel 2 (block15EFM d i j) (MixedFredCut425.block15EFC d i j) :=
  (LRel.pair _ _ _ _ (pairF15E j) (LRel.refl _)).cast rfl

theorem forward_rel (d : Bool) : LRel (if d then 44 else 80) (forwardLCM d) (MixedFredCut425.forwardL425C d) := by
  unfold forwardLCM MixedFredCut425.forwardL425C exitTailFM
  have h0 := LRel.keep (MixedFredCut425.portalC 45)
    (LRel.pair _ _ _ _ (pairF15 MixedWindow.j0 (by decide)) (LRel.refl [MixedWindow.packW d 45 45,
      Shadow7.routed MixedWindow.j0 1 14, MixedFredCut425.leave15C MixedWindow.j0]))
  have h1 := LRel.flatMap MixedWindow.prefixPairs (fun p => block15FM d p.1 p.2)
    (fun p => MixedFredCut425.block15FC d p.1 p.2) 2 (fun x hx => block15F_rel d x.1 x.2 (by
      simp only [MixedWindow.prefixPairs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have h7 := LRel.pair _ _ _ _ (pairF15 MixedWindow.j7 (by decide)) (LRel.refl [MixedWindow.packW d 150 140,
      Shadow7.archiveLoadP MixedWindow.j6 d, Shadow7.routed MixedWindow.j7 1 14, MixedFredCut425.leave150C])
  have h2 := LRel.flatMap (List.finRange 10) (block20FM d) (MixedFredCut425.block20FC d) 2
    (fun x _ => block20F_rel d x)
  have he0 := LRel.pair _ _ _ _ (pairF15E e0) (LRel.refl [MixedWindow.packW d 365 350,
      MixedWindow.packW d 365 355, archiveLoadP20 k9 d, routed15E e0 1 14, MixedFredCut425.leave15EC e0])
  have h3 := LRel.flatMap suffix15EPairs (fun p => block15EFM d p.1 p.2)
    (fun p => MixedFredCut425.block15EFC d p.1 p.2) 2 (fun x _ => block15EF_rel d x.1 x.2)
  cases d
  · have he := LRel.keep ParkEndpoint425.parkP425 (LRel.pair _ _ _ _ portalF_rel
      (LRel.refl [MixedWindow.packW false 425 415, Shadow7.exitLoadP 425 false]))
    exact ((((((h0.app h1).app h7).app h2).app he0).app h3).app he).cast (by
      simp [MixedWindow.prefixPairs, suffix15EPairs])
  · have he := LRel.refl [ParkEndpoint425.parkP425, MixedFredCut425.portalInvC 425, EndOrient425.physP,
      MixedWindow.packW true 425 415, Shadow7.exitLoadP 425 true]
    exact ((((((h0.app h1).app h7).app h2).app he0).app h3).app he).cast (by
      simp [MixedWindow.prefixPairs, suffix15EPairs])

def block15RM (d : Bool) (i j : Fin 26) : List Program :=
  [MixedFredCut425.unleave15C j, TickCut.Hosted.unroutedHigh j 1 14, Shadow7.archiveRestoreP i d,
   MixedWindow.unpackW d (start j) (start j - 10), u15 j, i15 j]

def block20RM (d : Bool) (j : Fin 10) : List Program :=
  let s := start20 j
  if h : j.val = 0 then
    [MixedFredCut425.unleave20C j, TickCut.Wide.unroutedHigh j 1 19, archiveRestore150To20 d,
     MixedWindow.unpackW d 165 155, u20 j, i20 j]
  else
    [MixedFredCut425.unleave20C j, TickCut.Wide.unroutedHigh j 1 19, archiveRestoreP20 ⟨j.val - 1, by omega⟩ d,
     MixedWindow.unpackW d s (s - 10), MixedWindow.unpackW d s (s - 15), u20 j, i20 j]

def block15ERM (d : Bool) (i : Fin 4) (j : Fin 5) : List Program :=
  [MixedFredCut425.unleave15EC j, TickCut15E.unrouted15EHigh j 1 14, archiveRestoreP15E i d,
   MixedWindow.unpackW d (start15E j) (start15E j - 10), u15E j, i15E j]

def exitHeadRM (d : Bool) : List Program :=
  if d then
    [Shadow7.exitRestoreP 425 true, MixedWindow.unpackW true 425 415, EndOrient425.physP,
     MixedFredCut425.portalC 425, ParkEndpoint425.parkInvP425]
  else
    [Shadow7.exitRestoreP 425 false, MixedWindow.unpackW false 425 415, recvWM,
     portalCM, ParkEndpoint425.parkInvP425]

def reverseLCM (d : Bool) : List Program :=
  exitHeadRM d ++
  (suffix15EPairs.reverse.flatMap fun p => block15ERM d p.1 p.2) ++
  [MixedFredCut425.unleave15EC e0, TickCut15E.unrouted15EHigh e0 1 14,
   archiveRestoreP20 k9 d, MixedWindow.unpackW d 365 355, MixedWindow.unpackW d 365 350,
   u15E e0, i15E e0] ++
  ((List.finRange 10).reverse.flatMap (block20RM d)) ++
  [MixedFredCut425.unleave150C, TickCut.Hosted.unroutedHigh MixedWindow.j7 1 14,
   Shadow7.archiveRestoreP MixedWindow.j6 d, MixedWindow.unpackW d 150 140,
   u15 MixedWindow.j7, i15 MixedWindow.j7] ++
  (MixedWindow.prefixPairs.reverse.flatMap fun p => block15RM d p.1 p.2) ++
  [MixedFredCut425.unleave15C MixedWindow.j0, TickCut.Hosted.unroutedHigh MixedWindow.j0 1 14,
   MixedWindow.unpackW d 45 45, u15 MixedWindow.j0, i15 MixedWindow.j0, MixedFredCut425.portalInvC 45]

theorem block15R_rel (d : Bool) (i j : Fin 26) (h : j.val ≤ 7) :
    LRel 2 (block15RM d i j) (MixedFredCut425.block15RC d i j) :=
  LRel.keep _ (LRel.keep _ (LRel.keep _ (LRel.keep _
    ((LRel.pair _ _ _ _ (pairR15 j h) (LRel.refl [])).cast rfl))))

theorem block20R_rel (d : Bool) (j : Fin 10) : LRel 2 (block20RM d j) (MixedFredCut425.block20RC d j) := by
  by_cases h : j.val = 0
  · simp only [block20RM, MixedFredCut425.block20RC, h, ↓reduceDIte]
    exact LRel.keep _ (LRel.keep _ (LRel.keep _ (LRel.keep _
      ((LRel.pair _ _ _ _ (pairR20 j) (LRel.refl [])).cast rfl))))
  · simp only [block20RM, MixedFredCut425.block20RC, h, ↓reduceDIte]
    exact LRel.keep _ (LRel.keep _ (LRel.keep _ (LRel.keep _ (LRel.keep _
      ((LRel.pair _ _ _ _ (pairR20 j) (LRel.refl [])).cast rfl)))))

theorem block15ER_rel (d : Bool) (i : Fin 4) (j : Fin 5) :
    LRel 2 (block15ERM d i j) (MixedFredCut425.block15ERC d i j) :=
  LRel.keep _ (LRel.keep _ (LRel.keep _ (LRel.keep _
    ((LRel.pair _ _ _ _ (pairR15E j) (LRel.refl [])).cast rfl))))

theorem reverse_rel (d : Bool) : LRel (if d then 44 else 81) (reverseLCM d) (MixedFredCut425.reverseL425C d) := by
  unfold reverseLCM MixedFredCut425.reverseL425C exitHeadRM
  have h3 := LRel.flatMap suffix15EPairs.reverse (fun p => block15ERM d p.1 p.2)
    (fun p => MixedFredCut425.block15ERC d p.1 p.2) 2 (fun x _ => block15ER_rel d x.1 x.2)
  have he0 := LRel.keep (MixedFredCut425.unleave15EC e0)
    (LRel.keep (TickCut15E.unrouted15EHigh e0 1 14)
    (LRel.keep (archiveRestoreP20 k9 d) (LRel.keep (MixedWindow.unpackW d 365 355)
    (LRel.keep (MixedWindow.unpackW d 365 350)
    ((LRel.pair _ _ _ _ (pairR15E e0) (LRel.refl [])).cast rfl)))))
  have h2 := LRel.flatMap (List.finRange 10).reverse (block20RM d) (MixedFredCut425.block20RC d) 2
    (fun x _ => block20R_rel d x)
  have h7 := LRel.keep MixedFredCut425.unleave150C (LRel.keep (TickCut.Hosted.unroutedHigh MixedWindow.j7 1 14)
    (LRel.keep (Shadow7.archiveRestoreP MixedWindow.j6 d) (LRel.keep (MixedWindow.unpackW d 150 140)
    ((LRel.pair _ _ _ _ (pairR15 MixedWindow.j7 (by decide)) (LRel.refl [])).cast rfl))))
  have h1 := LRel.flatMap MixedWindow.prefixPairs.reverse (fun p => block15RM d p.1 p.2)
    (fun p => MixedFredCut425.block15RC d p.1 p.2) 2 (fun x hx => block15R_rel d x.1 x.2 (by
      simp only [MixedWindow.prefixPairs, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have h0 := LRel.keep (MixedFredCut425.unleave15C MixedWindow.j0)
    (LRel.keep (TickCut.Hosted.unroutedHigh MixedWindow.j0 1 14)
    (LRel.keep (MixedWindow.unpackW d 45 45)
    ((LRel.pair _ _ _ _ (pairR15 MixedWindow.j0 (by decide)) (LRel.refl [MixedFredCut425.portalInvC 45])).cast rfl)))
  cases d
  · have he := LRel.keep (Shadow7.exitRestoreP 425 false) (LRel.keep (MixedWindow.unpackW false 425 415)
      (LRel.pair _ _ _ _ portalR_rel (LRel.refl [ParkEndpoint425.parkInvP425])))
    exact ((((((he.app h3).app he0).app h2).app h7).app h1).app h0).cast (by
      simp [MixedWindow.prefixPairs, suffix15EPairs])
  · have he := LRel.refl [Shadow7.exitRestoreP 425 true, MixedWindow.unpackW true 425 415, EndOrient425.physP,
      MixedFredCut425.portalC 425, ParkEndpoint425.parkInvP425]
    exact ((((((he.app h3).app he0).app h2).app h7).app h1).app h0).cast (by
      simp [MixedWindow.prefixPairs, suffix15EPairs])


theorem eqv_comm_disj (p q : Program) (hp : measurementCount p = 0)
    (hd : Disjoint (wires p) (wires q)) : Eqv (p ++ q) (q ++ p) := by
  intro m s
  have hp0 : ∀ (t : List Bool) (u : State), run p t u = run p [] u := by
    intro t u
    rw [← run_take p t u, hp, List.take_zero]
  rw [run_append, run_append, hp, List.take_zero, List.drop_zero, hp0 (m.drop _),
    ← run_take q m (run p [] s)]
  exact run_disjoint_commute q p hd.symm _ [] s

theorem Eqv.appLm {P P' Q : Program} (hP : Eqv P P') (hm : measurementCount P = measurementCount P') :
    Eqv (P ++ Q) (P' ++ Q) := by
  intro m s
  rw [run_append, run_append, hm, hP]

theorem Rel.trans {a b : Nat} {P Q R : Program} (h1 : Rel a P Q) (h2 : Rel b Q R) : Rel (a + b) P R where
  run_eq m s := (h1.run_eq m s).trans (h2.run_eq m s)
  mc_eq := h1.mc_eq.trans h2.mc_eq
  tc_eq := by have := h1.tc_eq; have := h2.tc_eq; omega
  wires_sub := h1.wires_sub.trans h2.wires_sub
  slots_le := h1.slots_le.trans h2.slots_le
  phys h := h1.phys (h2.phys h)


theorem disj_mask (E M : Program)
    (h : (MixedFredCut425.wl E).all (fun q => !(StairLoan.maskOf (MixedFredCut425.wl M)).testBit q) = true) :
    Disjoint (wires E) (wires M) := by
  refine Finset.disjoint_left.mpr (MixedFredCut425.avoid_of_check E M ?_)
  rw [List.all_eq_true] at h ⊢
  intro q hq
  have h1 := h q hq
  rw [StairLoan.testBit_maskOf] at h1
  simpa using h1

theorem sub_mask (D E : Program)
    (h : (MixedFredCut425.wl D).all (fun q => (StairLoan.maskOf (MixedFredCut425.wl E)).testBit q) = true) :
    wires D ⊆ wires E := by
  refine MixedFredCut425.sub_of_check D E ?_
  rw [List.all_eq_true] at h ⊢
  intro q hq
  have h1 := h q hq
  rw [StairLoan.testBit_maskOf] at h1
  simpa using h1



/-! ### Exit-425 lower-8 merge (`leave15EC e3` + `tickWM` / `recvWM` + `unleave15EC e3`, `d = false` only, 8 T) -/

def ps8 : List (Wire × Wire) := (List.range 8).map fun k => (484 + k, 829 + k)
def other42 : List (Wire × Wire) := (List.range 42).map fun k => (442 + k, 787 + k)

def leaveA_len : Nat := (MixedFredCut425.leave15EC e3).length - MixedFredCut425.K15E e3 - 24
def leaveA : Program := (MixedFredCut425.leave15EC e3).take leaveA_len
def leaveB : Program := (MixedFredCut425.leave15EC e3).drop (leaveA_len + 24)
def leaveX : Program := leaveA ++ leaveB

def nmX : Program :=
  other42.flatMap (fR 441) ++
    ([.CX 440 441] ++ fE 441 ps8 ++ [.CX 440 441]) ++
    (fE 440 [topP] ++ (([.CX 440 441] ++ fE 441 sharedF ++ [.CX 440 441]) ++ Wx))
def tickWX : Program := nmX ++ EndTick425.physP.drop (3 * 86)

theorem leave_split_of (h : ((MixedFredCut425.leave15EC e3).drop leaveA_len).take 24 = fE 440 ps8) :
    MixedFredCut425.leave15EC e3 = leaveA ++ (fE 440 ps8 ++ leaveB) := by
  have h3 : ((MixedFredCut425.leave15EC e3).drop leaveA_len).drop 24 = leaveB := by
    simp only [leaveB, List.drop_drop, Nat.add_comm]
  have e : (MixedFredCut425.leave15EC e3).drop leaveA_len = fE 440 ps8 ++ leaveB := by
    rw [← List.take_append_drop 24 ((MixedFredCut425.leave15EC e3).drop leaveA_len), h, h3]
  conv_lhs => rw [← List.take_append_drop leaveA_len (MixedFredCut425.leave15EC e3)]
  rw [e]; rfl

theorem other_split : otherF = other42 ++ ps8 := by decide

def midY : Program := leaveB ++ (ParkEndpoint425.parkP425 ++ (portalInvM ++ other42.flatMap (fR 441)))

theorem leave_facts : ((MixedFredCut425.leave15EC e3).drop leaveA_len).take 24 = fE 440 ps8 ∧
    (MixedFredCut425.wl (fE 440 ps8)).all (fun q => !(StairLoan.maskOf (MixedFredCut425.wl midY)).testBit q) = true := by
  decide +kernel

theorem leave_split : MixedFredCut425.leave15EC e3 = leaveA ++ (fE 440 ps8 ++ leaveB) :=
  leave_split_of leave_facts.1

theorem midY_disj : Disjoint (wires (fE 440 ps8)) (wires midY) := disj_mask _ _ leave_facts.2
theorem mc_L8 : measurementCount (fE 440 ps8) = 0 := by decide
theorem tc_L8 : toffoliCount (fE 440 ps8) = 8 := by decide
theorem good8 : Good [440, 441] ps8 := by unfold Good; decide

def tailX : Program :=
  fE 440 [topP] ++ (([.CX 440 441] ++ fE 441 sharedF ++ [.CX 440 441]) ++ Wx)

theorem nmF_split : nmF = other42.flatMap (fR 441) ++ (ps8.flatMap (fR 441) ++ tailX) := by
  simp only [nmF, other_split, List.flatMap_append, List.append_assoc, tailX]

theorem nmX_eq : nmX = other42.flatMap (fR 441) ++ (([.CX 440 441] ++ fE 441 ps8 ++ [.CX 440 441]) ++ tailX) := by
  simp only [nmX, tailX, List.append_assoc]

theorem exit_eqv (R : Program) :
    Eqv (leaveX ++ (ParkEndpoint425.parkP425 ++ (portalInvM ++ (nmX ++ R))))
      (MixedFredCut425.leave15EC e3 ++ (ParkEndpoint425.parkP425 ++ (portalInvM ++ (nmF ++ R)))) := by
  rw [leave_split, nmF_split, nmX_eq]
  have gL : GateOnly (fE 440 ps8) := gate_ce _ _
  have gO : GateOnly (ps8.flatMap (fR 441)) := gate_csl _ _
  have gC : GateOnly [Instr.CX 440 441] := by intro k hk; simp at hk; subst hk; rfl
  have gM : GateOnly ([.CX 440 441] ++ fE 441 ps8 ++ [.CX 440 441]) :=
    gate_app.mpr ⟨gate_app.mpr ⟨gC, gate_ce _ _⟩, gC⟩
  have hcomm := eqv_comm_disj (fE 440 ps8) midY mc_L8 midY_disj
  have hmerge := merge_fwd 440 441 ps8 good8
  have h1 : (leaveA ++ (fE 440 ps8 ++ leaveB)) ++
      (ParkEndpoint425.parkP425 ++ (portalInvM ++ ((other42.flatMap (fR 441) ++ (ps8.flatMap (fR 441) ++ tailX)) ++ R))) =
      leaveA ++ (((fE 440 ps8 ++ midY) ++ (ps8.flatMap (fR 441) ++ (tailX ++ R)))) := by
    simp [midY, List.append_assoc]
  have h2 : (leaveA ++ leaveB) ++
      (ParkEndpoint425.parkP425 ++ (portalInvM ++ ((other42.flatMap (fR 441) ++ (([.CX 440 441] ++ fE 441 ps8 ++ [.CX 440 441]) ++ tailX)) ++ R))) =
      leaveA ++ (midY ++ (([.CX 440 441] ++ fE 441 ps8 ++ [.CX 440 441]) ++ (tailX ++ R))) := by
    simp [midY, List.append_assoc]
  unfold leaveX; rw [h1, h2]
  have hm : measurementCount (fE 440 ps8 ++ midY) = measurementCount (midY ++ fE 440 ps8) := by
    simp [measurementCount_append, Nat.add_comm]
  have step1 := Eqv.appLm (Q := ps8.flatMap (fR 441) ++ (tailX ++ R)) hcomm hm
  have step2 : Eqv ((midY ++ fE 440 ps8) ++ (ps8.flatMap (fR 441) ++ (tailX ++ R)))
      (midY ++ (([.CX 440 441] ++ fE 441 ps8 ++ [.CX 440 441]) ++ (tailX ++ R))) := by
    have e3 : (midY ++ fE 440 ps8) ++ (ps8.flatMap (fR 441) ++ (tailX ++ R)) =
        midY ++ ((fE 440 ps8 ++ ps8.flatMap (fR 441)) ++ (tailX ++ R)) := by simp [List.append_assoc]
    rw [e3]
    exact Eqv.appR (Eqv.appL hmerge (gate_app.mpr ⟨gL, gO⟩) gM)
  exact (Eqv.appR (step1.trans step2)).symm

theorem nm_facts : toffoliCount nmX = toffoliCount nmF ∧ measurementCount nmX = 0 ∧
    measurementCount nmF = 0 ∧ gateSlots nmX ≤ gateSlots nmF + gateSlots (fE 440 ps8) ∧
    (MixedFredCut425.wl nmX).all (fun q => (StairLoan.maskOf (MixedFredCut425.wl nmF)).testBit q) = true ∧
    nmX.all physicalGateCheck = true := by
  decide +kernel

theorem exit_rel (R : Program) :
    Rel 8 (leaveX ++ (ParkEndpoint425.parkP425 ++ (portalInvM ++ (nmX ++ R))))
      (MixedFredCut425.leave15EC e3 ++ (ParkEndpoint425.parkP425 ++ (portalInvM ++ (nmF ++ R)))) where
  run_eq := exit_eqv R
  mc_eq := by
    have hl : measurementCount (MixedFredCut425.leave15EC e3) = measurementCount leaveX := by
      rw [leave_split]; simp [leaveX, measurementCount_append, mc_L8]
    simp only [measurementCount_append, hl, nm_facts.2.1, nm_facts.2.2.1]
  tc_eq := by
    have hl : toffoliCount (MixedFredCut425.leave15EC e3) = toffoliCount leaveX + 8 := by
      rw [leave_split]; simp [leaveX, toffoliCount_append, tc_L8]; omega
    simp only [toffoliCount_append, hl, nm_facts.1]; omega
  wires_sub := by
    have hlw : wires leaveX ⊆ wires (MixedFredCut425.leave15EC e3) := by
      rw [leave_split]; intro q hq; simp [leaveX, wires_append] at hq ⊢; tauto
    have hnw : wires nmX ⊆ wires nmF := sub_mask _ _ nm_facts.2.2.2.2.1
    intro q hq; simp only [wires_append, Finset.mem_union] at hq ⊢
    rcases hq with h | h | h | h | h
    · exact Or.inl (hlw h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (hnw h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  slots_le := by
    have hlg : gateSlots leaveX + gateSlots (fE 440 ps8) = gateSlots (MixedFredCut425.leave15EC e3) := by
      rw [leave_split]; simp [leaveX, gateSlots_append]; omega
    have hng := nm_facts.2.2.2.1
    simp only [gateSlots_append]; omega
  phys h := by
    have hlp : GatePhysical (MixedFredCut425.leave15EC e3) → GatePhysical leaveX := by
      rw [leave_split]; intro hp; simp only [gatePhysical_append, leaveX] at hp ⊢; exact ⟨hp.1, hp.2.2⟩
    have hnp : GatePhysical nmX := physicalGateCheck_correct _ nm_facts.2.2.2.2.2
    simp only [gatePhysical_append] at h ⊢
    exact ⟨hlp h.1, h.2.1, h.2.2.1, hnp, h.2.2.2.2⟩


/-! ### Exit-425 orient cancel (`d = true`, 45 T + 45 T per walk)

For `d = true` the exit runs `portalInvC 425`, whose tail swaps the pairs `topP :: sharedF.reverse`
under control 440, and then `EndOrient425.physP = flipSwap 440 regA regB`, which swaps the pairs
`(441 + i, 786 + i)` (`i = 1..87`) under the same control 440. Pairs `51..87` are the portal tail pairs
and pairs `43..50` are the `ps8` pairs of `leave15EC e3`; each meets its twin with only commuting or
wire-disjoint code in between, so the two swaps cancel outright. The orient keeps its low bit and pairs
`1..42` (`orientO`). The reverse walk is the mirror image (`Wr`, `portalC 425`, `unleave15EC e3`). -/

/-- Mask form of `allNI`: all gates, and neither side's targets touch the other side's wires. -/
def niMask (p q : Program) : Bool :=
  p.all isGate && q.all isGate &&
  (p.map tgt).all (fun w => !(StairLoan.maskOf (MixedFredCut425.wl q)).testBit w) &&
  (q.map tgt).all (fun w => !(StairLoan.maskOf (MixedFredCut425.wl p)).testBit w)

theorem iwl_sub_wl {j : Instr} {q : Program} (h : j ∈ q) :
    ∀ w ∈ MixedFredCut425.iwl j, w ∈ MixedFredCut425.wl q := by
  induction q with
  | nil => simp at h
  | cons k q ih =>
    intro w hw
    simp only [MixedFredCut425.wl, List.mem_append]
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inl hw
    · exact Or.inr (ih h w hw)

theorem niMask_sound (p q : Program) (h : niMask p q = true) : ∀ i ∈ p, ∀ j ∈ q, NonInt i j := by
  simp only [niMask, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨gp, gq⟩, h1⟩, h2⟩ := h
  intro i hi j hj
  have gi := gp i hi
  have gj := gq j hj
  refine ⟨gi, gj, ?_, ?_⟩
  · intro hm
    have a := h1 (tgt i) (List.mem_map.mpr ⟨i, hi, rfl⟩)
    rw [StairLoan.testBit_maskOf] at a
    have b : tgt i ∈ MixedFredCut425.wl q := iwl_sub_wl hj _ ((mem_iwl_gate j gj _).mp hm)
    simp [b] at a
  · intro hm
    have a := h2 (tgt j) (List.mem_map.mpr ⟨j, hj, rfl⟩)
    rw [StairLoan.testBit_maskOf] at a
    have b : tgt j ∈ MixedFredCut425.wl p := iwl_sub_wl hi _ ((mem_iwl_gate i gi _).mp hm)
    simp [b] at a

def orientO : Program :=
  FlipSwap.flipSwap 440 ((List.range 43).map (441 + ·)) ((List.range 43).map (786 + ·))
def restO : List (Wire × Wire) := ps8 ++ (sharedF ++ [topP])
def oH : Program := orientO.take 43
def oM1 : Program := (orientO.drop 43).take 43
def oM2 : Program := orientO.drop 86
def ox : Program := restO.map fun p => Instr.CX p.2 p.1
def oy : Program := restO.map fun p => Instr.CCX 440 p.1 p.2
def F8 : Program := ps8.flatMap (fR 440)
def FS : Program := sharedF.flatMap (fR 440)
def FT : Program := fR 440 topP
def FG : Program := F8 ++ (FS ++ FT)

theorem orient_flip : EndOrient425.physP =
    FlipSwap.flipSwap 440 ((List.range 88).map (441 + ·)) ((List.range 88).map (786 + ·)) := by
  rw [EndOrient425.physP_eq_flipSwap, EndOrient425.regA_lit, EndOrient425.regB_lit]

theorem orient_facts :
    FlipSwap.flipSwap 440 ((List.range 88).map (441 + ·)) ((List.range 88).map (786 + ·)) =
      oH ++ (ox ++ (oM1 ++ (oy ++ (oM2 ++ ox)))) ∧
    niMask ox oM1 = true ∧ niMask (ox ++ oy) oM2 = true ∧ orientO.all isGate = true ∧
    niMask orientO FG = true ∧ niMask Wx (F8 ++ FS) = true ∧
    niMask (fE 440 (topP :: sharedF.reverse)) F8 = true ∧
    niMask (orientO ++ (F8 ++ FS)) Wr = true ∧ niMask FT (fE 440 sharedF) = true := by
  decide +kernel

theorem goodO : Good [440] restO ∧ Good [440] ps8 := by unfold Good; decide +kernel

theorem orient_gate : GateOnly orientO := fun i hi => List.all_eq_true.mp orient_facts.2.2.2.1 i hi

theorem fE_app (c : Wire) (a b : List (Wire × Wire)) : fE c (a ++ b) = fE c a ++ fE c b := by
  simp [fE]

theorem physO : Eqv EndOrient425.physP (orientO ++ FG) := by
  obtain ⟨hP, n1, n2, _, _, _, _, _, _⟩ := orient_facts
  have gX : GateOnly ox := gate_map _ _ (fun _ => rfl)
  have gY : GateOnly oy := gate_map _ _ (fun _ => rfl)
  have gO : GateOnly orientO := orient_gate
  have gM1 : GateOnly oM1 := fun i hi => gO i (List.mem_of_mem_drop (List.mem_of_mem_take hi))
  have gM2 : GateOnly oM2 := fun i hi => gO i (List.mem_of_mem_drop hi)
  have c1 := commP ox oM1 gX gM1 (niMask_sound _ _ n1)
  have c2 := commP (ox ++ oy) oM2 (gate_app.mpr ⟨gX, gY⟩) gM2 (niMask_sound _ _ n2)
  have hT : passT 440 restO = ox ++ oy ++ ox := rfl
  have hs := passT_seq 440 restO goodO.1
  have hF : restO.flatMap (fR 440) = FG := by
    simp only [restO, FG, F8, FS, FT, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
  have hO : orientO = oH ++ (oM1 ++ oM2) := by
    unfold oH oM1 oM2
    rw [show (86 : Nat) = 43 + 43 from rfl, ← List.drop_drop, List.take_append_drop,
      List.take_append_drop]
  rw [orient_flip, hP]
  have s1 : Eqv (oH ++ (ox ++ (oM1 ++ (oy ++ (oM2 ++ ox)))))
      (oH ++ (oM1 ++ ((ox ++ oy) ++ (oM2 ++ ox)))) := by
    have e : ox ++ (oM1 ++ (oy ++ (oM2 ++ ox))) = (ox ++ oM1) ++ (oy ++ (oM2 ++ ox)) := by
      simp only [List.append_assoc]
    have e' : oM1 ++ ((ox ++ oy) ++ (oM2 ++ ox)) = (oM1 ++ ox) ++ (oy ++ (oM2 ++ ox)) := by
      simp only [List.append_assoc]
    rw [e, e']
    exact Eqv.appR (Eqv.appL c1 (gate_app.mpr ⟨gX, gM1⟩) (gate_app.mpr ⟨gM1, gX⟩))
  have s2 : Eqv (oH ++ (oM1 ++ ((ox ++ oy) ++ (oM2 ++ ox))))
      (oH ++ (oM1 ++ (oM2 ++ passT 440 restO))) := by
    have e : (ox ++ oy) ++ (oM2 ++ ox) = ((ox ++ oy) ++ oM2) ++ ox := by
      simp only [List.append_assoc]
    have e' : oM2 ++ passT 440 restO = (oM2 ++ (ox ++ oy)) ++ ox := by
      rw [hT]; simp only [List.append_assoc]
    rw [e, e']
    exact Eqv.appR (Eqv.appR (Eqv.appL c2 (gate_app.mpr ⟨gate_app.mpr ⟨gX, gY⟩, gM2⟩)
      (gate_app.mpr ⟨gM2, gate_app.mpr ⟨gX, gY⟩⟩)))
  have s3 : Eqv (oH ++ (oM1 ++ (oM2 ++ passT 440 restO))) (orientO ++ FG) := by
    have e : oH ++ (oM1 ++ (oM2 ++ passT 440 restO)) = orientO ++ passT 440 restO := by
      rw [hO]; simp only [List.append_assoc]
    rw [e, ← hF]
    exact Eqv.appR hs
  exact s1.trans (s2.trans s3)

theorem physO_mc : measurementCount EndOrient425.physP = measurementCount (orientO ++ FG) := by
  rw [EndOrient425.counts.2.1]
  exact (gate_mc (P := orientO ++ FG) (gate_app.mpr ⟨orient_gate, gate_app.mpr ⟨gate_csl _ _,
    gate_app.mpr ⟨gate_csl _ _, gate_cs _ _⟩⟩⟩)).symm

theorem gFG : GateOnly FG := gate_app.mpr ⟨gate_csl _ _, gate_app.mpr ⟨gate_csl _ _, gate_cs _ _⟩⟩

/-- `Wx` (the parity copy of the top pair) commutes with all 45 cancelled swaps. -/
theorem wxFG : Eqv (Wx ++ FG) (FG ++ Wx) := by
  have n := orient_facts.2.2.2.2.2.1
  have gW : GateOnly Wx := by intro k hk; simp [Wx] at hk; rcases hk with rfl | rfl <;> rfl
  have g8S : GateOnly (F8 ++ FS) := gate_app.mpr ⟨gate_csl _ _, gate_csl _ _⟩
  have c1 := commP Wx (F8 ++ FS) gW g8S (niMask_sound _ _ n)
  have c2 : Eqv (Wx ++ FT) (FT ++ Wx) :=
    wswapX 440 528 873 1615 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have e1 : Wx ++ FG = (Wx ++ (F8 ++ FS)) ++ FT := by simp only [FG, List.append_assoc]
  have e2 : FG ++ Wx = (F8 ++ FS) ++ (FT ++ Wx) := by simp only [FG, List.append_assoc]
  rw [e1, e2]
  refine (Eqv.appL c1 (gate_app.mpr ⟨gW, g8S⟩) (gate_app.mpr ⟨g8S, gW⟩)).trans ?_
  have e3 : ((F8 ++ FS) ++ Wx) ++ FT = (F8 ++ FS) ++ (Wx ++ FT) := by simp only [List.append_assoc]
  rw [e3]
  exact Eqv.appR c2

def midZ : Program := leaveB ++ (ParkEndpoint425.parkP425 ++ portalInvM)
def tailT : Program := Wx ++ orientO

theorem exitT_facts :
    True ∧
    toffoliCount tailT = 42 ∧ measurementCount tailT = 0 ∧ toffoliCount tlF = 37 ∧ measurementCount tlF = 0 ∧
    gateSlots tailT ≤ gateSlots tlF + 264 ∧
    (MixedFredCut425.wl tailT).all (fun q =>
      (StairLoan.maskOf (MixedFredCut425.wl (tlF ++
        FlipSwap.flipSwap 440 ((List.range 88).map (441 + ·)) ((List.range 88).map (786 + ·))))).testBit q) = true ∧
    tailT.all physicalGateCheck = true := by
  decide +kernel

theorem portalInv_split : MixedFredCut425.portalInvC 425 = portalInvM ++ tlF := by
  rw [← pf1]; exact (List.take_append_drop _ _).symm

theorem exitT_eqv (R : Program) :
    Eqv (leaveX ++ (ParkEndpoint425.parkP425 ++ (portalInvM ++ (tailT ++ R))))
      (MixedFredCut425.leave15EC e3 ++ (ParkEndpoint425.parkP425 ++
        (MixedFredCut425.portalInvC 425 ++ (EndOrient425.physP ++ R)))) := by
  have g8 : GateOnly F8 := gate_csl _ _
  have gS : GateOnly FS := gate_csl _ _
  have gT : GateOnly FT := gate_cs _ _
  have gO : GateOnly orientO := orient_gate
  have gL : GateOnly (fE 440 ps8) := gate_ce _ _
  have gL' : GateOnly (fE 440 ps8.reverse) := gate_ce _ _
  have gT1 : GateOnly (fE 440 [topP]) := gate_ce _ _
  have gT2 : GateOnly (fE 440 sharedF.reverse) := gate_ce _ _
  have gE : GateOnly ([] : Program) := by intro k hk; simp at hk
  have hTS : fE 440 (topP :: sharedF.reverse) = fE 440 [topP] ++ fE 440 sharedF.reverse :=
    fE_cons 440 topP sharedF.reverse
  have hR : MixedFredCut425.leave15EC e3 ++ (ParkEndpoint425.parkP425 ++
        (MixedFredCut425.portalInvC 425 ++ (EndOrient425.physP ++ R))) =
      leaveA ++ (fE 440 ps8 ++ (midZ ++ (fE 440 [topP] ++ (fE 440 sharedF.reverse ++
        (Wx ++ (EndOrient425.physP ++ R)))))) := by
    rw [leave_split, portalInv_split]; unfold tlF; rw [hTS]; simp only [midZ, List.append_assoc]
  have hL : leaveX ++ (ParkEndpoint425.parkP425 ++ (portalInvM ++ (tailT ++ R))) =
      leaveA ++ (midZ ++ (Wx ++ (orientO ++ R))) := by
    simp only [leaveX, midZ, tailT, List.append_assoc]
  rw [hR, hL]
  apply Eqv.symm
  -- 1. the orient splits into the kept part and the 45 cancelled swaps
  have s1 : Eqv (Wx ++ (EndOrient425.physP ++ R)) (FG ++ (Wx ++ (orientO ++ R))) := by
    have a := Eqv.appR (P := Wx) (Eqv.appLm (Q := R) physO physO_mc)
    refine a.trans ?_
    have c := commP orientO FG gO gFG (niMask_sound _ _ orient_facts.2.2.2.2.1)
    have b : Eqv (Wx ++ ((orientO ++ FG) ++ R)) (Wx ++ ((FG ++ orientO) ++ R)) :=
      Eqv.appR (Eqv.appL c (gate_app.mpr ⟨gO, gFG⟩) (gate_app.mpr ⟨gFG, gO⟩))
    refine b.trans ?_
    have gW : GateOnly Wx := by intro k hk; simp [Wx] at hk; rcases hk with rfl | rfl <;> rfl
    have e1 : Wx ++ ((FG ++ orientO) ++ R) = (Wx ++ FG) ++ (orientO ++ R) := by
      simp only [List.append_assoc]
    have e2 : FG ++ (Wx ++ (orientO ++ R)) = (FG ++ Wx) ++ (orientO ++ R) := by
      simp only [List.append_assoc]
    rw [e1, e2]
    exact Eqv.appL wxFG (gate_app.mpr ⟨gW, gFG⟩) (gate_app.mpr ⟨gFG, gW⟩)
  refine (Eqv.appR (Eqv.appR (Eqv.appR (Eqv.appR (Eqv.appR s1))))).trans ?_
  -- 2. the lower-8 swaps travel left to `leave15EC e3`'s twins
  set Q := Wx ++ (orientO ++ R)
  have s2 : Eqv (fE 440 [topP] ++ (fE 440 sharedF.reverse ++ (FG ++ Q)))
      (F8 ++ (fE 440 [topP] ++ (fE 440 sharedF.reverse ++ (FS ++ (FT ++ Q))))) := by
    have c := commP (fE 440 (topP :: sharedF.reverse)) F8 (gate_ce _ _) g8
      (niMask_sound _ _ orient_facts.2.2.2.2.2.2.1)
    rw [hTS] at c
    have e1 : fE 440 [topP] ++ (fE 440 sharedF.reverse ++ (FG ++ Q)) =
        ((fE 440 [topP] ++ fE 440 sharedF.reverse) ++ F8) ++ (FS ++ (FT ++ Q)) := by
      simp only [FG, List.append_assoc]
    have e2 : F8 ++ (fE 440 [topP] ++ (fE 440 sharedF.reverse ++ (FS ++ (FT ++ Q)))) =
        (F8 ++ (fE 440 [topP] ++ fE 440 sharedF.reverse)) ++ (FS ++ (FT ++ Q)) := by
      simp only [List.append_assoc]
    rw [e1, e2]
    exact Eqv.appL c (gate_app.mpr ⟨gate_app.mpr ⟨gT1, gT2⟩, g8⟩) (gate_app.mpr ⟨g8, gate_app.mpr ⟨gT1, gT2⟩⟩)
  refine (Eqv.appR (Eqv.appR (Eqv.appR s2))).trans ?_
  set W := fE 440 [topP] ++ (fE 440 sharedF.reverse ++ (FS ++ (FT ++ Q)))
  have hd : Disjoint (wires F8) (wires midZ) := by
    have h1 : wires F8 ⊆ wires (fE 440 ps8) := sub_mask _ _ (by decide +kernel)
    have h2 : wires midZ ⊆ wires midY := by
      intro q hq; simp only [midY, midZ, wires_append, Finset.mem_union] at hq ⊢; tauto
    exact (Disjoint.mono_left h1 midY_disj).mono_right h2
  have s3 : Eqv (midZ ++ (F8 ++ W)) (F8 ++ (midZ ++ W)) := by
    have c := (eqv_comm_disj F8 midZ (gate_mc g8) hd).symm
    have hm : measurementCount (midZ ++ F8) = measurementCount (F8 ++ midZ) := by
      simp [measurementCount_append, Nat.add_comm]
    have a := Eqv.appLm (Q := W) c hm
    simpa only [List.append_assoc] using a
  refine (Eqv.appR (Eqv.appR s3)).trans ?_
  -- 3. cancel: lower 8, then the 36 shared pairs, then the top pair
  have s4 : Eqv (fE 440 ps8 ++ (F8 ++ (midZ ++ W))) (midZ ++ W) := by
    have r := fE_rev 440 ps8 goodO.2
    have k : Eqv (fE 440 ps8 ++ F8) [] :=
      (Eqv.appL r.symm gL gL').trans (cancel_rev 440 ps8 goodO.2)
    have a := Eqv.appL (Q := midZ ++ W) k (gate_app.mpr ⟨gL, g8⟩) gE
    simpa only [List.append_assoc, List.nil_append] using a
  refine (Eqv.appR s4).trans ?_
  have s5 : Eqv W Q := by
    have k1 := cancel_rev 440 sharedF goods.2.1
    have k2 : Eqv (fE 440 [topP] ++ FT) [] := cswap_cancel 440 528 873 (by decide) (by decide) (by decide)
    have a1 : Eqv (fE 440 sharedF.reverse ++ (FS ++ (FT ++ Q))) (FT ++ Q) := by
      have a := Eqv.appL (Q := FT ++ Q) k1 (gate_app.mpr ⟨gT2, gS⟩) gE
      simpa only [List.append_assoc, List.nil_append] using a
    have a2 : Eqv (fE 440 [topP] ++ (FT ++ Q)) Q := by
      have a := Eqv.appL (Q := Q) k2 (gate_app.mpr ⟨gT1, gT⟩) gE
      simpa only [List.append_assoc, List.nil_append] using a
    exact (Eqv.appR a1).trans a2
  exact Eqv.appR (Eqv.appR s5)

theorem exitT_rel (R : Program) :
    Rel 90 (leaveX ++ (ParkEndpoint425.parkP425 ++ (portalInvM ++ (tailT ++ R))))
      (MixedFredCut425.leave15EC e3 ++ (ParkEndpoint425.parkP425 ++
        (MixedFredCut425.portalInvC 425 ++ (EndOrient425.physP ++ R)))) where
  run_eq := exitT_eqv R
  mc_eq := by
    have hl : measurementCount (MixedFredCut425.leave15EC e3) = measurementCount leaveX := by
      rw [leave_split]; simp [leaveX, measurementCount_append, mc_L8]
    have h1 := exitT_facts.2.2.1
    have h2 := exitT_facts.2.2.2.2.1
    have h3 := EndOrient425.counts.2.1
    rw [portalInv_split]
    simp only [measurementCount_append]; omega
  tc_eq := by
    have hl : toffoliCount (MixedFredCut425.leave15EC e3) = toffoliCount leaveX + 8 := by
      rw [leave_split]; simp [leaveX, toffoliCount_append, tc_L8]; omega
    have h1 := exitT_facts.2.1
    have h2 := exitT_facts.2.2.2.1
    have h3 := EndOrient425.counts.1
    rw [portalInv_split]
    simp only [toffoliCount_append]; omega
  wires_sub := by
    have hlw : wires leaveX ⊆ wires (MixedFredCut425.leave15EC e3) := by
      rw [leave_split]; intro q hq; simp [leaveX, wires_append] at hq ⊢; tauto
    have htw : wires tailT ⊆ wires (tlF ++ EndOrient425.physP) := by
      rw [orient_flip]; exact sub_mask _ _ exitT_facts.2.2.2.2.2.2.1
    rw [portalInv_split]
    intro q hq; simp only [wires_append, Finset.mem_union] at hq htw ⊢
    rcases hq with h | h | h | h | h
    · exact Or.inl (hlw h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
    · rcases Finset.mem_union.mp (htw h) with h' | h'
      · exact Or.inr (Or.inr (Or.inl (Or.inr h')))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  slots_le := by
    have hlg : gateSlots leaveX + gateSlots (fE 440 ps8) = gateSlots (MixedFredCut425.leave15EC e3) := by
      rw [leave_split]; simp [leaveX, gateSlots_append]; omega
    have hts := exitT_facts.2.2.2.2.2.1
    have hps := EndOrient425.counts.2.2
    rw [portalInv_split]
    simp only [gateSlots_append]; omega
  phys h := by
    have hlp : GatePhysical (MixedFredCut425.leave15EC e3) → GatePhysical leaveX := by
      rw [leave_split]; intro hp; simp only [gatePhysical_append, leaveX] at hp ⊢; exact ⟨hp.1, hp.2.2⟩
    have htp : GatePhysical tailT := physicalGateCheck_correct _ exitT_facts.2.2.2.2.2.2.2
    rw [portalInv_split] at h
    simp only [gatePhysical_append] at h ⊢
    exact ⟨hlp h.1, h.2.1, h.2.2.1.1, htp, h.2.2.2.2⟩

def forwardPreX (d : Bool) : List Program :=
  [MixedFredCut425.portalC 45, e15 MixedWindow.j0, r15 MixedWindow.j0, MixedWindow.packW d 45 45,
   Shadow7.routed MixedWindow.j0 1 14, MixedFredCut425.leave15C MixedWindow.j0] ++
  (MixedWindow.prefixPairs.flatMap fun p => block15FM d p.1 p.2) ++
  [e15 MixedWindow.j7, r15 MixedWindow.j7, MixedWindow.packW d 150 140,
   Shadow7.archiveLoadP MixedWindow.j6 d, Shadow7.routed MixedWindow.j7 1 14, MixedFredCut425.leave150C] ++
  ((List.finRange 10).flatMap (block20FM d)) ++
  [e15E e0, r15E e0, MixedWindow.packW d 365 350, MixedWindow.packW d 365 355,
   archiveLoadP20 k9 d, routed15E e0 1 14, MixedFredCut425.leave15EC e0] ++
  block15EFM d ⟨0, by decide⟩ e1 ++ block15EFM d ⟨1, by decide⟩ e2 ++
  [e15E e3, r15E e3, MixedWindow.packW d 410 400, archiveLoadP15E ⟨2, by decide⟩ d, routed15E e3 1 14]

def forwardSuffixX (d : Bool) : List Program :=
  if d then
    [leaveX, ParkEndpoint425.parkP425, portalInvM, tailT,
     MixedWindow.packW true 425 415, Shadow7.exitLoadP 425 true]
  else
    [leaveX, ParkEndpoint425.parkP425, portalInvM, tickWX,
     MixedWindow.packW false 425 415, Shadow7.exitLoadP 425 false]

def forwardLCX (d : Bool) : List Program := forwardPreX d ++ forwardSuffixX d

theorem forwardLCM_eq (d : Bool) : forwardLCM d = forwardPreX d ++
    (MixedFredCut425.leave15EC e3 :: exitTailFM d) := by
  have hs3 : start15E e3 = 410 := rfl
  unfold forwardLCM forwardPreX suffix15EPairs block15EFM
  simp only [hs3, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil,
    List.append_assoc, List.cons_append]

theorem forward_relX (d : Bool) : LRel (if d then 134 else 88) (forwardLCX d) (MixedFredCut425.forwardL425C d) := by
  cases d
  · have h1 : LRel 8 (forwardLCX false) (forwardLCM false) := by
      rw [forwardLCM_eq false]; unfold forwardLCX forwardSuffixX exitTailFM
      have ht : LRel 8 [leaveX, ParkEndpoint425.parkP425, portalInvM, tickWX,
          MixedWindow.packW false 425 415, Shadow7.exitLoadP 425 false]
          [MixedFredCut425.leave15EC e3, ParkEndpoint425.parkP425, portalInvM, tickWM,
           MixedWindow.packW false 425 415, Shadow7.exitLoadP 425 false] := by
        simpa only [LRel, List.flatten_cons, List.flatten_nil, List.append_nil, tickWX, tickWM, List.append_assoc]
          using exit_rel (EndTick425.physP.drop (3 * 86) ++
            (MixedWindow.packW false 425 415 ++ Shadow7.exitLoadP 425 false))
      exact (LRel.app (LRel.refl _) ht).cast (by omega)
    exact (Rel.trans h1 (forward_rel false)).cast (by decide)
  · have h1 : LRel 90 (forwardLCX true) (forwardLCM true) := by
      rw [forwardLCM_eq true]; unfold forwardLCX forwardSuffixX exitTailFM
      have ht : LRel 90 [leaveX, ParkEndpoint425.parkP425, portalInvM, tailT,
          MixedWindow.packW true 425 415, Shadow7.exitLoadP 425 true]
          [MixedFredCut425.leave15EC e3, ParkEndpoint425.parkP425, MixedFredCut425.portalInvC 425,
           EndOrient425.physP, MixedWindow.packW true 425 415, Shadow7.exitLoadP 425 true] := by
        simpa only [LRel, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
          using exitT_rel (MixedWindow.packW true 425 415 ++ Shadow7.exitLoadP 425 true)
      exact (LRel.app (LRel.refl _) ht).cast (by omega)
    exact (Rel.trans h1 (forward_rel true)).cast (by decide)

/-! Reverse lower-8 merge (`recvWM` + `unleave15EC e3`, `d = false` only, 8 T) -/

def recvA : Program := recvWM.take (recvWM.length - 24)
def mergedX : Program := [.CX 440 441] ++ fE 441 ps8 ++ [.CX 440 441]
def recvX : Program := recvA ++ mergedX
def unA : Program := (MixedFredCut425.unleave15EC e3).take (MixedFredCut425.K15E e3)
def unB : Program := (MixedFredCut425.unleave15EC e3).drop (MixedFredCut425.K15E e3 + 24)
def unleaveX : Program := unA ++ unB
def portA : Program := portalCM.take 115
def portB : Program := portalCM.drop 115
def midR : Program := portB ++ (ParkEndpoint425.parkInvP425 ++ unA)

theorem rexit_facts :
    recvWM.drop (recvWM.length - 24) = ps8.flatMap (fR 441) ∧
    ((MixedFredCut425.unleave15EC e3).drop (MixedFredCut425.K15E e3)).take 24 = fE 440 ps8.reverse ∧
    (MixedFredCut425.wl (fE 440 ps8.reverse)).all (fun q => !(StairLoan.maskOf (MixedFredCut425.wl midR)).testBit q) = true ∧
    (MixedFredCut425.wl mergedX).all (fun q => (StairLoan.maskOf (MixedFredCut425.wl (ps8.flatMap (fR 441) ++ fE 440 ps8.reverse))).testBit q) = true := by
  decide +kernel

theorem rexit_small :
    allNI portA (fE 440 ps8.reverse) = true ∧
    portA.all isGate = true ∧
    measurementCount mergedX = 0 ∧
    toffoliCount mergedX = 8 ∧
    toffoliCount (ps8.flatMap (fR 441)) = 8 ∧
    toffoliCount (fE 440 ps8.reverse) = 8 ∧
    gateSlots mergedX ≤ gateSlots (ps8.flatMap (fR 441)) + gateSlots (fE 440 ps8.reverse) ∧
    mergedX.all physicalGateCheck = true := by
  decide +kernel

theorem portA_nonint : ∀ i ∈ portA, ∀ j ∈ fE 440 ps8.reverse, NonInt i j :=
  allNI_sound _ _ rexit_small.1
theorem good8a : Good [440] ps8 := by unfold Good; decide

theorem recv_split : recvWM = recvA ++ ps8.flatMap (fR 441) := by
  have h := (List.take_append_drop (recvWM.length - 24) recvWM).symm
  rw [rexit_facts.1] at h; exact h

theorem unleave_split : MixedFredCut425.unleave15EC e3 = unA ++ (fE 440 ps8.reverse ++ unB) := by
  have h1 := (List.take_append_drop (MixedFredCut425.K15E e3) (MixedFredCut425.unleave15EC e3)).symm
  have h2 := (List.take_append_drop 24 ((MixedFredCut425.unleave15EC e3).drop (MixedFredCut425.K15E e3))).symm
  rw [rexit_facts.2.1, List.drop_drop] at h2
  rw [h2] at h1; exact h1

theorem portal_split : portalCM = portA ++ portB := (List.take_append_drop 115 portalCM).symm

theorem rexit_eqv (R : Program) :
    Eqv (recvX ++ (portalCM ++ (ParkEndpoint425.parkInvP425 ++ (unleaveX ++ R))))
      (recvWM ++ (portalCM ++ (ParkEndpoint425.parkInvP425 ++ (MixedFredCut425.unleave15EC e3 ++ R)))) := by
  rw [recv_split, unleave_split, portal_split]
  have gO : GateOnly (ps8.flatMap (fR 441)) := gate_csl _ _
  have gL : GateOnly (fE 440 ps8.reverse) := gate_ce _ _
  have gL0 : GateOnly (fE 440 ps8) := gate_ce _ _
  have gPA : GateOnly portA := fun i hi => List.all_eq_true.mp rexit_small.2.1 i hi
  have gC : GateOnly [Instr.CX 440 441] := by intro k hk; simp at hk; subst hk; rfl
  have gM : GateOnly mergedX := gate_app.mpr ⟨gate_app.mpr ⟨gC, gate_ce _ _⟩, gC⟩
  have hcomm1 := (eqv_comm_disj (fE 440 ps8.reverse) midR (gate_mc gL) (disj_mask _ _ rexit_facts.2.2.1)).symm
  have hcomm2 := commP portA (fE 440 ps8.reverse) gPA gL portA_nonint
  have hrev := fE_rev 440 ps8 good8a
  have hmg := merge_rev 440 441 ps8 good8
  have h1 : (recvA ++ ps8.flatMap (fR 441)) ++ ((portA ++ portB) ++ (ParkEndpoint425.parkInvP425 ++ ((unA ++ (fE 440 ps8.reverse ++ unB)) ++ R))) =
      recvA ++ (ps8.flatMap (fR 441) ++ (portA ++ ((midR ++ fE 440 ps8.reverse) ++ (unB ++ R)))) := by
    simp [midR, List.append_assoc]
  have h2 : (recvA ++ mergedX) ++ ((portA ++ portB) ++ (ParkEndpoint425.parkInvP425 ++ ((unA ++ unB) ++ R))) =
      recvA ++ (mergedX ++ (portA ++ (midR ++ (unB ++ R)))) := by
    simp [midR, List.append_assoc]
  unfold recvX unleaveX; rw [h1, h2]
  have hm1 : measurementCount (midR ++ fE 440 ps8.reverse) = measurementCount (fE 440 ps8.reverse ++ midR) := by
    simp [measurementCount_append, Nat.add_comm]
  have s1 := Eqv.appLm (Q := unB ++ R) hcomm1 hm1
  have s2 : Eqv (portA ++ ((fE 440 ps8.reverse ++ midR) ++ (unB ++ R)))
      (fE 440 ps8.reverse ++ (portA ++ (midR ++ (unB ++ R)))) := by
    have e := show portA ++ ((fE 440 ps8.reverse ++ midR) ++ (unB ++ R)) =
        (portA ++ fE 440 ps8.reverse) ++ (midR ++ (unB ++ R)) by simp [List.append_assoc]
    rw [e]
    have e' := Eqv.appL (Q := midR ++ (unB ++ R)) hcomm2 (gate_app.mpr ⟨gPA, gL⟩) (gate_app.mpr ⟨gL, gPA⟩)
    simpa [List.append_assoc] using e'
  have s3 : Eqv (ps8.flatMap (fR 441) ++ (fE 440 ps8.reverse ++ (portA ++ (midR ++ (unB ++ R)))))
      (mergedX ++ (portA ++ (midR ++ (unB ++ R)))) := by
    have e := show ps8.flatMap (fR 441) ++ (fE 440 ps8.reverse ++ (portA ++ (midR ++ (unB ++ R)))) =
        (ps8.flatMap (fR 441) ++ fE 440 ps8.reverse) ++ (portA ++ (midR ++ (unB ++ R))) by simp [List.append_assoc]
    rw [e]
    have stepA : Eqv (ps8.flatMap (fR 441) ++ fE 440 ps8.reverse) (ps8.flatMap (fR 441) ++ fE 440 ps8) :=
      Eqv.appR hrev
    exact Eqv.appL (stepA.trans hmg) (gate_app.mpr ⟨gO, gL⟩) gM
  exact (Eqv.appR (Eqv.appR ((Eqv.appR s1).trans s2) |>.trans s3)).symm

theorem rexit_rel (R : Program) :
    Rel 8 (recvX ++ (portalCM ++ (ParkEndpoint425.parkInvP425 ++ (unleaveX ++ R))))
      (recvWM ++ (portalCM ++ (ParkEndpoint425.parkInvP425 ++ (MixedFredCut425.unleave15EC e3 ++ R)))) where
  run_eq := rexit_eqv R
  mc_eq := by
    have gO : GateOnly (ps8.flatMap (fR 441)) := gate_csl _ _
    have gL : GateOnly (fE 440 ps8.reverse) := gate_ce _ _
    rw [recv_split, unleave_split]
    simp only [recvX, unleaveX, measurementCount_append, rexit_small.2.2.1, gate_mc gO, gate_mc gL]; omega
  tc_eq := by
    rw [recv_split, unleave_split]
    have h1 := rexit_small.2.2.2.1
    have h2 := rexit_small.2.2.2.2.1
    have h3 := rexit_small.2.2.2.2.2.1
    simp only [recvX, unleaveX, toffoliCount_append, h1, h2, h3]; omega
  wires_sub := by
    have hs := sub_mask _ _ rexit_facts.2.2.2
    rw [recv_split, unleave_split]
    intro q hq
    simp only [recvX, unleaveX, wires_append, Finset.mem_union] at hq hs ⊢
    rcases hq with (h | h) | h | h | ((h | h) | h)
    · exact Or.inl (Or.inl h)
    · have := hs h; simp only [wires_append, Finset.mem_union] at this
      rcases this with h' | h'
      · exact Or.inl (Or.inr h')
      · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h')))))
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  slots_le := by
    rw [recv_split, unleave_split]
    have hgs := rexit_small.2.2.2.2.2.2.1
    simp only [recvX, unleaveX, gateSlots_append]; omega
  phys h := by
    rw [recv_split, unleave_split] at h
    have hp := physicalGateCheck_correct _ rexit_small.2.2.2.2.2.2.2
    simp only [recvX, unleaveX, gatePhysical_append] at h ⊢
    exact ⟨⟨h.1.1, hp⟩, h.2.1, h.2.2.1, ⟨h.2.2.2.1.1, h.2.2.2.1.2.2⟩, h.2.2.2.2⟩


/-! Reverse orient cancel (`d = true`): `EndOrient425.physP` + `portalC 425` head + `unleave15EC e3`, 45 + 45 T -/

def portD : Program := (MixedFredCut425.portalC 425).drop 113
def midRT : Program := portD ++ (ParkEndpoint425.parkInvP425 ++ unA)
def headT : Program := Wr ++ orientO

theorem rexitT_facts :
    True ∧
    toffoliCount headT = 42 ∧ measurementCount headT = 0 ∧ toffoliCount tlR = 37 ∧ measurementCount tlR = 0 ∧
    gateSlots headT ≤ 264 + gateSlots tlR ∧
    (MixedFredCut425.wl headT).all (fun q =>
      (StairLoan.maskOf (MixedFredCut425.wl
        (FlipSwap.flipSwap 440 ((List.range 88).map (441 + ·)) ((List.range 88).map (786 + ·)) ++ tlR))).testBit q) = true ∧
    headT.all physicalGateCheck = true := by
  decide +kernel

theorem portal_splitT : MixedFredCut425.portalC 425 = tlR ++ portD := by
  rw [← pr2]; exact (List.take_append_drop _ _).symm

theorem rexitT_eqv (R : Program) :
    Eqv (headT ++ (portD ++ (ParkEndpoint425.parkInvP425 ++ (unleaveX ++ R))))
      (EndOrient425.physP ++ (MixedFredCut425.portalC 425 ++
        (ParkEndpoint425.parkInvP425 ++ (MixedFredCut425.unleave15EC e3 ++ R)))) := by
  have g8 : GateOnly F8 := gate_csl _ _
  have gS : GateOnly FS := gate_csl _ _
  have gT : GateOnly FT := gate_cs _ _
  have gO : GateOnly orientO := orient_gate
  have gW : GateOnly Wr := by intro k hk; simp [Wr] at hk; rcases hk with rfl | rfl <;> rfl
  have gL' : GateOnly (fE 440 ps8.reverse) := gate_ce _ _
  have gT3 : GateOnly (fE 440 sharedF) := gate_ce _ _
  have gT4 : GateOnly (fE 440 [topP]) := gate_ce _ _
  have gE : GateOnly ([] : Program) := by intro k hk; simp at hk
  have hR : EndOrient425.physP ++ (MixedFredCut425.portalC 425 ++
        (ParkEndpoint425.parkInvP425 ++ (MixedFredCut425.unleave15EC e3 ++ R))) =
      EndOrient425.physP ++ (Wr ++ (fE 440 sharedF ++ (fE 440 [topP] ++
        (midRT ++ (fE 440 ps8.reverse ++ (unB ++ R)))))) := by
    rw [portal_splitT, unleave_split]; unfold tlR; rw [fE_app]
    simp only [midRT, List.append_assoc]
  have hL : headT ++ (portD ++ (ParkEndpoint425.parkInvP425 ++ (unleaveX ++ R))) =
      Wr ++ (orientO ++ (midRT ++ (unB ++ R))) := by
    simp only [headT, midRT, unleaveX, List.append_assoc]
  rw [hR, hL]
  apply Eqv.symm
  set X := fE 440 sharedF ++ (fE 440 [topP] ++ (midRT ++ (fE 440 ps8.reverse ++ (unB ++ R))))
  -- 1. split the orient, move `Wr` to the front
  have s1 : Eqv (EndOrient425.physP ++ (Wr ++ X)) (Wr ++ (orientO ++ (F8 ++ (FS ++ (FT ++ X))))) := by
    have a := Eqv.appLm (Q := Wr ++ X) physO physO_mc
    refine a.trans ?_
    have wt : Eqv (FT ++ Wr) (Wr ++ FT) :=
      wswap 440 528 873 1615 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have gK : GateOnly (orientO ++ (F8 ++ FS)) := gate_app.mpr ⟨gO, gate_app.mpr ⟨g8, gS⟩⟩
    have c := commP (orientO ++ (F8 ++ FS)) Wr gK gW (niMask_sound _ _ orient_facts.2.2.2.2.2.2.2.1)
    have e1 : (orientO ++ FG) ++ (Wr ++ X) = (orientO ++ (F8 ++ FS)) ++ ((FT ++ Wr) ++ X) := by
      simp only [FG, List.append_assoc]
    rw [e1]
    have b := Eqv.appR (P := orientO ++ (F8 ++ FS))
      (Eqv.appL (Q := X) wt (gate_app.mpr ⟨gT, gW⟩) (gate_app.mpr ⟨gW, gT⟩))
    refine b.trans ?_
    have e2 : (orientO ++ (F8 ++ FS)) ++ ((Wr ++ FT) ++ X) = ((orientO ++ (F8 ++ FS)) ++ Wr) ++ (FT ++ X) := by
      simp only [List.append_assoc]
    have e3 : Wr ++ (orientO ++ (F8 ++ (FS ++ (FT ++ X)))) = (Wr ++ (orientO ++ (F8 ++ FS))) ++ (FT ++ X) := by
      simp only [List.append_assoc]
    rw [e2, e3]
    exact Eqv.appL c (gate_app.mpr ⟨gK, gW⟩) (gate_app.mpr ⟨gW, gK⟩)
  refine s1.trans ?_
  -- 2. cancel the 36 shared pairs and the top pair against the portal head
  set Y := midRT ++ (fE 440 ps8.reverse ++ (unB ++ R))
  have s2 : Eqv (FS ++ (FT ++ (fE 440 sharedF ++ (fE 440 [topP] ++ Y)))) Y := by
    have c := commP FT (fE 440 sharedF) gT gT3 (niMask_sound _ _ orient_facts.2.2.2.2.2.2.2.2)
    have a1 : Eqv (FS ++ (FT ++ (fE 440 sharedF ++ (fE 440 [topP] ++ Y))))
        (FS ++ (fE 440 sharedF ++ (FT ++ (fE 440 [topP] ++ Y)))) := by
      have e1 : FT ++ (fE 440 sharedF ++ (fE 440 [topP] ++ Y)) =
          (FT ++ fE 440 sharedF) ++ (fE 440 [topP] ++ Y) := by simp only [List.append_assoc]
      have e2 : fE 440 sharedF ++ (FT ++ (fE 440 [topP] ++ Y)) =
          (fE 440 sharedF ++ FT) ++ (fE 440 [topP] ++ Y) := by simp only [List.append_assoc]
      rw [e1, e2]
      exact Eqv.appR (Eqv.appL c (gate_app.mpr ⟨gT, gT3⟩) (gate_app.mpr ⟨gT3, gT⟩))
    have k1 : Eqv (FS ++ fE 440 sharedF) [] :=
      (Eqv.appR (fE_rev 440 sharedF goods.2.1).symm).trans (cancel_fwd 440 sharedF goods.2.1)
    have a2 : Eqv (FS ++ (fE 440 sharedF ++ (FT ++ (fE 440 [topP] ++ Y)))) (FT ++ (fE 440 [topP] ++ Y)) := by
      have a := Eqv.appL (Q := FT ++ (fE 440 [topP] ++ Y)) k1 (gate_app.mpr ⟨gS, gT3⟩) gE
      simpa only [List.append_assoc, List.nil_append] using a
    have k2 : Eqv (FT ++ fE 440 [topP]) [] := cswap_cancel' 440 528 873 (by decide) (by decide) (by decide)
    have a3 : Eqv (FT ++ (fE 440 [topP] ++ Y)) Y := by
      have a := Eqv.appL (Q := Y) k2 (gate_app.mpr ⟨gT, gT4⟩) gE
      simpa only [List.append_assoc, List.nil_append] using a
    exact a1.trans (a2.trans a3)
  refine (Eqv.appR (Eqv.appR (Eqv.appR s2))).trans ?_
  -- 3. the lower-8 swaps travel right to `unleave15EC e3`'s twins
  have hd : Disjoint (wires F8) (wires midRT) := by
    have h1 : wires F8 ⊆ wires (fE 440 ps8.reverse) := sub_mask _ _ (by decide +kernel)
    have hp : portD = portB := by
      unfold portB portalCM portD
      rw [List.drop_left' (by decide +kernel)]
    have h2 : midRT = midR := by simp only [midRT, midR, hp]
    rw [h2]
    exact Disjoint.mono_left h1 (disj_mask _ _ rexit_facts.2.2.1)
  have s3 : Eqv (F8 ++ Y) (midRT ++ (unB ++ R)) := by
    have c := eqv_comm_disj F8 midRT (gate_mc g8) hd
    have hm : measurementCount (F8 ++ midRT) = measurementCount (midRT ++ F8) := by
      simp [measurementCount_append, Nat.add_comm]
    have a := Eqv.appLm (Q := fE 440 ps8.reverse ++ (unB ++ R)) c hm
    have k := cancel_fwd 440 ps8 goodO.2
    have b : Eqv (midRT ++ (F8 ++ (fE 440 ps8.reverse ++ (unB ++ R)))) (midRT ++ (unB ++ R)) := by
      have a' := Eqv.appL (Q := unB ++ R) k (gate_app.mpr ⟨g8, gL'⟩) gE
      exact Eqv.appR (by simpa only [List.append_assoc, List.nil_append] using a')
    have e1 : F8 ++ Y = (F8 ++ midRT) ++ (fE 440 ps8.reverse ++ (unB ++ R)) := by
      simp only [Y, List.append_assoc]
    rw [e1]
    refine a.trans ?_
    simpa only [List.append_assoc] using b
  exact Eqv.appR (Eqv.appR s3)

theorem rexitT_rel (R : Program) :
    Rel 90 (headT ++ (portD ++ (ParkEndpoint425.parkInvP425 ++ (unleaveX ++ R))))
      (EndOrient425.physP ++ (MixedFredCut425.portalC 425 ++
        (ParkEndpoint425.parkInvP425 ++ (MixedFredCut425.unleave15EC e3 ++ R)))) where
  run_eq := rexitT_eqv R
  mc_eq := by
    have gL : GateOnly (fE 440 ps8.reverse) := gate_ce _ _
    have h0 := gate_mc gL
    have h1 := rexitT_facts.2.2.1
    have h2 := rexitT_facts.2.2.2.2.1
    have h3 := EndOrient425.counts.2.1
    rw [portal_splitT, unleave_split]
    simp only [unleaveX, measurementCount_append]; omega
  tc_eq := by
    have h0 := rexit_small.2.2.2.2.2.1
    have h1 := rexitT_facts.2.1
    have h2 := rexitT_facts.2.2.2.1
    have h3 := EndOrient425.counts.1
    rw [portal_splitT, unleave_split]
    simp only [unleaveX, toffoliCount_append]; omega
  wires_sub := by
    have hhw : wires headT ⊆ wires (EndOrient425.physP ++ tlR) := by
      rw [orient_flip]; exact sub_mask _ _ rexitT_facts.2.2.2.2.2.2.1
    rw [portal_splitT, unleave_split]
    intro q hq
    simp only [unleaveX, wires_append, Finset.mem_union] at hq hhw ⊢
    rcases hq with h | h | h | (h | h) | h
    · rcases Finset.mem_union.mp (hhw h) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl (Or.inl h'))
    · exact Or.inr (Or.inl (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  slots_le := by
    have h1 := rexitT_facts.2.2.2.2.2.1
    have h2 := EndOrient425.counts.2.2
    rw [portal_splitT, unleave_split]
    simp only [unleaveX, gateSlots_append]; omega
  phys h := by
    have hp : GatePhysical headT := physicalGateCheck_correct _ rexitT_facts.2.2.2.2.2.2.2
    rw [portal_splitT, unleave_split] at h
    simp only [unleaveX, gatePhysical_append] at h ⊢
    exact ⟨hp, h.2.1.2, h.2.2.1, ⟨h.2.2.2.1.1, h.2.2.2.1.2.2⟩, h.2.2.2.2⟩

def reversePostX (d : Bool) : List Program :=
  [TickCut15E.unrouted15EHigh e3 1 14, archiveRestoreP15E ⟨2, by decide⟩ d,
   MixedWindow.unpackW d 410 400, u15E e3, i15E e3] ++
  block15ERM d ⟨1, by decide⟩ e2 ++ block15ERM d ⟨0, by decide⟩ e1 ++
  [MixedFredCut425.unleave15EC e0, TickCut15E.unrouted15EHigh e0 1 14,
   archiveRestoreP20 k9 d, MixedWindow.unpackW d 365 355, MixedWindow.unpackW d 365 350,
   u15E e0, i15E e0] ++
  ((List.finRange 10).reverse.flatMap (block20RM d)) ++
  [MixedFredCut425.unleave150C, TickCut.Hosted.unroutedHigh MixedWindow.j7 1 14,
   Shadow7.archiveRestoreP MixedWindow.j6 d, MixedWindow.unpackW d 150 140,
   u15 MixedWindow.j7, i15 MixedWindow.j7] ++
  (MixedWindow.prefixPairs.reverse.flatMap fun p => block15RM d p.1 p.2) ++
  [MixedFredCut425.unleave15C MixedWindow.j0, TickCut.Hosted.unroutedHigh MixedWindow.j0 1 14,
   MixedWindow.unpackW d 45 45, u15 MixedWindow.j0, i15 MixedWindow.j0, MixedFredCut425.portalInvC 45]

def reversePrefixX (d : Bool) : List Program :=
  if d then
    [Shadow7.exitRestoreP 425 true, MixedWindow.unpackW true 425 415, headT,
     portD, ParkEndpoint425.parkInvP425, unleaveX]
  else
    [Shadow7.exitRestoreP 425 false, MixedWindow.unpackW false 425 415, recvX,
     portalCM, ParkEndpoint425.parkInvP425, unleaveX]

def reverseLCX (d : Bool) : List Program := reversePrefixX d ++ reversePostX d

theorem reverseLCM_eq (d : Bool) : reverseLCM d =
    exitHeadRM d ++ (MixedFredCut425.unleave15EC e3 :: reversePostX d) := by
  have hs3 : start15E e3 = 410 := rfl
  unfold reverseLCM reversePostX suffix15EPairs block15ERM
  simp only [hs3, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

theorem reverse_relX (d : Bool) : LRel (if d then 134 else 89) (reverseLCX d) (MixedFredCut425.reverseL425C d) := by
  cases d
  · have h1 : LRel 8 (reverseLCX false) (reverseLCM false) := by
      rw [reverseLCM_eq false]; unfold reverseLCX reversePrefixX exitHeadRM
      have ht : LRel 8 ([recvX, portalCM, ParkEndpoint425.parkInvP425, unleaveX] ++ reversePostX false)
          ([recvWM, portalCM, ParkEndpoint425.parkInvP425, MixedFredCut425.unleave15EC e3] ++ reversePostX false) := by
        simpa only [LRel, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
          using rexit_rel (reversePostX false).flatten
      exact LRel.keep _ (LRel.keep _ ht)
    exact (Rel.trans h1 (reverse_rel false)).cast (by decide)
  · have h1 : LRel 90 (reverseLCX true) (reverseLCM true) := by
      rw [reverseLCM_eq true]; unfold reverseLCX reversePrefixX exitHeadRM
      have ht : LRel 90 ([headT, portD, ParkEndpoint425.parkInvP425, unleaveX] ++ reversePostX true)
          ([EndOrient425.physP, MixedFredCut425.portalC 425, ParkEndpoint425.parkInvP425,
            MixedFredCut425.unleave15EC e3] ++ reversePostX true) := by
        simpa only [LRel, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
          using rexitT_rel (reversePostX true).flatten
      exact LRel.keep _ (LRel.keep _ ht)
    exact (Rel.trans h1 (reverse_rel true)).cast (by decide)



/-! ### Layer 3: All 21 interior edges (`182 T` fwd, `182 T` rev) -/

inductive InteriorWindow where
  | short (j : Fin 26)
  | wide (j : Fin 10)
  | end15 (j : Fin 5)
  deriving DecidableEq

def InteriorWindow.s : InteriorWindow → Nat
  | .short j => start j
  | .wide j => start20 j
  | .end15 j => start15E j

def InteriorWindow.n : InteriorWindow → Nat
  | .short j => nP15 j
  | .wide j => nP20 j
  | .end15 j => nP15E j

def InteriorWindow.port : InteriorWindow → Wire → Wire
  | .short j => port15 j
  | .wide j => port20 j
  | .end15 j => port15E j

def InteriorWindow.leaveF : InteriorWindow → Program
  | .short j => if j.val = 7 then MixedFredCut425.leave150C else MixedFredCut425.leave15C j
  | .wide j => MixedFredCut425.leave20C j
  | .end15 j => MixedFredCut425.leave15EC j

def InteriorWindow.leaveR : InteriorWindow → Program
  | .short j => if j.val = 7 then MixedFredCut425.unleave150C else MixedFredCut425.unleave15C j
  | .wide j => MixedFredCut425.unleave20C j
  | .end15 j => MixedFredCut425.unleave15EC j

def InteriorWindow.enterF : InteriorWindow → Program
  | .short j => e15 j
  | .wide j => e20 j
  | .end15 j => e15E j

def InteriorWindow.enterR : InteriorWindow → Program
  | .short j => i15 j
  | .wide j => i20 j
  | .end15 j => i15E j

def InteriorWindow.baseF : InteriorWindow → Program
  | .short j => Shadow7.routed j 0 1
  | .wide j => routed20 j 0 1
  | .end15 j => routed15E j 0 1

def InteriorWindow.baseR : InteriorWindow → Program
  | .short j => Shadow7.unrouted j 0 1
  | .wide j => unrouted20 j 0 1
  | .end15 j => unrouted15E j 0 1

def InteriorWindow.routeF : InteriorWindow → Program
  | .short j => r15 j
  | .wide j => r20 j
  | .end15 j => r15E j

def InteriorWindow.routeR : InteriorWindow → Program
  | .short j => u15 j
  | .wide j => u20 j
  | .end15 j => u15E j

def InteriorWindow.close : InteriorWindow → List GateMirror.Gate
  | .short j => if j.val = 7 then leaveClose150To20 else Shadow7.leaveClose (start j)
  | .wide j => leaveClose20 (start20 j)
  | .end15 j => leaveClose15E (start15E j)

structure InteriorEdge where
  left : InteriorWindow
  right : InteriorWindow
  first : Nat
  count : Nat
  deriving DecidableEq

def InteriorEdge.c (e : InteriorEdge) : Wire := e.right.s + 15
def InteriorEdge.r (e : InteriorEdge) : Wire := e.right.s + 16
def InteriorEdge.loPairs (e : InteriorEdge) : List (Wire × Wire) :=
  (List.range' e.first e.count).map fun i => (e.right.s + 17 + i, 787 + i)
def InteriorEdge.allPairs (e : InteriorEdge) : List (Wire × Wire) :=
  (List.range (e.right.n - 2)).map fun i => (e.right.s + 17 + i, 787 + i)
def InteriorEdge.otherPairs (e : InteriorEdge) : List (Wire × Wire) :=
  e.allPairs.take e.first ++ e.allPairs.drop (e.first + e.count)
def InteriorEdge.oldF (e : InteriorEdge) : List Program := [e.left.leaveF, e.right.enterF, e.right.routeF]
def InteriorEdge.oldR (e : InteriorEdge) : List Program := [e.right.routeR, e.right.enterR, e.left.leaveR]

def interiorEdges : List InteriorEdge :=
  [⟨.short 0, .short 1, 225, 7⟩, ⟨.short 1, .short 2, 217, 8⟩,
   ⟨.short 2, .short 3, 210, 7⟩, ⟨.short 3, .short 4, 202, 8⟩,
   ⟨.short 4, .short 5, 195, 7⟩, ⟨.short 5, .short 6, 187, 8⟩,
   ⟨.short 6, .short 7, 180, 7⟩, ⟨.short 7, .wide 0, 172, 10⟩,
   ⟨.wide 0, .wide 1, 162, 10⟩, ⟨.wide 1, .wide 2, 152, 10⟩,
   ⟨.wide 2, .wide 3, 142, 10⟩, ⟨.wide 3, .wide 4, 132, 10⟩,
   ⟨.wide 4, .wide 5, 122, 10⟩, ⟨.wide 5, .wide 6, 112, 10⟩,
   ⟨.wide 6, .wide 7, 102, 10⟩, ⟨.wide 7, .wide 8, 92, 10⟩,
   ⟨.wide 8, .wide 9, 82, 10⟩, ⟨.wide 9, .end15 0, 72, 8⟩,
   ⟨.end15 0, .end15 1, 65, 7⟩, ⟨.end15 1, .end15 2, 57, 8⟩,
   ⟨.end15 2, .end15 3, 50, 7⟩]

theorem interior_sum : (interiorEdges.map InteriorEdge.count).sum = 182 := by decide
theorem interior_sum_reverse : (interiorEdges.reverse.map InteriorEdge.count).sum = 182 := by decide

theorem interior_list_rel {α : Type} (xs : List α) (p q : α → List Program) (price : α → Nat)
    (h : ∀ x ∈ xs, LRel (price x) (p x) (q x)) :
    LRel (xs.map price).sum (xs.flatMap p) (xs.flatMap q) := by
  induction xs with
  | nil => exact LRel.refl []
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
    exact LRel.app (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))


private def fClose (e : InteriorEdge) : Program := GateMirror.forward e.left.close
private def fBefore (e : InteriorEdge) : List (Wire × Wire) := e.allPairs.take e.first
private def fAfter (e : InteriorEdge) : List (Wire × Wire) := e.allPairs.drop (e.first + e.count)
private def fCut (e : InteriorEdge) : Nat := e.left.leaveF.length - (fClose e).length - 3 * e.count
private def fHead (e : InteriorEdge) : Program := e.left.leaveF.take (fCut e)
private def fTail (e : InteriorEdge) : Program := e.right.routeF.drop (3 * e.allPairs.length)
private def fMiddle (e : InteriorEdge) : Program := fClose e ++ e.right.enterF
private def fShared (e : InteriorEdge) : Program := e.loPairs.flatMap (fR e.r)
private def fOther (e : InteriorEdge) : Program := passT e.r e.otherPairs
private def fFused (e : InteriorEdge) : Program := [.CX e.c e.r] ++ fE e.r e.loPairs ++ [.CX e.c e.r]

def InteriorEdge.newF (e : InteriorEdge) : List Program :=
  [fHead e ++ (fFused e ++ fClose e), e.right.enterF, fOther e ++ fTail e]

private def fOldCore (e : InteriorEdge) : Program := fE e.c e.loPairs ++ passT e.r e.allPairs
private def fNewCore (e : InteriorEdge) : Program := fFused e ++ fOther e

private def fTargets (p : Program) : Program := p.map fun i => Instr.X (tgt i)

private theorem fTargets_wires (p : Program) :
    wires (fTargets p) = ECDSAAdd.Arithmetic.BoundaryCommute.basisWrites p := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    change wires (Instr.X (tgt i) :: fTargets p) = _
    cases i <;>
      simp [wires, Instr.wires, ECDSAAdd.Arithmetic.BoundaryCommute.basisWrites, tgt, ih]

private def fAvoid (p q : Program) : Prop :=
  (MixedFredCut425.wl p).all (fun x => !(StairLoan.maskOf (MixedFredCut425.wl q)).testBit x) = true

private instance (p q : Program) : Decidable (fAvoid p q) := by
  unfold fAvoid
  infer_instance

private def fStable (p q : Program) : Prop := fAvoid p (fTargets q) ∧ fAvoid q (fTargets p)

private instance (p q : Program) : Decidable (fStable p q) := by
  unfold fStable
  infer_instance

private theorem fStable_swap (p q : Program) (hp : GateOnly p) (h : fStable p q) :
    Eqv (p ++ q) (q ++ p) := by
  have pRead := disj_mask p (fTargets q) h.1
  have qRead := disj_mask q (fTargets p) h.2
  rw [fTargets_wires] at pRead qRead
  exact fun m s => ECDSAAdd.Arithmetic.BoundaryCommute.run_append_commute_of_writes
    p q m s (gate_mc hp) pRead qRead

private def fRouteFacts (e : InteriorEdge) : Prop :=
  e.allPairs = fBefore e ++ (e.loPairs ++ fAfter e) ∧
  StairLoan.nodupMask ([e.r] ++ pw e.allPairs) 0 = true ∧
  StairLoan.nodupMask ([e.r] ++ pw e.otherPairs) 0 = true ∧
  fStable (fShared e) ((fAfter e).flatMap (fR e.r)) ∧
  fStable (fShared e) (fOther e)

private instance (e : InteriorEdge) : Decidable (fRouteFacts e) := by
  unfold fRouteFacts
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fRouteChecked : interiorEdges.all (fun e => decide (fRouteFacts e)) = true := by
  decide +kernel

private theorem fRouteFacts_of (e : InteriorEdge) (he : e ∈ interiorEdges) : fRouteFacts e :=
  of_decide_eq_true (List.all_eq_true.mp fRouteChecked e he)

private theorem fGateShared (e : InteriorEdge) : GateOnly (fShared e) := gate_csl _ _
private theorem fGateOther (e : InteriorEdge) : GateOnly (fOther e) := gate_passT _ _

theorem interior_route_partition (e : InteriorEdge) (he : e ∈ interiorEdges) :
    Eqv (passT e.r e.allPairs) (passT e.r e.otherPairs ++ e.loPairs.flatMap (fR e.r)) := by
  obtain ⟨hsplit, hall, hother, hstable, _⟩ := fRouteFacts_of e he
  have hAllSeq : Eqv (passT e.r e.allPairs)
      ((fBefore e).flatMap (fR e.r) ++ (fShared e ++ (fAfter e).flatMap (fR e.r))) := by
    have h := passT_seq e.r e.allPairs (StairLoan.nodup_of_mask _ hall)
    have h' : e.allPairs.flatMap (fR e.r) =
        (fBefore e).flatMap (fR e.r) ++ (fShared e ++ (fAfter e).flatMap (fR e.r)) := by
      conv_lhs => rw [hsplit]
      simp only [List.flatMap_append, fShared]
    rw [h'] at h
    exact h
  have hOtherSeq : Eqv (fOther e)
      ((fBefore e).flatMap (fR e.r) ++ (fAfter e).flatMap (fR e.r)) := by
    simpa only [fOther, InteriorEdge.otherPairs, List.flatMap_append, fBefore, fAfter] using
      passT_seq e.r e.otherPairs (StairLoan.nodup_of_mask _ hother)
  have hMove := fStable_swap _ _ (fGateShared e) hstable
  have hStep : Eqv ((fBefore e).flatMap (fR e.r) ++ ((fAfter e).flatMap (fR e.r) ++ fShared e))
      (fOther e ++ fShared e) := by
    simpa only [List.append_assoc] using Eqv.appL (Q := fShared e) hOtherSeq.symm
      (gate_app.mpr ⟨gate_csl _ _, gate_csl _ _⟩) (fGateOther e)
  exact hAllSeq.trans ((Eqv.appR hMove).trans hStep)

private theorem fRoute_first (e : InteriorEdge) (he : e ∈ interiorEdges) :
    Eqv (passT e.r e.allPairs) (fShared e ++ fOther e) :=
  (interior_route_partition e he).trans (fStable_swap _ _ (fGateShared e) (fRouteFacts_of e he).2.2.2.2).symm

private def fShapeFacts (e : InteriorEdge) : Prop :=
  ((e.left.leaveF.drop (fCut e)).take (3 * e.count) = fE e.c e.loPairs) ∧
  e.left.leaveF.drop (fCut e + 3 * e.count) = fClose e ∧
  e.right.routeF.take (3 * e.allPairs.length) = passT e.r e.allPairs ∧
  StairLoan.nodupMask ([e.c, e.r] ++ pw e.loPairs) 0 = true ∧
  fAvoid (fShared e) (fMiddle e)

private def fPreCRT : InteriorWindow → Program
  | .short j => if j.val = 7 then GateMirror.forward (CRTBarrel.before 150) ++ CRTBarrel.barrel 150 false
      else GateMirror.forward (CRTBarrel.before (start j)) ++ CRTBarrel.barrel (start j) false
  | .wide j => GateMirror.forward (WideSelectorNormalized.beforeRow (start20 j)) ++ barrel20 (start20 j) false
  | .end15 j => GateMirror.forward (beforeRow15E (start15E j)) ++ barrel15E (start15E j) false

private def fPostCRT : InteriorWindow → Program
  | .short j => if j.val = 7 then GateMirror.forward afterRow150
      else GateMirror.forward (CRTBarrel.afterPart (start j))
  | .wide j => GateMirror.forward (WideSelectorNormalized.afterRow (start20 j))
  | .end15 j => GateMirror.forward (afterRow15E (start15E j))

private def fDiscard : InteriorWindow → Program
  | .short j => if j.val = 7 then MixedFredCut425.Eblk150 else MixedFredCut425.Eblk15 (start j)
  | .wide j => MixedFredCut425.Eblk20 (start20 j)
  | .end15 j => MixedFredCut425.Eblk15E (start15E j)

private def fLeftOK : InteriorWindow → Prop
  | .short j => j.val ≤ 24
  | .wide _ => True
  | .end15 _ => True

private instance (w : InteriorWindow) : Decidable (fLeftOK w) := by cases w <;> unfold fLeftOK <;> infer_instance

private def fRawLeave : InteriorWindow → Program
  | .short j => if j.val = 7 then leave150To20Red else CRTBarrel.leave j
  | .wide j => leaveP20Red j
  | .end15 j => leaveP15E j

attribute [local irreducible] GateMirror.forward CRTBarrel.barrel barrel20 barrel15E in
private theorem fRawMatches (w : InteriorWindow) (ok : fLeftOK w) :
    fPreCRT w ++ fPostCRT w = fRawLeave w := by
  cases w with
  | short j =>
    change j.val ≤ 24 at ok
    by_cases h : j.val = 7
    · rw [fRawLeave, if_pos h, fPreCRT, fPostCRT, if_pos h, if_pos h, leave150To20Red]
    · simp only [fRawLeave, fPreCRT, fPostCRT, if_neg h, CRTBarrel.leave, if_pos ok, List.append_assoc]
  | wide j =>
    rw [fRawLeave, fPreCRT, fPostCRT, leaveP20Red]
  | end15 j =>
    rw [fRawLeave, fPreCRT, fPostCRT, leaveP15E]


attribute [local irreducible] CRTBarrel.leave leave150To20Red leaveP20Red GateMirror.forward
  leaveP15E Shadow7.leaveClose leaveClose150To20 leaveClose20 leaveClose15E in
private theorem fApplyCut (w : InteriorWindow) (ok : fLeftOK w) (p : Program)
    (h : fRawLeave w = p ++ (fDiscard w ++ GateMirror.forward w.close)) :
    w.leaveF = p ++ GateMirror.forward w.close := by
  cases w with
  | short j =>
    change j.val ≤ 24 at ok
    by_cases hit : j.val = 7
    · have raw : leave150To20Red = p ++ (MixedFredCut425.Eblk150 ++ GateMirror.forward leaveClose150To20) := by
        simpa only [fRawLeave, fDiscard, InteriorWindow.close, if_pos hit] using h
      simpa only [InteriorWindow.leaveF, InteriorWindow.close, if_pos hit] using MixedFredCut425.leave150C_eq p raw
    · have raw : CRTBarrel.leave j = p ++ (MixedFredCut425.Eblk15 (start j) ++ GateMirror.forward (Shadow7.leaveClose (start j))) := by
        simpa only [fRawLeave, fDiscard, InteriorWindow.close, if_neg hit] using h
      simpa only [InteriorWindow.leaveF, InteriorWindow.close, if_neg hit] using MixedFredCut425.leave15C_eq j ok p raw
  | wide j =>
    have raw : leaveP20Red j = p ++ (MixedFredCut425.Eblk20 (start20 j) ++ GateMirror.forward (leaveClose20 (start20 j))) := by
      simpa only [fRawLeave, fDiscard, InteriorWindow.close] using h
    simpa only [InteriorWindow.leaveF, InteriorWindow.close] using MixedFredCut425.leave20C_eq j p raw
  | end15 j =>
    have raw : leaveP15E j = p ++ (MixedFredCut425.Eblk15E (start15E j) ++ GateMirror.forward (leaveClose15E (start15E j))) := by
      simpa only [fRawLeave, fDiscard, InteriorWindow.close] using h
    simpa only [InteriorWindow.leaveF, InteriorWindow.close] using MixedFredCut425.leave15EC_eq j p raw

private def fLowProgram : InteriorWindow → Program
  | .short j => if j.val = 7 then GateMirror.forward leaveLowClose150
      else GateMirror.forward (Shadow7.leaveLowClose (start j))
  | .wide j => GateMirror.forward (leaveLowClose20 (start20 j))
  | .end15 j => GateMirror.forward (leaveLowClose15E (start15E j))

set_option linter.unusedSimpArgs false in
/-- Expose the low and closing programs without evaluating the earlier arithmetic. -/
private theorem fPostHasLow (w : InteriorWindow) :
    ∃ p, fPostCRT w = p ++ (fLowProgram w ++ GateMirror.forward w.close) := by
  cases w with
  | short j =>
    by_cases hit : j.val = 7
    · let top := Shadow7.a0P 150 + lows150 - 2
      refine ⟨GateMirror.forward (tailD0_150 ++ tailD1S150 ++ [.cx (Shadow7.e0P 150 + 4) 1559] ++
        tailE0_150 ++ [.cx top 1559] ++ chainMid150S ++ [.cx top 1559] ++
        (lowPre150 ++ (lowNew150 ++ lowPost150))), ?_⟩
      simp only [fPostCRT, fLowProgram, InteriorWindow.close, if_pos hit, afterRow150, tailE1_150S, top,
        GateMirror.forward, List.map_append, List.append_assoc]
    · let s := start j
      refine ⟨GateMirror.forward (DeadJoin.lowPreAll7 s ++ (DeadJoin.lowNew7 s ++ DeadJoin.lowPost7 s)), ?_⟩
      simp only [fPostCRT, fLowProgram, InteriorWindow.close, if_neg hit, CRTBarrel.afterPart, DeadJoin.after7S_low,
        DeadJoin.lowEnd7, s, GateMirror.forward, List.map_append, List.append_assoc]
  | wide j =>
    let s := start20 j
    let top := a0P20 s + lowsP20 s - 2
    refine ⟨GateMirror.forward (WideSelectorNormalized.tailD0 s ++ WideSelectorNormalized.tailD1 s ++
      [.cx (e0P20 s + 4) 1559] ++ tailE0_20 s ++ [.cx top 1559] ++ WideSelectorNormalized.chainMidS s ++
      [.cx top 1559] ++ (lowPre20 s ++ (lowNew20 s ++ lowPost20 s))), ?_⟩
    simp only [fPostCRT, fLowProgram, InteriorWindow.close, WideSelectorNormalized.afterRow, tailE1_20S,
      s, top, GateMirror.forward, List.map_append, List.append_assoc]
  | end15 j =>
    let s := start15E j
    let L := lows15E s
    let top := a015E s + L - 2
    let H := liveW15E s - L
    let hi := (List.range H).map fun i => bankW15E s (L + i)
    let seq2 := (List.range (L - 1)).map (b015E s - 1 + ·)
    refine ⟨GateMirror.forward (tailD0_15E s ++ tailD1_15ESel s ++ [.cx (e015E s + 4) 1559] ++ tailE0_15E s ++
      [.cx top 1559] ++ chainMid15E s ++ [.cx top 1559] ++
      (Partial.xsG hi.reverse ++ [.x top, .x 1558, .make 1556 1557 1558, .x 1558] ++ Partial.xsG seq2 ++
       Partial.chainG (1558 + ·) (b015E s - 1 + ·) [.cx (1558 + (L - 1)) 1556, .x 1556] 0 (L - 1) ++
       Partial.xsG seq2.reverse ++ [.x 1558])), ?_⟩
    simp only [fPostCRT, fLowProgram, InteriorWindow.close, afterRow15E, tailE1_15E,
      s, L, top, H, hi, seq2, GateMirror.forward, List.map_append, List.append_assoc]

private def fLowCut (e : InteriorEdge) : Nat :=
  (fLowProgram e.left).length - 6 - 3 * e.count

private def fLowFacts (e : InteriorEdge) : Prop :=
  fLeftOK e.left ∧ (fE e.c e.loPairs).length = 3 * e.count ∧ (fDiscard e.left).length = 6 ∧
  (fLowProgram e.left).drop (fLowCut e) = fE e.c e.loPairs ++ fDiscard e.left

private instance (e : InteriorEdge) : Decidable (fLowFacts e) := by unfold fLowFacts; infer_instance

set_option maxRecDepth 100000 in
/-- The deciding expression has neither a CRT program nor a closing program. -/
private theorem fLowChecked : interiorEdges.all (fun e => decide (fLowFacts e)) = true := by
  decide +kernel

private theorem fLowTransfer (e : InteriorEdge) (h : fLowFacts e) :
    ∃ p : Program, e.left.leaveF = p ++ (fE e.c e.loPairs ++ fClose e) := by
  obtain ⟨ok, _, _, low⟩ := h
  obtain ⟨postPrefix, post⟩ := fPostHasLow e.left
  let p := fPreCRT e.left ++ (postPrefix ++ (fLowProgram e.left).take (fLowCut e))
  have lowSplit : fLowProgram e.left =
      (fLowProgram e.left).take (fLowCut e) ++ (fE e.c e.loPairs ++ fDiscard e.left) := by
    have cut := List.take_append_drop (fLowCut e) (fLowProgram e.left)
    rw [low] at cut
    exact cut.symm
  have before : fPreCRT e.left ++ fPostCRT e.left =
      (p ++ fE e.c e.loPairs) ++ (fDiscard e.left ++ fClose e) := by
    rw [post, lowSplit]
    simp only [p, fClose, List.append_assoc]
  have hRaw := (fRawMatches e.left ok).symm.trans before
  refine ⟨p, (fApplyCut e.left ok (p ++ fE e.c e.loPairs) hRaw).trans ?_⟩
  exact List.append_assoc p (fE e.c e.loPairs) (fClose e)

/-- These are the first two fields of the original forward shape certificate. -/
theorem forward_leave_body (e : InteriorEdge) (he : e ∈ interiorEdges) :
    ((e.left.leaveF.drop (fCut e)).take (3 * e.count) = fE e.c e.loPairs) ∧
    e.left.leaveF.drop (fCut e + 3 * e.count) = fClose e := by
  have facts : fLowFacts e := of_decide_eq_true (List.all_eq_true.mp fLowChecked e he)
  obtain ⟨p, shape⟩ := fLowTransfer e facts
  have keptLen := facts.2.1
  have cut : fCut e = p.length := by
    simp only [fCut, shape, List.length_append, keptLen]
    omega
  constructor
  · rw [cut, shape, List.drop_left' rfl, ← keptLen]
    exact List.take_left' rfl
  · rw [cut, shape, ← List.append_assoc, ← keptLen, ← List.length_append, List.drop_left' rfl]

private def fNextFacts (e : InteriorEdge) : Prop :=
  e.right.routeF.take (3 * e.allPairs.length) = passT e.r e.allPairs ∧
  StairLoan.nodupMask ([e.c, e.r] ++ pw e.loPairs) 0 = true ∧
  fAvoid (fShared e) (fMiddle e)

private instance (e : InteriorEdge) : Decidable (fNextFacts e) := by unfold fNextFacts; infer_instance

set_option maxRecDepth 100000 in
private theorem fNextChecked : interiorEdges.all (fun e => decide (fNextFacts e)) = true := by
  decide +kernel

theorem forward_route_frame (e : InteriorEdge) (he : e ∈ interiorEdges) : fNextFacts e :=
  of_decide_eq_true (List.all_eq_true.mp fNextChecked e he)

private theorem fShapeFacts_of (e : InteriorEdge) (he : e ∈ interiorEdges) : fShapeFacts e := by
  obtain ⟨kept, close⟩ := forward_leave_body e he
  obtain ⟨route, distinct, frame⟩ := forward_route_frame e he
  exact ⟨kept, close, route, distinct, frame⟩

private theorem fOld_flat (e : InteriorEdge) (he : e ∈ interiorEdges) :
    e.oldF.flatten = fHead e ++ (fE e.c e.loPairs ++ (fMiddle e ++ (passT e.r e.allPairs ++ fTail e))) := by
  obtain ⟨hex, hclose, hroute, _, _⟩ := fShapeFacts_of e he
  have hLeave : e.left.leaveF = fHead e ++ (fE e.c e.loPairs ++ fClose e) := by
    have h := List.take_append_drop (3 * e.count) (e.left.leaveF.drop (fCut e))
    rw [hex, List.drop_drop, hclose] at h
    exact (List.take_append_drop (fCut e) e.left.leaveF).symm.trans
      (congrArg (fun p => fHead e ++ p) h.symm)
  have hRoute : e.right.routeF = passT e.r e.allPairs ++ fTail e := by
    have h := List.take_append_drop (3 * e.allPairs.length) e.right.routeF
    rw [hroute] at h
    exact h.symm
  simp only [InteriorEdge.oldF, List.flatten_cons, List.flatten_nil, List.append_nil,
    hLeave, hRoute, fMiddle, List.append_assoc]

private theorem fNew_flat (e : InteriorEdge) :
    e.newF.flatten = fHead e ++ (fFused e ++ (fMiddle e ++ (fOther e ++ fTail e))) := by
  simp only [InteriorEdge.newF, List.flatten_cons, List.flatten_nil, List.append_nil,
    fMiddle, List.append_assoc]

private theorem fGateFused (e : InteriorEdge) : GateOnly (fFused e) := by
  have hc : GateOnly [.CX e.c e.r] := by
    intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    rfl
  exact gate_app.mpr ⟨gate_app.mpr ⟨hc, gate_ce _ _⟩, hc⟩

private theorem fRun (e : InteriorEdge) (he : e ∈ interiorEdges) : Eqv e.newF.flatten e.oldF.flatten := by
  rw [fOld_flat e he, fNew_flat]
  have hr : Eqv (passT e.r e.allPairs ++ fTail e) (fShared e ++ (fOther e ++ fTail e)) := by
    simpa only [List.append_assoc] using Eqv.appL (Q := fTail e) (fRoute_first e he)
      (gate_passT _ _) (gate_app.mpr ⟨fGateShared e, fGateOther e⟩)
  have hm : Eqv (fMiddle e ++ (fShared e ++ (fOther e ++ fTail e)))
      (fShared e ++ (fMiddle e ++ (fOther e ++ fTail e))) := by
    have h := eqv_comm_disj (fShared e) (fMiddle e) (gate_mc (fGateShared e))
      (disj_mask _ _ (fShapeFacts_of e he).2.2.2.2)
    have hc : measurementCount (fMiddle e ++ fShared e) = measurementCount (fShared e ++ fMiddle e) := by
      simp only [measurementCount_append, Nat.add_comm]
    simpa only [List.append_assoc] using Eqv.appLm (Q := fOther e ++ fTail e) h.symm hc
  have hf : Eqv (fE e.c e.loPairs ++ (fShared e ++ (fMiddle e ++ (fOther e ++ fTail e))))
      (fFused e ++ (fMiddle e ++ (fOther e ++ fTail e))) := by
    have hg := merge_fwd e.c e.r e.loPairs
      (StairLoan.nodup_of_mask _ (fShapeFacts_of e he).2.2.2.1)
    simpa only [List.append_assoc] using
      Eqv.appL (P := fE e.c e.loPairs ++ fShared e) (P' := fFused e)
        (Q := fMiddle e ++ (fOther e ++ fTail e)) hg
        (gate_app.mpr ⟨gate_ce _ _, fGateShared e⟩) (fGateFused e)
  exact (Eqv.appR ((Eqv.appR (Eqv.appR hr)).trans ((Eqv.appR hm).trans hf))).symm

private def fCostFacts (e : InteriorEdge) : Prop :=
  toffoliCount (fNewCore e) + e.count = toffoliCount (fOldCore e) ∧
  gateSlots (fNewCore e) + (3 * e.count - 2) = gateSlots (fOldCore e) ∧
  (MixedFredCut425.wl (fNewCore e)).all
    (fun q => (StairLoan.maskOf (MixedFredCut425.wl (fOldCore e))).testBit q) = true ∧
  (fNewCore e).all physicalGateCheck = true

private instance (e : InteriorEdge) : Decidable (fCostFacts e) := by
  unfold fCostFacts
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem fCostChecked : interiorEdges.all (fun e => decide (fCostFacts e)) = true := by
  decide +kernel

private theorem fCostFacts_of (e : InteriorEdge) (he : e ∈ interiorEdges) : fCostFacts e :=
  of_decide_eq_true (List.all_eq_true.mp fCostChecked e he)

theorem interior_localF_slots (e : InteriorEdge) (he : e ∈ interiorEdges) :
    gateSlots e.newF.flatten + (3 * e.count - 2) = gateSlots e.oldF.flatten := by
  rw [fNew_flat, fOld_flat e he]
  have h := (fCostFacts_of e he).2.1
  simp only [fOldCore, fNewCore, gateSlots_append] at h
  simp only [gateSlots_append]
  omega

theorem interior_localF (e : InteriorEdge) (he : e ∈ interiorEdges) :
    LRel e.count e.newF e.oldF := by
  refine ⟨fRun e he, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fNew_flat, fOld_flat e he]
    simp only [measurementCount_append, gate_mc (fGateFused e), gate_mc (fGateOther e),
      gate_mc (gate_ce e.c e.loPairs), gate_mc (gate_passT e.r e.allPairs)]
  · rw [fNew_flat, fOld_flat e he]
    have h := (fCostFacts_of e he).1
    simp only [fOldCore, fNewCore, toffoliCount_append] at h
    simp only [toffoliCount_append]
    omega
  · rw [fNew_flat, fOld_flat e he]
    have hs := sub_mask _ _ (fCostFacts_of e he).2.2.1
    have newEq :
        wires (fHead e ++ (fFused e ++ (fMiddle e ++ (fOther e ++ fTail e)))) =
        (wires (fHead e) ∪ wires (fMiddle e) ∪ wires (fTail e)) ∪ wires (fNewCore e) := by
      simp only [fNewCore, wires_append]
      ac_rfl
    have oldEq :
        wires (fHead e ++ (fE e.c e.loPairs ++ (fMiddle e ++ (passT e.r e.allPairs ++ fTail e)))) =
        (wires (fHead e) ∪ wires (fMiddle e) ∪ wires (fTail e)) ∪ wires (fOldCore e) := by
      simp only [fOldCore, wires_append]
      ac_rfl
    rw [newEq, oldEq]
    exact Finset.union_subset_union (Finset.Subset.refl _) hs
  · have h := interior_localF_slots e he
    omega
  · rw [fNew_flat, fOld_flat e he]
    intro h
    have hp := phys_of_all _ (fCostFacts_of e he).2.2.2
    simp only [fNewCore, gatePhysical_append] at hp
    simp only [gatePhysical_append] at h ⊢
    exact ⟨h.1, hp.1, h.2.2.1, hp.2, h.2.2.2.2⟩




def interiorPrefixF (d : Bool) : List Program :=
  [MixedFredCut425.portalC 45, e15 MixedWindow.j0, r15 MixedWindow.j0, MixedWindow.packW d 45 45,
   Shadow7.routed MixedWindow.j0 1 14]

def interiorBodyF (d : Bool) : InteriorWindow → List Program
  | .short j =>
    [MixedWindow.packW d (start j) (start j - 10),
     Shadow7.archiveLoadP ⟨j.val - 1, by have := j.isLt; omega⟩ d, Shadow7.routed j 1 14]
  | .wide j =>
    let s := start20 j
    if j.val = 0 then
      [MixedWindow.packW d 165 155, archiveLoad150To20 d, routed20 j 1 19]
    else
      [MixedWindow.packW d s (s - 15), MixedWindow.packW d s (s - 10),
       archiveLoadP20 ⟨j.val - 1, by have := j.isLt; omega⟩ d, routed20 j 1 19]
  | .end15 j =>
    let s := start15E j
    if j.val = 0 then
      [MixedWindow.packW d 365 350, MixedWindow.packW d 365 355, archiveLoadP20 k9 d, routed15E j 1 14]
    else
      [MixedWindow.packW d s (s - 10),
       archiveLoadP15E ⟨j.val - 1, by have := j.isLt; omega⟩ d, routed15E j 1 14]

def interiorFC (d : Bool) : List Program :=
  interiorPrefixF d ++
    (interiorEdges.flatMap (fun e => e.newF ++ interiorBodyF d e.right) ++ forwardSuffixX d)

private theorem leaveF_short (j : Fin 26) (h : j.val ≠ 7) :
    (InteriorWindow.short j).leaveF = MixedFredCut425.leave15C j := if_neg h

private theorem leaveF_seven : (InteriorWindow.short 7).leaveF = MixedFredCut425.leave150C :=
  (if_pos (show (7 : Fin 26).val = 7 by decide) :
    (if (7 : Fin 26).val = 7 then MixedFredCut425.leave150C else MixedFredCut425.leave15C 7) =
      MixedFredCut425.leave150C)

theorem interiorF_old (d : Bool) : forwardLCX d =
    interiorPrefixF d ++
      (interiorEdges.flatMap (fun e => e.oldF ++ interiorBodyF d e.right) ++ forwardSuffixX d) := by
  simp only [interiorEdges, List.flatMap_cons, List.flatMap_nil, InteriorEdge.oldF]
  rw [leaveF_short 0 (by decide), leaveF_short 1 (by decide), leaveF_short 2 (by decide), leaveF_short 3 (by decide),
    leaveF_short 4 (by decide), leaveF_short 5 (by decide), leaveF_short 6 (by decide), leaveF_seven]
  rfl

theorem interiorF_rel (d : Bool) : LRel 182 (interiorFC d) (forwardLCX d) := by
  rw [interiorF_old d]
  unfold interiorFC
  have mid := interior_list_rel interiorEdges
    (fun e => e.newF ++ interiorBodyF d e.right)
    (fun e => e.oldF ++ interiorBodyF d e.right) InteriorEdge.count
    (fun e he => (interior_localF e he).app (LRel.refl (interiorBodyF d e.right)))
  rw [interior_sum] at mid
  exact (LRel.refl (interiorPrefixF d)).app (mid.app (LRel.refl (forwardSuffixX d)))

def forward (d : Bool) : Program := (interiorFC d).flatten

theorem fwdRel (d : Bool) : Rel (if d then 316 else 270) (forward d) (MixedWindow425.forward425Cut d) := by
  cases d
  · exact (Rel.trans (interiorF_rel false) (forward_relX false)).cast (by decide)
  · exact (Rel.trans (interiorF_rel true) (forward_relX true)).cast (by decide)

/-! ### Reverse interior edges (`182 T` in one clean `interior_list_rel` pass) -/

private theorem restR_suffix (P S : Program) (n : Nat) (hS : S.length = 3 * n) :
    restR (P ++ S) n = restR S n := by
  have e0 : (P ++ S).length = P.length + S.length := by simp only [List.length_append]
  have h4 : (P ++ S).drop ((P ++ S).length - 3 * n) = S.drop (S.length - 3 * n) := by
    rw [e0, show P.length + S.length - 3 * n = P.length + (S.length - 3 * n) by omega, drop_suf]
  have h5 : (P ++ S).drop ((P ++ S).length - 2 * n) = S.drop (S.length - 2 * n) := by
    rw [e0, show P.length + S.length - 2 * n = P.length + (S.length - 2 * n) by omega, drop_suf]
  have h6 : (P ++ S).drop ((P ++ S).length - n) = S.drop (S.length - n) := by
    rw [e0, show P.length + S.length - n = P.length + (S.length - n) by omega, drop_suf]
  unfold restR; rw [h4, h5, h6]

private theorem routeSuffix15 (e : InteriorEdge) (j : Fin 26) (hr : e.right = .short j)
    (hlen : (sw15 j).length = 3 * nP15 j) (hs : restR (sw15 j) (nP15 j) = passT e.r e.allPairs) :
    restR e.right.baseR e.right.n = passT e.r e.allPairs := by
  obtain ⟨P, hP⟩ := unrouted15_split j
  have hb : restR e.right.baseR e.right.n = restR (Shadow7.unrouted j 0 1) (nP15 j) := by rw [hr]; rfl
  rw [hb, hP, restR_suffix P _ _ hlen]; exact hs

private theorem routeSuffix20 (e : InteriorEdge) (j : Fin 10) (hr : e.right = .wide j)
    (hlen : (sw20 j).length = 3 * nP20 j) (hs : restR (sw20 j) (nP20 j) = passT e.r e.allPairs) :
    restR e.right.baseR e.right.n = passT e.r e.allPairs := by
  obtain ⟨P, hP⟩ := unrouted20_split j
  have hb : restR e.right.baseR e.right.n = restR (unrouted20 j 0 1) (nP20 j) := by rw [hr]; rfl
  rw [hb, hP, restR_suffix P _ _ hlen]; exact hs

private theorem routeSuffix15E (e : InteriorEdge) (j : Fin 5) (hr : e.right = .end15 j)
    (hlen : (sw15E j).length = 3 * nP15E j) (hs : restR (sw15E j) (nP15E j) = passT e.r e.allPairs) :
    restR e.right.baseR e.right.n = passT e.r e.allPairs := by
  obtain ⟨P, hP⟩ := unrouted15E_split j
  have hb : restR e.right.baseR e.right.n = restR (unrouted15E j 0 1) (nP15E j) := by rw [hr]; rfl
  rw [hb, hP, restR_suffix P _ _ hlen]; exact hs

private def InteriorEdge.closeR (e : InteriorEdge) : Program := GateMirror.inverse e.left.close
private def InteriorEdge.swapR (e : InteriorEdge) : Program := fE e.c e.loPairs.reverse
private def InteriorEdge.leaveTailR (e : InteriorEdge) : Program :=
  e.left.leaveR.drop (e.closeR.length + 3 * e.count)
private def InteriorEdge.routeHeadR (e : InteriorEdge) : Program :=
  e.right.baseR.take (e.right.baseR.length - 3 * e.right.n)
private def InteriorEdge.interiorMidR (e : InteriorEdge) : Program := e.right.enterR ++ e.closeR
private def InteriorEdge.mergeR (e : InteriorEdge) : Program :=
  [.CX e.c e.r] ++ fE e.r e.loPairs ++ [.CX e.c e.r]
private def InteriorEdge.replacedR (e : InteriorEdge) : Program := passT e.r e.otherPairs ++ e.mergeR
private def InteriorEdge.newR (e : InteriorEdge) : List Program :=
  [e.routeHeadR ++ e.replacedR, e.right.enterR, e.closeR ++ e.leaveTailR]
private def reverseSlotSaving (e : InteriorEdge) : Nat := 3 * e.count - 2

private structure ReverseLowerFacts (e : InteriorEdge) : Prop where
  leavePrefix : e.left.leaveR.take (e.closeR.length + 3 * e.count) = e.closeR ++ e.swapR
  routeSuffix : restR e.right.baseR e.right.n = passT e.r e.allPairs
  leaveDistinct : StairLoan.nodupMask ([e.c] ++ pw e.loPairs) 0 = true
  bothDistinct : StairLoan.nodupMask ([e.c, e.r] ++ pw e.loPairs) 0 = true
  stable : fStable e.swapR e.interiorMidR
  measurements : measurementCount e.replacedR = 0
  toffolis : toffoliCount e.replacedR + e.count = toffoliCount (passT e.r e.allPairs ++ e.swapR)
  slots : gateSlots e.replacedR + reverseSlotSaving e = gateSlots (passT e.r e.allPairs ++ e.swapR)
  support : (MixedFredCut425.wl e.replacedR).all
    (fun q => (StairLoan.maskOf (MixedFredCut425.wl (passT e.r e.allPairs ++ e.swapR))).testBit q) = true
  physical : e.replacedR.all physicalGateCheck = true

private theorem reverseLowerOld (e : InteriorEdge) (h : ReverseLowerFacts e) :
    e.oldR.flatten =
      e.routeHeadR ++ (passT e.r e.allPairs ++ (e.interiorMidR ++ (e.swapR ++ e.leaveTailR))) := by
  have route : e.right.routeR = e.routeHeadR ++ restR e.right.baseR e.right.n := by
    unfold InteriorEdge.routeHeadR; cases e.right <;> rfl
  rw [h.routeSuffix] at route
  have leave : e.left.leaveR = (e.closeR ++ e.swapR) ++ e.leaveTailR := by
    rw [← h.leavePrefix]; exact (List.take_append_drop _ _).symm
  simp only [InteriorEdge.oldR, InteriorEdge.interiorMidR, List.flatten_cons, List.flatten_nil,
    List.append_nil, route, leave, List.append_assoc]

private theorem reverseLowerNew (e : InteriorEdge) :
    e.newR.flatten = e.routeHeadR ++ (e.replacedR ++ (e.interiorMidR ++ e.leaveTailR)) := by
  simp only [InteriorEdge.newR, InteriorEdge.interiorMidR, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

private theorem reverseLowerRun (e : InteriorEdge) (he : e ∈ interiorEdges) (h : ReverseLowerFacts e) :
    Eqv e.newR.flatten e.oldR.flatten := by
  rw [reverseLowerNew, reverseLowerOld e h]
  have gSwap : GateOnly e.swapR := gate_ce _ _
  have gFused : GateOnly e.mergeR := by
    have gC : GateOnly [.CX e.c e.r] := by intro i hi; simp only [List.mem_singleton] at hi; subst i; rfl
    exact gate_app.mpr ⟨gate_app.mpr ⟨gC, gate_ce _ _⟩, gC⟩
  have hPart := interior_route_partition e he
  have hSwapMove : Eqv (e.interiorMidR ++ (e.swapR ++ e.leaveTailR))
      (e.swapR ++ (e.interiorMidR ++ e.leaveTailR)) := by
    have hcomm := (fStable_swap e.swapR e.interiorMidR gSwap h.stable).symm
    have hmc : measurementCount (e.interiorMidR ++ e.swapR) = measurementCount (e.swapR ++ e.interiorMidR) := by
      simp only [measurementCount_append, Nat.add_comm]
    simpa only [List.append_assoc] using Eqv.appLm (Q := e.leaveTailR) hcomm hmc
  have hRev := fE_rev e.c e.loPairs (StairLoan.nodup_of_mask _ h.leaveDistinct)
  have hMerge := merge_rev e.c e.r e.loPairs (StairLoan.nodup_of_mask _ h.bothDistinct)
  have hStep : Eqv (passT e.r e.allPairs ++ (e.interiorMidR ++ (e.swapR ++ e.leaveTailR)))
      (e.replacedR ++ (e.interiorMidR ++ e.leaveTailR)) := by
    refine (Eqv.appR hSwapMove).trans ?_
    have e1 : passT e.r e.allPairs ++ (e.swapR ++ (e.interiorMidR ++ e.leaveTailR)) =
        (passT e.r e.allPairs ++ e.swapR) ++ (e.interiorMidR ++ e.leaveTailR) := by simp [List.append_assoc]
    rw [e1]
    have hCore : Eqv (passT e.r e.allPairs ++ e.swapR) e.replacedR := by
      have s1 := Eqv.appL (Q := e.swapR) hPart (gate_passT _ _)
        (gate_app.mpr ⟨gate_passT _ _, gate_csl _ _⟩)
      have s2 : Eqv ((passT e.r e.otherPairs ++ e.loPairs.flatMap (fR e.r)) ++ e.swapR)
          (passT e.r e.otherPairs ++ (e.loPairs.flatMap (fR e.r) ++ fE e.c e.loPairs)) := by
        simpa only [List.append_assoc] using Eqv.appR (P := passT e.r e.otherPairs)
          (Eqv.appR (P := e.loPairs.flatMap (fR e.r)) hRev)
      exact (s1.trans s2).trans (Eqv.appR hMerge)
    exact Eqv.appL hCore (gate_app.mpr ⟨gate_passT _ _, gSwap⟩)
      (gate_app.mpr ⟨gate_passT _ _, gFused⟩)
  exact (Eqv.appR hStep).symm

private theorem reverseLowerRel (e : InteriorEdge) (he : e ∈ interiorEdges) (h : ReverseLowerFacts e) :
    LRel e.count e.newR e.oldR := by
  have hr := reverseLowerRun e he h
  unfold LRel
  rw [reverseLowerNew, reverseLowerOld e h] at hr ⊢
  have swapZero : measurementCount e.swapR = 0 := gate_mc (gate_ce _ _)
  have routeZero : measurementCount (passT e.r e.allPairs) = 0 := gate_mc (gate_passT _ _)
  have supported := sub_mask _ _ h.support
  have proper := phys_of_all _ h.physical
  refine ⟨hr, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [measurementCount_append, swapZero, routeZero, h.measurements, Nat.zero_add]
  · have t := h.toffolis; simp only [toffoliCount_append] at t ⊢; omega
  · intro q hq
    have sub : q ∈ wires e.replacedR → q ∈ wires (passT e.r e.allPairs) ∨ q ∈ wires e.swapR := by
      intro uses; rw [← Finset.mem_union, ← wires_append]; exact supported uses
    simp only [wires_append, Finset.mem_union] at hq ⊢; tauto
  · have hs := h.slots; simp only [gateSlots_append] at hs ⊢; omega
  · intro original; simp only [gatePhysical_append] at original ⊢
    exact ⟨original.1, proper, original.2.2.1, original.2.2.2.2⟩

private def revRouteOK (e : InteriorEdge) : Bool :=
  match e.right with
  | .short j => ((sw15 j).length == 3 * nP15 j) && (restR (sw15 j) (nP15 j) == passT e.r e.allPairs)
  | .wide j => ((sw20 j).length == 3 * nP20 j) && (restR (sw20 j) (nP20 j) == passT e.r e.allPairs)
  | .end15 j => ((sw15E j).length == 3 * nP15E j) && (restR (sw15E j) (nP15E j) == passT e.r e.allPairs)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem revRouteChecked : interiorEdges.all revRouteOK = true := by decide +kernel

private theorem revRoute_of (e : InteriorEdge) (he : e ∈ interiorEdges) :
    restR e.right.baseR e.right.n = passT e.r e.allPairs := by
  have h := List.all_eq_true.mp revRouteChecked e he
  cases hr : e.right with
  | short j =>
    rw [revRouteOK, hr] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    have r := routeSuffix15 e j hr h.1 h.2; rwa [hr] at r
  | wide j =>
    rw [revRouteOK, hr] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    have r := routeSuffix20 e j hr h.1 h.2; rwa [hr] at r
  | end15 j =>
    rw [revRouteOK, hr] at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
    have r := routeSuffix15E e j hr h.1 h.2; rwa [hr] at r

private theorem revFacts_edge (e : InteriorEdge) (he : e ∈ interiorEdges)
    (h1 : e.left.leaveR.take (e.closeR.length + 3 * e.count) = e.closeR ++ e.swapR)
    (h3 : StairLoan.nodupMask ([e.c] ++ pw e.loPairs) 0 = true)
    (h4 : StairLoan.nodupMask ([e.c, e.r] ++ pw e.loPairs) 0 = true)
    (h5 : fStable e.swapR e.interiorMidR)
    (h6 : measurementCount e.replacedR = 0)
    (h7 : toffoliCount e.replacedR + e.count = toffoliCount (passT e.r e.allPairs ++ e.swapR))
    (h8 : gateSlots e.replacedR + reverseSlotSaving e = gateSlots (passT e.r e.allPairs ++ e.swapR))
    (h9 : (MixedFredCut425.wl e.replacedR).all
      (fun q => (StairLoan.maskOf (MixedFredCut425.wl (passT e.r e.allPairs ++ e.swapR))).testBit q) = true)
    (h10 : e.replacedR.all physicalGateCheck = true) :
    ReverseLowerFacts e :=
  ⟨h1, revRoute_of e he, h3, h4, h5, h6, h7, h8, h9, h10⟩

set_option maxRecDepth 100000 in
private theorem revF_0 : ReverseLowerFacts ⟨.short 0, .short 1, 225, 7⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem revF_1 : ReverseLowerFacts ⟨.short 1, .short 2, 217, 8⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem revF_2 : ReverseLowerFacts ⟨.short 2, .short 3, 210, 7⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem revF_3 : ReverseLowerFacts ⟨.short 3, .short 4, 202, 8⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem revF_4 : ReverseLowerFacts ⟨.short 4, .short 5, 195, 7⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem revF_5 : ReverseLowerFacts ⟨.short 5, .short 6, 187, 8⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem revF_6 : ReverseLowerFacts ⟨.short 6, .short 7, 180, 7⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem revF_7 : ReverseLowerFacts ⟨.short 7, .wide 0, 172, 10⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem revF_8 : ReverseLowerFacts ⟨.wide 0, .wide 1, 162, 10⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem revF_9 : ReverseLowerFacts ⟨.wide 1, .wide 2, 152, 10⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem revF_10 : ReverseLowerFacts ⟨.wide 2, .wide 3, 142, 10⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem revF_11 : ReverseLowerFacts ⟨.wide 3, .wide 4, 132, 10⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem revF_12 : ReverseLowerFacts ⟨.wide 4, .wide 5, 122, 10⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem revF_13 : ReverseLowerFacts ⟨.wide 5, .wide 6, 112, 10⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem revF_14 : ReverseLowerFacts ⟨.wide 6, .wide 7, 102, 10⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem revF_15 : ReverseLowerFacts ⟨.wide 7, .wide 8, 92, 10⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem revF_16 : ReverseLowerFacts ⟨.wide 8, .wide 9, 82, 10⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem revF_17 : ReverseLowerFacts ⟨.wide 9, .end15 0, 72, 8⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem revF_18 : ReverseLowerFacts ⟨.end15 0, .end15 1, 65, 7⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem revF_19 : ReverseLowerFacts ⟨.end15 1, .end15 2, 57, 8⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel
set_option maxRecDepth 100000 in
private theorem revF_20 : ReverseLowerFacts ⟨.end15 2, .end15 3, 50, 7⟩ := by
  refine revFacts_edge _ (by decide) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

private theorem revFacts_of (e : InteriorEdge) (he : e ∈ interiorEdges) : ReverseLowerFacts e := by
  simp only [interiorEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [revF_0, revF_1, revF_2, revF_3, revF_4, revF_5, revF_6, revF_7, revF_8, revF_9, revF_10,
    revF_11, revF_12, revF_13, revF_14, revF_15, revF_16, revF_17, revF_18, revF_19, revF_20]

def interiorPrefixR (d : Bool) : List Program :=
  reversePrefixX d ++
    [TickCut15E.unrouted15EHigh e3 1 14, archiveRestoreP15E ⟨2, by decide⟩ d, MixedWindow.unpackW d 410 400]

def interiorBodyR (d : Bool) : InteriorWindow → List Program
  | .short j =>
    if j.val = 0 then
      [TickCut.Hosted.unroutedHigh j 1 14, MixedWindow.unpackW d 45 45]
    else
      [TickCut.Hosted.unroutedHigh j 1 14, Shadow7.archiveRestoreP ⟨j.val - 1, by have := j.isLt; omega⟩ d,
       MixedWindow.unpackW d (start j) (start j - 10)]
  | .wide j =>
    let s := start20 j
    if j.val = 0 then
      [TickCut.Wide.unroutedHigh j 1 19, archiveRestore150To20 d, MixedWindow.unpackW d 165 155]
    else
      [TickCut.Wide.unroutedHigh j 1 19, archiveRestoreP20 ⟨j.val - 1, by have := j.isLt; omega⟩ d,
       MixedWindow.unpackW d s (s - 10), MixedWindow.unpackW d s (s - 15)]
  | .end15 j =>
    let s := start15E j
    if j.val = 0 then
      [TickCut15E.unrouted15EHigh j 1 14, archiveRestoreP20 k9 d,
       MixedWindow.unpackW d 365 355, MixedWindow.unpackW d 365 350]
    else
      [TickCut15E.unrouted15EHigh j 1 14, archiveRestoreP15E ⟨j.val - 1, by have := j.isLt; omega⟩ d,
       MixedWindow.unpackW d s (s - 10)]

def interiorSuffixR : List Program := [u15 MixedWindow.j0, i15 MixedWindow.j0, MixedFredCut425.portalInvC 45]

def interiorRC (d : Bool) : List Program :=
  interiorPrefixR d ++
    (interiorEdges.reverse.flatMap (fun e => e.newR ++ interiorBodyR d e.left) ++ interiorSuffixR)

private theorem leaveR_short (j : Fin 26) (h : j.val ≠ 7) :
    (InteriorWindow.short j).leaveR = MixedFredCut425.unleave15C j := if_neg h

private theorem leaveR_seven : (InteriorWindow.short 7).leaveR = MixedFredCut425.unleave150C :=
  (if_pos (show (7 : Fin 26).val = 7 by decide) :
    (if (7 : Fin 26).val = 7 then MixedFredCut425.unleave150C else MixedFredCut425.unleave15C 7) =
      MixedFredCut425.unleave150C)

attribute [local irreducible] unroutedM enterInvM Shadow7.unrouted unrouted20 unrouted15E
  TickCut.Hosted.unroutedHigh TickCut.Wide.unroutedHigh TickCut15E.unrouted15EHigh
  Shadow7.archiveRestoreP archiveRestore150To20 archiveRestoreP20 archiveRestoreP15E
  MixedWindow.unpackW Shadow7.exitRestoreP EndOrient425.physP ParkEndpoint425.parkInvP425
  recvX portalCM unleaveX headT portD in
theorem interiorR_old (d : Bool) : reverseLCX d =
    interiorPrefixR d ++
      (interiorEdges.reverse.flatMap (fun e => e.oldR ++ interiorBodyR d e.left) ++ interiorSuffixR) := by
  simp only [interiorEdges, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.flatMap_cons, List.flatMap_nil, InteriorEdge.oldR, List.append_assoc]
  rw [leaveR_short 0 (by decide), leaveR_short 1 (by decide), leaveR_short 2 (by decide), leaveR_short 3 (by decide),
    leaveR_short 4 (by decide), leaveR_short 5 (by decide), leaveR_short 6 (by decide), leaveR_seven]
  cases d <;> rfl

theorem interiorR_rel (d : Bool) : LRel 182 (interiorRC d) (reverseLCX d) := by
  rw [interiorR_old d]
  unfold interiorRC
  have mid := interior_list_rel interiorEdges.reverse
    (fun e => e.newR ++ interiorBodyR d e.left)
    (fun e => e.oldR ++ interiorBodyR d e.left) InteriorEdge.count
    (fun e he =>
      let hm := List.mem_reverse.mp he
      (reverseLowerRel e hm (revFacts_of e hm)).app (LRel.refl (interiorBodyR d e.left)))
  rw [interior_sum_reverse] at mid
  exact (LRel.refl (interiorPrefixR d)).app (mid.app (LRel.refl interiorSuffixR))

def reverse (d : Bool) : Program := (interiorRC d).flatten

theorem revRel (d : Bool) : Rel (if d then 316 else 271) (reverse d) (MixedWindow425.reverse425Cut d) := by
  cases d
  · exact (Rel.trans (interiorR_rel false) (reverse_relX false)).cast (by decide)
  · exact (Rel.trans (interiorR_rel true) (reverse_relX true)).cast (by decide)

theorem run_eq (d : Bool) : run (forward d) = run (MixedWindow425.forward425 d) := by
  have h1 : run (forward d) = run (MixedWindow425.forward425Cut d) :=
    funext fun m => funext fun s => (fwdRel d).run_eq m s
  exact h1.trans (MixedWindow425.mixedCut425_run_eq d).1

theorem reverse_run_eq (d : Bool) : run (reverse d) = run (MixedWindow425.reverse425 d) := by
  have h1 : run (reverse d) = run (MixedWindow425.reverse425Cut d) :=
    funext fun m => funext fun s => (revRel d).run_eq m s
  exact h1.trans (MixedWindow425.mixedCut425_run_eq d).2

theorem mixed_counts (d : Bool) :
    toffoliCount (forward d) = (if d then 126817 else 126948) ∧
    toffoliCount (reverse d) = (if d then 126642 else 126794) ∧
    measurementCount (forward d) = (if d then 65560 else 65669) ∧
    measurementCount (reverse d) = (if d then 65465 else 65573) := by
  have h0 := MixedWindow425.mixedCut425_counts d
  have hf := fwdRel d
  have hr := revRel d
  have ft := hf.tc_eq; have fm := hf.mc_eq
  have rt := hr.tc_eq; have rm := hr.mc_eq
  cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at h0 ft fm rt rm ⊢ <;>
    exact ⟨by omega, by omega, by omega, by omega⟩

theorem physical (d : Bool) : GatePhysical (forward d) :=
  (fwdRel d).phys (MixedWindow425.mixedCut425_phys d).1

theorem covered (d : Bool) : WindowCovered.CoveredW (forward d) :=
  fun q hq => (MixedWindow425.mixedCut425_cov d).1 q ((fwdRel d).wires_sub hq)

theorem slots_le (d : Bool) : gateSlots (forward d) ≤ gateSlots (MixedWindow425.forward425 d) :=
  (fwdRel d).slots_le.trans (MixedWindow425.mixedCut425_slots_le d).1

theorem rphysical (d : Bool) : GatePhysical (reverse d) :=
  (revRel d).phys (MixedWindow425.mixedCut425_phys d).2

theorem rcovered (d : Bool) : WindowCovered.CoveredW (reverse d) :=
  fun q hq => (MixedWindow425.mixedCut425_cov d).2 q ((revRel d).wires_sub hq)

theorem rslots_le (d : Bool) : gateSlots (reverse d) ≤ gateSlots (MixedWindow425.reverse425 d) :=
  (revRel d).slots_le.trans (MixedWindow425.mixedCut425_slots_le d).2


/-! ### Shadow15 `[45..440]` `d = false` MergeCut (`Rel 228` fwd and rev) -/

def forwardSuffix440 : List Program :=
  [MixedFredCut425.leave15EC e3, e15E e4, r15E e4, MixedWindow.packW false 425 415,
   archiveLoadP15E ⟨3, by decide⟩ false, routed15E e4 1 14, leaveP15E e4,
   ParkEndpoint440.parkP440, Shadow7.portalInvP 440, EndTick440.physP,
   MixedWindow.packW false 440 430, Shadow7.exitLoadP 440 false]

def forwardLC440 : List Program := forwardPreX false ++ forwardSuffix440

def interiorFC440 : List Program :=
  interiorPrefixF false ++
    (interiorEdges.flatMap (fun e => e.newF ++ interiorBodyF false e.right) ++ forwardSuffix440)

def forward440M : Program := interiorFC440.flatten

theorem forward_rel440 : LRel 46 forwardLC440 MixedWindow440.forwardL440C := by
  have hL : MixedWindow440.forwardL440C =
      ([MixedFredCut425.portalC 45, MixedFredCut425.enter15C MixedWindow.j0, Shadow7.routed MixedWindow.j0 0 1,
        MixedWindow.packW false 45 45, Shadow7.routed MixedWindow.j0 1 14, MixedFredCut425.leave15C MixedWindow.j0] ++
       (MixedWindow.prefixPairs.flatMap fun p => MixedFredCut425.block15FC false p.1 p.2) ++
       [MixedFredCut425.enter15C MixedWindow.j7, Shadow7.routed MixedWindow.j7 0 1, MixedWindow.packW false 150 140,
        Shadow7.archiveLoadP MixedWindow.j6 false, Shadow7.routed MixedWindow.j7 1 14, MixedFredCut425.leave150C] ++
       ((List.finRange 10).flatMap (MixedFredCut425.block20FC false)) ++
       [MixedFredCut425.enter15EC e0, routed15E e0 0 1, MixedWindow.packW false 365 350, MixedWindow.packW false 365 355,
        archiveLoadP20 k9 false, routed15E e0 1 14, MixedFredCut425.leave15EC e0] ++
       (suffix15EPairs.flatMap fun p => MixedFredCut425.block15EFC false p.1 p.2)) ++
      [MixedFredCut425.enter15EC e4, routed15E e4 0 1, MixedWindow.packW false 425 415,
       archiveLoadP15E ⟨3, by decide⟩ false, routed15E e4 1 14, leaveP15E e4,
       ParkEndpoint440.parkP440, Shadow7.portalInvP 440, EndTick440.physP,
       MixedWindow.packW false 440 430, Shadow7.exitLoadP 440 false] := by
    have hs4 : start15E e4 = 425 := rfl
    simp only [MixedWindow440.forwardL440C, hs4, List.append_assoc]
  have hM : forwardLC440 =
      ([MixedFredCut425.portalC 45, e15 MixedWindow.j0, r15 MixedWindow.j0, MixedWindow.packW false 45 45,
        Shadow7.routed MixedWindow.j0 1 14, MixedFredCut425.leave15C MixedWindow.j0] ++
       (MixedWindow.prefixPairs.flatMap fun p => block15FM false p.1 p.2) ++
       [e15 MixedWindow.j7, r15 MixedWindow.j7, MixedWindow.packW false 150 140,
        Shadow7.archiveLoadP MixedWindow.j6 false, Shadow7.routed MixedWindow.j7 1 14, MixedFredCut425.leave150C] ++
       ((List.finRange 10).flatMap (block20FM false)) ++
       [e15E e0, r15E e0, MixedWindow.packW false 365 350, MixedWindow.packW false 365 355,
        archiveLoadP20 k9 false, routed15E e0 1 14, MixedFredCut425.leave15EC e0] ++
       (suffix15EPairs.flatMap fun p => block15EFM false p.1 p.2)) ++
      [e15E e4, r15E e4, MixedWindow.packW false 425 415,
       archiveLoadP15E ⟨3, by decide⟩ false, routed15E e4 1 14, leaveP15E e4,
       ParkEndpoint440.parkP440, Shadow7.portalInvP 440, EndTick440.physP,
       MixedWindow.packW false 440 430, Shadow7.exitLoadP 440 false] := by
    have hs3 : start15E e3 = 410 := rfl
    unfold forwardLC440 forwardPreX forwardSuffix440 suffix15EPairs block15EFM
    simp only [hs3, List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil,
      List.append_assoc, List.cons_append]
  rw [hL, hM]
  have h0 := LRel.keep (MixedFredCut425.portalC 45)
    (LRel.pair _ _ _ _ (pairF15 MixedWindow.j0 (by decide)) (LRel.refl [MixedWindow.packW false 45 45,
      Shadow7.routed MixedWindow.j0 1 14, MixedFredCut425.leave15C MixedWindow.j0]))
  have h1 := LRel.flatMap MixedWindow.prefixPairs (fun p => block15FM false p.1 p.2)
    (fun p => MixedFredCut425.block15FC false p.1 p.2) 2 (fun x hx => block15F_rel false x.1 x.2 (by
      simp only [MixedWindow.prefixPairs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have h7 := LRel.pair _ _ _ _ (pairF15 MixedWindow.j7 (by decide)) (LRel.refl [MixedWindow.packW false 150 140,
      Shadow7.archiveLoadP MixedWindow.j6 false, Shadow7.routed MixedWindow.j7 1 14, MixedFredCut425.leave150C])
  have h2 := LRel.flatMap (List.finRange 10) (block20FM false) (MixedFredCut425.block20FC false) 2
    (fun x _ => block20F_rel false x)
  have he0 := LRel.pair _ _ _ _ (pairF15E e0) (LRel.refl [MixedWindow.packW false 365 350,
      MixedWindow.packW false 365 355, archiveLoadP20 k9 false, routed15E e0 1 14, MixedFredCut425.leave15EC e0])
  have h3 := LRel.flatMap suffix15EPairs (fun p => block15EFM false p.1 p.2)
    (fun p => MixedFredCut425.block15EFC false p.1 p.2) 2 (fun x _ => block15EF_rel false x.1 x.2)
  have he4 := LRel.pair _ _ _ _ (pairF15E e4) (LRel.refl [MixedWindow.packW false 425 415,
      archiveLoadP15E ⟨3, by decide⟩ false, routed15E e4 1 14, leaveP15E e4,
      ParkEndpoint440.parkP440, Shadow7.portalInvP 440, EndTick440.physP,
      MixedWindow.packW false 440 430, Shadow7.exitLoadP 440 false])
  exact ((((((h0.app h1).app h7).app h2).app he0).app h3).app he4).cast (by
    simp [MixedWindow.prefixPairs, suffix15EPairs])

theorem interiorF_old440 : forwardLC440 =
    interiorPrefixF false ++
      (interiorEdges.flatMap (fun e => e.oldF ++ interiorBodyF false e.right) ++ forwardSuffix440) := by
  simp only [interiorEdges, List.flatMap_cons, List.flatMap_nil, InteriorEdge.oldF]
  rw [leaveF_short 0 (by decide), leaveF_short 1 (by decide), leaveF_short 2 (by decide), leaveF_short 3 (by decide),
    leaveF_short 4 (by decide), leaveF_short 5 (by decide), leaveF_short 6 (by decide), leaveF_seven]
  rfl

theorem interiorF_rel440 : LRel 182 interiorFC440 forwardLC440 := by
  rw [interiorF_old440]
  unfold interiorFC440
  have mid := interior_list_rel interiorEdges
    (fun e => e.newF ++ interiorBodyF false e.right)
    (fun e => e.oldF ++ interiorBodyF false e.right) InteriorEdge.count
    (fun e he => (interior_localF e he).app (LRel.refl (interiorBodyF false e.right)))
  rw [interior_sum] at mid
  exact (LRel.refl (interiorPrefixF false)).app (mid.app (LRel.refl forwardSuffix440))

theorem fwdRel440 : Rel 228 forward440M MixedWindow440.forward440Cut :=
  (Rel.trans interiorF_rel440 forward_rel440).cast (by decide)

def reversePrefix440 : List Program :=
  [Shadow7.exitRestoreP 440 false, MixedWindow.unpackW false 440 430, EndTick440.physQ,
   Shadow7.portalP 440, ParkEndpoint440.parkInvP440,
   leaveInvP15E e4, TickCut15E.unrouted15EHigh e4 1 14, archiveRestoreP15E ⟨3, by decide⟩ false,
   MixedWindow.unpackW false 425 415, u15E e4, i15E e4, MixedFredCut425.unleave15EC e3]

def reverseLC440 : List Program := reversePrefix440 ++ reversePostX false

def interiorPrefixR440 : List Program :=
  reversePrefix440 ++
    [TickCut15E.unrouted15EHigh e3 1 14, archiveRestoreP15E ⟨2, by decide⟩ false, MixedWindow.unpackW false 410 400]

def interiorRC440 : List Program :=
  interiorPrefixR440 ++
    (interiorEdges.reverse.flatMap (fun e => e.newR ++ interiorBodyR false e.left) ++ interiorSuffixR)

def reverse440M : Program := interiorRC440.flatten

theorem reverse_rel440 : LRel 46 reverseLC440 MixedWindow440.reverseL440C := by
  have hL : MixedWindow440.reverseL440C =
      [Shadow7.exitRestoreP 440 false, MixedWindow.unpackW false 440 430, EndTick440.physQ,
       Shadow7.portalP 440, ParkEndpoint440.parkInvP440,
       leaveInvP15E e4, TickCut15E.unrouted15EHigh e4 1 14, archiveRestoreP15E ⟨3, by decide⟩ false,
       MixedWindow.unpackW false 425 415, unrouted15E e4 0 1, MixedFredCut425.enterInv15EC e4] ++
      ((suffix15EPairs.reverse.flatMap fun p => MixedFredCut425.block15ERC false p.1 p.2) ++
       [MixedFredCut425.unleave15EC e0, TickCut15E.unrouted15EHigh e0 1 14, archiveRestoreP20 k9 false,
        MixedWindow.unpackW false 365 355, MixedWindow.unpackW false 365 350, unrouted15E e0 0 1, MixedFredCut425.enterInv15EC e0] ++
       ((List.finRange 10).reverse.flatMap (MixedFredCut425.block20RC false)) ++
       [MixedFredCut425.unleave150C, TickCut.Hosted.unroutedHigh MixedWindow.j7 1 14, Shadow7.archiveRestoreP MixedWindow.j6 false,
        MixedWindow.unpackW false 150 140, Shadow7.unrouted MixedWindow.j7 0 1, MixedFredCut425.enterInv15C MixedWindow.j7] ++
       (MixedWindow.prefixPairs.reverse.flatMap fun p => MixedFredCut425.block15RC false p.1 p.2) ++
       [MixedFredCut425.unleave15C MixedWindow.j0, TickCut.Hosted.unroutedHigh MixedWindow.j0 1 14, MixedWindow.unpackW false 45 45,
        Shadow7.unrouted MixedWindow.j0 0 1, MixedFredCut425.enterInv15C MixedWindow.j0, MixedFredCut425.portalInvC 45]) := by
    have hs4 : start15E e4 = 425 := rfl
    simp only [MixedWindow440.reverseL440C, hs4, List.append_assoc]
  have hM : reverseLC440 =
      [Shadow7.exitRestoreP 440 false, MixedWindow.unpackW false 440 430, EndTick440.physQ,
       Shadow7.portalP 440, ParkEndpoint440.parkInvP440,
       leaveInvP15E e4, TickCut15E.unrouted15EHigh e4 1 14, archiveRestoreP15E ⟨3, by decide⟩ false,
       MixedWindow.unpackW false 425 415, u15E e4, i15E e4] ++
      ((suffix15EPairs.reverse.flatMap fun p => block15ERM false p.1 p.2) ++
       [MixedFredCut425.unleave15EC e0, TickCut15E.unrouted15EHigh e0 1 14, archiveRestoreP20 k9 false,
        MixedWindow.unpackW false 365 355, MixedWindow.unpackW false 365 350, u15E e0, i15E e0] ++
       ((List.finRange 10).reverse.flatMap (block20RM false)) ++
       [MixedFredCut425.unleave150C, TickCut.Hosted.unroutedHigh MixedWindow.j7 1 14, Shadow7.archiveRestoreP MixedWindow.j6 false,
        MixedWindow.unpackW false 150 140, u15 MixedWindow.j7, i15 MixedWindow.j7] ++
       (MixedWindow.prefixPairs.reverse.flatMap fun p => block15RM false p.1 p.2) ++
       [MixedFredCut425.unleave15C MixedWindow.j0, TickCut.Hosted.unroutedHigh MixedWindow.j0 1 14, MixedWindow.unpackW false 45 45,
        u15 MixedWindow.j0, i15 MixedWindow.j0, MixedFredCut425.portalInvC 45]) := by
    have hs3 : start15E e3 = 410 := rfl
    unfold reverseLC440 reversePrefix440 reversePostX suffix15EPairs block15ERM
    simp only [hs3, List.reverse_cons, List.reverse_nil, List.flatMap_cons, List.flatMap_nil,
      List.nil_append, List.append_nil, List.append_assoc, List.cons_append]
  rw [hL, hM]
  have he4 := LRel.keep (Shadow7.exitRestoreP 440 false) (LRel.keep (MixedWindow.unpackW false 440 430)
    (LRel.keep EndTick440.physQ (LRel.keep (Shadow7.portalP 440) (LRel.keep ParkEndpoint440.parkInvP440
    (LRel.keep (leaveInvP15E e4) (LRel.keep (TickCut15E.unrouted15EHigh e4 1 14)
    (LRel.keep (archiveRestoreP15E ⟨3, by decide⟩ false) (LRel.keep (MixedWindow.unpackW false 425 415)
    ((LRel.pair _ _ _ _ (pairR15E e4) (LRel.refl [])).cast rfl)))))))))
  have h3 := LRel.flatMap suffix15EPairs.reverse (fun p => block15ERM false p.1 p.2)
    (fun p => MixedFredCut425.block15ERC false p.1 p.2) 2 (fun x _ => block15ER_rel false x.1 x.2)
  have he0 := LRel.keep (MixedFredCut425.unleave15EC e0) (LRel.keep (TickCut15E.unrouted15EHigh e0 1 14)
    (LRel.keep (archiveRestoreP20 k9 false) (LRel.keep (MixedWindow.unpackW false 365 355)
    (LRel.keep (MixedWindow.unpackW false 365 350) ((LRel.pair _ _ _ _ (pairR15E e0) (LRel.refl [])).cast rfl)))))
  have h2 := LRel.flatMap (List.finRange 10).reverse (block20RM false) (MixedFredCut425.block20RC false) 2
    (fun x _ => block20R_rel false x)
  have h7 := LRel.keep MixedFredCut425.unleave150C (LRel.keep (TickCut.Hosted.unroutedHigh MixedWindow.j7 1 14)
    (LRel.keep (Shadow7.archiveRestoreP MixedWindow.j6 false) (LRel.keep (MixedWindow.unpackW false 150 140)
    ((LRel.pair _ _ _ _ (pairR15 MixedWindow.j7 (by decide)) (LRel.refl [])).cast rfl))))
  have h1 := LRel.flatMap MixedWindow.prefixPairs.reverse (fun p => block15RM false p.1 p.2)
    (fun p => MixedFredCut425.block15RC false p.1 p.2) 2 (fun x hx => block15R_rel false x.1 x.2 (by
      rw [List.mem_reverse] at hx
      simp only [MixedWindow.prefixPairs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
  have h0 := LRel.keep (MixedFredCut425.unleave15C MixedWindow.j0) (LRel.keep (TickCut.Hosted.unroutedHigh MixedWindow.j0 1 14)
    (LRel.keep (MixedWindow.unpackW false 45 45)
    ((LRel.pair _ _ _ _ (pairR15 MixedWindow.j0 (by decide)) (LRel.refl [MixedFredCut425.portalInvC 45])).cast rfl)))
  exact (he4.app (((((h3.app he0).app h2).app h7).app h1).app h0)).cast (by
    simp [MixedWindow.prefixPairs, suffix15EPairs])

attribute [local irreducible] unroutedM enterInvM Shadow7.unrouted unrouted20 unrouted15E
  TickCut.Hosted.unroutedHigh TickCut.Wide.unroutedHigh TickCut15E.unrouted15EHigh
  Shadow7.archiveRestoreP archiveRestore150To20 archiveRestoreP20 archiveRestoreP15E
  MixedWindow.unpackW Shadow7.exitRestoreP EndTick440.physQ ParkEndpoint440.parkInvP440
  leaveInvP15E in
theorem interiorR_old440 : reverseLC440 =
    interiorPrefixR440 ++
      (interiorEdges.reverse.flatMap (fun e => e.oldR ++ interiorBodyR false e.left) ++ interiorSuffixR) := by
  simp only [interiorEdges, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.flatMap_cons, List.flatMap_nil, InteriorEdge.oldR, List.append_assoc]
  rw [leaveR_short 0 (by decide), leaveR_short 1 (by decide), leaveR_short 2 (by decide), leaveR_short 3 (by decide),
    leaveR_short 4 (by decide), leaveR_short 5 (by decide), leaveR_short 6 (by decide), leaveR_seven]
  rfl

theorem interiorR_rel440 : LRel 182 interiorRC440 reverseLC440 := by
  rw [interiorR_old440]
  unfold interiorRC440
  have mid := interior_list_rel interiorEdges.reverse
    (fun e => e.newR ++ interiorBodyR false e.left)
    (fun e => e.oldR ++ interiorBodyR false e.left) InteriorEdge.count
    (fun e he =>
      let hm := List.mem_reverse.mp he
      (reverseLowerRel e hm (revFacts_of e hm)).app (LRel.refl (interiorBodyR false e.left)))
  rw [interior_sum_reverse] at mid
  exact (LRel.refl interiorPrefixR440).app (mid.app (LRel.refl interiorSuffixR))

theorem revRel440 : Rel 228 reverse440M MixedWindow440.reverse440Cut :=
  (Rel.trans interiorR_rel440 reverse_rel440).cast (by decide)

theorem run_eq440 : run forward440M = run MixedWindow440.forward440 := by
  have h1 : run forward440M = run MixedWindow440.forward440Cut :=
    funext fun m => funext fun s => fwdRel440.run_eq m s
  exact h1.trans MixedWindow440.mixedCut440_run_eq.1

theorem reverse_run_eq440 : run reverse440M = run MixedWindow440.reverse440 := by
  have h1 : run reverse440M = run MixedWindow440.reverse440Cut :=
    funext fun m => funext fun s => revRel440.run_eq m s
  exact h1.trans MixedWindow440.mixedCut440_run_eq.2

theorem mixed440_counts :
    toffoliCount forward440M = 128801 ∧
    toffoliCount reverse440M = 128659 ∧
    measurementCount forward440M = 66648 ∧
    measurementCount reverse440M = 66532 := by
  have h0 := MixedWindow440.mixedCut440_counts
  have ft := fwdRel440.tc_eq; have fm := fwdRel440.mc_eq
  have rt := revRel440.tc_eq; have rm := revRel440.mc_eq
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem physical440 : GatePhysical forward440M :=
  fwdRel440.phys MixedWindow440.mixedCut440_phys.1

theorem covered440 : WindowCovered.CoveredW forward440M :=
  fun q hq => MixedWindow440.mixedCut440_cov.1 q (fwdRel440.wires_sub hq)

theorem slots_le440 : gateSlots forward440M ≤ gateSlots MixedWindow440.forward440 :=
  fwdRel440.slots_le.trans MixedWindow440.mixedCut440_slots_le.1

theorem rphysical440 : GatePhysical reverse440M :=
  revRel440.phys MixedWindow440.mixedCut440_phys.2

theorem rcovered440 : WindowCovered.CoveredW reverse440M :=
  fun q hq => MixedWindow440.mixedCut440_cov.2 q (revRel440.wires_sub hq)

theorem rslots_le440 : gateSlots reverse440M ≤ gateSlots MixedWindow440.reverse440 :=
  revRel440.slots_le.trans MixedWindow440.mixedCut440_slots_le.2

end ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut

end


-- ==== declarations formerly at the head of module MainS ====

section

open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Arithmetic.MappedCompressed

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldCosts
open Arithmetic MappedCompressed Stair44Resources StairConcreteAssembly StairArchiveInactive
open StairArchiveRelease StairArchiveNativeCut StairArchiveTen StairArchiveGates
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
attribute [local irreducible] toffoliCount measurementCount StairGroups.packet
  StairArchiveInactive.packet fieldHook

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

/-- Temporarily form two XORs on their pivot wires. Neither list uses either pivot. -/
private def parityProduct (a b target : Wire) (left right : List Wire) (erase : Bool) : Program :=
  let prep := left.map (fun q => Instr.CX q a) ++ right.map (fun q => Instr.CX q b)
  let gate : Instr := if erase then .measureX target [] [.CZ a b] else .CCX a b target
  prep ++ [gate] ++ prep.reverse

/-- Five products in the XOR of the decoder outputs. Only four are kept as workspace.
    The fifth product consumes the fourth workspace in a temporary XOR basis. -/
def prefixSignMode (erase : Bool) : Program :=
  let first := parityProduct 3 6 0 [1,2,4] [1,2,4]
  let second := parityProduct 2 3 5 [1,8] [1,4,8]
  let third := parityProduct 2 4 9 [1,3,7,0,5] [1,8,0,5]
  -- Keep L = x2 xor x4 xor x8 xor x5 on 2.  Wire 1 can then hold
  -- the fourth right factor Q = x1 xor L xor x7 xor x0 xor x9
  -- until the measurement of (P AND Q) xor L on wire 10.
  let prepare : Program := [
    .CX 4 2, .CX 8 2, .CX 5 2, .CX 5 3,
    .CX 2 1, .CX 7 1, .CX 0 1, .CX 9 1, .CCX 3 1 10,
    .CX 8 3, .CX 2 10]
  let consume : Program := if erase then
    [.X 12, .measureX 12 [] [.CZ 3 10, .Z 3, .Z 5, .Z 4, .Z 6, .Z 7]]
    else [.CCX 3 10 12]
  let release : Program := [
    .CX 8 3, .measureX 10 [] [.Z 2, .CZ 3 1],
    .CX 9 1, .CX 0 1, .CX 7 1, .CX 2 1,
    .CX 5 3, .CX 5 2, .CX 8 2, .CX 4 2]
  let affine : Program := if erase then [] else
    [.X 12, .CX 3 12, .CX 4 12, .CX 6 12, .CX 7 12, .CX 8 12]
  first false ++ second false ++ third false ++
    prepare ++ consume ++ release ++ affine ++ third true ++ second true ++ first true

def prefixSignCircuit := prefixSignMode false

def placedPrefix (erase : Bool) : Program :=
  renameProgram (fun q => if q = 12 then signHost else prefixLoanPort q) (prefixSignMode erase)

def prefixParity : Program :=
  renameProgram (fun q => if q = 12 then signHost else prefixLoanPort q) prefixSignCircuit

def signBracket : Program := prefixParity ++ xorIntoSign signPayload

def signErase : Program := xorIntoSign signPayload ++ placedPrefix true

def spk (d : Bool) (k : Nat) : Program :=
  renameProgram (Equiv.swap (base 720) signHost) (rpk d k)

def sfirst (j : Nat) (rev : Bool) := spk (!rev) (if rev then j + 1 else j)
def ssecond (j : Nat) (rev : Bool) := spk (!rev) (if rev then j else j + 1)

def sten (j : Nat) (rev : Bool) :=
  fieldHook j (enter rev) ++ (sfirst j rev ++ (fieldHook j (shift rev) ++
    (ssecond j rev ++ fieldHook j (leave rev))))


/-- Fully decoded packet `k`, hosted like `opk` with its half-window carry on the archive tag,
    for every packet of the field group. -/
def gpk (d : Bool) (k : Nat) : Program :=
  renameProgram rawSwap (StairLoan.rebindMany StairSchedule.exclusiveRoles (StairPhysicalLayout.hosts 87)
    (renameProgram (OB5.sig 511) (RouteA.Rolling1588.rawPacket d k)))

/-- The fully decoded packet with its carry on the relocated sign site. -/
def epk (d : Bool) (k : Nat) : Program :=
  renameProgram (Equiv.swap (base 720) signHost) (gpk d k)

/-- A native leg of fully decoded packets with the carry on the sign site. -/
def egroup (d : Bool) (j n : Nat) : Program := PacketSequence.program d (epk d) j n

theorem gpk_hosted (d : Bool) (k : Nat) :
    gpk d k=renameProgram (fun q => rawSwap (StairArchiveInactive.host (OB5.sig 511 q)))
      (RouteA.Rolling1588.rawPacket d k) := by
  rw [gpk,StairArchiveInactive.hosts_eq,renameProgram_comp,renameProgram_comp]
  rfl

section
attribute [local irreducible] wires renameProgram opk
theorem gpk_sub (d : Bool) (k : Nat) (lo : 1≤k) (hi : k≤84) :
    wires (gpk d k)⊆insert (base 720) (wires (opk d k)) := by
  rw [gpk_hosted d k,renameProgram_support]
  intro q hq
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
  have sub := RouteA.Rolling1588.rawPacket_wires d k (by omega) hp
  rw [← oddPk_regular d k lo hi] at sub
  rcases Finset.mem_insert.mp sub with e|member
  · subst e
    apply Finset.mem_insert.mpr
    left
    simp only [host_760,rawSwap,Equiv.swap_apply_left]
  · apply Finset.mem_insert_of_mem
    have hw : StairArchiveInactive.host (OB5.sig 511 p)∈wires (opk d k) := by
      rw [opk_hosted,renameProgram_support]; exact Finset.mem_image_of_mem _ member
    have fix : rawSwap (StairArchiveInactive.host (OB5.sig 511 p))=StairArchiveInactive.host (OB5.sig 511 p) :=
      Equiv.swap_apply_of_ne_of_ne (fun e => opk_avoid760 d k lo hi (e ▸ hw))
        (fun e => opk_avoid720 d k lo hi (e ▸ hw))
    simpa only [fix] using hw

end

theorem gpk_measure (c : Cost) (d : Bool) (k : Nat) (h1 : 1≤k) (h2 : k≤84) :
    c.measure (gpk d k)+(c.measure Rolling1588.d3short+c.measure Rolling1588.e3short)=c.measure (opk d k) := by
  have raw := RouteA.Rolling1588.rawPacket_measure_regular c d k
  have o : c.measure (opk d k)=c.measure (oddPk d k) := by
    simp only [opk,StairArchiveInactive.hosts_eq,c.rename]
  rw [o,oddPk_regular d k h1 h2,c.rename]
  rw [gpk,c.rename,StairArchiveInactive.hosts_eq,c.rename,c.rename]
  omega

theorem epk_measure (c : Cost) (d : Bool) (k : Nat) (h1 : 1≤k) (h2 : k≤84) :
    c.measure (epk d k)+(c.measure Rolling1588.d3short+c.measure Rolling1588.e3short)=c.measure (opk d k) := by
  rw [epk,c.rename]
  exact gpk_measure c d k h1 h2

theorem egroup_measure (c : Cost) (d : Bool) (j n : Nat) (lo : 1≤j) (hi : j+n≤85) :
    c.measure (egroup d j n)+n*(c.measure Rolling1588.d3short+c.measure Rolling1588.e3short)=
      c.measure (ogroup d j n) := by
  unfold egroup ogroup
  induction n generalizing j with
  | zero => simp only [PacketSequence.program,Nat.zero_mul,Nat.add_zero]
  | succ n ih =>
    have head := epk_measure c d j lo (by omega)
    have tail := ih (j+1) (by omega) (by omega)
    rw [Nat.succ_mul]
    cases d <;> simp only [PacketSequence.program,Bool.false_eq_true,if_false,if_true,c.append] <;> omega


def group84SignBody (d : Bool) : Program :=
  ordered d (sten 10 (!d)) (ordered d (rgroup d 12 1) (ordered d (sten 13 (!d)) (ordered d (rgroup d 15 1) (ordered d (sten 16 (!d)) (ordered d (rgroup d 18 1) (ordered d (sten 19 (!d)) (ordered d (rgroup d 21 1) (ordered d (sten 22 (!d)) (ordered d (rgroup d 24 1) (ordered d (sten 25 (!d)) (ordered d (rgroup d 27 1) (ordered d (sten 28 (!d)) (ordered d (rgroup d 30 1) (ordered d (sten 31 (!d)) (ordered d (rgroup d 33 2) (ordered d (sten 35 (!d)) (ordered d (rgroup d 37 2) (ordered d (sten 39 (!d)) (ordered d (rgroup d 41 2) (ordered d (sten 43 (!d)) (ordered d (rgroup d 45 2) (ordered d (sten 47 (!d)) (ordered d (rgroup d 49 2) (ordered d (sten 51 (!d)) (ordered d (rgroup d 53 2) (ordered d (sten 55 (!d)) (ordered d (rgroup d 57 2) (ordered d (sten 59 (!d)) (ordered d (rgroup d 61 2) (ordered d (sten 63 (!d)) (ordered d (rgroup d 65 2) (ordered d (sten 67 (!d)) (ordered d (rgroup d 69 2) (ordered d (sten 71 (!d)) (ordered d (rgroup d 73 1) (ordered d (sten 74 (!d)) (ordered d (rgroup d 76 1) (ordered d (sten 77 (!d)) (ordered d (rgroup d 79 1) (ordered d (sten 80 (!d)) (ordered d (rgroup d 82 1) ((sten 83 (!d))))))))))))))))))))))))))))))))))))))))))))

def group84Sign (d : Bool) : Program :=
  signErase ++ ordered d (egroup d 1 9)
    (packTag ++ renameProgram tagSwap (group84SignBody d) ++ unpackTag) ++ signBracket


namespace SignCounts

attribute [local irreducible] opk

theorem signErase_t : toffoliCount signErase = 4 := by decide +kernel
theorem signErase_m : measurementCount signErase = 5 := by decide +kernel
theorem signErase_slots : Challenge.gateSlots signErase = 792 := by decide +kernel
theorem signBracket_t : toffoliCount signBracket = 5 := by decide +kernel
theorem signBracket_m : measurementCount signBracket = 4 := by decide +kernel
theorem signBracket_slots : Challenge.gateSlots signBracket = 791 := by decide +kernel

theorem sten_measure (c : Stair44Resources.Cost) (d : Bool) (j : Nat)
    (lo : 10 ≤ j) (hi : j ≤ 83) :
    c.measure (sten j (!d)) +
        2 * (c.measure Rolling1588.d3short + c.measure Rolling1588.e3short) =
      c.measure (oten j (!d)) := by
  have a := rpk_measure c d j lo (by omega)
  have b := rpk_measure c d (j + 1) (by omega) (by omega)
  cases d <;>
    simp only [sten, oten, sfirst, ssecond, ofirst, osecond, spk, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, if_false, if_true, c.append, c.rename] <;> omega

theorem signBody_measure (c : Stair44Resources.Cost) (d : Bool) :
    c.measure (group84SignBody d) +
        44 * (c.measure Rolling1588.d3short + c.measure Rolling1588.e3short) =
      c.measure (group84Body d) := by
  have h10 := sten_measure c d 10 (by decide) (by decide)
  have h13 := sten_measure c d 13 (by decide) (by decide)
  have h16 := sten_measure c d 16 (by decide) (by decide)
  have h19 := sten_measure c d 19 (by decide) (by decide)
  have h22 := sten_measure c d 22 (by decide) (by decide)
  have h25 := sten_measure c d 25 (by decide) (by decide)
  have h28 := sten_measure c d 28 (by decide) (by decide)
  have h31 := sten_measure c d 31 (by decide) (by decide)
  have h35 := sten_measure c d 35 (by decide) (by decide)
  have h39 := sten_measure c d 39 (by decide) (by decide)
  have h43 := sten_measure c d 43 (by decide) (by decide)
  have h47 := sten_measure c d 47 (by decide) (by decide)
  have h51 := sten_measure c d 51 (by decide) (by decide)
  have h55 := sten_measure c d 55 (by decide) (by decide)
  have h59 := sten_measure c d 59 (by decide) (by decide)
  have h63 := sten_measure c d 63 (by decide) (by decide)
  have h67 := sten_measure c d 67 (by decide) (by decide)
  have h71 := sten_measure c d 71 (by decide) (by decide)
  have h74 := sten_measure c d 74 (by decide) (by decide)
  have h77 := sten_measure c d 77 (by decide) (by decide)
  have h80 := sten_measure c d 80 (by decide) (by decide)
  have h83 := sten_measure c d 83 (by decide) (by decide)
  simp only [group84SignBody, group84Body, ord]
  omega

theorem group_delta (d : Bool) :
    toffoliCount (group84Sign d) + 256 = toffoliCount (group84 d) ∧
    measurementCount (group84Sign d) + 44 = measurementCount (group84 d) ∧
    Challenge.gateSlots (group84Sign d) + 10236 = Challenge.gateSlots (group84 d) := by
  have et := egroup_measure Stair44Resources.tc d 1 9 (by decide) (by decide)
  have em := egroup_measure Stair44Resources.mc d 1 9 (by decide) (by decide)
  have es := egroup_measure Stair44Resources.slots d 1 9 (by decide) (by decide)
  change toffoliCount _ + 9 * (toffoliCount _ + toffoliCount _) = toffoliCount _ at et
  change measurementCount _ + 9 * (measurementCount _ + measurementCount _) = measurementCount _ at em
  change Challenge.gateSlots _ + 9 * (Challenge.gateSlots _ + Challenge.gateSlots _) =
    Challenge.gateSlots _ at es
  have ht := signBody_measure Stair44Resources.tc d
  have hm := signBody_measure Stair44Resources.mc d
  have hs := signBody_measure Stair44Resources.slots d
  have hc := RouteA.Rolling1588.codec_short_counts
  change toffoliCount _ + 44 * (toffoliCount _ + toffoliCount _) = toffoliCount _ at ht
  change measurementCount _ + 44 * (measurementCount _ + measurementCount _) = measurementCount _ at hm
  change Challenge.gateSlots _ + 44 * (Challenge.gateSlots _ + Challenge.gateSlots _) =
    Challenge.gateSlots _ at hs
  cases d <;> simp only [group84Sign, group84, ordered, Bool.false_eq_true, if_false, if_true,
    toffoliCount_append, measurementCount_append, Challenge.gateSlots_append,
    Baselines.rename_gateSlots, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2,
    signBracket_t, signBracket_m, signBracket_slots, signErase_t, signErase_m, signErase_slots] <;> omega

end SignCounts


end ECDSAAdd.Entrant.StairPacket.WindowFieldCosts





section

namespace ECDSAAdd.Entrant.StairPacket.WindowWalkCosts
open Arithmetic MappedCompressed Stair44Resources Partial PartialCosts
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

def firstPackHead : Program :=
  renameProgram StairV3Primitives.xRelabel (StairV3Primitives.orientFlip 425) ++
    renameProgram (OB5.sig 425) (Rolling1588.Integer.packFirst base true 425)

def firstPackTail : Program :=
  StairPhysicalLayout.phaseBMove ++
    renameProgram StairPhysicalLayout.phaseRelabel (StairPhysicalPrimitives.pack 87)

def firstUnpackHead : Program :=
  renameProgram StairPhysicalLayout.phaseRelabel (StairPhysicalPrimitives.unpack 87) ++
    StairPhysicalPhase.phaseBReturn

def firstUnpackTail : Program :=
  renameProgram (OB5.sig 425) (Rolling1588.unpackAtTick true 425) ++
    renameProgram StairV3Primitives.xRelabel (StairV3Primitives.orientFlip 425)

theorem firstPack_split :
    StairConcreteAssembly.checkpointPrimitives.firstPack = firstPackHead ++ firstPackTail := by
  simp only [StairConcreteAssembly.checkpointPrimitives, StairV3Primitives.primitives,
    StairV3Primitives.firstPack, firstPackHead, firstPackTail, List.append_assoc]

theorem firstUnpack_split :
    StairConcreteAssembly.checkpointPrimitives.firstUnpack = firstUnpackHead ++ firstUnpackTail := by
  simp only [StairConcreteAssembly.checkpointPrimitives, StairV3Primitives.primitives,
    StairV3Primitives.firstUnpack, firstUnpackHead, firstUnpackTail, List.append_assoc]

theorem firstPackHead_counts :
    toffoliCount firstPackHead = 96 ∧ measurementCount firstPackHead = 4 ∧
    toffoliCount firstUnpackTail = 98 ∧ measurementCount firstUnpackTail = 2 := by
  have ho := EndOrient425.counts
  have hc := Rolling1588.code_counts true
  have hp : toffoliCount (renameProgram (OB5.sig 425) (Rolling1588.Integer.packFirst base true 425)) = 9 ∧
      measurementCount (renameProgram (OB5.sig 425) (Rolling1588.Integer.packFirst base true 425)) = 4 := by
    simp only [Rolling1588.Integer.packFirst, Rolling1588.Integer.packAfter, Rolling1588.Integer.encode,
      Rolling1588.encodeAt, Rolling1588.codeEncodeAt, show (425 : Nat) ≠ 5 by decide,
      show (425 : Nat) - 5 ≠ 0 by decide, show History5.packDue 425 = true by decide,
      if_false, if_true, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2, hc.1, hc.2.1]
    exact ⟨trivial, trivial⟩
  have hu : toffoliCount (renameProgram (OB5.sig 425) (Rolling1588.unpackAtTick true 425)) = 11 ∧
      measurementCount (renameProgram (OB5.sig 425) (Rolling1588.unpackAtTick true 425)) = 2 := by
    simp only [Rolling1588.unpackAtTick, show (425 : Nat) ≠ 5 by decide,
      show History5.packDue 425 = true by decide, if_false, if_true,
      (renameProgram_counts _ _).1, (renameProgram_counts _ _).2, hc.2.2.1, hc.2.2.2]
    exact ⟨trivial, trivial⟩
  have heq : renameProgram StairV3Primitives.xRelabel (StairV3Primitives.orientFlip 425) = EndOrient425.physP := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [firstPackHead, toffoliCount_append, heq, ho.1, hp.1]
  · rw [firstPackHead, measurementCount_append, heq, ho.2.1, hp.2]
  · rw [firstUnpackTail, toffoliCount_append, heq, hu.1, ho.1]
  · rw [firstUnpackTail, measurementCount_append, heq, hu.2, ho.2.1]

/-- The replacement occupies [45, 425) for `d = true` (folding `firstPackHead`) and [45, 426) for `d = false`;
    suffix ticks start at 426. -/
def forward (d : Bool) (tail : Nat) : Program :=
  renameProgram Stair44WalkMap.first (Rolling1588TickGap.forward d 1 15) ++
  renameProgram Stair44WalkMap.rest (Rolling1588TickGap.forward d 16 29 ++
    Shadow20.MergeCut.forward d ++ Rolling1588TickGap.forward d 426 tail)

def backward (d : Bool) (tail : Nat) : Program :=
  renameProgram Stair44WalkMap.rest (Rolling1588.reverse d 426 tail ++
    Shadow20.MergeCut.reverse d ++ Rolling1588.reverse d 16 29) ++
  renameProgram Stair44WalkMap.first (Rolling1588.reverse d 1 15)

theorem fwd_zero (d : Bool) (i : Nat) : Rolling1588TickGap.forward d i 0 = [] := rfl
theorem rev_zero (d : Bool) (i : Nat) : Rolling1588.reverse d i 0 = [] := rfl

attribute [local irreducible] Shadow20.MergeCut.forward Shadow20.MergeCut.reverse Rolling1588TickGap.forward Rolling1588.reverse
  Stair44WalkRun.forward Stair44WalkRun.backward toffoliCount measurementCount forward backward firstPackHead firstUnpackTail

private theorem walkFalse (c : Cost) (tail f r : Nat)
    (hf : c.measure (Shadow20.MergeCut.forward false) + f = c.measure (Rolling1588TickGap.forward false 45 381))
    (hr : c.measure (Shadow20.MergeCut.reverse false) + r = c.measure (Rolling1588.reverse false 45 381)) :
    c.measure (forward false tail) + f = c.measure (Stair44WalkRun.forward false (410 + tail)) ∧
    c.measure (backward false tail) + r = c.measure (Stair44WalkRun.backward false (410 + tail)) := by
  have a := StairRestSupport.forward_append false 29 16 (381 + tail)
  have b := StairRestSupport.forward_append false 381 45 tail
  have x := StairRestSupport.reverse_append false 29 16 (381 + tail)
  have y := StairRestSupport.reverse_append false 381 45 tail
  rw [show (16 : Nat) + 29 = 45 from rfl] at a x
  rw [show (45 : Nat) + 381 = 426 from rfl] at b y
  rw [b] at a; rw [y] at x
  have num : 410 + tail = 29 + (381 + tail) := by omega
  simp only [Stair44WalkRun.forward, Stair44WalkRun.backward, forward, backward, num, a, x, c.append, c.rename]
  constructor <;> omega

private theorem walkTrue (c : Cost) (f r : Nat)
    (hf : c.measure (Shadow20.MergeCut.forward true) + f = c.measure (Rolling1588TickGap.forward true 45 380) + c.measure firstPackHead)
    (hr : c.measure (Shadow20.MergeCut.reverse true) + r = c.measure firstUnpackTail + c.measure (Rolling1588.reverse true 45 380)) :
    c.measure (forward true 0) + f = c.measure (Stair44WalkRun.forward true 409) + c.measure firstPackHead ∧
    c.measure (backward true 0) + r = c.measure firstUnpackTail + c.measure (Stair44WalkRun.backward true 409) := by
  have a := StairRestSupport.forward_append true 29 16 380
  have x := StairRestSupport.reverse_append true 29 16 380
  rw [show (16 : Nat) + 29 = 45 from rfl] at a x
  have num : (409 : Nat) = 29 + 380 := by omega
  have hnil : c.measure [] = 0 := by
    have h0 := c.append [] []; rw [List.nil_append] at h0; omega
  have h1 : c.measure (forward true 0) = c.measure (Rolling1588TickGap.forward true 1 15) +
      (c.measure (Rolling1588TickGap.forward true 16 29) + c.measure (Shadow20.MergeCut.forward true) + 0) := by
    rw [forward, c.append, c.rename, c.rename, c.append, c.append, fwd_zero, hnil]
  have h2 : c.measure (backward true 0) = (0 + c.measure (Shadow20.MergeCut.reverse true) +
      c.measure (Rolling1588.reverse true 16 29)) + c.measure (Rolling1588.reverse true 1 15) := by
    rw [backward, c.append, c.rename, c.rename, c.append, c.append, rev_zero, hnil]
  have h3 : c.measure (Stair44WalkRun.forward true 409) =
      c.measure (Rolling1588TickGap.forward true 1 15) +
      (c.measure (Rolling1588TickGap.forward true 16 29) + c.measure (Rolling1588TickGap.forward true 45 380)) := by
    rw [Stair44WalkRun.forward, num, a, c.append, c.rename, c.rename, c.append]
  have h4 : c.measure (Stair44WalkRun.backward true 409) =
      (c.measure (Rolling1588.reverse true 45 380) + c.measure (Rolling1588.reverse true 16 29)) +
      c.measure (Rolling1588.reverse true 1 15) := by
    rw [Stair44WalkRun.backward, num, x, c.append, c.rename, c.rename, c.append]
  constructor <;> omega

private theorem subEq {x y a b : Nat} (n : Nat) (hx : x = a) (hy : y = b) (h : a + n = b) : x + n = y := by omega
private theorem subEq2 {x y z a b c : Nat} (n : Nat) (hx : x = a) (hy : y = b) (hz : z = c) (h : a + n = b + c) : x + n = y + z := by omega

theorem exactWalksTrue :
    toffoliCount (forward true 0) + 40087 = toffoliCount (Stair44WalkRun.forward true 409) + toffoliCount firstPackHead ∧
    toffoliCount (backward true 0) + 40237 = toffoliCount firstUnpackTail + toffoliCount (Stair44WalkRun.backward true 409) ∧
    measurementCount (forward true 0) + 18013 = measurementCount (Stair44WalkRun.forward true 409) + measurementCount firstPackHead ∧
    measurementCount (backward true 0) + 17783 = measurementCount firstUnpackTail + measurementCount (Stair44WalkRun.backward true 409) := by
  have sf := StockWindowCosts420.stock424from45 true
  have mcw := Shadow20.MergeCut.mixed_counts true
  have hp := firstPackHead_counts
  simp only [↓reduceIte] at mcw
  have htc : tc.measure = toffoliCount := rfl
  have hmc : mc.measure = measurementCount := rfl
  have t := walkTrue tc 40087 40237
    (by rw [htc]; exact subEq2 40087 mcw.1 sf.1 hp.1 rfl)
    (by rw [htc]; exact subEq2 40237 mcw.2.1 hp.2.2.1 sf.2.2.1 rfl)
  have mv := walkTrue mc 18013 17783
    (by rw [hmc]; exact subEq2 18013 mcw.2.2.1 sf.2.1 hp.2.1 rfl)
    (by rw [hmc]; exact subEq2 17783 mcw.2.2.2 hp.2.2.2 sf.2.2.2 rfl)
  rw [htc] at t; rw [hmc] at mv
  exact ⟨t.1, t.2, mv.1, mv.2⟩

theorem exactWalksFalse (tail : Nat) :
    toffoliCount (forward false tail) + 40041 = toffoliCount (Stair44WalkRun.forward false (410 + tail)) ∧
    toffoliCount (backward false tail) + 40170 = toffoliCount (Stair44WalkRun.backward false (410 + tail)) ∧
    measurementCount (forward false tail) + 17991 = measurementCount (Stair44WalkRun.forward false (410 + tail)) ∧
    measurementCount (backward false tail) + 17761 = measurementCount (Stair44WalkRun.backward false (410 + tail)) := by
  have sf := StockWindowCosts420.stock425from45 false
  have mcw := Shadow20.MergeCut.mixed_counts false
  simp only [Bool.false_eq_true, ↓reduceIte] at mcw
  have htc : tc.measure = toffoliCount := rfl
  have hmc : mc.measure = measurementCount := rfl
  have t := walkFalse tc tail 40041 40170
    (by rw [htc]; exact subEq 40041 mcw.1 sf.1 rfl)
    (by rw [htc]; exact subEq 40170 mcw.2.1 sf.2.2.1 rfl)
  have mv := walkFalse mc tail 17991 17761
    (by rw [hmc]; exact subEq 17991 mcw.2.2.1 sf.2.1 rfl)
    (by rw [hmc]; exact subEq 17761 mcw.2.2.2 sf.2.2.2 rfl)
  rw [htc] at t; rw [hmc] at mv
  exact ⟨t.1, t.2, mv.1, mv.2⟩


def forward440 (tail : Nat) : Program :=
  renameProgram Stair44WalkMap.first (Rolling1588TickGap.forward false 1 15) ++
  renameProgram Stair44WalkMap.rest (Rolling1588TickGap.forward false 16 29 ++
    Shadow20.MergeCut.forward440M ++ Rolling1588TickGap.forward false 441 tail)

def backward440 (tail : Nat) : Program :=
  renameProgram Stair44WalkMap.rest (Rolling1588.reverse false 441 tail ++
    Shadow20.MergeCut.reverse440M ++ Rolling1588.reverse false 16 29) ++
  renameProgram Stair44WalkMap.first (Rolling1588.reverse false 1 15)

attribute [local irreducible] Shadow20.MergeCut.forward440M Shadow20.MergeCut.reverse440M forward440 backward440 in
private theorem walkFalse440 (c : Cost) (tail f r : Nat)
    (hf : c.measure Shadow20.MergeCut.forward440M + f = c.measure (Rolling1588TickGap.forward false 45 396))
    (hr : c.measure Shadow20.MergeCut.reverse440M + r = c.measure (Rolling1588.reverse false 45 396)) :
    c.measure (forward440 tail) + f = c.measure (Stair44WalkRun.forward false (425 + tail)) ∧
    c.measure (backward440 tail) + r = c.measure (Stair44WalkRun.backward false (425 + tail)) := by
  have a := StairRestSupport.forward_append false 29 16 (396 + tail)
  have b := StairRestSupport.forward_append false 396 45 tail
  have x := StairRestSupport.reverse_append false 29 16 (396 + tail)
  have y := StairRestSupport.reverse_append false 396 45 tail
  rw [show (16 : Nat) + 29 = 45 from rfl] at a x
  rw [show (45 : Nat) + 396 = 441 from rfl] at b y
  rw [b] at a; rw [y] at x
  have num : 425 + tail = 29 + (396 + tail) := by omega
  simp only [Stair44WalkRun.forward, Stair44WalkRun.backward, forward440, backward440, num, a, x, c.append, c.rename]
  constructor <;> omega

attribute [local irreducible] Shadow20.MergeCut.forward440M Shadow20.MergeCut.reverse440M forward440 backward440 in
theorem exactWalksFalse440 (tail : Nat) :
    toffoliCount (forward440 tail) + 40555 = toffoliCount (Stair44WalkRun.forward false (425 + tail)) ∧
    toffoliCount (backward440 tail) + 40678 = toffoliCount (Stair44WalkRun.backward false (425 + tail)) ∧
    measurementCount (forward440 tail) + 18209 = measurementCount (Stair44WalkRun.forward false (425 + tail)) ∧
    measurementCount (backward440 tail) + 17978 = measurementCount (Stair44WalkRun.backward false (425 + tail)) := by
  have sf := StockWindowCosts420.stock440from45 false
  have mcw := Shadow20.MergeCut.mixed440_counts
  have htc : tc.measure = toffoliCount := rfl
  have hmc : mc.measure = measurementCount := rfl
  have t := walkFalse440 tc tail 40555 40678
    (by rw [htc]; exact subEq 40555 mcw.1 sf.1 rfl)
    (by rw [htc]; exact subEq 40678 mcw.2.1 sf.2.2.1 rfl)
  have mv := walkFalse440 mc tail 18209 17978
    (by rw [hmc]; exact subEq 18209 mcw.2.2.1 sf.2.1 rfl)
    (by rw [hmc]; exact subEq 17978 mcw.2.2.2 sf.2.2.2 rfl)
  rw [htc] at t; rw [hmc] at mv
  exact ⟨t.1, t.2, mv.1, mv.2⟩

end ECDSAAdd.Entrant.StairPacket.WindowWalkCosts

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowCallerCosts
open Arithmetic MappedCompressed Secp256k1 BalancedField Baselines DirectSkywalk OB5
open StairConcreteAssembly Stair44Resources StairHostsSchedule
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def entryTailPrefix (p : StairSchedule.StairPrimitives)
     : Program :=
  WindowFieldCosts.group84Sign true ++
    StairSchedule.forwardSegment p 87 62 425 450 ++
    OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 85 5 ++
    StairSchedule.forwardSegment p 62 47 450 465 ++
    OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 23 90 3 ++
    StairSchedule.forwardSegment p 47 32 465 480 ++
    OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 31 93 3 ++
    StairSchedule.forwardSegment p 32 22 480 490 ++
    OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 37 96 2 ++
    StairSchedule.forwardSegment p 22 12 490 500 ++
    OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 42 98 2 ++ StairSchedule.forwardLast p

def exitHeadSuffix (p : StairSchedule.StairPrimitives)
     : Program :=
  StairSchedule.reverseLast p ++
    PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1 ++
    PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1 ++
    PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2 ++
    PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2 ++
    PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4 ++
    WindowFieldCosts.group84Sign false

/-- Odd-word half-cell on `base 760` used for cells 2, 3, 4 of `placedFirstPacketOdd`. -/
def oddFirstHalf (divide : Bool) : Program :=
  P1Life.half (base 760) divide base (base 2409)

theorem oddFirstHalf_physical (divide : Bool) : GatePhysical (oddFirstHalf divide) :=
  (P1Life.half_resources (base 760) divide base (base 2409)
    Rolling1588Lifetime.half_ports_nodup RouteA.Rolling1588.route_retired_member).1

theorem oddFirstHalf_support (divide : Bool) :
    JointOdd1588.OddHalfSupport (oddFirstHalf divide) := by
  intro q hq
  have hsub := (P1Life.half_resources (base 760) divide base (base 2409)
    Rolling1588Lifetime.half_ports_nodup RouteA.Rolling1588.route_retired_member).2 hq
  have hne := (Finset.mem_erase.mp hsub).1
  have hmem := Finset.mem_of_mem_erase hsub
  rw [P1Life.junction_footprint_ports, List.mem_toFinset] at hmem
  have hindices : q ∈ (2409 :: 768 :: 1797 :: 1027 ::
      (List.range' 2056 256 ++ List.range' 770 256 ++ (List.range' 512 253 ++ [1540]))).map base := by
    simpa only [List.map_cons, List.map_append, List.map_nil, wireBlock] using hmem
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hindices
  have h760 : i ≠ 760 := fun e => hne (congrArg base e)
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1] at hi
  have inside : i = 2409 ∨ i ∈ Q6EndpointCell.ids := by
    simp only [Q6EndpointCell.ids, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1]
    omega
  refine ⟨?_, ?_⟩
  · rw [StairFirstPacketKernel.LT48T.env]
    rcases inside with rfl | hi
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
  · intro hit
    simp only [StairFirstPacketKernel.LT48T.bad, List.mem_cons, List.not_mem_nil, or_false,
      base_injective.eq_iff] at hit
    omega

theorem oddFirstHalf_slots_le (divide : Bool) :
    Challenge.gateSlots (oddFirstHalf divide) ≤ Challenge.gateSlots (R2Life760.half760 divide) := by
  have h1 := RouteA.slot_half (base 760) divide base (base 2409)
  have h2 := RouteA.slot_record_half divide
  cases divide <;> simp only [oddFirstHalf, Bool.false_eq_true, if_false, if_true] at h1 h2 ⊢ <;> omega

theorem fpSup_bounds (w : Wire) (h : StairWireCheck.fpSup w = true) :
    (16 ≤ w ∧ w < 2330) ∨ w = 2425 := by
  unfold StairWireCheck.fpSup at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  simp only [Wire] at *
  omega

private theorem rebindMany_slots_eq (roles hosts : List Wire) (P : Program) :
    Challenge.gateSlots (StairLoan.rebindMany roles hosts P) = Challenge.gateSlots P := by
  induction roles generalizing hosts with
  | nil => rfl
  | cons r roles ih =>
    cases hosts with
    | nil => rfl
    | cons h hosts => simp only [StairLoan.rebindMany, Baselines.rename_gateSlots, ih]

def entryLowPrefix (p : StairSchedule.StairPrimitives)
     : Program :=
  StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket true)
      (JointOdd1588.placedFirstPacketOdd oddFirstHalf true) ++
    FourScratchWindow.clearProgram ++
    renameProgram Prefix1590.borrow (entryTailPrefix p) ++
    FourScratchWindow.unprefix

def exitLowSuffix (p : StairSchedule.StairPrimitives)
     : Program :=
  FourScratchWindow.clearProgram ++
    renameProgram Prefix1590.borrow (exitHeadSuffix p) ++
    FourScratchWindow.unprefix ++
    StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket false)
      (JointOdd1588.placedFirstPacketOdd oddFirstHalf false)

/-- `exitLowSuffix` without its leading `clearProgram` (the window arrives packed). -/
def exitLowSuffixU (p : StairSchedule.StairPrimitives)
     : Program :=
  renameProgram Prefix1590.borrow (exitHeadSuffix p) ++
    FourScratchWindow.unprefix ++
    StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket false)
      (JointOdd1588.placedFirstPacketOdd oddFirstHalf false)

def entryFieldHosted (p : StairSchedule.StairPrimitives)
     : Program :=
  StairSchedule.fieldRename (entryLowPrefix p) ++
    StairSchedule.paritySetup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename (OddFullPass.P1LifeLoan.entryLowSuffixOdd OddFullPass.P1LifeLoan.hostPlan1542) ++
    StairSchedule.hostedX ++ StairSchedule.paritySetup

def exitFieldHosted (p : StairSchedule.StairPrimitives)
     : Program :=
  StairSchedule.paritySetup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename (OddFullPass.P1LifeLoan.exitLowPrefixOdd OddFullPass.P1LifeLoan.hostPlan1542) ++
    StairSchedule.paritySetup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename (exitLowSuffix p)

/-- The division field's tail prefix with the five packet-cut odd rows. -/
def entryTailPrefixCut : Program :=
  WindowFieldCosts.group84Sign true ++
    (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4 ++
    (PackCutOdd.cutRowOdd 62 47 450 465 23 90 2 ++
    (PackCutOdd.cutRowOdd 47 32 465 480 31 93 2 ++
    (PackCutOdd.cutRowOdd 32 22 480 490 37 96 1 ++
    (PackCutOdd.cutRowOdd 22 12 490 500 42 98 1 ++ StairSchedule.forwardLast checkpointPrimitives)))))

def entryLowPrefixCut : Program :=
  StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket true)
      (JointOdd1588.placedFirstPacketOdd oddFirstHalf true) ++
    FourScratchWindow.clearProgram ++
    renameProgram Prefix1590.borrow entryTailPrefixCut ++
    FourScratchWindow.unprefix

/-- `entryLowPrefixCut` without its trailing `unprefix` (the window stays packed). -/
def entryLowPrefixCutU : Program :=
  StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket true)
      (JointOdd1588.placedFirstPacketOdd oddFirstHalf true) ++
    FourScratchWindow.clearProgram ++
    renameProgram Prefix1590.borrow entryTailPrefixCut

def entryFieldHostedCut : Program :=
  StairSchedule.fieldRename entryLowPrefixCut ++
    StairSchedule.paritySetup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename (OddFullPass.P1LifeLoan.entryLowSuffixOdd OddFullPass.P1LifeLoan.hostPlan1542) ++
    StairSchedule.hostedX ++ StairSchedule.paritySetup

theorem field_delta_tc_div (n : Nat)
    (h : tc.measure (WindowFieldCosts.group84Sign true)=tc.measure (WindowFieldCosts.group true 1 84)+n) :
    tc.measure (entryFieldHosted checkpointPrimitives)+626 =
      tc.measure (StairHostsSchedule.entryFieldHosted checkpointPrimitives hostPlan)+n := by
  have g13 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift true 13 85 5 (by decide) (by decide)).1
  have g22 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift true 22 90 3 (by decide) (by decide)).1
  have g30 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift true 30 93 3 (by decide) (by decide)).1
  have g36 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift true 36 96 2 (by decide) (by decide)).1
  have g41 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift true 41 98 2 (by decide) (by decide)).1
  have g43 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift true 43 100 2 (by decide) (by decide)).1
  have hc := OddFullPass.HalfConvertOdd.canon760OddLoan_counts.1
  have hcn := StairBoundaryLoan.canon760Loan_counts.1
  have hcb : toffoliCount R2SqEp760.canon760 = 254 := by
    rw [StairBoundaryLoan.canon760_eq]
    exact (HalfConvert.counts StairBoundaryLoan.converterLayout760 StairBoundaryLoan.converterLayout760_facts.widths).2.2.1
  have hde := OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan_counts.1
  have hfp := (JointOdd1588.placedFirstPacketOdd_counts_delta oddFirstHalf true
    (P1Life.half_counts (base 760) true base (base 2409)).1
    (P1Life.half_counts (base 760) true base (base 2409)).2).1
  have hrNew := (StairLoan.rebindMany_counts StairSchedule.exclusiveRoles (hostPlan.firstPacket true)
    (JointOdd1588.placedFirstPacketOdd oddFirstHalf true)).1
  have hrOld := (StairLoan.rebindMany_counts StairSchedule.exclusiveRoles (hostPlan.firstPacket true)
    (Rolling1588.placedFirstPacket true)).1
  rw [show tc.measure=toffoliCount from rfl] at h ⊢
  simp only [if_true,WindowFieldCosts.group,entryFieldHosted,entryLowPrefix,entryTailPrefix,
    OddFullPass.P1LifeLoan.entryLowSuffixOdd,OddFullPass.P1LifeLoan.entryTailSuffixOdd,
    StairHostsSchedule.entryFieldHosted,StairHostsSchedule.entryLowPrefix,
    StairHostsSchedule.entryTailPrefix,StairHostsSchedule.entryLowSuffix,
    StairHostsSchedule.entryTailSuffix,StairConcrete.bestLoans_divEndpoint,
    StairConcrete.bestLoans,StairSchedule.fieldRename,StairSchedule.parityRename,
    renameProgram_counts,toffoliCount_append] at *
  simp only [show FoldLoanTop.saving (13 + 1) = 1 from rfl,show FoldLoanTop.saving (22 + 1) = 1 from rfl,show FoldLoanTop.saving (30 + 1) = 1 from rfl,show FoldLoanTop.saving (36 + 1) = 1 from rfl,show FoldLoanTop.saving (41 + 1) = 1 from rfl,show FoldLoanTop.saving (43 + 1) = 1 from rfl] at g13 g22 g30 g36 g41 g43
  norm_num only at g13 g22 g30 g36 g41 g43
  omega

theorem field_delta_tc_mul (n : Nat)
    (h : tc.measure (WindowFieldCosts.group84Sign false)=tc.measure (WindowFieldCosts.group false 1 84)+n) :
    tc.measure (exitFieldHosted checkpointPrimitives)+737 =
      tc.measure (StairHostsSchedule.exitFieldHosted checkpointPrimitives hostPlan)+n := by
  have g13 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift false 13 85 5 (by decide) (by decide)).1
  have g22 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift false 22 90 3 (by decide) (by decide)).1
  have g30 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift false 30 93 3 (by decide) (by decide)).1
  have g36 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift false 36 96 2 (by decide) (by decide)).1
  have g41 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift false 41 98 2 (by decide) (by decide)).1
  have g43 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift false 43 100 2 (by decide) (by decide)).1
  have hct := OddFullPass.HalfConvertOdd.center760OddLoan_counts.1
  have hctn := StairBoundaryLoan.center760Loan_counts.1
  have hctb : toffoliCount R2SqEp760.center760 = 254 := by
    rw [StairBoundaryLoan.center760_eq]
    exact (HalfConvert.counts StairBoundaryLoan.converterLayout760 StairBoundaryLoan.converterLayout760_facts.widths).1
  have hme := OddFullPass.InverseTailCOdd.endPacket760OddLoan44_counts.1
  have hfp := (JointOdd1588.placedFirstPacketOdd_counts_delta oddFirstHalf false
    (P1Life.half_counts (base 760) false base (base 2409)).1
    (P1Life.half_counts (base 760) false base (base 2409)).2).1
  have hrNew := (StairLoan.rebindMany_counts StairSchedule.exclusiveRoles (hostPlan.firstPacket false)
    (JointOdd1588.placedFirstPacketOdd oddFirstHalf false)).1
  have hrOld := (StairLoan.rebindMany_counts StairSchedule.exclusiveRoles (hostPlan.firstPacket false)
    (Rolling1588.placedFirstPacket false)).1
  have cr0 := PackCutOddExit.cutRow0_counts.1
  have cr1 := PackCutOddExit.cutRow1_counts.1
  have cr2 := PackCutOddExit.cutRow2_counts.1
  have cr3 := PackCutOddExit.cutRow3_counts.1
  have cr4 := PackCutOddExit.cutRow4_counts.1
  rw [show tc.measure=toffoliCount from rfl] at h ⊢
  simp only [WindowFieldCosts.group,exitFieldHosted,exitLowSuffix,exitHeadSuffix,
    OddFullPass.P1LifeLoan.exitLowPrefixOdd,OddFullPass.P1LifeLoan.exitHeadPrefixOdd,
    StairHostsSchedule.exitFieldHosted,StairHostsSchedule.exitLowSuffix,
    StairHostsSchedule.exitHeadSuffix,StairHostsSchedule.exitLowPrefix,
    StairHostsSchedule.exitHeadPrefix,StairHostsSchedule.hostedEndpoint,
    StairSchedule.placedEndPacket,StairConcrete.bestLoans,StairConcrete.endPacket,
    Bool.false_eq_true,if_false,if_true,StairSchedule.fieldRename,StairSchedule.parityRename,
    renameProgram_counts,toffoliCount_append] at *
  simp only [show FoldLoanTop.saving (13 + 1) = 1 from rfl,show FoldLoanTop.saving (22 + 1) = 1 from rfl,show FoldLoanTop.saving (30 + 1) = 1 from rfl,show FoldLoanTop.saving (36 + 1) = 1 from rfl,show FoldLoanTop.saving (41 + 1) = 1 from rfl,show FoldLoanTop.saving (43 + 1) = 1 from rfl] at g13 g22 g30 g36 g41 g43
  norm_num only at g13 g22 g30 g36 g41 g43
  omega

theorem field_delta_mc_div (n : Nat)
    (h : mc.measure (WindowFieldCosts.group84Sign true)=mc.measure (WindowFieldCosts.group true 1 84)+n) :
    mc.measure (entryFieldHosted checkpointPrimitives)+1390 =
      mc.measure (StairHostsSchedule.entryFieldHosted checkpointPrimitives hostPlan)+n := by
  have g13 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift true 13 85 5 (by decide) (by decide)).2
  have g22 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift true 22 90 3 (by decide) (by decide)).2
  have g30 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift true 30 93 3 (by decide) (by decide)).2
  have g36 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift true 36 96 2 (by decide) (by decide)).2
  have g41 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift true 41 98 2 (by decide) (by decide)).2
  have g43 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift true 43 100 2 (by decide) (by decide)).2
  have hc := OddFullPass.HalfConvertOdd.canon760OddLoan_counts.2
  have hcn := StairBoundaryLoan.canon760Loan_counts.2
  have hcb : measurementCount R2SqEp760.canon760 = 254 := by
    rw [StairBoundaryLoan.canon760_eq]
    exact (HalfConvert.counts StairBoundaryLoan.converterLayout760 StairBoundaryLoan.converterLayout760_facts.widths).2.2.2
  have hde := OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan_counts.2
  have hfp := (JointOdd1588.placedFirstPacketOdd_counts_delta oddFirstHalf true
    (P1Life.half_counts (base 760) true base (base 2409)).1
    (P1Life.half_counts (base 760) true base (base 2409)).2).2
  have hrNew := (StairLoan.rebindMany_counts StairSchedule.exclusiveRoles (hostPlan.firstPacket true)
    (JointOdd1588.placedFirstPacketOdd oddFirstHalf true)).2
  have hrOld := (StairLoan.rebindMany_counts StairSchedule.exclusiveRoles (hostPlan.firstPacket true)
    (Rolling1588.placedFirstPacket true)).2
  rw [show mc.measure=measurementCount from rfl] at h ⊢
  simp only [WindowFieldCosts.group,entryFieldHosted,entryLowPrefix,entryTailPrefix,
    OddFullPass.P1LifeLoan.entryLowSuffixOdd,OddFullPass.P1LifeLoan.entryTailSuffixOdd,
    StairHostsSchedule.entryFieldHosted,StairHostsSchedule.entryLowPrefix,
    StairHostsSchedule.entryTailPrefix,StairHostsSchedule.entryLowSuffix,
    StairHostsSchedule.entryTailSuffix,StairConcrete.bestLoans_divEndpoint,
    StairConcrete.bestLoans,StairSchedule.fieldRename,StairSchedule.parityRename,
    renameProgram_counts,measurementCount_append] at *
  simp only [show FoldLoanTop.saving (13 + 1) = 1 from rfl,show FoldLoanTop.saving (22 + 1) = 1 from rfl,show FoldLoanTop.saving (30 + 1) = 1 from rfl,show FoldLoanTop.saving (36 + 1) = 1 from rfl,show FoldLoanTop.saving (41 + 1) = 1 from rfl,show FoldLoanTop.saving (43 + 1) = 1 from rfl] at g13 g22 g30 g36 g41 g43
  norm_num only at g13 g22 g30 g36 g41 g43
  omega

theorem field_delta_mc_mul (n : Nat)
    (h : mc.measure (WindowFieldCosts.group84Sign false)=mc.measure (WindowFieldCosts.group false 1 84)+n) :
    mc.measure (exitFieldHosted checkpointPrimitives)+1715 =
      mc.measure (StairHostsSchedule.exitFieldHosted checkpointPrimitives hostPlan)+n := by
  have g13 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift false 13 85 5 (by decide) (by decide)).2
  have g22 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift false 22 90 3 (by decide) (by decide)).2
  have g30 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift false 30 93 3 (by decide) (by decide)).2
  have g36 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift false 36 96 2 (by decide) (by decide)).2
  have g41 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift false 41 98 2 (by decide) (by decide)).2
  have g43 := (OddFullPass.P1LifeLoan.hostedGroup_counts_shift false 43 100 2 (by decide) (by decide)).2
  have hct := OddFullPass.HalfConvertOdd.center760OddLoan_counts.2
  have hctn := StairBoundaryLoan.center760Loan_counts.2
  have hctb : measurementCount R2SqEp760.center760 = 254 := by
    rw [StairBoundaryLoan.center760_eq]
    exact (HalfConvert.counts StairBoundaryLoan.converterLayout760 StairBoundaryLoan.converterLayout760_facts.widths).2.1
  have hme := OddFullPass.InverseTailCOdd.endPacket760OddLoan44_counts.2
  have hfp := (JointOdd1588.placedFirstPacketOdd_counts_delta oddFirstHalf false
    (P1Life.half_counts (base 760) false base (base 2409)).1
    (P1Life.half_counts (base 760) false base (base 2409)).2).2
  have hrNew := (StairLoan.rebindMany_counts StairSchedule.exclusiveRoles (hostPlan.firstPacket false)
    (JointOdd1588.placedFirstPacketOdd oddFirstHalf false)).2
  have hrOld := (StairLoan.rebindMany_counts StairSchedule.exclusiveRoles (hostPlan.firstPacket false)
    (Rolling1588.placedFirstPacket false)).2
  have cr0 := PackCutOddExit.cutRow0_counts.2
  have cr1 := PackCutOddExit.cutRow1_counts.2
  have cr2 := PackCutOddExit.cutRow2_counts.2
  have cr3 := PackCutOddExit.cutRow3_counts.2
  have cr4 := PackCutOddExit.cutRow4_counts.2
  rw [show mc.measure=measurementCount from rfl] at h ⊢
  simp only [WindowFieldCosts.group,exitFieldHosted,exitLowSuffix,exitHeadSuffix,
    OddFullPass.P1LifeLoan.exitLowPrefixOdd,OddFullPass.P1LifeLoan.exitHeadPrefixOdd,
    StairHostsSchedule.exitFieldHosted,StairHostsSchedule.exitLowSuffix,
    StairHostsSchedule.exitHeadSuffix,StairHostsSchedule.exitLowPrefix,
    StairHostsSchedule.exitHeadPrefix,StairHostsSchedule.hostedEndpoint,
    StairSchedule.placedEndPacket,StairConcrete.bestLoans,StairConcrete.endPacket,
    Bool.false_eq_true,if_false,if_true,StairSchedule.fieldRename,StairSchedule.parityRename,
    renameProgram_counts,measurementCount_append] at *
  simp only [show FoldLoanTop.saving (13 + 1) = 1 from rfl,show FoldLoanTop.saving (22 + 1) = 1 from rfl,show FoldLoanTop.saving (30 + 1) = 1 from rfl,show FoldLoanTop.saving (36 + 1) = 1 from rfl,show FoldLoanTop.saving (41 + 1) = 1 from rfl,show FoldLoanTop.saving (43 + 1) = 1 from rfl] at g13 g22 g30 g36 g41 g43
  norm_num only at g13 g22 g30 g36 g41 g43
  omega

theorem field_delta_slots (d : Bool) (n : Nat)
    (h : slots.measure (WindowFieldCosts.group84Sign d)=slots.measure (WindowFieldCosts.group d 1 84)+n) :
    (if d then slots.measure (entryFieldHosted checkpointPrimitives)
     else slots.measure (exitFieldHosted checkpointPrimitives)) ≤
    (if d then slots.measure (StairHostsSchedule.entryFieldHosted checkpointPrimitives hostPlan)
     else slots.measure (StairHostsSchedule.exitFieldHosted checkpointPrimitives hostPlan))+n+
      (if d then 11871 else 12131) := by
  have g13 := OddFullPass.P1LifeLoan.hostedGroup_slots_shift d 13 85 5 (by decide) (by decide)
  have g22 := OddFullPass.P1LifeLoan.hostedGroup_slots_shift d 22 90 3 (by decide) (by decide)
  have g30 := OddFullPass.P1LifeLoan.hostedGroup_slots_shift d 30 93 3 (by decide) (by decide)
  have g36 := OddFullPass.P1LifeLoan.hostedGroup_slots_shift d 36 96 2 (by decide) (by decide)
  have g41 := OddFullPass.P1LifeLoan.hostedGroup_slots_shift d 41 98 2 (by decide) (by decide)
  have g43 := OddFullPass.P1LifeLoan.hostedGroup_slots_shift d 43 100 2 (by decide) (by decide)
  have hc := OddFullPass.HalfConvertOdd.canon760OddLoan_slots_le
  have hct := OddFullPass.HalfConvertOdd.center760OddLoan_slots_le
  have hde := OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan_slots_le
  have hme := OddFullPass.InverseTailCOdd.endPacket760OddLoan44_slots_le
  have hfp := JointOdd1588.placedFirstPacketOdd_slots_le oddFirstHalf d (oddFirstHalf_slots_le d)
  have hrNew := rebindMany_slots_eq StairSchedule.exclusiveRoles (hostPlan.firstPacket d)
    (JointOdd1588.placedFirstPacketOdd oddFirstHalf d)
  have hrOld := rebindMany_slots_eq StairSchedule.exclusiveRoles (hostPlan.firstPacket d)
    (Rolling1588.placedFirstPacket d)
  have cs0 := PackCutOddExit.cutRow0_slots
  have cs1 := PackCutOddExit.cutRow1_slots
  have cs2 := PackCutOddExit.cutRow2_slots
  have cs3 := PackCutOddExit.cutRow3_slots
  have cs4 := PackCutOddExit.cutRow4_slots
  rw [show slots.measure=Challenge.gateSlots from rfl] at h ⊢
  cases d <;> simp only [Bool.false_eq_true,if_true,if_false,WindowFieldCosts.group,
    entryFieldHosted,exitFieldHosted,entryLowPrefix,exitLowSuffix,
    entryTailPrefix,exitHeadSuffix,OddFullPass.P1LifeLoan.entryLowSuffixOdd,
    OddFullPass.P1LifeLoan.exitLowPrefixOdd,OddFullPass.P1LifeLoan.entryTailSuffixOdd,
    OddFullPass.P1LifeLoan.exitHeadPrefixOdd,
    StairHostsSchedule.entryFieldHosted,StairHostsSchedule.exitFieldHosted,
    StairHostsSchedule.entryLowPrefix,StairHostsSchedule.exitLowSuffix,
    StairHostsSchedule.entryTailPrefix,StairHostsSchedule.exitHeadSuffix,
    StairHostsSchedule.entryLowSuffix,StairHostsSchedule.exitLowPrefix,
    StairHostsSchedule.entryTailSuffix,StairHostsSchedule.exitHeadPrefix,
    StairHostsSchedule.hostedEndpoint,StairSchedule.placedEndPacket,
    StairConcrete.bestLoans_divEndpoint,StairConcrete.bestLoans,StairConcrete.endPacket,
    StairSchedule.fieldRename,StairSchedule.parityRename,
    Baselines.rename_gateSlots,Challenge.gateSlots_append] at * <;> (norm_num only at g13 g22 g30 g36 g41 g43; omega)

open Stair44Outer

def divide : Program :=
  phasePlace (WindowWalkCosts.forward true 0) ++ phasePlace WindowWalkCosts.firstPackTail ++
    kernelPlace entryFieldHostedCut ++
    phasePlace reverseEnd ++ phasePlace (WindowWalkCosts.backward false 80) ++
    phasePlace (renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base))

def multiply (k : Nat) : Program :=
  phasePlace (WindowWalkCosts.forward false 79) ++ phasePlace forwardEnd ++
    kernelPlace (exitFieldHosted checkpointPrimitives) ++
    phasePlace WindowWalkCosts.firstUnpackHead ++ phasePlace (WindowWalkCosts.backward true 0) ++
    Stair44PointMap.switchX (phasePlace (ParityXExitInverse23Kernel.x1N k))

def generic (cx cy : Fp) : Program :=
  Stair44PointMap.encodeY (EntryFuseOdd.entryYAllOdd layout (-cy)) ++
    Stair44PointMap.switchX (FlagEntry.entryXNew layout (FlagEntry.pkW layout) (-cx)) ++
    divide ++ Stair44Square.program (ReflectionE1.correction cx) ++ multiply cx.val ++
    Stair44PointMap.encodeY (EntryFuseOdd.exitYAllOdd layout cy)

def borrowGeneric (cx cy : Fp) := renameProgram (Equiv.swap layout.doubleSelect layout.control)
  (renameProgram (FlagTop.rho layout) (generic cx cy))

def finite (C : Point) (cx cy : Fp) : Program :=
  Stair44PointMap.encode (FlagTop.stageNew layout C (FlagEntry.pkW layout) ++
    AboveFieldPointDevelop.encode C ++ AboveFieldPointDevelop.eraseB) ++
    borrowGeneric cx cy ++ Stair44PointMap.encode (AboveFieldPointDevelop.loadB ++
      AboveFieldPointDevelop.decode C ++ ControlPointEncodingDevelop.borrowOut C)

def program (C : Point) : Program := match C with
  | .zero => []
  | @WeierstrassCurve.Affine.Point.some _ _ _ cx cy hc =>
      renameProgram (Wrapper5.U layout) (finite (.some hc) cx cy)

theorem tailPrefix_rows : entryTailPrefix checkpointPrimitives = WindowFieldCosts.group84Sign true ++
      ((StairSchedule.forwardSegment checkpointPrimitives 87 62 425 450 ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 85 (4 + 1)) ++
      ((StairSchedule.forwardSegment checkpointPrimitives 62 47 450 465 ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 23 90 (2 + 1)) ++
      ((StairSchedule.forwardSegment checkpointPrimitives 47 32 465 480 ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 31 93 (2 + 1)) ++
      ((StairSchedule.forwardSegment checkpointPrimitives 32 22 480 490 ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 37 96 (1 + 1)) ++
      ((StairSchedule.forwardSegment checkpointPrimitives 22 12 490 500 ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 42 98 (1 + 1)) ++
        StairSchedule.forwardLast checkpointPrimitives))))) := by
  simp only [entryTailPrefix, List.append_assoc]

theorem tail_sublist : entryTailPrefixCut.Sublist (entryTailPrefix checkpointPrimitives) := by
  rw [tailPrefix_rows]
  unfold entryTailPrefixCut
  exact (List.Sublist.refl _).append ((PackCutOdd.row_subOdd 87 62 425 450 14 85 4 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp1_1542).append
    ((PackCutOdd.row_subOdd 62 47 450 465 23 90 2 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp2_1542).append
    ((PackCutOdd.row_subOdd 47 32 465 480 31 93 2 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp3_1542).append
    ((PackCutOdd.row_subOdd 32 22 480 490 37 96 1 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp4_1542).append
    ((PackCutOdd.row_subOdd 22 12 490 500 42 98 1 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp5_1542).append
    (List.Sublist.refl _))))))

theorem low_sublist : entryLowPrefixCut.Sublist (entryLowPrefix checkpointPrimitives) := by
  unfold entryLowPrefixCut entryLowPrefix
  exact ((List.Sublist.refl _).append (PackCutSub.rename_sub _ tail_sublist)).append (List.Sublist.refl _)

theorem field_sublist : entryFieldHostedCut.Sublist (entryFieldHosted checkpointPrimitives) := by
  have f : (StairSchedule.fieldRename entryLowPrefixCut).Sublist
      (StairSchedule.fieldRename (entryLowPrefix checkpointPrimitives)) :=
    PackCutSub.rename_sub _ (PackCutSub.rename_sub _ low_sublist)
  unfold entryFieldHostedCut entryFieldHosted
  exact ((((f.append (List.Sublist.refl _)).append (List.Sublist.refl _)).append (List.Sublist.refl _)).append
    (List.Sublist.refl _)).append (List.Sublist.refl _)

/-- One cut odd row costs the placed `ep` and `dp` less, for every additive renaming-invariant cost. -/
theorem rowOdd_cost (c : Cost) (B N s f d first cc : Nat)
    (h1 : s + 1 ≤ 5 * first + 5) (h2 : 5 * first + 5 + 1 ≤ f)
    (h5 : 5 * first + 5 ≠ 5) (hdue : History5.packDue (5 * first + 5) = true) (hf0 : first ≠ 0)
    (hdp : StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop d)
        (OddFullPass.P1LifeLoan.hostPlan1542.group true d first (cc + 1))
        (renameProgram (OB5.sig 511) (renameProgram (shifted (Placement5.pi first))
          (Rolling1588.onPacket first Rolling1588.dp))) =
      renameProgram (MeasuredCodec5.label (History5.historyMap
        (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf (s + 1))) (5 * first)))
        Rolling1588.dp) :
    c.measure (StairSchedule.forwardSegment checkpointPrimitives B N s f ++
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true d first (cc + 1)) =
      c.measure (PackCutOdd.cutRowOdd B N s f d first cc) + (c.measure Rolling1588.ep + c.measure Rolling1588.dp) := by
  obtain ⟨X, M, Y, ho, hc⟩ := PackCutOdd.row_shapeOdd B N s f d first cc h1 h2 h5 hdue hf0 hdp
  rw [ho, hc]
  simp only [c.append, c.rename]
  omega

theorem rows_cost (c : Cost) :
    c.measure (entryTailPrefix checkpointPrimitives) =
      c.measure entryTailPrefixCut + 5 * (c.measure Rolling1588.ep + c.measure Rolling1588.dp) := by
  have r1 := rowOdd_cost c 87 62 425 450 14 85 4 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp1_1542
  have r2 := rowOdd_cost c 62 47 450 465 23 90 2 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp2_1542
  have r3 := rowOdd_cost c 47 32 465 480 31 93 2 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp3_1542
  have r4 := rowOdd_cost c 32 22 480 490 37 96 1 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp4_1542
  have r5 := rowOdd_cost c 22 12 490 500 42 98 1 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp5_1542
  rw [tailPrefix_rows]
  simp only [entryTailPrefixCut, c.append] at r1 r2 r3 r4 r5 ⊢
  omega

theorem field_cut (c : Cost) :
    c.measure (entryFieldHosted checkpointPrimitives) =
      c.measure entryFieldHostedCut + 5 * (c.measure Rolling1588.ep + c.measure Rolling1588.dp) := by
  have hr := rows_cost c
  simp only [entryFieldHosted, entryFieldHostedCut, entryLowPrefix, entryLowPrefixCut,
    StairSchedule.fieldRename, StairSchedule.parityRename, c.rename, c.append]
  omega

theorem kernels (c : Cost) (gainF gainR tailSave fieldExtra : Nat)
    (dF : c.measure (WindowWalkCosts.forward true 0)+gainF=c.measure (Stair44WalkRun.forward true 409)+c.measure WindowWalkCosts.firstPackHead)
    (dR : c.measure (WindowWalkCosts.backward false 80)+gainR=c.measure (Stair44WalkRun.backward false 490))
    (h : c.measure (entryFieldHosted checkpointPrimitives)+tailSave=
      c.measure (StairHostsSchedule.entryFieldHosted checkpointPrimitives hostPlan)+fieldExtra) :
    c.measure divide+gainF+gainR+tailSave+5 * (c.measure Rolling1588.ep + c.measure Rolling1588.dp)=
      c.measure Stair44Outer.divide+fieldExtra := by
  have hc := field_cut c
  have hfp := WindowWalkCosts.firstPack_split
  simp only [divide,Stair44Outer.divide,hfp,phasePlace,kernelPlace,c.append,c.rename]
  omega

theorem kernelsM (c : Cost) (k gainF gainR tailSave fieldExtra : Nat)
    (mF : c.measure (WindowWalkCosts.forward false 79)+gainF=c.measure (Stair44WalkRun.forward false 489))
    (mR : c.measure (WindowWalkCosts.backward true 0)+gainR=c.measure WindowWalkCosts.firstUnpackTail+c.measure (Stair44WalkRun.backward true 409))
    (h : c.measure (exitFieldHosted checkpointPrimitives)+tailSave=
      c.measure (StairHostsSchedule.exitFieldHosted checkpointPrimitives hostPlan)+fieldExtra) :
    c.measure (multiply k)+gainF+gainR+tailSave=c.measure (Stair44Outer.multiply k)+fieldExtra := by
  have hfu := WindowWalkCosts.firstUnpack_split
  simp only [multiply,Stair44Outer.multiply,hfu,phasePlace,kernelPlace,c.append,c.rename,Stair44PointMap.switchX]
  omega

theorem finite_delta (c : Cost) (C : Point) (cx cy : Fp) (gain : Nat)
    (hEn : c.measure (EntryFuseOdd.entryYAllOdd layout (-cy)) = c.measure (ParityUniform.entryYAll layout (-cy)))
    (hEx : c.measure (EntryFuseOdd.exitYAllOdd layout cy) = c.measure (ParityUniform.exitYAll layout cy))
    (h : c.measure divide+c.measure (multiply cx.val)+gain =
      c.measure Stair44Outer.divide+c.measure (Stair44Outer.multiply cx.val)) :
    c.measure (finite C cx cy)+gain=c.measure (Stair44Outer.finite C cx cy) := by
  simp only [finite,Stair44Outer.finite,borrowGeneric,Stair44Outer.borrowGeneric,
    generic,Stair44Outer.generic,Stair44PointMap.encodeY,c.append,c.rename,hEn,hEx]
  omega

end ECDSAAdd.Entrant.StairPacket.WindowCallerCosts



section

namespace ECDSAAdd.Entrant.StairPacket.WindowCallerCosts
open Arithmetic MappedCompressed Secp256k1 BalancedField Baselines DirectSkywalk OB5
open StairConcreteAssembly Stair44Resources StairHostsSchedule
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

section
attribute [local irreducible] WindowFieldCosts.group84Sign WindowFieldCosts.group84
  WindowFieldCosts.group toffoliCount measurementCount

private theorem fieldCountScalar (stock signed field total saving extra : Nat)
    (before : stock = field + total) (after : signed + saving = stock)
    (offset : total = saving + extra) : signed = field + extra := by omega

private theorem fieldCountTransport (c : Cost) (f : Program → Nat) (measure_eq : c.measure = f)
    (stock signed field : Program) (total saving extra : Nat)
    (before : f stock = f field + total) (after : f signed + saving = f stock)
    (offset : total = saving + extra) : c.measure signed = c.measure field + extra :=
  Eq.mpr (congrArg (fun measure : Program → Nat => measure signed = measure field + extra) measure_eq)
    (fieldCountScalar (f stock) (f signed) (f field) total saving extra before after offset)

private theorem fieldTcDiv :
    tc.measure (WindowFieldCosts.group84Sign true)=tc.measure (WindowFieldCosts.group true 1 84)+808 :=
  fieldCountTransport tc toffoliCount rfl
    (WindowFieldCosts.group84 true) (WindowFieldCosts.group84Sign true) (WindowFieldCosts.group true 1 84)
    1064 256 808 WindowFieldCosts.group_cost_div.1
    (WindowFieldCosts.SignCounts.group_delta true).1 rfl
private theorem fieldMcDiv :
    mc.measure (WindowFieldCosts.group84Sign true)=mc.measure (WindowFieldCosts.group true 1 84)+642 :=
  fieldCountTransport mc measurementCount rfl
    (WindowFieldCosts.group84 true) (WindowFieldCosts.group84Sign true) (WindowFieldCosts.group true 1 84)
    686 44 642 WindowFieldCosts.group_cost_div.2
    (WindowFieldCosts.SignCounts.group_delta true).2.1 rfl
private theorem fieldTcMul :
    tc.measure (WindowFieldCosts.group84Sign false)=tc.measure (WindowFieldCosts.group false 1 84)+720 :=
  fieldCountTransport tc toffoliCount rfl
    (WindowFieldCosts.group84 false) (WindowFieldCosts.group84Sign false) (WindowFieldCosts.group false 1 84)
    976 256 720 WindowFieldCosts.group_cost_mul.1
    (WindowFieldCosts.SignCounts.group_delta false).1 rfl
private theorem fieldMcMul :
    mc.measure (WindowFieldCosts.group84Sign false)=mc.measure (WindowFieldCosts.group false 1 84)+532 :=
  fieldCountTransport mc measurementCount rfl
    (WindowFieldCosts.group84 false) (WindowFieldCosts.group84Sign false) (WindowFieldCosts.group false 1 84)
    576 44 532 WindowFieldCosts.group_cost_mul.2
    (WindowFieldCosts.SignCounts.group_delta false).2.1 rfl

end

private theorem pair_delta2 {a b x y g h i j t1 t2 f1 f2 r : Nat}
    (l : a+g+h+t1=x+f1) (rr : b+i+j+t2=y+f2) (v : g+h+t1+i+j+t2=r+f1+f2) : a+b+r=x+y := by omega
attribute [local irreducible] Stair44Outer.divide Stair44Outer.multiply divide multiply
  finite Stair44Outer.finite WindowWalkCosts.forward WindowWalkCosts.backward
  WindowFieldCosts.group84Sign WindowFieldCosts.group Stair44WalkRun.forward Stair44WalkRun.backward
  toffoliCount measurementCount

theorem tc_div : tc.measure divide+40087+40170+691=tc.measure Stair44Outer.divide+808 := by
  have htc : tc.measure = toffoliCount := rfl
  have k := kernels tc 40087 40170 626 808
    (by rw [htc]; exact WindowWalkCosts.exactWalksTrue.1)
    (by rw [htc]; exact (WindowWalkCosts.exactWalksFalse 80).2.1)
    (field_delta_tc_div 808 fieldTcDiv)
  have e : tc.measure Rolling1588.ep + tc.measure Rolling1588.dp = 13 := by
    rw [htc, PackCutCounts.tc_ep, PackCutCounts.tc_dp]
  omega

theorem tc_mul (k : Nat) : tc.measure (multiply k)+40041+40237+737=tc.measure (Stair44Outer.multiply k)+720 := by
  have htc : tc.measure = toffoliCount := rfl
  exact kernelsM tc k 40041 40237 737 720
    (by rw [htc]; exact (WindowWalkCosts.exactWalksFalse 79).1)
    (by rw [htc]; exact WindowWalkCosts.exactWalksTrue.2.1)
    (field_delta_tc_mul 720 fieldTcMul)

theorem mc_div : mc.measure divide+18013+17761+1415=mc.measure Stair44Outer.divide+642 := by
  have hmc : mc.measure = measurementCount := rfl
  have k := kernels mc 18013 17761 1390 642
    (by rw [hmc]; exact WindowWalkCosts.exactWalksTrue.2.2.1)
    (by rw [hmc]; exact (WindowWalkCosts.exactWalksFalse 80).2.2.2)
    (field_delta_mc_div 642 fieldMcDiv)
  have e : mc.measure Rolling1588.ep + mc.measure Rolling1588.dp = 5 := by
    rw [hmc]; exact PackCutCounts.mc_epdp
  omega

theorem mc_mul (k : Nat) : mc.measure (multiply k)+17991+17783+1715=mc.measure (Stair44Outer.multiply k)+532 := by
  have hmc : mc.measure = measurementCount := rfl
  exact kernelsM mc k 17991 17783 1715 532
    (by rw [hmc]; exact (WindowWalkCosts.exactWalksFalse 79).2.2.1)
    (by rw [hmc]; exact WindowWalkCosts.exactWalksTrue.2.2.2)
    (field_delta_mc_mul 532 fieldMcMul)

theorem deltas (C : Point) (cx cy : Fp) :
    toffoliCount (finite C cx cy)+160435=toffoliCount (Stair44Outer.finite C cx cy) ∧
    measurementCount (finite C cx cy)+73504=measurementCount (Stair44Outer.finite C cx cy) := by
  have htc : tc.measure = toffoliCount := rfl
  have hmc : mc.measure = measurementCount := rfl
  have h1 := finite_delta tc C cx cy 160435
    (by rw [htc]; exact OddOuterBridge.entryYAllOdd_tc_eq layout layout_widths (-cy))
    (by rw [htc]; exact OddOuterBridge.exitYAllOdd_tc_eq layout layout_widths cy)
    (pair_delta2 tc_div (tc_mul _) rfl)
  have h2 := finite_delta mc C cx cy 73504
    (by rw [hmc]; exact OddOuterBridge.entryYAllOdd_mc_eq layout layout_widths (-cy))
    (by rw [hmc]; exact OddOuterBridge.exitYAllOdd_mc_eq layout layout_widths cy)
    (pair_delta2 mc_div (mc_mul _) rfl)
  rw [htc] at h1; rw [hmc] at h2
  exact ⟨h1, h2⟩

theorem totals (C : Point) : toffoliCount (program C) ≤ 2007140 ∧
    measurementCount (program C) ≤ 1446082 := by
  have h := Stair44Resources.totals C
  cases C with
  | zero => change toffoliCount [] ≤ _ ∧ measurementCount [] ≤ _; simp [toffoliCount,measurementCount]
  | @some cx cy hc =>
    have d := deltas (.some hc) cx cy
    simp only [program,Stair44Outer.program,(renameProgram_counts _ _).1,
      (renameProgram_counts _ _).2] at h ⊢
    exact ⟨by omega,by omega⟩

end ECDSAAdd.Entrant.StairPacket.WindowCallerCosts


section

namespace ECDSAAdd.Entrant.StairPacket.WindowSites
open Arithmetic MappedCompressed StairSiteAvoidance StairSiteEasy StairConcreteAssembly
open ArchiveFieldScratch StairArchiveRelease StairArchiveNativeCut StairArchiveTen

def reserved : List Wire := StairPhysicalInventory.physicalHoles
theorem subset {q : Wire} (h : q∈reserved) : q∈StairPhysicalInventory.physicalHoles := h

theorem weaken {P : Program} {f : Wire → Wire} (h : PieceOK StairPhysicalInventory.physicalHoles f P) :
    PieceOK reserved f P := h

theorem app {a b : Program} {f : Wire → Wire} {hs : List Wire} :
    PieceOK hs f (a++b) ↔ PieceOK hs f a ∧ PieceOK hs f b := by
  refine ⟨fun h => ⟨?_,?_⟩,fun h => h.1.append h.2⟩ <;>
    constructor <;> intro q hq
  · exact h.1 q (wires_append a b ▸ Finset.mem_union_left _ hq)
  · exact h.2 q (wires_append a b ▸ Finset.mem_union_left _ hq)
  · exact h.1 q (wires_append a b ▸ Finset.mem_union_right _ hq)
  · exact h.2 q (wires_append a b ▸ Finset.mem_union_right _ hq)

theorem ren {a : Program} {f g : Wire → Wire} {hs : List Wire} :
    PieceOK hs f (renameProgram g a) ↔ PieceOK hs (fun q => f (g q)) a := by
  refine ⟨fun h => ⟨?_,?_⟩,PieceOK.rename⟩ <;> intro x hx
  · exact h.1 (g x) (renameProgram_support g a ▸ Finset.mem_image.mpr ⟨x,hx,rfl⟩)
  · exact h.2 (g x) (renameProgram_support g a ▸ Finset.mem_image.mpr ⟨x,hx,rfl⟩)

private theorem singleton_ok {q : Wire} (h : Stair44OuterSites.fit q=true) :
    q∈StairHoleSupport.recordArena ∧ q∉StairHoleSupport.oldHoles ∧ q∉reserved := by
  let P : Program := [.X q]
  have inv : PieceOK StairPhysicalInventory.physicalHoles id P := Stair44OuterSites.fits
    (fun x hx => by
      have eq : x=q := by simpa [P,wires,Instr.wires] using hx
      exact eq ▸ h)
  have here : q∈wires P := by simp [P,wires,Instr.wires]
  exact ⟨(inv.1 q here).1,(inv.1 q here).2,(weaken inv).2 q here⟩

private theorem tagOK : 4835∈StairHoleSupport.recordArena ∧ 4835∉StairHoleSupport.oldHoles ∧
    4835∉Stair44FieldSites.holes := by
  rw [StairPhysicalLayout.recordArena_eq,StairPhysicalLayout.oldHoles_eq]
  decide +kernel

private theorem addresses (j : Nat) (hj : j∈List.range' 1 83) (q : Wire) (hq : q∈layout j) :
    Stair44OuterSites.fit q=true ∨ q=4835 := by
  have p := List.all_eq_true.mp packets_exact j hj
  dsimp only [packetOK,Id.run,pure] at p
  simp only [Bool.and_eq_true] at p
  simp only [layout,transient_exact,List.mem_append,List.mem_cons] at hq
  rcases hq with a | a | a
  · have z := List.all_eq_true.mp p.2 q a
    simp only [Bool.and_eq_true] at z
    exact Or.inl z.1
  · exact Or.inr a
  · exact Or.inl (List.all_eq_true.mp permanent_exact.2 q a)

theorem hook43 (j : Nat) (hj : j∈List.range' 1 83) (op : Stage) :
    PieceOK Stair44FieldSites.holes TP (fieldHook j op) := by
  rw [fieldHook,ren]
  have cover (x : Wire) (hx : x∈wires (program op)) :
      TP (fieldPort j x)∈StairHoleSupport.recordArena ∧
      TP (fieldPort j x)∉StairHoleSupport.oldHoles ∧ TP (fieldPort j x)∉Stair44FieldSites.holes := by
    have lt := Finset.mem_range.mp (sub op hx)
    have sl := (layout_frame j hj).2
    have small : x < (layout j).length := sl ▸ lt
    have member : port j x ∈ layout j := by
      simp only [port,List.getElem?_eq_getElem small,Option.getD_some,List.getElem_mem]
    change StairOuterPlacement.outerPlace _ ∈ _ ∧ _ ∧ _
    simp only [show TP=StairOuterPlacement.outerPlace from rfl,StairPlaceFast.outerPlace_eqB,placed_port j hj x lt]
    rcases addresses j hj _ member with p|e
    · have sok := singleton_ok p
      exact ⟨sok.1, sok.2.1, fun h => sok.2.2 (Stair44FieldSites.hsub _ h)⟩
    · rw [e]; exact tagOK
  exact ⟨fun x hx => ⟨(cover x hx).1,(cover x hx).2.1⟩,fun x hx => (cover x hx).2.2⟩

theorem width {P : Program} (h : PieceOK reserved id P) : Challenge.qubits P ≤ 1542 := by
  have listOK := StairCertificate.holeList_of_physical_sub reserved
    (by rw [reserved, StairPhysicalLayout.physicalHoles_eq_nat]; decide +kernel) (fun _ hx => subset hx)
  have hq := StairCertificate.qubits_le_holes reserved listOK P (holePlacement_of_ok h)
  have hlen : reserved.length = 44 := by rw [reserved, StairPhysicalLayout.physicalHoles_eq_nat]; decide +kernel
  omega
end ECDSAAdd.Entrant.StairPacket.WindowSites

end

section

namespace ECDSAAdd.Entrant.StairPacket.PartialSites
open Arithmetic MappedCompressed Partial StairSiteAvoidance
set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

attribute [local irreducible] wires domain

theorem forwardMixed_domain (d : Bool) : Covered (Shadow20.MergeCut.forward d) := by
  intro q h
  rw [domain_eq]
  exact Shadow20.MergeCut.covered d q h
theorem reverseMixed_domain (d : Bool) : Covered (Shadow20.MergeCut.reverse d) := by
  intro q h
  rw [domain_eq]
  exact Shadow20.MergeCut.rcovered d q h

theorem forwardMixed_fits (d : Bool) : ∀ q ∈ wires (Shadow20.MergeCut.forward d), Stair44PhaseSites.valid (Stair44WalkMap.rest q) = true :=
  fun q h => valid (forwardMixed_domain d q h)

theorem reverseMixed_fits (d : Bool) : ∀ q ∈ wires (Shadow20.MergeCut.reverse d), Stair44PhaseSites.valid (Stair44WalkMap.rest q) = true :=
  fun q h => valid (reverseMixed_domain d q h)


theorem forward440_domain : Covered Shadow20.MergeCut.forward440M := by
  intro q h
  rw [domain_eq]
  exact Shadow20.MergeCut.covered440 q h

theorem reverse440_domain : Covered Shadow20.MergeCut.reverse440M := by
  intro q h
  rw [domain_eq]
  exact Shadow20.MergeCut.rcovered440 q h

theorem forward440_fits : ∀ q ∈ wires Shadow20.MergeCut.forward440M, Stair44PhaseSites.valid (Stair44WalkMap.rest q) = true :=
  fun q h => valid (forward440_domain q h)

theorem reverse440_fits : ∀ q ∈ wires Shadow20.MergeCut.reverse440M, Stair44PhaseSites.valid (Stair44WalkMap.rest q) = true :=
  fun q h => valid (reverse440_domain q h)

end ECDSAAdd.Entrant.StairPacket.PartialSites

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowSlots
open Arithmetic MappedCompressed Secp256k1 Baselines Challenge Stair44Resources Stair44Outer
open StairConcreteAssembly WindowWalkCosts WindowFold
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
attribute [local irreducible] toffoliCount gateSlots measurementCount wires renameProgram
  Rolling1588TickGap.forward Rolling1588.reverse Shadow20.MergeCut.forward Shadow20.MergeCut.reverse

theorem walkFalse (c : Cost) (tail f r n : Nat) (hn : 410+tail=n)
    (hf : c.measure (Shadow20.MergeCut.forward false) ≤ f) (hr : c.measure (Shadow20.MergeCut.reverse false) ≤ r) :
    c.measure (WindowWalkCosts.forward false tail) ≤ c.measure (Stair44WalkRun.forward false n)+f ∧
    c.measure (WindowWalkCosts.backward false tail) ≤ c.measure (Stair44WalkRun.backward false n)+r := by
  subst n
  have a := StairRestSupport.forward_append false 29 16 (381+tail)
  have b := StairRestSupport.forward_append false 381 45 tail
  have x := StairRestSupport.reverse_append false 29 16 (381+tail)
  have y := StairRestSupport.reverse_append false 381 45 tail
  change Rolling1588TickGap.forward false 16 (29+(381+tail)) =
    Rolling1588TickGap.forward false 16 29 ++ Rolling1588TickGap.forward false 45 (381+tail) at a
  change Rolling1588.reverse false 16 (29+(381+tail)) =
    Rolling1588.reverse false 45 (381+tail) ++ Rolling1588.reverse false 16 29 at x
  rw [b] at a
  rw [y] at x
  have num : 410+tail=29+(381+tail) := by omega
  simp only [Stair44WalkRun.forward, Stair44WalkRun.backward, WindowWalkCosts.forward, WindowWalkCosts.backward, num, a, x,
    c.append, c.rename]
  norm_num only []
  constructor <;> omega

theorem walkTrue (c : Cost) (f r : Nat)
    (hf : c.measure (Shadow20.MergeCut.forward true) ≤ f) (hr : c.measure (Shadow20.MergeCut.reverse true) ≤ r) :
    c.measure (WindowWalkCosts.forward true 0) ≤ c.measure (Stair44WalkRun.forward true 409)+f ∧
    c.measure (WindowWalkCosts.backward true 0) ≤ c.measure (Stair44WalkRun.backward true 409)+r := by
  have a := StairRestSupport.forward_append true 29 16 380
  have x := StairRestSupport.reverse_append true 29 16 380
  rw [show (16 : Nat) + 29 = 45 from rfl] at a x
  have num : (409 : Nat) = 29 + 380 := by omega
  have hnil : c.measure [] = 0 := by
    have h0 := c.append [] []; rw [List.nil_append] at h0; omega
  have h1 : c.measure (WindowWalkCosts.forward true 0) = c.measure (Rolling1588TickGap.forward true 1 15) +
      (c.measure (Rolling1588TickGap.forward true 16 29) + c.measure (Shadow20.MergeCut.forward true) + 0) := by
    rw [WindowWalkCosts.forward, c.append, c.rename, c.rename, c.append, c.append, WindowWalkCosts.fwd_zero, hnil]
  have h2 : c.measure (WindowWalkCosts.backward true 0) = (0 + c.measure (Shadow20.MergeCut.reverse true) +
      c.measure (Rolling1588.reverse true 16 29)) + c.measure (Rolling1588.reverse true 1 15) := by
    rw [WindowWalkCosts.backward, c.append, c.rename, c.rename, c.append, c.append, WindowWalkCosts.rev_zero, hnil]
  have h3 : c.measure (Stair44WalkRun.forward true 409) =
      c.measure (Rolling1588TickGap.forward true 1 15) +
      (c.measure (Rolling1588TickGap.forward true 16 29) + c.measure (Rolling1588TickGap.forward true 45 380)) := by
    rw [Stair44WalkRun.forward, num, a, c.append, c.rename, c.rename, c.append]
  have h4 : c.measure (Stair44WalkRun.backward true 409) =
      (c.measure (Rolling1588.reverse true 45 380) + c.measure (Rolling1588.reverse true 16 29)) +
      c.measure (Rolling1588.reverse true 1 15) := by
    rw [Stair44WalkRun.backward, num, x, c.append, c.rename, c.rename, c.append]
  constructor <;> omega

private theorem kernels (gainF gainR fieldExtra : Nat)
    (dF : slots.measure (WindowWalkCosts.forward true 0) ≤ slots.measure (Stair44WalkRun.forward true 409)+gainF)
    (dR : slots.measure (WindowWalkCosts.backward false 80) ≤ slots.measure (Stair44WalkRun.backward false 490)+gainR)
    (g : slots.measure (WindowFieldCosts.group84Sign true)=slots.measure (WindowFieldCosts.group true 1 84)+fieldExtra) :
    slots.measure WindowCallerCosts.divide ≤ slots.measure Stair44Outer.divide+gainF+gainR+fieldExtra+11871 := by
  have h := WindowCallerCosts.field_delta_slots true _ g
  have hc := WindowCallerCosts.field_cut slots
  have hfp := WindowWalkCosts.firstPack_split
  simp only [if_true] at h
  simp only [WindowCallerCosts.divide,Stair44Outer.divide,hfp,phasePlace,kernelPlace,
    Stair44Resources.slots.append,Stair44Resources.slots.rename]
  omega

private theorem kernelsM (k gainF gainR fieldExtra : Nat)
    (mF : slots.measure (WindowWalkCosts.forward false 79) ≤ slots.measure (Stair44WalkRun.forward false 489)+gainF)
    (mR : slots.measure (WindowWalkCosts.backward true 0) ≤ slots.measure (Stair44WalkRun.backward true 409)+gainR)
    (g : slots.measure (WindowFieldCosts.group84Sign false)=slots.measure (WindowFieldCosts.group false 1 84)+fieldExtra) :
    slots.measure (WindowCallerCosts.multiply k) ≤ slots.measure (Stair44Outer.multiply k)+gainF+gainR+fieldExtra+12131 := by
  have h := WindowCallerCosts.field_delta_slots false _ g
  have hfu := WindowWalkCosts.firstUnpack_split
  simp only [Bool.false_eq_true,if_false] at h
  simp only [WindowCallerCosts.multiply,Stair44Outer.multiply,hfu,phasePlace,kernelPlace,
    Stair44Resources.slots.append,Stair44Resources.slots.rename,Stair44PointMap.switchX]
  omega

private theorem finite_upper (C : Point) (cx cy : Fp) (gain : Nat)
    (h : slots.measure WindowCallerCosts.divide+slots.measure (WindowCallerCosts.multiply cx.val)+7144 ≤
      slots.measure Stair44Outer.divide+slots.measure (Stair44Outer.multiply cx.val)+gain) :
    slots.measure (WindowCallerCosts.finite C cx cy) ≤ slots.measure (Stair44Outer.finite C cx cy)+gain := by
  have hy := OddOuterBridge.outerY_slots_delta cy
  rw [show slots.measure=Challenge.gateSlots from rfl] at h ⊢
  simp only [WindowCallerCosts.finite,Stair44Outer.finite,WindowCallerCosts.borrowGeneric,Stair44Outer.borrowGeneric,
    WindowCallerCosts.generic,Stair44Outer.generic,Challenge.gateSlots_append,Baselines.rename_gateSlots] at *
  omega

private theorem route20_slots (j : Fin 10) (i n : Nat) :
    gateSlots (Shadow20.routed20 j i n) ≤ 5000 * n ∧
    gateSlots (Shadow20.unrouted20 j i n) ≤ 5000 * n := by
  induction n generalizing i with
  | zero =>
    simp only [Shadow20.routed20, Shadow20.unrouted20, gateSlots_nil, Nat.mul_zero, Nat.le_refl, and_self]
  | succ n ih =>
    have tail := ih (i + 1)
    have t := WindowSlots.tick (Shadow20.shape20 j) i
    have u := WindowSlots7.untickR_slots (Shadow20.shape20 j) i
    simp only [Shadow20.routed20, Shadow20.unrouted20, gateSlots_append, rename_gateSlots, Nat.mul_succ]
    exact ⟨by omega, by omega⟩

theorem route15E_slots_pub (j : Fin 5) (i n : Nat) :
    gateSlots (Shadow15End.routed15E j i n) ≤ 5000 * n ∧
    gateSlots (Shadow15End.unrouted15E j i n) ≤ 5000 * n := by
  induction n generalizing i with
  | zero =>
    simp only [Shadow15End.routed15E, Shadow15End.unrouted15E, gateSlots_nil, Nat.mul_zero, Nat.le_refl, and_self]
  | succ n ih =>
    have tail := ih (i + 1)
    have t := WindowSlots.tick (Shadow15End.shape15E j) i
    have u := WindowSlots7.untickR_slots (Shadow15End.shape15E j) i
    simp only [Shadow15End.routed15E, Shadow15End.unrouted15E, gateSlots_append, rename_gateSlots, Nat.mul_succ]
    exact ⟨by omega, by omega⟩

private theorem sum_flatten_slots (ps : List Program) :
    gateSlots ps.flatten = (ps.map gateSlots).sum := by
  induction ps with
  | nil => simp only [List.flatten_nil, gateSlots_nil, List.map_nil, List.sum_nil]
  | cons p ps ih => simp only [List.flatten_cons, gateSlots_append, List.map_cons, List.sum_cons, ih]

private theorem sum_flatMap_slots_le {α : Type} (f : α → List Program) (b : α → Nat) (xs : List α)
    (h : ∀ x ∈ xs, ((f x).map gateSlots).sum ≤ b x) :
    ((xs.flatMap f).map gateSlots).sum ≤ (xs.map b).sum := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

private def b15SF (j : Fin 26) : Nat :=
  35 + 5000 + 168 + 15988 + 70000 +
  (6 * CRTBarrel.adjustWidth (start j) + 5 * Shadow7.liveW (start j) + 10 * Shadow7.lowsP (start j) + 646 +
    3 * Shadow7.wpP (start j + 15) + CRTBarrel.barrelSlots (start j) false)

private def b15SR (j : Fin 26) : Nat :=
  36 + 5000 + 166 + 12262 + 70098 +
  (6 * CRTBarrel.adjustWidth (start j) + 5 * Shadow7.liveW (start j) + 11 * Shadow7.lowsP (start j) + 616 +
    3 * Shadow7.wpP (start j + 15) + CRTBarrel.barrelSlots (start j) true)

private def b20SF (j : Fin 10) : Nat :=
  let s := Shadow20.start20 j
  35 + 5000 + (if j.val = 0 then 168 else 336) + 15988 + 95000 +
  (6 * Shadow20.TrimHigh.adjustWidth s + 5 * Shadow20.liveW20 s + 10 * Shadow20.lowsP20 s + 900 +
    3 * Shadow20.nextWp20 s + Shadow20.barrel20Slots s false)

private def b20SR (j : Fin 10) : Nat :=
  let s := Shadow20.start20 j
  36 + 5000 + (if j.val = 0 then 166 else 332) + 12262 + 95133 +
  (6 * Shadow20.TrimHigh.adjustWidth s + 5 * Shadow20.liveW20 s + 11 * Shadow20.lowsP20 s + 859 +
    3 * Shadow20.nextWp20 s + Shadow20.barrel20Slots s true)

private def b15ESF (j : Fin 5) : Nat :=
  let s := Shadow15End.start15E j
  35 + 5000 + 168 + 15988 + 70000 +
  (6 * Shadow15End.adjW15E s + 5 * Shadow15End.liveW15E s + 10 * Shadow15End.lows15E s + 650 +
    3 * Shadow15End.nextWp15E s + Shadow15End.barrel15ESlots s false)

private def b15ESR (j : Fin 5) : Nat :=
  let s := Shadow15End.start15E j
  36 + 5000 + 166 + 12262 + 70000 +
  (6 * Shadow15End.adjW15E s + 5 * Shadow15End.liveW15E s + 11 * Shadow15End.lows15E s + 619 +
    3 * Shadow15End.nextWp15E s + Shadow15End.barrel15ESlots s true)

private theorem packW_slots_le (d : Bool) (s t : Nat) (hd : WindowParams.dueTick t = true) :
    gateSlots (Shadow20.MixedWindow.packW d s t) ≤ 168 ∧
    gateSlots (Shadow20.MixedWindow.unpackW d s t) ≤ 166 := by
  have h1 := WindowParams7.slots_le.pack d s t
  have h2 := WindowParams7.slots_le.unpack d s t
  simp only [Pieces.map, Shadow7.params, ofParts, WindowParams7.slotsV, hd, ↓reduceIte] at h1 h2
  change gateSlots (Shadow20.MixedWindow.packW d s t) ≤ _ at h1
  change gateSlots (Shadow20.MixedWindow.unpackW d s t) ≤ _ at h2
  cases d <;> simp only [if_true, if_false, Bool.false_eq_true] at h1 h2 <;> exact ⟨by omega, by omega⟩

private theorem arch15_slots_le (j : Fin 26) (d : Bool) :
    gateSlots (Shadow7.archiveLoadP j d) ≤ 15988 ∧
    gateSlots (Shadow7.archiveRestoreP j d) ≤ 12262 := by
  have h1 := WindowParams7.slots_le.load j d
  have h2 := WindowParams7.slots_le.restore j d
  simp only [Pieces.map, Shadow7.params, ofParts, WindowParams7.slotsV] at h1 h2
  cases d <;> simp only [if_true, if_false, Bool.false_eq_true] at h1 h2 <;> exact ⟨by omega, by omega⟩

private theorem arch20_slots_le (j : Fin 10) (d : Bool) :
    gateSlots (Shadow20.archiveLoadP20 j d) ≤ 15988 ∧
    gateSlots (Shadow20.archiveRestoreP20 j d) ≤ 12262 := by
  have h := Shadow20.archive20_counts j d
  have h1 := (Shadow7.archive_counts WindowParams.first 0 d).2.2.1
  have h2 := (Shadow7.archive_counts WindowParams.first 0 d).2.2.2.2.2.1
  have a := arch15_slots_le WindowParams.first d
  exact ⟨by omega, by omega⟩

private theorem arch150_slots_le (d : Bool) :
    gateSlots (Shadow20.archiveLoad150To20 d) ≤ 15988 ∧
    gateSlots (Shadow20.archiveRestore150To20 d) ≤ 12262 := by
  obtain ⟨_, _, l3, _, _, l6⟩ := Partial.moves_counts 165 (Shadow20.e0P20 165 + 6)
  obtain ⟨_, _, m3, _, _, m6⟩ := Partial.moves240_counts
  have hL : gateSlots (Shadow20.archiveLoad150To20 d) = gateSlots (Partial.archiveLoad240 d) := by
    simp only [Shadow20.archiveLoad150To20, Partial.archiveLoad240, gateSlots_append, rename_gateSlots, l3, m3]
  have hR : gateSlots (Shadow20.archiveRestore150To20 d) = gateSlots (Partial.archiveRestore240 d) := by
    simp only [Shadow20.archiveRestore150To20, Partial.archiveRestore240, gateSlots_append, rename_gateSlots, l6, m6]
  have h1 := (Shadow7.archive_counts WindowParams.first 0 d).2.2.1
  have h2 := (Shadow7.archive_counts WindowParams.first 0 d).2.2.2.2.2.1
  have a := arch15_slots_le WindowParams.first d
  exact ⟨by omega, by omega⟩

private theorem arch15E_slots_le (j : Fin 4) (d : Bool) :
    gateSlots (Shadow15End.archiveLoadP15E j d) ≤ 15988 ∧
    gateSlots (Shadow15End.archiveRestoreP15E j d) ≤ 12262 := by
  obtain ⟨_, _, l3, _, _, l6⟩ := Partial.moves_counts (Shadow15End.start15E ⟨j.val + 1, by omega⟩)
    (Shadow15End.e015E (Shadow15End.start15E ⟨j.val + 1, by omega⟩) + 6)
  obtain ⟨_, _, m3, _, _, m6⟩ := Partial.moves240_counts
  have hL : gateSlots (Shadow15End.archiveLoadP15E j d) = gateSlots (Partial.archiveLoad240 d) := by
    simp only [Shadow15End.archiveLoadP15E, Partial.archiveLoad240, gateSlots_append, rename_gateSlots, l3, m3]
  have hR : gateSlots (Shadow15End.archiveRestoreP15E j d) = gateSlots (Partial.archiveRestore240 d) := by
    simp only [Shadow15End.archiveRestoreP15E, Partial.archiveRestore240, gateSlots_append, rename_gateSlots, l6, m6]
  have h1 := (Shadow7.archive_counts WindowParams.first 0 d).2.2.1
  have h2 := (Shadow7.archive_counts WindowParams.first 0 d).2.2.2.2.2.1
  have a := arch15_slots_le WindowParams.first d
  exact ⟨by omega, by omega⟩

private theorem exit425_slots_le (d : Bool) :
    gateSlots (Shadow7.exitLoadP 425 d) ≤ 15988 ∧
    gateSlots (Shadow7.exitRestoreP 425 d) ≤ 12262 := by
  have h1 := WindowParams7.slots_le.exitLoad 425 d
  have h2 := WindowParams7.slots_le.exitRestore 425 d
  simp only [Pieces.map, Shadow7.params, ofParts, WindowParams7.slotsV] at h1 h2
  cases d <;> simp only [if_true, if_false, Bool.false_eq_true] at h1 h2 <;> exact ⟨by omega, by omega⟩

private theorem step425_slots_le (d : Bool) :
    gateSlots (NativePack425.stepFwd425 d) ≤ 6004 ∧
    gateSlots (NativePack425.stepRev425 d) ≤ 6008 := by
  cases d
  · have hF := TickRanges.tick_slots base 425 (by decide) base_pool_nodup
    have rF := W.repairedTick_slots base 425 (by decide) base_pool_nodup
    have c4 := W.compactTick_gateSlots_le base 425 (by decide)
    have hR := W.ReverseCarry.compactReceiverTick_slots base 425 (by decide) base_pool_nodup
    have hP : gateSlots (NativePack425.stepFwd425 false) = gateSlots (TickRanges.tick base 425) :=
      rename_gateSlots (OB5.sig 425) (TickRanges.tick base 425)
    have hQ : gateSlots (NativePack425.stepRev425 false) = gateSlots (W.ReverseCarry.compactReceiverTick base 425) :=
      rename_gateSlots (OB5.sig 425) (W.ReverseCarry.compactReceiverTick base 425)
    split_ifs at hR <;> exact ⟨by omega, by omega⟩
  · have ho := EndOrient425.counts.2.2
    simp only [NativePack425.stepFwd425, NativePack425.stepRev425, ite_true]
    exact ⟨by omega, by omega⟩

private theorem mixed425_slot_sum_vals :
    ((22 * Shadow7.wpP 45 - 9) + (35 + (5000 + (168 + (70000 +
      ((6 * CRTBarrel.adjustWidth 45 + 5 * Shadow7.liveW 45 + 10 * Shadow7.lowsP 45 + 641 + 3 * Shadow7.wpP 60 + CRTBarrel.barrelSlots 45 false) + 0)))))) +
    (Shadow20.MixedWindow.prefixPairs.map fun p => b15SF p.2).sum +
    (35 + (5000 + (168 + (15988 + (70000 + (11679 + 0)))))) +
    ((List.finRange 10).map b20SF).sum +
    (35 + (5000 + (168 + (168 + (15988 + (70000 +
      ((6 * Shadow15End.adjW15E 365 + 5 * Shadow15End.liveW15E 365 + 10 * Shadow15End.lows15E 365 + 646 + 3 * Shadow15End.nextWp15E 365 + Shadow15End.barrel15ESlots 365 false) + 0))))))) +
    (Shadow20.MixedWindow425.suffix15EPairs.map fun p => b15ESF p.2).sum +
    (9 + ((21 * Shadow7.wpP 425 - 7) + (6004 + (168 + (15988 + 0))))) ≤ 2850000 ∧
    (12262 + (166 + (6008 + ((22 * Shadow7.wpP 425 - 9) + (9 + 0))))) +
    (Shadow20.MixedWindow425.suffix15EPairs.reverse.map fun p => b15ESR p.2).sum +
    ((6 * Shadow15End.adjW15E 365 + 5 * Shadow15End.liveW15E 365 + 11 * Shadow15End.lows15E 365 + 616 + 3 * Shadow15End.nextWp15E 365 + Shadow15End.barrel15ESlots 365 true) +
      (70000 + (12262 + (166 + (166 + (5000 + (36 + 0))))))) +
    ((List.finRange 10).reverse.map b20SR).sum +
    (11697 + (70098 + (12262 + (166 + (5000 + (36 + 0)))))) +
    (Shadow20.MixedWindow.prefixPairs.reverse.map fun p => b15SR p.2).sum +
    ((6 * CRTBarrel.adjustWidth 45 + 5 * Shadow7.liveW 45 + 11 * Shadow7.lowsP 45 + 611 + 3 * Shadow7.wpP 60 + CRTBarrel.barrelSlots 45 true) +
      (70098 + (166 + (5000 + (36 + ((21 * Shadow7.wpP 45 - 7) + 0)))))) ≤ 2850000 := by
  decide +kernel

private theorem b15F_slots_le (d : Bool) (i j : Fin 26) (hj : j.val ≤ 24)
    (hd : WindowParams.dueTick (start j - 10) = true) :
    ((Shadow20.MixedWindow.block15F d i j).map gateSlots).sum ≤ b15SF j := by
  have e := (Shadow7.enter_counts j).2.2.2.2.1
  have r0 := (WindowSlots7.route j 0 1).1
  have r1 := (WindowSlots7.route j 1 14).1
  have pk := (packW_slots_le d (start j) (start j - 10) hd).1
  have ar := (arch15_slots_le i d).1
  have lv := (CRTWindow.leave_metrics j (Nat.zero_le _) hj).2.2.2.2.1
  simp only [Shadow20.MixedWindow.block15F, b15SF, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

private theorem tail15_slots_le (j : Fin 26) :
    gateSlots (TickCut.Hosted.unroutedHigh j 1 14) ≤ 70098 := by
  have h1 := (TickCut.Tail.tail_counts j).2.2
  have h2 := (WindowSlots7.route j 1 14).2
  omega

private theorem b15R_slots_le (d : Bool) (i j : Fin 26) (hj : j.val ≤ 24)
    (hd : WindowParams.dueTick (start j - 10) = true) :
    ((Shadow20.MixedWindow.block15R d i j).map gateSlots).sum ≤ b15SR j := by
  have e := (Shadow7.enter_counts j).2.2.2.2.2
  have r0 := (WindowSlots7.route j 0 1).2
  have r1 := tail15_slots_le j
  have pk := (packW_slots_le d (start j) (start j - 10) hd).2
  have ar := (arch15_slots_le i d).2
  have lv := (CRTWindow.leave_metrics j (Nat.zero_le _) hj).2.2.2.2.2
  simp only [Shadow20.MixedWindow.block15R, TickCut.Tail.selected14_eq, b15SR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

private theorem b20F_slots_le (d : Bool) (j : Fin 10) :
    ((Shadow20.MixedWindow425.block20FRed d j).map gateSlots).sum ≤ b20SF j := by
  have e := (Shadow20.enter20_counts j).2.2.2.2.1
  have r0 := (route20_slots j 0 1).1
  have r1 := (route20_slots j 1 19).1
  have lv := (Shadow20.leave20Red_counts j).2.2.2.2.1
  by_cases h0 : j.val = 0
  · have pk := (packW_slots_le d 165 155 (by decide)).1
    have ar := (arch150_slots_le d).1
    simp only [Shadow20.MixedWindow425.block20FRed, Shadow20.MixedWindow.block20F, b20SF, h0, ↓reduceDIte, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  · have hd1 : WindowParams.dueTick (Shadow20.start20 j - 15) = true := by
      have h : ∀ k : Fin 10, k.val ≠ 0 → WindowParams.dueTick (Shadow20.start20 k - 15) = true := by decide +kernel
      exact h j h0
    have hd2 : WindowParams.dueTick (Shadow20.start20 j - 10) = true := by
      have h : ∀ k : Fin 10, k.val ≠ 0 → WindowParams.dueTick (Shadow20.start20 k - 10) = true := by decide +kernel
      exact h j h0
    have pk1 := (packW_slots_le d (Shadow20.start20 j) (Shadow20.start20 j - 15) hd1).1
    have pk2 := (packW_slots_le d (Shadow20.start20 j) (Shadow20.start20 j - 10) hd2).1
    have ar := (arch20_slots_le ⟨j.val - 1, by omega⟩ d).1
    simp only [Shadow20.MixedWindow425.block20FRed, Shadow20.MixedWindow.block20F, b20SF, h0, ↓reduceDIte, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

private theorem b20R_slots_le (d : Bool) (j : Fin 10) :
    ((Shadow20.MixedWindow425.block20RRed d j).map gateSlots).sum ≤ b20SR j := by
  have e := (Shadow20.enter20_counts j).2.2.2.2.2
  have r0 := (route20_slots j 0 1).2
  have r1a := (TickCut.Wide.tail_counts j).2.2
  have r1b := (route20_slots j 1 19).2
  have lv := (Shadow20.leave20Red_counts j).2.2.2.2.2
  by_cases h0 : j.val = 0
  · have pk := (packW_slots_le d 165 155 (by decide)).2
    have ar := (arch150_slots_le d).2
    simp only [Shadow20.MixedWindow425.block20RRed, Shadow20.MixedWindow.block20R425, b20SR, h0, ↓reduceDIte, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  · have hd1 : WindowParams.dueTick (Shadow20.start20 j - 15) = true := by
      have h : ∀ k : Fin 10, k.val ≠ 0 → WindowParams.dueTick (Shadow20.start20 k - 15) = true := by decide +kernel
      exact h j h0
    have hd2 : WindowParams.dueTick (Shadow20.start20 j - 10) = true := by
      have h : ∀ k : Fin 10, k.val ≠ 0 → WindowParams.dueTick (Shadow20.start20 k - 10) = true := by decide +kernel
      exact h j h0
    have pk1 := (packW_slots_le d (Shadow20.start20 j) (Shadow20.start20 j - 15) hd1).2
    have pk2 := (packW_slots_le d (Shadow20.start20 j) (Shadow20.start20 j - 10) hd2).2
    have ar := (arch20_slots_le ⟨j.val - 1, by omega⟩ d).2
    simp only [Shadow20.MixedWindow425.block20RRed, Shadow20.MixedWindow.block20R425, b20SR, h0, ↓reduceDIte, ↓reduceIte,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega

private theorem b15EF_slots_le (d : Bool) (i : Fin 4) (j : Fin 5)
    (hd : WindowParams.dueTick (Shadow15End.start15E j - 10) = true) :
    ((Shadow20.MixedWindow425.block15EF d i j).map gateSlots).sum ≤ b15ESF j := by
  have e := (Shadow15End.EnterJ15E.enter15E_counts j).2.2.2.2.1
  have r0 := (route15E_slots_pub j 0 1).1
  have r1 := (route15E_slots_pub j 1 14).1
  have pk := (packW_slots_le d (Shadow15End.start15E j) (Shadow15End.start15E j - 10) hd).1
  have ar := (arch15E_slots_le i d).1
  have lv := (Shadow15End.leave15E_counts j).2.2.2.2.1
  simp only [Shadow20.MixedWindow425.block15EF, b15ESF, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

private theorem b15ER_slots_le (d : Bool) (i : Fin 4) (j : Fin 5)
    (hd : WindowParams.dueTick (Shadow15End.start15E j - 10) = true) :
    ((Shadow20.MixedWindow425.block15ER d i j).map gateSlots).sum ≤ b15ESR j := by
  have e := (Shadow15End.EnterJ15E.enter15E_counts j).2.2.2.2.2
  have r0 := (route15E_slots_pub j 0 1).2
  have r1 := Shadow15End.TickCut15E.tail15E_slots j
  have pk := (packW_slots_le d (Shadow15End.start15E j) (Shadow15End.start15E j - 10) hd).2
  have ar := (arch15E_slots_le i d).2
  have lv := (Shadow15End.leave15E_counts j).2.2.2.2.2
  simp only [Shadow20.MixedWindow425.block15ER, b15ESR, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

private theorem sum_map_append7 (a b c d e f g : List Program) :
    ((a ++ b ++ c ++ d ++ e ++ f ++ g).map gateSlots).sum =
      (a.map gateSlots).sum + (b.map gateSlots).sum + (c.map gateSlots).sum +
      (d.map gateSlots).sum + (e.map gateSlots).sum + (f.map gateSlots).sum + (g.map gateSlots).sum := by
  simp only [List.map_append, List.sum_append]

private theorem sum_map5 (a b c d e : Program) :
    ([a, b, c, d, e].map gateSlots).sum =
      gateSlots a + (gateSlots b + (gateSlots c + (gateSlots d + (gateSlots e + 0)))) := rfl

private theorem sum_map6 (a b c d e f : Program) :
    ([a, b, c, d, e, f].map gateSlots).sum =
      gateSlots a + (gateSlots b + (gateSlots c + (gateSlots d + (gateSlots e + (gateSlots f + 0))))) := rfl

private theorem sum_map7 (a b c d e f g : Program) :
    ([a, b, c, d, e, f, g].map gateSlots).sum =
      gateSlots a + (gateSlots b + (gateSlots c + (gateSlots d + (gateSlots e + (gateSlots f + (gateSlots g + 0)))))) := rfl

attribute [local irreducible] Shadow7.enterP Shadow7.enterInvP
  Shadow7.portalP Shadow7.portalInvP ParkEndpoint425.parkP425 ParkEndpoint425.parkInvP425
  Shadow7.routed Shadow7.unrouted TickCut.Hosted.unroutedHigh
  Shadow7.archiveLoadP Shadow7.archiveRestoreP Shadow7.exitLoadP Shadow7.exitRestoreP
  CRTBarrel.leave CRTBarrel.unleave Shadow20.enterP20 Shadow20.enterInvP20
  Shadow20.leaveP20Red Shadow20.leaveInvP20Red
  Shadow20.routed20 Shadow20.unrouted20 TickCut.Wide.unroutedHigh
  Shadow20.archiveLoadP20 Shadow20.archiveRestoreP20
  Shadow20.leave150To20Red Shadow20.leaveInv150To20Red Shadow20.archiveLoad150To20 Shadow20.archiveRestore150To20
  Shadow15End.EnterJ15E.enterP15E Shadow15End.EnterJ15E.enterInvP15E
  Shadow15End.routed15E Shadow15End.unrouted15E Shadow15End.TickCut15E.unrouted15EHigh
  Shadow15End.leaveP15E Shadow15End.leaveInvP15E Shadow15End.archiveLoadP15E Shadow15End.archiveRestoreP15E
  NativePack425.stepFwd425 NativePack425.stepRev425
  Shadow20.MixedWindow.packW Shadow20.MixedWindow.unpackW
  Shadow20.MixedWindow.block15F Shadow20.MixedWindow.block15R
  Shadow20.MixedWindow425.block20FRed Shadow20.MixedWindow425.block20RRed
  Shadow20.MixedWindow425.block15EF Shadow20.MixedWindow425.block15ER in
theorem mixed425_slots_F (d : Bool) :
    gateSlots (Shadow20.MixedWindow425.forward425 d) ≤ 2850000 := by
  have hp15 : ∀ p ∈ Shadow20.MixedWindow.prefixPairs, p.2.val ≤ 24 ∧ WindowParams.dueTick (start p.2 - 10) = true := by decide
  have hs15E : ∀ p ∈ Shadow20.MixedWindow425.suffix15EPairs, WindowParams.dueTick (Shadow15End.start15E p.2 - 10) = true := by decide
  have hprF := sum_flatMap_slots_le (fun p : Fin 26 × Fin 26 => Shadow20.MixedWindow.block15F d p.1 p.2) (fun p => b15SF p.2) Shadow20.MixedWindow.prefixPairs (fun p hp => by have h := hp15 p hp; exact b15F_slots_le d p.1 p.2 h.1 h.2)
  have hsuF := sum_flatMap_slots_le (fun p : Fin 4 × Fin 5 => Shadow20.MixedWindow425.block15EF d p.1 p.2) (fun p => b15ESF p.2) Shadow20.MixedWindow425.suffix15EPairs (fun p hp => b15EF_slots_le d p.1 p.2 (hs15E p hp))
  have h20F := sum_flatMap_slots_le (Shadow20.MixedWindow425.block20FRed d) b20SF (List.finRange 10) (fun j _ => b20F_slots_le d j)
  have p45 := (Shadow7.portal_counts 45 (by decide)).2.2.2.2.1
  have p425 := (Shadow7.portal_counts 425 (by decide)).2.2.2.2.2
  have pk425 := ParkEndpoint425.park425_counts.2.2.2.2.1
  have st425 := (step425_slots_le d).1
  have exF := (exit425_slots_le d).1
  have e0 := (Shadow7.enter_counts Shadow20.MixedWindow.j0).2.2.2.2.1
  have r0a : gateSlots (Shadow7.routed Shadow20.MixedWindow.j0 0 1) ≤ 5000 := by
    simpa only [show 5000 * 1 = 5000 from rfl] using (WindowSlots7.route Shadow20.MixedWindow.j0 0 1).1
  have r0b : gateSlots (Shadow7.routed Shadow20.MixedWindow.j0 1 14) ≤ 70000 := by
    simpa only [show 5000 * 14 = 70000 from rfl] using (WindowSlots7.route Shadow20.MixedWindow.j0 1 14).1
  have l0 := (CRTWindow.leave_metrics Shadow20.MixedWindow.j0 (by decide) (by decide)).2.2.2.2.1
  have e7 := (Shadow7.enter_counts Shadow20.MixedWindow.j7).2.2.2.2.1
  have r7a : gateSlots (Shadow7.routed Shadow20.MixedWindow.j7 0 1) ≤ 5000 := by
    simpa only [show 5000 * 1 = 5000 from rfl] using (WindowSlots7.route Shadow20.MixedWindow.j7 0 1).1
  have r7b : gateSlots (Shadow7.routed Shadow20.MixedWindow.j7 1 14) ≤ 70000 := by
    simpa only [show 5000 * 14 = 70000 from rfl] using (WindowSlots7.route Shadow20.MixedWindow.j7 1 14).1
  have a6 := (arch15_slots_le Shadow20.MixedWindow.j6 d).1
  have l7 := Shadow20.leave150To20Red_counts.2.2.2.2.1
  have ee0 := (Shadow15End.EnterJ15E.enter15E_counts Shadow20.MixedWindow425.e0).2.2.2.2.1
  have re0a : gateSlots (Shadow15End.routed15E Shadow20.MixedWindow425.e0 0 1) ≤ 5000 := by
    simpa only [show 5000 * 1 = 5000 from rfl] using (route15E_slots_pub Shadow20.MixedWindow425.e0 0 1).1
  have re0b : gateSlots (Shadow15End.routed15E Shadow20.MixedWindow425.e0 1 14) ≤ 70000 := by
    simpa only [show 5000 * 14 = 70000 from rfl] using (route15E_slots_pub Shadow20.MixedWindow425.e0 1 14).1
  have ak9 := (arch20_slots_le Shadow20.MixedWindow425.k9 d).1
  have le0 := (Shadow15End.leave15E_counts Shadow20.MixedWindow425.e0).2.2.2.2.1
  have pk45 := (packW_slots_le d 45 45 (by decide)).1
  have pk140 := (packW_slots_le d 150 140 (by decide)).1
  have pk350 := (packW_slots_le d 365 350 (by decide)).1
  have pk355 := (packW_slots_le d 365 355 (by decide)).1
  have pk415 := (packW_slots_le d 425 415 (by decide)).1
  have mv := mixed425_slot_sum_vals.1
  rw [show start Shadow20.MixedWindow.j0 = 45 from rfl, show (45 : Nat) + 15 = 60 from rfl] at l0
  rw [show Shadow15End.start15E Shadow20.MixedWindow425.e0 = 365 from rfl] at le0
  have hdef : Shadow20.MixedWindow425.forward425 d = (Shadow20.MixedWindow425.forwardL425 d).flatten := by
    unfold Shadow20.MixedWindow425.forward425; rfl
  rw [hdef, sum_flatten_slots, Shadow20.MixedWindow425.forwardL425, sum_map_append7, sum_map6, sum_map6, sum_map7, sum_map5]
  rw [p45, e0, l0, e7, l7, ee0, le0, pk425, p425]
  refine Nat.le_trans ?_ mv
  exact Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add
              (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add r0a (Nat.add_le_add pk45 (Nat.add_le_add r0b (Nat.le_refl _)))) _) _)
              hprF)
            (Nat.add_le_add_left (Nat.add_le_add r7a (Nat.add_le_add pk140 (Nat.add_le_add a6 (Nat.add_le_add r7b (Nat.le_refl _))))) _))
          h20F)
        (Nat.add_le_add_left (Nat.add_le_add re0a (Nat.add_le_add pk350 (Nat.add_le_add pk355 (Nat.add_le_add ak9 (Nat.add_le_add re0b (Nat.le_refl _)))))) _))
      hsuF)
    (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add st425 (Nat.add_le_add pk415 (Nat.add_le_add exF (Nat.le_refl _)))) _) _)

attribute [local irreducible] Shadow7.enterP Shadow7.enterInvP
  Shadow7.portalP Shadow7.portalInvP ParkEndpoint425.parkP425 ParkEndpoint425.parkInvP425
  Shadow7.routed Shadow7.unrouted TickCut.Hosted.unroutedHigh
  Shadow7.archiveLoadP Shadow7.archiveRestoreP Shadow7.exitLoadP Shadow7.exitRestoreP
  CRTBarrel.leave CRTBarrel.unleave Shadow20.enterP20 Shadow20.enterInvP20
  Shadow20.leaveP20Red Shadow20.leaveInvP20Red
  Shadow20.routed20 Shadow20.unrouted20 TickCut.Wide.unroutedHigh
  Shadow20.archiveLoadP20 Shadow20.archiveRestoreP20
  Shadow20.leave150To20Red Shadow20.leaveInv150To20Red Shadow20.archiveLoad150To20 Shadow20.archiveRestore150To20
  Shadow15End.EnterJ15E.enterP15E Shadow15End.EnterJ15E.enterInvP15E
  Shadow15End.routed15E Shadow15End.unrouted15E Shadow15End.TickCut15E.unrouted15EHigh
  Shadow15End.leaveP15E Shadow15End.leaveInvP15E Shadow15End.archiveLoadP15E Shadow15End.archiveRestoreP15E
  NativePack425.stepFwd425 NativePack425.stepRev425
  Shadow20.MixedWindow.packW Shadow20.MixedWindow.unpackW
  Shadow20.MixedWindow.block15F Shadow20.MixedWindow.block15R
  Shadow20.MixedWindow425.block20FRed Shadow20.MixedWindow425.block20RRed
  Shadow20.MixedWindow425.block15EF Shadow20.MixedWindow425.block15ER in
theorem mixed425_slots_R (d : Bool) :
    gateSlots (Shadow20.MixedWindow425.reverse425 d) ≤ 2850000 := by
  have hp15 : ∀ p ∈ Shadow20.MixedWindow.prefixPairs, p.2.val ≤ 24 ∧ WindowParams.dueTick (start p.2 - 10) = true := by decide
  have hs15E : ∀ p ∈ Shadow20.MixedWindow425.suffix15EPairs, WindowParams.dueTick (Shadow15End.start15E p.2 - 10) = true := by decide
  have hprR := sum_flatMap_slots_le (fun p : Fin 26 × Fin 26 => Shadow20.MixedWindow.block15R425 d p.1 p.2) (fun p => b15SR p.2) Shadow20.MixedWindow.prefixPairs.reverse (fun p hp => by have h := hp15 p (List.mem_reverse.mp hp); dsimp only; rw [Shadow20.MixedWindow.block15R425_eq]; exact b15R_slots_le d p.1 p.2 h.1 h.2)
  have hsuR := sum_flatMap_slots_le (fun p : Fin 4 × Fin 5 => Shadow20.MixedWindow425.block15ER d p.1 p.2) (fun p => b15ESR p.2) Shadow20.MixedWindow425.suffix15EPairs.reverse (fun p hp => b15ER_slots_le d p.1 p.2 (hs15E p (List.mem_reverse.mp hp)))
  have h20R := sum_flatMap_slots_le (Shadow20.MixedWindow425.block20RRed d) b20SR (List.finRange 10).reverse (fun j _ => b20R_slots_le d j)
  have p45 := (Shadow7.portal_counts 45 (by decide)).2.2.2.2.2
  have p425 := (Shadow7.portal_counts 425 (by decide)).2.2.2.2.1
  have pk425 := ParkEndpoint425.park425_counts.2.2.2.2.2
  have st425 := (step425_slots_le d).2
  have exR := (exit425_slots_le d).2
  have e0 := (Shadow7.enter_counts Shadow20.MixedWindow.j0).2.2.2.2.2
  have r0a : gateSlots (Shadow7.unrouted Shadow20.MixedWindow.j0 0 1) ≤ 5000 := by
    simpa only [show 5000 * 1 = 5000 from rfl] using (WindowSlots7.route Shadow20.MixedWindow.j0 0 1).2
  have r0b : gateSlots (TickCut.Hosted.unroutedHigh Shadow20.MixedWindow.j0 1 14) ≤ 70098 :=
    tail15_slots_le Shadow20.MixedWindow.j0
  have l0 := (CRTWindow.leave_metrics Shadow20.MixedWindow.j0 (by decide) (by decide)).2.2.2.2.2
  have e7 := (Shadow7.enter_counts Shadow20.MixedWindow.j7).2.2.2.2.2
  have r7a : gateSlots (Shadow7.unrouted Shadow20.MixedWindow.j7 0 1) ≤ 5000 := by
    simpa only [show 5000 * 1 = 5000 from rfl] using (WindowSlots7.route Shadow20.MixedWindow.j7 0 1).2
  have r7b : gateSlots (TickCut.Hosted.unroutedHigh Shadow20.MixedWindow.j7 1 14) ≤ 70098 :=
    tail15_slots_le Shadow20.MixedWindow.j7
  have a6 := (arch15_slots_le Shadow20.MixedWindow.j6 d).2
  have l7 := Shadow20.leave150To20Red_counts.2.2.2.2.2
  have ee0 := (Shadow15End.EnterJ15E.enter15E_counts Shadow20.MixedWindow425.e0).2.2.2.2.2
  have re0a : gateSlots (Shadow15End.unrouted15E Shadow20.MixedWindow425.e0 0 1) ≤ 5000 := by
    simpa only [show 5000 * 1 = 5000 from rfl] using (route15E_slots_pub Shadow20.MixedWindow425.e0 0 1).2
  have re0b : gateSlots (Shadow15End.TickCut15E.unrouted15EHigh Shadow20.MixedWindow425.e0 1 14) ≤ 70000 :=
    Shadow15End.TickCut15E.tail15E_slots Shadow20.MixedWindow425.e0
  have ak9 := (arch20_slots_le Shadow20.MixedWindow425.k9 d).2
  have le0 := (Shadow15End.leave15E_counts Shadow20.MixedWindow425.e0).2.2.2.2.2
  have pk45 := (packW_slots_le d 45 45 (by decide)).2
  have pk140 := (packW_slots_le d 150 140 (by decide)).2
  have pk350 := (packW_slots_le d 365 350 (by decide)).2
  have pk355 := (packW_slots_le d 365 355 (by decide)).2
  have pk415 := (packW_slots_le d 425 415 (by decide)).2
  have mv := mixed425_slot_sum_vals.2
  rw [show start Shadow20.MixedWindow.j0 = 45 from rfl, show (45 : Nat) + 15 = 60 from rfl] at l0
  rw [show Shadow15End.start15E Shadow20.MixedWindow425.e0 = 365 from rfl] at le0
  have hdef : Shadow20.MixedWindow425.reverse425 d = (Shadow20.MixedWindow425.reverseL425 d).flatten := by
    unfold Shadow20.MixedWindow425.reverse425; rfl
  rw [hdef, sum_flatten_slots, Shadow20.MixedWindow425.reverseL425, sum_map_append7, sum_map5, sum_map7, sum_map6, sum_map6]
  rw [p45, e0, l0, e7, l7, ee0, le0, pk425, p425]
  refine Nat.le_trans ?_ mv
  exact Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add
              (Nat.add_le_add exR (Nat.add_le_add pk415 (Nat.add_le_add st425 (Nat.le_refl _))))
              hsuR)
            (Nat.add_le_add_left (Nat.add_le_add re0b (Nat.add_le_add ak9 (Nat.add_le_add pk355 (Nat.add_le_add pk350 (Nat.add_le_add re0a (Nat.le_refl _)))))) _))
          h20R)
        (Nat.add_le_add_left (Nat.add_le_add r7b (Nat.add_le_add a6 (Nat.add_le_add pk140 (Nat.add_le_add r7a (Nat.le_refl _))))) _))
      hprR)
    (Nat.add_le_add_left (Nat.add_le_add r0b (Nat.add_le_add pk45 (Nat.add_le_add r0a (Nat.le_refl _)))) _)

private theorem mixed_slots (d : Bool) :
    gateSlots (Shadow20.MixedWindow425.forward425 d) ≤ 2850000 ∧
    gateSlots (Shadow20.MixedWindow425.reverse425 d) ≤ 2850000 :=
  ⟨mixed425_slots_F d, mixed425_slots_R d⟩

private theorem casts {P : Program} {n : Nat} (h : gateSlots P ≤ n) : slots.measure P ≤ n := h
private theorem groupCap (d : Bool) (n : Nat)
    (hn : 22*(if d then 5322 else 6122)+913=n+(if d then 31429 else 28909)) :
    slots.measure (WindowFieldCosts.group84Sign d)=slots.measure (WindowFieldCosts.group d 1 84)+n := by
  have offset : (if d then 21193 else 18673) + 10236 =
      (if d then 31429 else 28909) := by cases d <;> decide
  have transport (stock signed field : Nat)
      (before : stock + (if d then 21193 else 18673) =
        field + 22 * (if d then 5322 else 6122) + 913)
      (after : signed + 10236 = stock) : signed = field + n := by omega
  exact transport (slots.measure (WindowFieldCosts.group84 d))
    (slots.measure (WindowFieldCosts.group84Sign d))
    (slots.measure (WindowFieldCosts.group d 1 84)) (WindowFieldCosts.group_slots d)
    (WindowFieldCosts.SignCounts.group_delta d).2.2

theorem div : slots.measure WindowCallerCosts.divide ≤
    slots.measure Stair44Outer.divide+2850000+2851197+94713+11871 :=
  Nat.le_trans (kernels 2850000 2851197 86568
    (walkTrue slots 2850000 2851197 (casts ((Shadow20.MergeCut.slots_le true).trans (mixed_slots true).1)) (casts ((Shadow20.MergeCut.rslots_le true).trans (Nat.le_trans (mixed_slots true).2 (by decide))))).1
    (walkFalse slots 80 2850000 2851197 490 rfl (casts ((Shadow20.MergeCut.slots_le false).trans (mixed_slots false).1)) (casts ((Shadow20.MergeCut.rslots_le false).trans (Nat.le_trans (mixed_slots false).2 (by decide))))).2
    (groupCap true 86568 rfl)) (by omega)

theorem mul (k : Nat) : slots.measure (WindowCallerCosts.multiply k) ≤
    slots.measure (Stair44Outer.multiply k)+2850000+2851197+114833+12131 :=
  Nat.le_trans (kernelsM k 2850000 2851197 106688
    (walkFalse slots 79 2850000 2851197 489 rfl (casts ((Shadow20.MergeCut.slots_le false).trans (mixed_slots false).1)) (casts ((Shadow20.MergeCut.rslots_le false).trans (Nat.le_trans (mixed_slots false).2 (by decide))))).1
    (walkTrue slots 2850000 2851197 (casts ((Shadow20.MergeCut.slots_le true).trans (mixed_slots true).1)) (casts ((Shadow20.MergeCut.rslots_le true).trans (Nat.le_trans (mixed_slots true).2 (by decide))))).2
    (groupCap false 106688 rfl)) (by omega)

private theorem sum_caps {a b x y : Nat} (hd : a ≤ x+2850000+2851197+94713+11871)
    (hm : b ≤ y+2850000+2851197+114833+12131) : a+b+7144 ≤ x+y+11643086 := by omega

theorem cap (C : Point) (cx cy : Fp) :
    slots.measure (WindowCallerCosts.finite C cx cy) ≤
    slots.measure (Stair44Outer.finite C cx cy)+11643086 :=
  finite_upper C cx cy 11643086 (sum_caps div (mul _))

theorem slotBound (C : Point) : gateSlots (WindowCallerCosts.program C) ≤ 67994166 := by
  have h := Stair44Resources.slotBound C
  cases C with
  | zero => change gateSlots [] ≤ _; simp [gateSlots]
  | @some cx cy hc =>
    have f := cap (.some hc) cx cy
    rw [show slots.measure=gateSlots from rfl] at f
    simp only [WindowCallerCosts.program,Stair44Outer.program,rename_gateSlots] at h ⊢
    omega

private def fwdShared440S : List Program :=
  [Shadow7.portalP 45, Shadow7.enterP Shadow20.MixedWindow.j0, Shadow7.routed Shadow20.MixedWindow.j0 0 1,
   Shadow20.MixedWindow.packW false 45 45, Shadow7.routed Shadow20.MixedWindow.j0 1 14,
   CRTBarrel.leave Shadow20.MixedWindow.j0] ++
  (Shadow20.MixedWindow.prefixPairs.flatMap fun p => Shadow20.MixedWindow.block15F false p.1 p.2) ++
  [Shadow7.enterP Shadow20.MixedWindow.j7, Shadow7.routed Shadow20.MixedWindow.j7 0 1,
   Shadow20.MixedWindow.packW false 150 140, Shadow7.archiveLoadP Shadow20.MixedWindow.j6 false,
   Shadow7.routed Shadow20.MixedWindow.j7 1 14, Shadow20.leave150To20Red] ++
  ((List.finRange 10).flatMap (Shadow20.MixedWindow425.block20FRed false)) ++
  [Shadow15End.EnterJ15E.enterP15E Shadow20.MixedWindow425.e0, Shadow15End.routed15E Shadow20.MixedWindow425.e0 0 1,
   Shadow20.MixedWindow.packW false 365 350, Shadow20.MixedWindow.packW false 365 355,
   Shadow20.archiveLoadP20 Shadow20.MixedWindow425.k9 false, Shadow15End.routed15E Shadow20.MixedWindow425.e0 1 14,
   Shadow15End.leaveP15E Shadow20.MixedWindow425.e0] ++
  (Shadow20.MixedWindow425.suffix15EPairs.flatMap fun p => Shadow20.MixedWindow425.block15EF false p.1 p.2)

private def revShared440S : List Program :=
  (Shadow20.MixedWindow425.suffix15EPairs.reverse.flatMap fun p => Shadow20.MixedWindow425.block15ER false p.1 p.2) ++
  [Shadow15End.leaveInvP15E Shadow20.MixedWindow425.e0, Shadow15End.TickCut15E.unrouted15EHigh Shadow20.MixedWindow425.e0 1 14,
   Shadow20.archiveRestoreP20 Shadow20.MixedWindow425.k9 false, Shadow20.MixedWindow.unpackW false 365 355,
   Shadow20.MixedWindow.unpackW false 365 350, Shadow15End.unrouted15E Shadow20.MixedWindow425.e0 0 1,
   Shadow15End.EnterJ15E.enterInvP15E Shadow20.MixedWindow425.e0] ++
  ((List.finRange 10).reverse.flatMap (Shadow20.MixedWindow425.block20RRed false)) ++
  [Shadow20.leaveInv150To20Red, TickCut.Hosted.unroutedHigh Shadow20.MixedWindow.j7 1 14,
   Shadow7.archiveRestoreP Shadow20.MixedWindow.j6 false, Shadow20.MixedWindow.unpackW false 150 140,
   Shadow7.unrouted Shadow20.MixedWindow.j7 0 1, Shadow7.enterInvP Shadow20.MixedWindow.j7] ++
  (Shadow20.MixedWindow.prefixPairs.reverse.flatMap fun p => Shadow20.MixedWindow.block15R425 false p.1 p.2) ++
  [CRTBarrel.unleave Shadow20.MixedWindow.j0, TickCut.Hosted.unroutedHigh Shadow20.MixedWindow.j0 1 14,
   Shadow20.MixedWindow.unpackW false 45 45, Shadow7.unrouted Shadow20.MixedWindow.j0 0 1,
   Shadow7.enterInvP Shadow20.MixedWindow.j0, Shadow7.portalInvP 45]

private theorem hsplitF440S : Shadow20.MixedWindow440.forwardL440 = fwdShared440S ++
    (Shadow20.MixedWindow425.block15EF false ⟨3, by decide⟩ Shadow20.MixedWindow425.e4 ++
      [ParkEndpoint440.parkP440, Shadow7.portalInvP 440, EndTick440.physP,
       Shadow20.MixedWindow.packW false 440 430, Shadow7.exitLoadP 440 false]) := by
  simp only [Shadow20.MixedWindow440.forwardL440, fwdShared440S, Shadow20.MixedWindow440.suffix15EPairs440,
    Shadow20.MixedWindow425.suffix15EPairs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem hsplitF425S : Shadow20.MixedWindow425.forwardL425 false = fwdShared440S ++
    [ParkEndpoint425.parkP425, Shadow7.portalInvP 425, EndTick425.physP,
     Shadow20.MixedWindow.packW false 425 415, Shadow7.exitLoadP 425 false] := by
  simp only [Shadow20.MixedWindow425.forwardL425, fwdShared440S, NativePack425.stepFwd425,
    Bool.false_eq_true, ↓reduceIte, List.append_assoc]

private theorem hsplitR440S : Shadow20.MixedWindow440.reverseL440 =
    ([Shadow7.exitRestoreP 440 false, Shadow20.MixedWindow.unpackW false 440 430, EndTick440.physQ,
      Shadow7.portalP 440, ParkEndpoint440.parkInvP440] ++
     Shadow20.MixedWindow425.block15ER false ⟨3, by decide⟩ Shadow20.MixedWindow425.e4) ++ revShared440S := by
  simp only [Shadow20.MixedWindow440.reverseL440, revShared440S, Shadow20.MixedWindow440.suffix15EPairs440,
    Shadow20.MixedWindow425.suffix15EPairs, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem hsplitR425S : Shadow20.MixedWindow425.reverseL425 false =
    [Shadow7.exitRestoreP 425 false, Shadow20.MixedWindow.unpackW false 425 415, EndTick425.physQ,
     Shadow7.portalP 425, ParkEndpoint425.parkInvP425] ++ revShared440S := by
  simp only [Shadow20.MixedWindow425.reverseL425, revShared440S, NativePack425.stepRev425,
    Bool.false_eq_true, ↓reduceIte, List.append_assoc]

private theorem exit440_slots_le (d : Bool) :
    gateSlots (Shadow7.exitLoadP 440 d) ≤ 15988 ∧
    gateSlots (Shadow7.exitRestoreP 440 d) ≤ 12262 := by
  have h1 := WindowParams7.slots_le.exitLoad 440 d
  have h2 := WindowParams7.slots_le.exitRestore 440 d
  simp only [Pieces.map, Shadow7.params, ofParts, WindowParams7.slotsV] at h1 h2
  cases d <;> simp only [if_true, if_false, Bool.false_eq_true] at h1 h2 <;> exact ⟨by omega, by omega⟩

private theorem endTick440_slots_le :
    gateSlots EndTick440.physP ≤ 6004 ∧
    gateSlots EndTick440.physQ ≤ 6008 := by
  have hF := TickRanges.tick_slots base 440 (by decide) base_pool_nodup
  have rF := W.repairedTick_slots base 440 (by decide) base_pool_nodup
  have c4 := W.compactTick_gateSlots_le base 440 (by decide)
  have hR := W.ReverseCarry.compactReceiverTick_slots base 440 (by decide) base_pool_nodup
  have hP : gateSlots EndTick440.physP = gateSlots (TickRanges.tick base 440) :=
    rename_gateSlots (OB5.sig 440) (TickRanges.tick base 440)
  have hQ : gateSlots EndTick440.physQ = gateSlots (W.ReverseCarry.compactReceiverTick base 440) :=
    rename_gateSlots (OB5.sig 440) (W.ReverseCarry.compactReceiverTick base 440)
  split_ifs at hR <;> exact ⟨by omega, by omega⟩

private theorem sum65_le {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 N : Nat}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) (h6 : a6 ≤ b6)
    (h7 : a7 ≤ b7) (h8 : a8 ≤ b8) (h9 : a9 ≤ b9) (h10 : a10 ≤ b10) (h11 : a11 ≤ b11)
    (hs : b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 ≤ N) :
    (a1 + (a2 + (a3 + (a4 + (a5 + (a6 + 0)))))) + (a7 + (a8 + (a9 + (a10 + (a11 + 0))))) ≤ N := by omega

private theorem sum56_le {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 N : Nat}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) (h6 : a6 ≤ b6)
    (h7 : a7 ≤ b7) (h8 : a8 ≤ b8) (h9 : a9 ≤ b9) (h10 : a10 ≤ b10) (h11 : a11 ≤ b11)
    (hs : b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 + b10 + b11 ≤ N) :
    (a1 + (a2 + (a3 + (a4 + (a5 + 0))))) + (a6 + (a7 + (a8 + (a9 + (a10 + (a11 + 0)))))) ≤ N := by omega

theorem mixed440_slots :
    gateSlots Shadow20.MixedWindow440.forward440 ≤ 3000000 ∧
    gateSlots Shadow20.MixedWindow440.reverse440 ≤ 3000000 := by
  have h425F := mixed425_slots_F false
  have h425R := mixed425_slots_R false
  have hshF : (fwdShared440S.map gateSlots).sum ≤ 2850000 := by
    have h1 : gateSlots (Shadow20.MixedWindow425.forward425 false) =
        (fwdShared440S.map gateSlots).sum +
        (([ParkEndpoint425.parkP425, Shadow7.portalInvP 425, EndTick425.physP,
          Shadow20.MixedWindow.packW false 425 415, Shadow7.exitLoadP 425 false]).map gateSlots).sum := by
      have hd : Shadow20.MixedWindow425.forward425 false = (Shadow20.MixedWindow425.forwardL425 false).flatten := rfl
      rw [hd, sum_flatten_slots, hsplitF425S, List.map_append, List.sum_append]
    exact Nat.le_trans (Nat.le_add_right _ _) (h1 ▸ h425F)
  have hshR : (revShared440S.map gateSlots).sum ≤ 2850000 := by
    have h1 : gateSlots (Shadow20.MixedWindow425.reverse425 false) =
        (([Shadow7.exitRestoreP 425 false, Shadow20.MixedWindow.unpackW false 425 415, EndTick425.physQ,
          Shadow7.portalP 425, ParkEndpoint425.parkInvP425]).map gateSlots).sum +
        (revShared440S.map gateSlots).sum := by
      have hd : Shadow20.MixedWindow425.reverse425 false = (Shadow20.MixedWindow425.reverseL425 false).flatten := rfl
      rw [hd, sum_flatten_slots, hsplitR425S, List.map_append, List.sum_append]
    exact Nat.le_trans (Nat.le_add_left _ _) (h1 ▸ h425R)
  have e4c := Shadow15End.EnterJ15E.enter15E_counts Shadow20.MixedWindow425.e4
  have r0 := route15E_slots_pub Shadow20.MixedWindow425.e4 0 1
  have r1 := route15E_slots_pub Shadow20.MixedWindow425.e4 1 14
  have tc15 := Shadow15End.TickCut15E.tail15E_slots Shadow20.MixedWindow425.e4
  have lv := Shadow15End.leave15E_counts Shadow20.MixedWindow425.e4
  have pk440 := ParkEndpoint440.park440_counts
  have p440 := Shadow7.portal_counts 440 (by decide)
  have et440 := endTick440_slots_le
  have ex440 := exit440_slots_le false
  have ar3 := arch15E_slots_le ⟨3, by decide⟩ false
  have wp1 := packW_slots_le false 425 415 (by decide)
  have wp2 := packW_slots_le false 440 430 (by decide)
  have hlvF : gateSlots (Shadow15End.leaveP15E Shadow20.MixedWindow425.e4) = 3951 := lv.2.2.2.2.1.trans (by decide)
  have hlvR : gateSlots (Shadow15End.leaveInvP15E Shadow20.MixedWindow425.e4) = 3927 := lv.2.2.2.2.2.trans (by decide)
  have hp440F : gateSlots (Shadow7.portalInvP 440) = 602 := p440.2.2.2.2.2.trans (by decide)
  have hp440R : gateSlots (Shadow7.portalP 440) = 629 := p440.2.2.2.2.1.trans (by decide)
  have htailF : ((Shadow20.MixedWindow425.block15EF false ⟨3, by decide⟩ Shadow20.MixedWindow425.e4 ++
      [ParkEndpoint440.parkP440, Shadow7.portalInvP 440, EndTick440.physP,
       Shadow20.MixedWindow.packW false 440 430, Shadow7.exitLoadP 440 false]).map gateSlots).sum ≤ 150000 := by
    rw [List.map_append, List.sum_append, Shadow20.MixedWindow425.block15EF, sum_map6, sum_map5,
      show Shadow15End.start15E Shadow20.MixedWindow425.e4 = 425 from rfl, show (425 : Nat) - 10 = 415 from rfl]
    exact sum65_le (Nat.le_of_eq e4c.2.2.2.2.1) r0.1 wp1.1 ar3.1 r1.1 (Nat.le_of_eq hlvF)
      (Nat.le_of_eq pk440.2.2.2.2.1) (Nat.le_of_eq hp440F) et440.1 wp2.1 ex440.1 (by decide)
  have htailR : (([Shadow7.exitRestoreP 440 false, Shadow20.MixedWindow.unpackW false 440 430, EndTick440.physQ,
      Shadow7.portalP 440, ParkEndpoint440.parkInvP440] ++
     Shadow20.MixedWindow425.block15ER false ⟨3, by decide⟩ Shadow20.MixedWindow425.e4).map gateSlots).sum ≤ 150000 := by
    rw [List.map_append, List.sum_append, Shadow20.MixedWindow425.block15ER, sum_map5, sum_map6,
      show Shadow15End.start15E Shadow20.MixedWindow425.e4 = 425 from rfl, show (425 : Nat) - 10 = 415 from rfl]
    exact sum56_le ex440.2 wp2.2 et440.2 (Nat.le_of_eq hp440R) (Nat.le_of_eq pk440.2.2.2.2.2)
      (Nat.le_of_eq hlvR) tc15 ar3.2 wp1.2 r0.2 (Nat.le_of_eq e4c.2.2.2.2.2) (by decide)
  constructor
  · have hd : Shadow20.MixedWindow440.forward440 = Shadow20.MixedWindow440.forwardL440.flatten := rfl
    rw [hd, sum_flatten_slots, hsplitF440S, List.map_append, List.sum_append]
    exact Nat.le_trans (Nat.add_le_add hshF htailF) (by decide)
  · have hd : Shadow20.MixedWindow440.reverse440 = Shadow20.MixedWindow440.reverseL440.flatten := rfl
    rw [hd, sum_flatten_slots, hsplitR440S, List.map_append, List.sum_append]
    exact Nat.le_trans (Nat.add_le_add htailR hshR) (by decide)

theorem walkFalse440 (c : Cost) (tail f r n : Nat) (hn : 425 + tail = n)
    (hf : c.measure Shadow20.MergeCut.forward440M ≤ f)
    (hr : c.measure Shadow20.MergeCut.reverse440M ≤ r) :
    c.measure (WindowWalkCosts.forward440 tail) ≤ c.measure (Stair44WalkRun.forward false n) + f ∧
    c.measure (WindowWalkCosts.backward440 tail) ≤ c.measure (Stair44WalkRun.backward false n) + r := by
  subst hn
  have a := StairRestSupport.forward_append false 29 16 (396 + tail)
  have b := StairRestSupport.forward_append false 396 45 tail
  have x := StairRestSupport.reverse_append false 29 16 (396 + tail)
  have y := StairRestSupport.reverse_append false 396 45 tail
  rw [show (16 : Nat) + 29 = 45 from rfl] at a x
  rw [show (45 : Nat) + 396 = 441 from rfl] at b y
  rw [b] at a; rw [y] at x
  have num : 425 + tail = 29 + (396 + tail) := by omega
  simp only [Stair44WalkRun.forward, Stair44WalkRun.backward, WindowWalkCosts.forward440,
    WindowWalkCosts.backward440, num, a, x, c.append, c.rename]
  constructor <;> omega

end ECDSAAdd.Entrant.StairPacket.WindowSlots

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowPhysical
open StairRestSupport StairPhysicalV3 ArchiveFieldScratch StairArchiveRelease StairArchiveGates Baselines
open Arithmetic MappedCompressed StairSiteAvoidance StairSiteEasy StairConcreteAssembly
open StairArchiveInactive StairArchiveNativeCut StairArchiveTen WindowFieldCosts
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
attribute [local irreducible] wires renameProgram StairArchiveInactive.packet


theorem app {p q : Program} : Sound (p++q) ↔ Sound p ∧ Sound q :=
  ⟨fun h => ⟨⟨gp_left h.physical,good_left h.good⟩,⟨gp_right h.physical,good_right h.good⟩⟩,
    fun h => sound_append h.1 h.2⟩

theorem emitted (op : Stage) : GatePhysical (StairArchiveRelease.program op) := by
  cases op
  exacts [ReducedWindowArchives.enter0_counts.1,ReducedWindowArchives.switch0_counts.1,ReducedWindowArchives.leave0_counts.1,
    ReducedWindowArchives.enter1_counts.1,ReducedWindowArchives.switch1_counts.1,ReducedWindowArchives.leave1_counts.1]

theorem hook (j : Nat) (hj : j∈[10,13,16,19,22,25,28,31,35,39,43,47,51,55,59,63,67,71,74,77,80,83]) (op : Stage) :
    Sound (fieldHook j op) := by
  have span : j∈List.range' 1 83 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hj; apply List.mem_range'_1.mpr; omega
  have chk : (fieldSites j).all (fun q => decide (InDom q))=true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  refine ⟨gatePhysical_rename_support _ _ (fun a ha b hb eq => field_inj j span a (sub op ha) b (sub op hb) eq) (emitted op),?_⟩
  intro q hq
  rw [fieldHook,renameProgram_support] at hq
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hq
  have len : (fieldSites j).length=121 := by
    have hh := (layout_frame j span).2
    rwa [←field_layout,List.length_map] at hh
  have lt : x < (fieldSites j).length := len ▸ (Finset.mem_range.mp (sub op hx))
  apply of_decide_eq_true (List.all_eq_true.mp chk _ ?_)
  simp only [fieldPort,List.getElem?_eq_getElem lt,Option.getD_some,List.getElem_mem]

private theorem distributed_ok (d : Bool) (j n : Nat) :
    Sound (distributed d j n) ↔
    ∀ (i : Nat), j ≤ i → i < j+n → Sound (packet d i) := by
  induction n generalizing j with
  | zero =>
    change Sound [] ↔ _
    exact ⟨fun _ i lo hi => False.elim (by omega),fun _ => ⟨by simp [GatePhysical],fun _ h => by simp [wires] at h⟩⟩
  | succ n ih =>
    change Sound (if d then packet d j ++ distributed d (j+1) n
      else distributed d (j+1) n ++ packet d j) ↔ _
    have both : (Sound (packet d j) ∧ Sound (distributed d (j+1) n)) ↔
        ∀ (i : Nat), j ≤ i → i < j+(n+1) → Sound (packet d i) := by
      rw [ih]
      refine ⟨fun h i l u => ?_,fun h => ⟨h j (by omega) (by omega),?_⟩⟩
      · by_cases e : j=i
        · exact e ▸ h.1
        · exact h.2 i (by omega) (by omega)
      · exact fun i l u => h i (by omega) (by omega)
    cases d <;> simp only [Bool.false_eq_true,if_false,if_true,app]
    · exact and_comm.trans both
    · exact both

theorem whole (d : Bool) : ∀ (i : Nat), 1 ≤ i → i < 85 → Sound (packet d i) := by
  apply (distributed_ok d 1 84).mp
  rw [←distribute]
  exact sound_hostedGroup StairOpenWiring.half760 hostSlots_v3 d 0 1 84 (by decide) (by decide) (by decide) (by decide)

/-- oddten: the field group's own packets are sound (record footprint, odd packets physical). -/
private theorem ot_opk_sound (d : Bool) (k : Nat) (lo : 1≤k) (hi : k≤84) : Sound (opk d k) := by
  by_cases big : 84<k
  · rw [WindowFieldCosts.ot_opk_std d k big]; exact whole d k lo (by omega)
  · refine ⟨?_,good_of_subset (WindowFieldCosts.ot_opk_sub d k) (whole d k lo (by omega)).good⟩
    simp only [opk,StairArchiveInactive.hosts_eq]
    exact gatePhysical_rename _ (Equiv.injective _) _
      (gatePhysical_rename _ (OB5.sig_injective 511 (by decide)) _ (WindowFieldCosts.oddPk_physical d k lo (by omega)))

private theorem ot_ogroup_sound (d : Bool) (j n : Nat) (lo : 1≤j) (hi : j+n≤85) : Sound (ogroup d j n) := by
  unfold ogroup
  induction n generalizing j with
  | zero =>
    show Sound []
    exact ⟨by simp [GatePhysical],fun _ h => by simp [wires] at h⟩
  | succ n ih =>
    have head := ot_opk_sound d j lo (by omega)
    have tail := ih (j+1) (by omega) (by omega)
    cases d <;> simp only [PacketSequence.program,Bool.false_eq_true,if_false,if_true]
    · exact sound_append tail head
    · exact sound_append head tail

/-- the fully decoded field-body packets are sound (regular footprint plus the archive tag). -/
private theorem ot_rpk_sound (d : Bool) (k : Nat) (lo : 1≤k) (hi : k≤84) : Sound (rpk d k) := by
  by_cases big : 10≤k
  · refine ⟨?_,?_⟩
    · rw [WindowFieldCosts.rpk_hosted d k big hi]
      exact gatePhysical_rename _ (rawSwap.injective.comp (StairArchiveInactive.host.injective.comp
        (OB5.sig_injective 511 (by decide)))) _ (RouteA.Rolling1588.rawPacket_physical d k (by omega))
    · intro q hq
      rcases Finset.mem_insert.mp (WindowFieldCosts.rpk_sub d k hq) with e|m
      · subst e
        decide
      · exact (ot_opk_sound d k lo hi).good q m
  · rw [WindowFieldCosts.rpk_low d k (by omega)]
    exact ot_opk_sound d k lo hi

private theorem ot_rgroup_sound (d : Bool) (j n : Nat) (lo : 1≤j) (hi : j+n≤85) : Sound (rgroup d j n) := by
  unfold rgroup
  induction n generalizing j with
  | zero =>
    show Sound []
    exact ⟨by simp [GatePhysical],fun _ h => by simp [wires] at h⟩
  | succ n ih =>
    have head := ot_rpk_sound d j lo (by omega)
    have tail := ih (j+1) (by omega) (by omega)
    cases d <;> simp only [PacketSequence.program,Bool.false_eq_true,if_false,if_true]
    · exact sound_append tail head
    · exact sound_append head tail

private theorem ot_pair (d : Bool) (j : Nat) (pick : j∈[10,13,16,19,22,25,28,31,35,39,43,47,51,55,59,63,67,71,74,77,80,83]) (lo : 1≤j) (hi : j≤83) :
    Sound (oten j (!d)) := by
  have here := ot_opk_sound d j lo (by omega)
  have next := ot_opk_sound d (j+1) (by omega) (by omega)
  have firstOK : Sound (ofirst j (!d)) := by cases d <;> first | exact here | exact next
  have lastOK : Sound (osecond j (!d)) := by cases d <;> first | exact here | exact next
  exact sound_append (hook j pick _) (sound_append firstOK (sound_append (hook j pick _) (sound_append lastOK (hook j pick _))))

private theorem tagSites_inDom : tagSites.all (fun q => decide (InDom q)) = true := by decide +kernel

theorem packTag_sound : Sound packTag := by
  refine ⟨gatePhysical_rename_support _ _
    (fun a ha b hb eq => tagPort_inj a (Finset.mem_range.mpr (TagPack1542.packTagProg_wires_lt a ha))
      b (Finset.mem_range.mpr (TagPack1542.packTagProg_wires_lt b hb)) eq)
    TagPack1542.packTagProg_physical, ?_⟩
  intro q hq
  rw [packTag, renameProgram_support] at hq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  have lt : x < tagSites.length := tagSites_length ▸ TagPack1542.packTagProg_wires_lt x hx
  apply of_decide_eq_true (List.all_eq_true.mp tagSites_inDom _ ?_)
  simp only [tagPort, List.getElem?_eq_getElem lt, Option.getD_some, List.getElem_mem]

theorem unpackTag_sound : Sound unpackTag := by
  refine ⟨gatePhysical_rename_support _ _
    (fun a ha b hb eq => tagPort_inj a (Finset.mem_range.mpr (TagPack1542.unpackTagProg_wires_lt a ha))
      b (Finset.mem_range.mpr (TagPack1542.unpackTagProg_wires_lt b hb)) eq)
    TagPack1542.unpackTagProg_physical, ?_⟩
  intro q hq
  rw [unpackTag, renameProgram_support] at hq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  have lt : x < tagSites.length := tagSites_length ▸ TagPack1542.unpackTagProg_wires_lt x hx
  apply of_decide_eq_true (List.all_eq_true.mp tagSites_inDom _ ?_)
  simp only [tagPort, List.getElem?_eq_getElem lt, Option.getD_some, List.getElem_mem]

theorem tagSwap_inDom (q : Wire) (hq : InDom q) : InDom (tagSwap q) :=
  indom_swap _ _ (by decide) (by decide) q hq

theorem group84Body_ok (d : Bool) : Sound (group84Body d) := by
  have ord {a b : Program} (ha : Sound a) (hb : Sound b) :
      Sound (ordered d a b) := by cases d <;> first | exact sound_append ha hb | exact sound_append hb ha
  have c42 := ord (ot_rgroup_sound d 82 1 (by decide) (by decide)) (ot_pair d 83 (by decide) (by decide) (by decide))
  have c41 := ord (ot_pair d 80 (by decide) (by decide) (by decide)) c42
  have c40 := ord (ot_rgroup_sound d 79 1 (by decide) (by decide)) c41
  have c39 := ord (ot_pair d 77 (by decide) (by decide) (by decide)) c40
  have c38 := ord (ot_rgroup_sound d 76 1 (by decide) (by decide)) c39
  have c37 := ord (ot_pair d 74 (by decide) (by decide) (by decide)) c38
  have c36 := ord (ot_rgroup_sound d 73 1 (by decide) (by decide)) c37
  have c35 := ord (ot_pair d 71 (by decide) (by decide) (by decide)) c36
  have c34 := ord (ot_rgroup_sound d 69 2 (by decide) (by decide)) c35
  have c33 := ord (ot_pair d 67 (by decide) (by decide) (by decide)) c34
  have c32 := ord (ot_rgroup_sound d 65 2 (by decide) (by decide)) c33
  have c31 := ord (ot_pair d 63 (by decide) (by decide) (by decide)) c32
  have c30 := ord (ot_rgroup_sound d 61 2 (by decide) (by decide)) c31
  have c29 := ord (ot_pair d 59 (by decide) (by decide) (by decide)) c30
  have c28 := ord (ot_rgroup_sound d 57 2 (by decide) (by decide)) c29
  have c27 := ord (ot_pair d 55 (by decide) (by decide) (by decide)) c28
  have c26 := ord (ot_rgroup_sound d 53 2 (by decide) (by decide)) c27
  have c25 := ord (ot_pair d 51 (by decide) (by decide) (by decide)) c26
  have c24 := ord (ot_rgroup_sound d 49 2 (by decide) (by decide)) c25
  have c23 := ord (ot_pair d 47 (by decide) (by decide) (by decide)) c24
  have c22 := ord (ot_rgroup_sound d 45 2 (by decide) (by decide)) c23
  have c21 := ord (ot_pair d 43 (by decide) (by decide) (by decide)) c22
  have c20 := ord (ot_rgroup_sound d 41 2 (by decide) (by decide)) c21
  have c19 := ord (ot_pair d 39 (by decide) (by decide) (by decide)) c20
  have c18 := ord (ot_rgroup_sound d 37 2 (by decide) (by decide)) c19
  have c17 := ord (ot_pair d 35 (by decide) (by decide) (by decide)) c18
  have c16 := ord (ot_rgroup_sound d 33 2 (by decide) (by decide)) c17
  have c15 := ord (ot_pair d 31 (by decide) (by decide) (by decide)) c16
  have c14 := ord (ot_rgroup_sound d 30 1 (by decide) (by decide)) c15
  have c13 := ord (ot_pair d 28 (by decide) (by decide) (by decide)) c14
  have c12 := ord (ot_rgroup_sound d 27 1 (by decide) (by decide)) c13
  have c11 := ord (ot_pair d 25 (by decide) (by decide) (by decide)) c12
  have c10 := ord (ot_rgroup_sound d 24 1 (by decide) (by decide)) c11
  have c9 := ord (ot_pair d 22 (by decide) (by decide) (by decide)) c10
  have c8 := ord (ot_rgroup_sound d 21 1 (by decide) (by decide)) c9
  have c7 := ord (ot_pair d 19 (by decide) (by decide) (by decide)) c8
  have c6 := ord (ot_rgroup_sound d 18 1 (by decide) (by decide)) c7
  have c5 := ord (ot_pair d 16 (by decide) (by decide) (by decide)) c6
  have c4 := ord (ot_rgroup_sound d 15 1 (by decide) (by decide)) c5
  have c3 := ord (ot_pair d 13 (by decide) (by decide) (by decide)) c4
  have c2 := ord (ot_rgroup_sound d 12 1 (by decide) (by decide)) c3
  exact ord (ot_pair d 10 (by decide) (by decide) (by decide)) c2

theorem group84_ok (d : Bool) : Sound (group84 d) := by
  have ord {a b : Program} (ha : Sound a) (hb : Sound b) :
      Sound (ordered d a b) := by cases d <;> first | exact sound_append ha hb | exact sound_append hb ha
  have hbody : Sound (renameProgram tagSwap (group84Body d)) :=
    sound_rename tagSwap tagSwap.injective tagSwap_inDom (group84Body_ok d)
  exact ord (ot_ogroup_sound d 1 9 (by decide) (by decide))
    (sound_append (sound_append packTag_sound hbody) unpackTag_sound)

end ECDSAAdd.Entrant.StairPacket.WindowPhysical

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowSites
open Arithmetic MappedCompressed StairSiteAvoidance StairSiteEasy StairConcreteAssembly
open StairArchiveInactive StairArchiveNativeCut StairArchiveTen WindowFieldCosts
set_option maxRecDepth 18000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
attribute [local irreducible] wires renameProgram StairArchiveInactive.packet

private theorem distributed_ok43 (d : Bool) (j n : Nat) :
    PieceOK Stair44FieldSites.holes TP (distributed d j n) ↔
    ∀ (i : Nat), j ≤ i → i < j+n → PieceOK Stair44FieldSites.holes TP (packet d i) := by
  induction n generalizing j with
  | zero =>
    change PieceOK _ _ [] ↔ _
    exact ⟨fun _ i lo hi => False.elim (by omega),fun _ => pieceOK_nil _ _⟩
  | succ n ih =>
    change PieceOK _ _ (if d then packet d j ++ distributed d (j+1) n
      else distributed d (j+1) n ++ packet d j) ↔ _
    have both : (PieceOK Stair44FieldSites.holes TP (packet d j) ∧ PieceOK Stair44FieldSites.holes TP (distributed d (j+1) n)) ↔
        ∀ (i : Nat), j ≤ i → i < j+(n+1) → PieceOK Stair44FieldSites.holes TP (packet d i) := by
      rw [ih]
      refine ⟨fun h i l u => ?_,fun h => ⟨h j (by omega) (by omega),?_⟩⟩
      · by_cases e : j=i
        · exact e ▸ h.1
        · exact h.2 i (by omega) (by omega)
      · exact fun i l u => h i (by omega) (by omega)
    cases d <;> simp only [Bool.false_eq_true,if_false,if_true,app]
    · exact and_comm.trans both
    · exact both

theorem whole43 (d : Bool) : ∀ (i : Nat), 1 ≤ i → i < 85 → PieceOK Stair44FieldSites.holes TP (packet d i) := by
  apply (distributed_ok43 d 1 84).mp
  rw [←distribute]
  exact Stair44Groups.hostedGroup44 d 0 1 84 (by decide)

theorem ordinary43 (d : Bool) (j n : Nat) (lo : 1≤j) (hi : j+n≤85) :
    PieceOK Stair44FieldSites.holes TP (group d j n) := by
  rw [group,distribute,distributed_ok43]
  exact fun i l u => whole43 d i (by omega) (by omega)

theorem pair43 (d : Bool) (j : Nat) (lo : 1≤j) (hi : j≤83) :
    PieceOK Stair44FieldSites.holes TP (ten j (!d)) := by
  have jmem : j∈List.range' 1 83 := List.mem_range'_1.mpr ⟨lo,by omega⟩
  have here := whole43 d j lo (by omega)
  have next := whole43 d (j+1) (by omega) (by omega)
  have firstOK : PieceOK Stair44FieldSites.holes TP (first j (!d)) := by cases d <;> first | exact here | exact next
  have lastOK : PieceOK Stair44FieldSites.holes TP (second j (!d)) := by cases d <;> first | exact here | exact next
  exact (hook43 j jmem _).append (firstOK.append ((hook43 j jmem _).append (lastOK.append (hook43 j jmem _))))


-- oddten:begin SITES
private theorem ot_ogroup_piece43 (d : Bool) (j n : Nat) (lo : 1≤j) (hi : j+n≤85) :
    PieceOK Stair44FieldSites.holes TP (ogroup d j n) := by
  have hrec := ordinary43 d j n lo hi
  exact ⟨fun x hx => hrec.1 x (WindowFieldCosts.ot_ogroup_sub d j n hx),
    fun x hx => hrec.2 x (WindowFieldCosts.ot_ogroup_sub d j n hx)⟩

private theorem ot_oten_piece43 (d : Bool) (j : Nat) (lo : 1≤j) (hi : j≤83) :
    PieceOK Stair44FieldSites.holes TP (oten j (!d)) := by
  have hrec := pair43 d j lo hi
  exact ⟨fun x hx => hrec.1 x (WindowFieldCosts.ot_oten_sub j (!d) hx),
    fun x hx => hrec.2 x (WindowFieldCosts.ot_oten_sub j (!d) hx)⟩

private theorem tag720_piece : TP (base 720)∈StairHoleSupport.recordArena ∧
    TP (base 720)∉StairHoleSupport.oldHoles ∧ TP (base 720)∉Stair44FieldSites.holes := by
  have e : TP (base 720)=4835 := by
    change StairOuterPlacement.outerPlace _=_
    rw [StairPlaceFast.outerPlace_eqB]
    decide +kernel
  rw [e]
  exact tagOK

private theorem ot_rgroup_piece43 (d : Bool) (j n : Nat) (lo : 1≤j) (hi : j+n≤85) :
    PieceOK Stair44FieldSites.holes TP (rgroup d j n) := by
  have hrec := ot_ogroup_piece43 d j n lo hi
  refine ⟨fun x hx => ?_,fun x hx => ?_⟩
  · rcases Finset.mem_insert.mp (WindowFieldCosts.rgroup_sub d j n hx) with e|m
    · subst e
      exact ⟨tag720_piece.1,tag720_piece.2.1⟩
    · exact hrec.1 x m
  · rcases Finset.mem_insert.mp (WindowFieldCosts.rgroup_sub d j n hx) with e|m
    · subst e
      exact tag720_piece.2.2
    · exact hrec.2 x m

private theorem tagSites_fit :
    tagSites.all (fun q => Stair44OuterSites.fit (StairPlaceFast.outerPlaceB q)) = true := by
  decide +kernel

theorem packTag_ok : PieceOK reserved TP packTag := by
  apply Stair44OuterSites.fits
  intro q hq
  rw [packTag, renameProgram_support] at hq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  have lt : x < tagSites.length := tagSites_length ▸ TagPack1542.packTagProg_wires_lt x hx
  have hmem : tagPort x ∈ tagSites := by
    simp only [tagPort, List.getElem?_eq_getElem lt, Option.getD_some, List.getElem_mem]
  change Stair44OuterSites.fit (StairOuterPlacement.outerPlace (tagPort x)) = true
  rw [StairPlaceFast.outerPlace_eqB]
  exact List.all_eq_true.mp tagSites_fit _ hmem

theorem unpackTag_ok : PieceOK reserved TP unpackTag := by
  apply Stair44OuterSites.fits
  intro q hq
  rw [unpackTag, renameProgram_support] at hq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  have lt : x < tagSites.length := tagSites_length ▸ TagPack1542.unpackTagProg_wires_lt x hx
  have hmem : tagPort x ∈ tagSites := by
    simp only [tagPort, List.getElem?_eq_getElem lt, Option.getD_some, List.getElem_mem]
  change Stair44OuterSites.fit (StairOuterPlacement.outerPlace (tagPort x)) = true
  rw [StairPlaceFast.outerPlace_eqB]
  exact List.all_eq_true.mp tagSites_fit _ hmem

private theorem sLetter435_fit :
    Stair44OuterSites.fit (StairPlaceFast.outerPlaceB (StairPhysicalLayout.sLetter 435)) = true := by
  decide +kernel

private theorem packet_avoids_wire (w : Wire)
    (hchk : (List.range' 1 84).all (fun k => !(StairArchiveInactive.cover k).contains (StairArchiveInactive.preimage k w)) = true)
    (d : Bool) (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 84) :
    w ∉ wires (packet d k) := by
  intro hw
  have yes := StairArchiveInactive.original d k (by omega) hw
  have no := List.all_eq_true.mp hchk k (List.mem_range'_1.mpr ⟨lo, by omega⟩)
  simp [yes] at no

/-- Off the placement's zero region, the archive preimage of a wire does not depend on the packet. -/
theorem preimage_const (k : Nat) (hk : k < 102) (q : Wire)
    (h16 : 16 ≤ OB5.sig 511 (StairArchiveInactive.host.symm q))
    (hw : ¬ Placement5.workRegion (OB5.sig 511 (StairArchiveInactive.host.symm q) - 16))
    (hh : ¬ Placement5.holeRegion (OB5.sig 511 (StairArchiveInactive.host.symm q) - 16)) :
    StairArchiveInactive.preimage k q = OB5.sig 511 (StairArchiveInactive.host.symm q) := by
  unfold StairArchiveInactive.preimage
  generalize OB5.sig 511 (StairArchiveInactive.host.symm q) = x at h16 hw hh ⊢
  apply (Equiv.symm_apply_eq (shifted (Placement5.pi k))).mpr
  have hx : x = base (x - 16) := by simp only [base, Wire] at *; omega
  rw [hx, shifted_base, Placement5.pi_outside k _ hk (fun h => h.elim hw hh)]

/-- Both archive-tag wires at once (also reused by `WindowFieldView.tagged`): their preimages are
packet-independent (`preimage_const`), so the kernel evaluates each preimage once. -/
theorem opk_both_chk : (List.range' 1 84).all (fun k =>
    !(StairArchiveInactive.cover k).contains (StairArchiveInactive.preimage k (base 720)) &&
    !(StairArchiveInactive.cover k).contains
      (StairArchiveInactive.preimage k (StairPhysicalLayout.sLetter 435))) = true := by
  have c := (by decide +kernel :
    (let x := OB5.sig 511 (StairArchiveInactive.host.symm (base 720))
     let y := OB5.sig 511 (StairArchiveInactive.host.symm (StairPhysicalLayout.sLetter 435))
     let fc := [base 2400, base 2409, base 2410] ++ Q6EndpointCell.ids.map base
     decide (16 ≤ x) && !decide (Placement5.workRegion (x - 16)) && !decide (Placement5.holeRegion (x - 16)) &&
     decide (16 ≤ y) && !decide (Placement5.workRegion (y - 16)) && !decide (Placement5.holeRegion (y - 16)) &&
     !fc.contains x && !fc.contains y &&
     (List.range' 1 84).all (fun k => (List.finRange 10).all (fun j =>
       History5.historyMap base (5 * k) j != x && History5.historyMap base (5 * k) j != y))) = true)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at c
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx16, hxw⟩, hxh⟩, hy16⟩, hyw⟩, hyh⟩, hfx⟩, hfy⟩, hall⟩ := c
  have key : ∀ k z, ([base 2400, base 2409, base 2410] ++ Q6EndpointCell.ids.map base).contains z = false →
      (∀ j ∈ List.finRange 10, History5.historyMap base (5 * k) j ≠ z) →
      (!(StairArchiveInactive.cover k).contains z) = true := by
    intro k z hf hj
    simp only [Bool.not_eq_true']
    rw [Bool.eq_false_iff]
    intro hc
    have hm := List.contains_iff_mem.mp hc
    simp only [StairArchiveInactive.cover, List.mem_append] at hm
    rcases hm with (hm | hm) | hm
    · exact Bool.noConfusion (hf.symm.trans (List.contains_iff_mem.mpr (List.mem_append_left _ hm)))
    · exact Bool.noConfusion (hf.symm.trans (List.contains_iff_mem.mpr (List.mem_append_right _ hm)))
    · obtain ⟨j, hjm, hje⟩ := List.mem_map.mp hm
      exact hj j hjm hje
  rw [List.all_eq_true] at hall ⊢
  intro k hk
  have hk' := List.mem_range'_1.mp hk
  have hh := List.all_eq_true.mp (hall k hk)
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hh
  rw [preimage_const k (by omega) _ hx16 hxw hxh, preimage_const k (by omega) _ hy16 hyw hyh,
    Bool.and_eq_true]
  exact ⟨key k _ hfx (fun j hj => (hh j hj).1), key k _ hfy (fun j hj => (hh j hj).2)⟩

private theorem opk_avoids_720 (d : Bool) (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 84) :
    base 720 ∉ wires (opk d k) :=
  fun hw => packet_avoids_wire (base 720)
    (List.all_eq_true.mpr fun j hj => ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp opk_both_chk j hj)).1)
    d k lo hi (WindowFieldCosts.ot_opk_sub d k hw)

private theorem opk_avoids_435 (d : Bool) (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 84) :
    StairPhysicalLayout.sLetter 435 ∉ wires (opk d k) :=
  fun hw => packet_avoids_wire (StairPhysicalLayout.sLetter 435)
    (List.all_eq_true.mpr fun j hj => ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp opk_both_chk j hj)).2)
    d k lo hi (WindowFieldCosts.ot_opk_sub d k hw)

private theorem ogroup_avoids_wire (w : Wire)
    (hpk : ∀ k, 1 ≤ k → k ≤ 84 → w ∉ wires (opk d k))
    (j n : Nat) (lo : 1 ≤ j) (hi : j + n ≤ 85) :
    w ∉ wires (ogroup d j n) := by
  unfold ogroup
  induction n generalizing j with
  | zero => intro h; simp [PacketSequence.program, wires] at h
  | succ n ih =>
    intro h
    cases d <;> simp only [PacketSequence.program, Bool.false_eq_true, if_false, if_true,
      wires_append, Finset.mem_union] at h
    · rcases h with h1 | h2
      · exact ih (j + 1) (by omega) (by omega) h1
      · exact hpk j lo (by omega) h2
    · rcases h with h1 | h2
      · exact hpk j lo (by omega) h1
      · exact ih (j + 1) (by omega) (by omega) h2

private theorem fieldHook_avoids_435_chk :
    WindowBankCheck.banks.all (fun j =>
      (StairArchiveRelease.fieldSites j).all (fun q => q != StairPhysicalLayout.sLetter 435)) = true := by
  decide +kernel

private theorem fieldHook_avoids_435 (j : Nat)
    (hj : j ∈ [10,13,16,19,22,25,28,31,35,39,43,47,51,55,59,63,67,71,74,77,80,83]) (op : StairArchiveRelease.Stage) :
    StairPhysicalLayout.sLetter 435 ∉ wires (StairArchiveRelease.fieldHook j op) := by
  have hchk : (StairArchiveRelease.fieldSites j).all (fun q => q != StairPhysicalLayout.sLetter 435) = true :=
    List.all_eq_true.mp fieldHook_avoids_435_chk j hj
  have hspan : j ∈ List.range' 1 83 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    apply List.mem_range'_1.mpr; omega
  intro hw
  rw [StairArchiveRelease.fieldHook, renameProgram_support] at hw
  obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hw
  have len : (StairArchiveRelease.fieldSites j).length = 121 := by
    have hh := (ArchiveFieldScratch.layout_frame j hspan).2
    rwa [← StairArchiveRelease.field_layout, List.length_map] at hh
  have lt : x < (StairArchiveRelease.fieldSites j).length :=
    len ▸ (Finset.mem_range.mp (StairArchiveRelease.sub op hx))
  have hmem : StairArchiveRelease.fieldPort j x ∈ StairArchiveRelease.fieldSites j := by
    simp only [StairArchiveRelease.fieldPort, List.getElem?_eq_getElem lt, Option.getD_some, List.getElem_mem]
  have hne := List.all_eq_true.mp hchk _ hmem
  rw [hxeq] at hne
  simp at hne

private theorem oten_avoids_435 (d : Bool) (j : Nat)
    (hj : j ∈ [10,13,16,19,22,25,28,31,35,39,43,47,51,55,59,63,67,71,74,77,80,83]) (lo : 1 ≤ j) (hi : j ≤ 83) :
    StairPhysicalLayout.sLetter 435 ∉ wires (oten j (!d)) := by
  intro h
  simp only [oten, wires_append, Finset.mem_union] at h
  rcases h with h1 | h2 | h3 | h4 | h5
  · exact fieldHook_avoids_435 j hj _ h1
  · cases d <;> simp only [ofirst, Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true] at h2
    · exact opk_avoids_435 false (j + 1) (by omega) (by omega) h2
    · exact opk_avoids_435 true j lo (by omega) h2
  · exact fieldHook_avoids_435 j hj _ h3
  · cases d <;> simp only [osecond, Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true] at h4
    · exact opk_avoids_435 false j lo (by omega) h4
    · exact opk_avoids_435 true (j + 1) (by omega) (by omega) h4
  · exact fieldHook_avoids_435 j hj _ h5

private theorem group84Body_ok43_and_avoids435 (d : Bool) :
    PieceOK Stair44FieldSites.holes TP (group84Body d) ∧
    StairPhysicalLayout.sLetter 435 ∉ wires (group84Body d) := by
  have ord {a b : Program}
      (ha : PieceOK Stair44FieldSites.holes TP a ∧ StairPhysicalLayout.sLetter 435 ∉ wires a)
      (hb : PieceOK Stair44FieldSites.holes TP b ∧ StairPhysicalLayout.sLetter 435 ∉ wires b) :
      PieceOK Stair44FieldSites.holes TP (ordered d a b) ∧ StairPhysicalLayout.sLetter 435 ∉ wires (ordered d a b) := by
    cases d <;> simp only [ordered, if_true, if_false, Bool.false_eq_true, wires_append, Finset.mem_union]
    · exact ⟨hb.1.append ha.1, fun h => h.elim hb.2 ha.2⟩
    · exact ⟨ha.1.append hb.1, fun h => h.elim ha.2 hb.2⟩
  have ot (j : Nat) (hj : j ∈ [10,13,16,19,22,25,28,31,35,39,43,47,51,55,59,63,67,71,74,77,80,83]) (lo : 1 ≤ j) (hi : j ≤ 83) :
      PieceOK Stair44FieldSites.holes TP (oten j (!d)) ∧ StairPhysicalLayout.sLetter 435 ∉ wires (oten j (!d)) :=
    ⟨ot_oten_piece43 d j lo hi, oten_avoids_435 d j hj lo hi⟩
  have og (j n : Nat) (lo : 1 ≤ j) (hi : j + n ≤ 85) :
      PieceOK Stair44FieldSites.holes TP (rgroup d j n) ∧ StairPhysicalLayout.sLetter 435 ∉ wires (rgroup d j n) :=
    ⟨ot_rgroup_piece43 d j n lo hi, rgroup_avoids d (StairPhysicalLayout.sLetter 435) j n (by decide +kernel)
      (ogroup_avoids_wire (StairPhysicalLayout.sLetter 435) (opk_avoids_435 d) j n lo hi)⟩
  have c42 := ord (og 82 1 (by decide) (by decide)) (ot 83 (by decide) (by decide) (by decide))
  have c41 := ord (ot 80 (by decide) (by decide) (by decide)) c42
  have c40 := ord (og 79 1 (by decide) (by decide)) c41
  have c39 := ord (ot 77 (by decide) (by decide) (by decide)) c40
  have c38 := ord (og 76 1 (by decide) (by decide)) c39
  have c37 := ord (ot 74 (by decide) (by decide) (by decide)) c38
  have c36 := ord (og 73 1 (by decide) (by decide)) c37
  have c35 := ord (ot 71 (by decide) (by decide) (by decide)) c36
  have c34 := ord (og 69 2 (by decide) (by decide)) c35
  have c33 := ord (ot 67 (by decide) (by decide) (by decide)) c34
  have c32 := ord (og 65 2 (by decide) (by decide)) c33
  have c31 := ord (ot 63 (by decide) (by decide) (by decide)) c32
  have c30 := ord (og 61 2 (by decide) (by decide)) c31
  have c29 := ord (ot 59 (by decide) (by decide) (by decide)) c30
  have c28 := ord (og 57 2 (by decide) (by decide)) c29
  have c27 := ord (ot 55 (by decide) (by decide) (by decide)) c28
  have c26 := ord (og 53 2 (by decide) (by decide)) c27
  have c25 := ord (ot 51 (by decide) (by decide) (by decide)) c26
  have c24 := ord (og 49 2 (by decide) (by decide)) c25
  have c23 := ord (ot 47 (by decide) (by decide) (by decide)) c24
  have c22 := ord (og 45 2 (by decide) (by decide)) c23
  have c21 := ord (ot 43 (by decide) (by decide) (by decide)) c22
  have c20 := ord (og 41 2 (by decide) (by decide)) c21
  have c19 := ord (ot 39 (by decide) (by decide) (by decide)) c20
  have c18 := ord (og 37 2 (by decide) (by decide)) c19
  have c17 := ord (ot 35 (by decide) (by decide) (by decide)) c18
  have c16 := ord (og 33 2 (by decide) (by decide)) c17
  have c15 := ord (ot 31 (by decide) (by decide) (by decide)) c16
  have c14 := ord (og 30 1 (by decide) (by decide)) c15
  have c13 := ord (ot 28 (by decide) (by decide) (by decide)) c14
  have c12 := ord (og 27 1 (by decide) (by decide)) c13
  have c11 := ord (ot 25 (by decide) (by decide) (by decide)) c12
  have c10 := ord (og 24 1 (by decide) (by decide)) c11
  have c9 := ord (ot 22 (by decide) (by decide) (by decide)) c10
  have c8 := ord (og 21 1 (by decide) (by decide)) c9
  have c7 := ord (ot 19 (by decide) (by decide) (by decide)) c8
  have c6 := ord (og 18 1 (by decide) (by decide)) c7
  have c5 := ord (ot 16 (by decide) (by decide) (by decide)) c6
  have c4 := ord (og 15 1 (by decide) (by decide)) c5
  have c3 := ord (ot 13 (by decide) (by decide) (by decide)) c4
  have c2 := ord (og 12 1 (by decide) (by decide)) c3
  exact ord (ot 10 (by decide) (by decide) (by decide)) c2

private theorem newHolesNat_sub_43_or_4835 :
    StairPhysicalLayout.newHolesNat.all (fun v => decide (v ∈ Stair44FieldSites.holes) || (v == 4835)) = true := by
  decide +kernel

private theorem sw_in_range {a b z lo hi : Nat}
    (h : lo ≤ StairPlaceFast.sw a b z ∧ StairPlaceFast.sw a b z ≤ hi)
    (ha : ¬(lo ≤ a ∧ a ≤ hi)) (hb : ¬(lo ≤ b ∧ b ≤ hi)) :
    StairPlaceFast.sw a b z = z := by
  unfold StairPlaceFast.sw at h ⊢
  by_cases h1 : z = a
  · rw [if_pos h1] at h; omega
  · by_cases h2 : z = b
    · rw [if_neg h1, if_pos h2] at h; omega
    · rw [if_neg h1, if_neg h2]

private theorem metaN_not_4835_4839 (j : Nat) :
    ¬(4835 ≤ StairPlaceFast.metaN j ∧ StairPlaceFast.metaN j ≤ 4839) := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => decide
  | j + 12 => unfold StairPlaceFast.metaN; simp

private theorem pwN_window (i : Nat)
    (h : 4835 ≤ StairPlaceFast.pwN i ∧ StairPlaceFast.pwN i ≤ 4839) :
    720 ≤ i ∧ i ≤ 724 ∧ StairPlaceFast.pwN i = 4115 + i := by
  unfold StairPlaceFast.pwN at h ⊢
  by_cases h1 : i < 2314
  · rw [if_pos h1] at h ⊢
    by_cases h2 : 770 ≤ i ∧ i < 1026
    · rw [if_pos h2] at h; omega
    · rw [if_neg h2] at h ⊢
      by_cases h3 : 2056 ≤ i ∧ i < 2312
      · rw [if_pos h3] at h; omega
      · rw [if_neg h3] at h ⊢
        by_cases h4 : 1026 ≤ i <;> by_cases h5 : 2312 ≤ i
        · rw [if_pos h4, if_pos h5] at h; omega
        · rw [if_pos h4, if_neg h5] at h; omega
        · rw [if_neg h4, if_pos h5] at h; omega
        · rw [if_neg h4, if_neg h5] at h ⊢; omega
  · rw [if_neg h1] at h
    exact (metaN_not_4835_4839 (i - 2400) h).elim

private theorem outerPlace_in_4835_4839 (x : Wire)
    (h : 4835 ≤ StairOuterPlacement.outerPlace x ∧ StairOuterPlacement.outerPlace x ≤ 4839) :
    x = StairOuterPlacement.outerPlace x - 4835 + 736 := by
  rw [StairPlaceFast.outerPlace_eqN] at h ⊢
  unfold StairPlaceFast.outerPlaceN StairPlaceFast.kernelPlaceN at h ⊢
  have s1 := sw_in_range h (by omega) (by omega); rw [s1] at h ⊢
  have s2 := sw_in_range h (by omega) (by omega); rw [s2] at h ⊢
  have s3 := sw_in_range h (by omega) (by omega); rw [s3] at h ⊢
  have s4 := sw_in_range h (by omega) (by omega); rw [s4] at h ⊢
  have s5 := sw_in_range h (by omega) (by omega); rw [s5] at h ⊢
  have s6 := sw_in_range h (by omega) (by omega); rw [s6] at h ⊢
  have s7 := sw_in_range h (by omega) (by omega); rw [s7] at h ⊢
  have hpw := pwN_window (StairPlaceFast.sw 785 1813 (StairPlaceFast.fieldPlaceN x) - 16) h
  rw [hpw.2.2]
  have hfp : 736 ≤ StairPlaceFast.sw 785 1813 (StairPlaceFast.fieldPlaceN x) ∧
      StairPlaceFast.sw 785 1813 (StairPlaceFast.fieldPlaceN x) ≤ 740 := by omega
  have hsw0 := sw_in_range hfp (by omega) (by omega)
  rw [hsw0] at hfp ⊢
  unfold StairPlaceFast.fieldPlaceN at hfp ⊢
  have hsw1 := sw_in_range hfp (by omega) (by omega); rw [hsw1] at hfp ⊢
  have hsw2 := sw_in_range hfp (by omega) (by omega); rw [hsw2] at hfp ⊢
  have hsw3 := sw_in_range hfp (by omega) (by omega); rw [hsw3] at hfp ⊢
  have hsw4 := sw_in_range hfp (by omega) (by omega); rw [hsw4] at hfp ⊢
  dsimp only [Wire] at *
  omega

private theorem upgrade44_of_avoids_720 {P : Program}
    (h43 : PieceOK Stair44FieldSites.holes TP P)
    (hdom : ∀ x ∈ wires P, x < 2428)
    (h720 : base 720 ∉ wires P) :
    PieceOK reserved TP P := by
  have _ := hdom
  refine ⟨h43.1, fun x hx bad => ?_⟩
  rw [reserved, StairPhysicalLayout.physicalHoles_eq_nat] at bad
  have hmem := List.all_eq_true.mp newHolesNat_sub_43_or_4835 (TP x) bad
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hmem
  rcases hmem with h43b | h4835
  · exact h43.2 x hx h43b
  · have h1 : x = base 720 := by
      have h4835' : StairOuterPlacement.outerPlace x = 4835 := h4835
      have hxeq := outerPlace_in_4835_4839 x ⟨Nat.le_of_eq h4835'.symm, Nat.le_trans (Nat.le_of_eq h4835') (by decide)⟩
      dsimp only [base, Wire] at *
      omega
    exact h720 (h1 ▸ hx)

private theorem lt_2428_of_inDom {x : Wire} (h : StairRestSupport.InDom x) : x < 2428 := by
  unfold StairRestSupport.InDom StairRestSupport.InDomN at h
  dsimp only [Wire] at *
  omega

theorem group84_ok (d : Bool) : PieceOK reserved TP (group84 d) := by
  have ord {a b : Program} (ha : PieceOK reserved TP a) (hb : PieceOK reserved TP b) :
      PieceOK reserved TP (ordered d a b) := by cases d <;> first | exact ha.append hb | exact hb.append ha
  have h19 : PieceOK reserved TP (ogroup d 1 9) :=
    upgrade44_of_avoids_720 (ot_ogroup_piece43 d 1 9 (by decide) (by decide))
      (fun x hx => lt_2428_of_inDom ((WindowPhysical.ot_ogroup_sound d 1 9 (by decide) (by decide)).good x hx))
      (ogroup_avoids_wire (base 720) (opk_avoids_720 d) 1 9 (by decide) (by decide))
  have ⟨hb43, hb435⟩ := group84Body_ok43_and_avoids435 d
  have h435_ok : TP (StairPhysicalLayout.sLetter 435) ∈ StairHoleSupport.recordArena ∧
      TP (StairPhysicalLayout.sLetter 435) ∉ StairHoleSupport.oldHoles ∧
      TP (StairPhysicalLayout.sLetter 435) ∉ reserved := by
    have hf := sLetter435_fit
    rw [← StairPlaceFast.outerPlace_eqB] at hf
    exact singleton_ok hf
  have hbody : PieceOK reserved TP (renameProgram tagSwap (group84Body d)) := by
    rw [ren]
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · dsimp only
      by_cases hx720 : x = base 720
      · subst hx720
        have heq : tagSwap (base 720) = StairPhysicalLayout.sLetter 435 := Equiv.swap_apply_left _ _
        rw [heq]
        exact ⟨h435_ok.1, h435_ok.2.1⟩
      · have hx435 : x ≠ StairPhysicalLayout.sLetter 435 := fun h => hb435 (h ▸ hx)
        rw [tagSwap, Equiv.swap_apply_of_ne_of_ne hx720 hx435]
        exact hb43.1 x hx
    · dsimp only
      by_cases hx720 : x = base 720
      · subst hx720
        have heq : tagSwap (base 720) = StairPhysicalLayout.sLetter 435 := Equiv.swap_apply_left _ _
        rw [heq]
        exact h435_ok.2.2
      · have hx435 : x ≠ StairPhysicalLayout.sLetter 435 := fun h => hb435 (h ▸ hx)
        rw [tagSwap, Equiv.swap_apply_of_ne_of_ne hx720 hx435]
        intro bad
        rw [reserved, StairPhysicalLayout.physicalHoles_eq_nat] at bad
        have hmem := List.all_eq_true.mp newHolesNat_sub_43_or_4835 (TP x) bad
        simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hmem
        rcases hmem with h43b | h4835
        · exact hb43.2 x hx h43b
        · have h1 : x = base 720 := by
            have h4835' : StairOuterPlacement.outerPlace x = 4835 := h4835
            have hxeq := outerPlace_in_4835_4839 x ⟨Nat.le_of_eq h4835'.symm, Nat.le_trans (Nat.le_of_eq h4835') (by decide)⟩
            dsimp only [base, Wire] at *
            omega
          exact hx720 h1
  exact ord h19 ((packTag_ok.append hbody).append unpackTag_ok)

end ECDSAAdd.Entrant.StairPacket.WindowSites

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldCosts

open Arithmetic MappedCompressed StairArchiveInactive StairArchiveRelease RecordedQuantum
open StairArchiveNativeCut StairArchiveTen
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
attribute [local irreducible] wires run opk rpk fieldHook

theorem signHost_ne_tag : signHost ≠ base 720 := by decide +kernel

theorem packet_avoids_sign (d : Bool) (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 84) :
    signHost ∉ wires (packet d k) := by
  intro used
  have pre_eq : preimage k signHost = signHost := by
    rw [WindowSites.preimage_const k (by omega) signHost (by decide +kernel)
      (by decide +kernel) (by decide +kernel)]
    decide +kernel
  have admissible := StairArchiveInactive.original d k (by omega) used
  rw [pre_eq] at admissible
  have check : (List.range' 1 84).all (fun j => !(cover j).contains signHost) = true := by
    decide +kernel
  have out := List.all_eq_true.mp check k (List.mem_range'_1.mpr ⟨lo, by omega⟩)
  simp [admissible] at out

theorem opk_avoids_sign (d : Bool) (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 84) :
    signHost ∉ wires (opk d k) :=
  fun used => packet_avoids_sign d k lo hi (ot_opk_sub d k used)

theorem spk_sub (d : Bool) (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 84) :
    wires (spk d k) ⊆ insert signHost (wires (opk d k)) := by
  rw [spk, renameProgram_support]
  intro q hq
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
  rcases Finset.mem_insert.mp (rpk_sub d k hw) with h | h
  · subst w
    rw [Equiv.swap_apply_left]
    exact Finset.mem_insert_self _ _
  · have ht : w ≠ base 720 := fun he => opk_avoid720 d k lo hi (he ▸ h)
    have hs : w ≠ signHost := fun he => opk_avoids_sign d k lo hi (he ▸ h)
    rw [Equiv.swap_apply_of_ne_of_ne ht hs]
    exact Finset.mem_insert_of_mem h

theorem spk_physical (d : Bool) (k : Nat) (lo : 10 ≤ k) (hi : k ≤ 84) :
    GatePhysical (spk d k) := by
  rw [spk, rpk_hosted d k lo hi]
  exact gatePhysical_rename _ (Equiv.swap _ _).injective _
    (gatePhysical_rename _ (rawSwap.injective.comp
      (StairArchiveInactive.host.injective.comp (OB5.sig_injective 511 (by decide)))) _
      (RouteA.Rolling1588.rawPacket_physical d k (by omega)))

section
attribute [local irreducible] gpk

theorem epk_sub (d : Bool) (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 84) :
    wires (epk d k) ⊆ insert signHost (wires (opk d k)) := by
  rw [epk, renameProgram_support]
  intro q hq
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
  rcases Finset.mem_insert.mp (gpk_sub d k lo hi hw) with h | h
  · subst w
    rw [Equiv.swap_apply_left]
    exact Finset.mem_insert_self _ _
  · have ht : w ≠ base 720 := fun he => opk_avoid720 d k lo hi (he ▸ h)
    have hs : w ≠ signHost := fun he => opk_avoids_sign d k lo hi (he ▸ h)
    rw [Equiv.swap_apply_of_ne_of_ne ht hs]
    exact Finset.mem_insert_of_mem h

theorem epk_physical (d : Bool) (k : Nat) (lo : 1 ≤ k) (hi : k ≤ 84) :
    GatePhysical (epk d k) := by
  rw [epk, gpk_hosted d k]
  exact gatePhysical_rename _ (Equiv.swap _ _).injective _
    (gatePhysical_rename _ (rawSwap.injective.comp
      (StairArchiveInactive.host.injective.comp (OB5.sig_injective 511 (by decide)))) _
      (RouteA.Rolling1588.rawPacket_physical d k (by omega)))

theorem egroup_sub (d : Bool) (j n : Nat) (lo : 1 ≤ j) (hi : j + n ≤ 85) :
    wires (egroup d j n) ⊆ insert signHost (wires (ogroup d j n)) := by
  unfold egroup ogroup
  induction n generalizing j with
  | zero =>
    intro q hq
    simp [PacketSequence.program, wires] at hq
  | succ n ih =>
    have head := epk_sub d j lo (by omega)
    have tail := ih (j + 1) (by omega) (by omega)
    intro q hq
    cases d <;> simp only [PacketSequence.program, Bool.false_eq_true, if_false, if_true,
      wires_append, Finset.mem_union, Finset.mem_insert] at hq ⊢
    · rcases hq with h | h
      · have := Finset.mem_insert.mp (tail h); tauto
      · have := Finset.mem_insert.mp (head h); tauto
    · rcases hq with h | h
      · have := Finset.mem_insert.mp (head h); tauto
      · have := Finset.mem_insert.mp (tail h); tauto

theorem egroup_physical (d : Bool) (j n : Nat) (lo : 1 ≤ j) (hi : j + n ≤ 85) :
    GatePhysical (egroup d j n) := by
  unfold egroup
  induction n generalizing j with
  | zero => simp [PacketSequence.program, GatePhysical]
  | succ n ih =>
    have head := epk_physical d j lo (by omega)
    have tail := ih (j + 1) (by omega) (by omega)
    cases d <;> simp only [PacketSequence.program, Bool.false_eq_true, if_false, if_true,
      gatePhysical_append]
    · exact ⟨tail, head⟩
    · exact ⟨head, tail⟩

end

theorem hook_avoids_sign (j : Nat) (hj : j ∈ WindowBankCheck.banks) (op : Stage) :
    signHost ∉ wires (fieldHook j op) := by
  intro used
  rw [fieldHook, renameProgram_support] at used
  obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp used
  have inRange : j ∈ List.range' 1 83 := by
    simp only [WindowBankCheck.banks, List.mem_cons, List.not_mem_nil, or_false] at hj
    exact List.mem_range'_1.mpr (by omega)
  have len : (fieldSites j).length = 121 := by
    have h := (ArchiveFieldScratch.layout_frame j inRange).2
    rwa [← field_layout, List.length_map] at h
  have lt : i < (fieldSites j).length := len ▸ Finset.mem_range.mp (StairArchiveRelease.sub op hi)
  have hmem : fieldPort j i ∈ fieldSites j := by
    simp only [fieldPort, List.getElem?_eq_getElem lt, Option.getD_some, List.getElem_mem]
  have check : WindowBankCheck.banks.all
      (fun b => !(fieldSites b).contains signHost) = true := by decide +kernel
  have out := List.all_eq_true.mp check j hj
  rw [eq] at hmem
  simp [hmem] at out

private theorem xorIntoSign_sub (xs : List Wire) :
    wires (xorIntoSign xs) ⊆ insert signHost xs.toFinset := by
  induction xs with
  | nil => simp [xorIntoSign, wires]
  | cons x xs ih =>
    intro q hq
    rw [xorIntoSign, List.map_cons, wires] at hq
    rcases Finset.mem_union.mp hq with h | h
    · simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at h
      simp only [List.toFinset_cons, Finset.mem_insert]
      exact h.elim (fun he => Or.inr (Or.inl he)) Or.inl
    · exact (Finset.mem_insert.mp (ih h)).elim
        (fun he => Finset.mem_insert.mpr (Or.inl he))
        (fun hu => Finset.mem_insert_of_mem
          (List.mem_toFinset.mpr (List.mem_cons_of_mem x (List.mem_toFinset.mp hu))))

theorem prefixLoanPort_mem (i : Nat) (hi : i < 12) : prefixLoanPort i ∈ tagSites := by
  have h : ∀ k : Fin 12, prefixLoanPort k ∈ tagSites := by decide +kernel
  exact h ⟨i, hi⟩

theorem signBracket_sub :
    wires signBracket ⊆ insert signHost (tagSites.toFinset ∪ signPayload.toFinset) := by
  have localSupport : wires prefixSignCircuit ⊆ Finset.range 13 := by decide +kernel
  have small : wires prefixParity ⊆ insert signHost tagSites.toFinset := by
    intro q hq
    rw [prefixParity, renameProgram_support] at hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
    have bound : i < 13 := Finset.mem_range.mp (localSupport hi)
    by_cases eq : i = 12
    · simp [eq]
    · simp only [if_neg eq]
      exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr (prefixLoanPort_mem i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ bound) eq)))
  intro q hq
  rw [signBracket, wires_append, Finset.mem_union] at hq
  rcases hq with h | h
  · rcases Finset.mem_insert.mp (small h) with hs | ht
    · exact Finset.mem_insert.mpr (Or.inl hs)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ht)
  · rcases Finset.mem_insert.mp (xorIntoSign_sub _ h) with hs | hp
    · exact Finset.mem_insert.mpr (Or.inl hs)
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hp)

def signPayloadBand (q : Wire) : Prop :=
  (21 ≤ q ∧ q < 441) ∨ (1049 ≤ q ∧ q < 1301) ∨ (1645 ≤ q ∧ q < 1813)

private theorem sign_rebinder_fix : ∀ (rs hs : List Wire) (x : Wire), x ∉ rs → x ∉ hs →
    StairArchiveInactive.rebinder rs hs x = x
  | r :: rs, h :: hs, x, hr, hh => by
    simp only [List.mem_cons, not_or] at hr hh
    simp only [StairArchiveInactive.rebinder, Equiv.trans_apply]
    rw [sign_rebinder_fix rs hs x hr.2 hh.2]
    exact Equiv.swap_apply_of_ne_of_ne hr.1 hh.1
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl

private theorem signPayload_raw_band (k : Nat) (hk : k ∈ List.range' 1 84) (i : Fin 8) :
    signPayloadBand (OB5.sig 511 (History5.historyMap base (5 * k) (NewHistory5.payloadPort i))) := by
  have hk' := List.mem_range'_1.mp hk
  have hi := (NewHistory5.payloadPort i).isLt
  unfold OB5.sig History5.historyMap History5.historyId signPayloadBand
  simp only [MappedCompressed.base, Wire]
  split_ifs <;> omega

theorem signPayload_host_fix (k : Nat) (hk : k ∈ List.range' 1 84) (i : Fin 8) :
    let x := OB5.sig 511 (History5.historyMap base (5 * k) (NewHistory5.payloadPort i))
    StairArchiveInactive.host x = x := by
  let x := OB5.sig 511 (History5.historyMap base (5 * k) (NewHistory5.payloadPort i))
  have bound : signPayloadBand x := signPayload_raw_band k hk i
  have roles : x ∉ StairSchedule.exclusiveRoles := by
    intro h
    simp only [StairWireCheck.exclusiveRoles_eq_nat, StairWireCheck.exclusiveNat,
      List.mem_append, List.mem_range'_1] at h
    unfold signPayloadBand at bound
    dsimp only [Wire] at *
    omega
  have hosts : x ∉ StairPhysicalLayout.hosts 87 := by
    intro h
    have hostBounds : StairWireCheck.hosts87Nat.all (fun w => decide (1561 ≤ w ∧ w ≤ 1633)) = true := by
      decide +kernel
    rw [StairWireCheck.hosts87_eq_nat] at h
    have hh := of_decide_eq_true (List.all_eq_true.mp hostBounds x h)
    unfold signPayloadBand at bound
    dsimp only [Wire] at *
    omega
  exact sign_rebinder_fix _ _ x roles hosts

theorem signPayload_band (q : Wire) (hq : q ∈ signPayload) : signPayloadBand q := by
  change q ∈ (List.range' 1 84).flatMap pkSitesOf at hq
  obtain ⟨k, hk, hq⟩ := List.mem_flatMap.mp hq
  simp only [pkSitesOf, List.mem_map] at hq
  obtain ⟨i, _, rfl⟩ := hq
  have fixed := signPayload_host_fix k hk i
  dsimp only at fixed
  rw [fixed]
  exact signPayload_raw_band k hk i

theorem signPayload_hosted_shape :
    signPayload = (List.range' 8 672).map (fun i =>
      StairArchiveInactive.host (OB5.sig 511 (NewHistory5.payloadWire base i))) := by
  let blocks := (List.range' 1 84).flatMap (fun k => (List.finRange 8).map (fun i => 8*k+i.val))
  have indices : blocks = List.range' 8 672 := by decide +kernel
  rw [← indices]
  dsimp only [blocks]
  rw [List.map_flatMap]
  simp only [signPayload, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro k _
  simp only [pkSitesOf, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [NewHistory5.payloadWire_packet base k i.val i.isLt]

theorem signPayload_unhosted_shape :
    signPayload = (List.range' 8 672).map (fun i => OB5.sig 511 (NewHistory5.payloadWire base i)) := by
  rw [signPayload_hosted_shape]
  apply List.map_congr_left
  intro n hn
  have span := List.mem_range'_1.mp hn
  have packet : n / 8 ∈ List.range' 1 84 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  exact signPayload_host_fix (n / 8) packet ⟨n % 8, Nat.mod_lt _ (by decide)⟩

theorem signPayload_range :
    signPayload.all (fun q => decide (16 ≤ q ∧ q < 2330)) = true := by
  apply List.all_eq_true.mpr
  intro q hq
  have h := signPayload_band q hq
  unfold signPayloadBand at h
  apply decide_eq_true_eq.mpr
  dsimp only [Wire] at *
  omega

theorem sten_sub (j : Nat) (lo : 1 ≤ j) (hi : j ≤ 83) (rev : Bool) :
    wires (sten j rev) ⊆ insert signHost (wires (oten j rev)) := by
  have hfirst : wires (sfirst j rev) ⊆ insert signHost (wires (ofirst j rev)) := by
    unfold sfirst ofirst
    exact spk_sub _ _ (by split <;> omega) (by split <;> omega)
  have hsecond : wires (ssecond j rev) ⊆ insert signHost (wires (osecond j rev)) := by
    unfold ssecond osecond
    exact spk_sub _ _ (by split <;> omega) (by split <;> omega)
  intro q hq
  simp only [sten, oten, wires_append, Finset.mem_union, Finset.mem_insert] at hq ⊢
  rcases hq with a | b | c | d | e
  · tauto
  · have := Finset.mem_insert.mp (hfirst b); tauto
  · tauto
  · have := Finset.mem_insert.mp (hsecond d); tauto
  · tauto

private theorem ordered_wires (d : Bool) (A B : Program) :
    wires (ordered d A B) = wires A ∪ wires B := by
  cases d <;> simp [ordered, Finset.union_comm]

private def signBodyRows : List (Nat × Nat) :=
  WindowBankCheck.banks.zip WindowBankCheck.banks.tail

private abbrev signBodyRowOK (r : Nat × Nat) : Prop :=
  r.1 ∈ WindowBankCheck.banks ∧ 10 ≤ r.1 ∧ r.1 ≤ 83 ∧
    1 ≤ r.1 + 2 ∧ r.1 + 2 + (r.2 - (r.1 + 2)) ≤ 85

private theorem signBodyRows_ok : ∀ r ∈ signBodyRows, signBodyRowOK r := by decide +kernel

private def signBodyFold (d : Bool) (pair : Nat → Program) : List (Nat × Nat) → Program
  | [] => pair 83
  | r :: rs => ordered d (pair r.1)
      (ordered d (rgroup d (r.1 + 2) (r.2 - (r.1 + 2))) (signBodyFold d pair rs))

section
attribute [local irreducible] ordered sten oten rgroup

theorem signBody_rel (d : Bool) (R : Program → Program → Prop)
    (join : ∀ {A A' B B'}, R A A' → R B B' → R (ordered d A B) (ordered d A' B'))
    (pair : ∀ j ∈ WindowBankCheck.banks, 10 ≤ j → j ≤ 83 → R (sten j (!d)) (oten j (!d)))
    (native : ∀ j n, 1 ≤ j → j + n ≤ 85 → R (rgroup d j n) (rgroup d j n)) :
    R (group84SignBody d) (group84Body d) := by
  have assemble : ∀ xs : List (Nat × Nat), (∀ r ∈ xs, signBodyRowOK r) →
      R (signBodyFold d (fun j => sten j (!d)) xs) (signBodyFold d (fun j => oten j (!d)) xs) := by
    intro xs
    induction xs with
    | nil =>
      intro _
      exact pair 83 (by decide) (by decide) (by decide)
    | cons r rs ih =>
      intro valid
      have h := valid r List.mem_cons_self
      have tail := ih (fun q hq => valid q (List.mem_cons_of_mem r hq))
      exact join (pair r.1 h.1 h.2.1 h.2.2.1)
        (join (native (r.1 + 2) (r.2 - (r.1 + 2)) h.2.2.2.1 h.2.2.2.2) tail)
  change R (signBodyFold d (fun j => sten j (!d)) signBodyRows)
    (signBodyFold d (fun j => oten j (!d)) signBodyRows)
  exact assemble signBodyRows signBodyRows_ok
end

theorem signBody_sub (d : Bool) :
    wires (group84SignBody d) ⊆ insert signHost (wires (group84Body d)) := by
  have step {A A' B B' : Program}
      (a : wires A' ⊆ insert signHost (wires A))
      (b : wires B' ⊆ insert signHost (wires B)) :
      wires (ordered d A' B') ⊆ insert signHost (wires (ordered d A B)) := by
    rw [ordered_wires, ordered_wires]
    intro q hq
    simp only [Finset.mem_union, Finset.mem_insert] at hq ⊢
    rcases hq with hl | hr
    · have := Finset.mem_insert.mp (a hl); tauto
    · have := Finset.mem_insert.mp (b hr); tauto
  exact signBody_rel d (fun A B => wires A ⊆ insert signHost (wires B))
    (fun a b => step a b) (fun j _ lo hi => sten_sub j (by omega) hi (!d))
    (fun _ _ _ _ => Finset.subset_insert _ _)

theorem tagSwap_signHost : tagSwap signHost = signHost := by decide +kernel

private theorem rename_sign_sub (f : Wire → Wire) (hf : f signHost = signHost)
    (P Q : Program) (h : wires P ⊆ insert signHost (wires Q)) :
    wires (renameProgram f P) ⊆ insert signHost (wires (renameProgram f Q)) := by
  intro q hq
  rw [renameProgram_support] at hq
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
  rcases Finset.mem_insert.mp (h hi) with pin | old
  · subst i
    rw [hf]
    exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    rw [renameProgram_support]
    exact Finset.mem_image_of_mem _ old

private theorem signErase_support : wires signErase = wires signBracket := by
  have same : wires (prefixSignMode true) = wires prefixSignCircuit := by decide +kernel
  rw [signErase, signBracket, wires_append, wires_append, placedPrefix, prefixParity,
    renameProgram_support, renameProgram_support, same, Finset.union_comm]

private theorem signBracketed_sub (d : Bool)
    (enter bracket early first pack old body unpack : Program) (tag payload : Finset Wire)
    (hEnter : wires enter = wires bracket)
    (hBracket : wires bracket ⊆ insert signHost (tag ∪ payload))
    (hEarly : wires first ⊆ insert signHost (wires early))
    (hBody : wires body ⊆ insert signHost (wires old)) :
    wires (enter ++ ordered d first (pack ++ body ++ unpack) ++ bracket) ⊆
      insert signHost ((wires (ordered d early (pack ++ old ++ unpack)) ∪ tag) ∪ payload) := by
  intro q used
  simp only [wires_append, ordered_wires, Finset.mem_union, Finset.mem_insert] at used ⊢
  rw [hEnter] at used
  rcases used with (left | (bare | ((packed | newBody) | unpacked))) | right
  · have hit := Finset.mem_insert.mp (hBracket left)
    simp only [Finset.mem_union] at hit
    tauto
  · have hit := Finset.mem_insert.mp (hEarly bare)
    tauto
  · tauto
  · have hit := Finset.mem_insert.mp (hBody newBody)
    tauto
  · tauto
  · have hit := Finset.mem_insert.mp (hBracket right)
    simp only [Finset.mem_union] at hit
    tauto

theorem group84Sign_sub (d : Bool) :
    wires (group84Sign d) ⊆ insert signHost
      ((wires (group84 d) ∪ tagSites.toFinset) ∪ signPayload.toFinset) :=
  signBracketed_sub d signErase signBracket (ogroup d 1 9) (egroup d 1 9) packTag
    (renameProgram tagSwap (group84Body d)) (renameProgram tagSwap (group84SignBody d)) unpackTag
    tagSites.toFinset signPayload.toFinset signErase_support signBracket_sub
    (egroup_sub d 1 9 (by decide) (by decide))
    (rename_sign_sub tagSwap tagSwap_signHost _ _ (signBody_sub d))

end ECDSAAdd.Entrant.StairPacket.WindowFieldCosts

namespace ECDSAAdd.Entrant.StairPacket.WindowPhysical

open Arithmetic MappedCompressed RecordedQuantum StairPhysicalV3 StairRestSupport
open StairArchiveRelease StairArchiveNativeCut StairArchiveTen WindowFieldCosts
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
attribute [local irreducible] wires group84SignBody group84Body rgroup

private def signPhysicalBool : Instr → Bool
  | .X _ => true
  | .CX c t => decide (c ≠ t)
  | .CCX a b t => decide (a ≠ t ∧ b ≠ t)
  | .measureX _ _ _ => true

theorem signBracket_physical : GatePhysical signBracket := by
  have check : prefixParity.all signPhysicalBool = true := by decide +kernel
  intro i hi
  rw [signBracket, List.mem_append] at hi
  rcases hi with hi | hi
  · have h := List.all_eq_true.mp check i hi
    cases i <;> simp_all [signPhysicalBool, PhysicalInstr, ProperGate]
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hi
    have band := signPayload_band q hq
    have ne : q ≠ signHost := by
      intro same
      rw [same] at band
      exact absurd band (by unfold signPayloadBand; decide +kernel)
    simpa [PhysicalInstr, ProperGate] using ne

private theorem signErase_physical : GatePhysical signErase := by
  have check : (placedPrefix true).all signPhysicalBool = true := by decide +kernel
  intro i hi
  rw [signErase, List.mem_append] at hi
  rcases hi with hp | hp
  · exact signBracket_physical i (List.mem_append_right _ hp)
  · have h := List.all_eq_true.mp check i hp
    cases i <;> simp_all [signPhysicalBool, PhysicalInstr, ProperGate]

private theorem sten_physical (d : Bool) (j : Nat) (lo : 10 ≤ j) (hi : j ≤ 83)
    (pick : j ∈ [10,13,16,19,22,25,28,31,35,39,43,47,51,55,59,63,67,71,74,77,80,83]) :
    GatePhysical (sten j (!d)) := by
  have firstOK : GatePhysical (sfirst j (!d)) := by
    unfold sfirst
    exact spk_physical _ _ (by split <;> omega) (by split <;> omega)
  have lastOK : GatePhysical (ssecond j (!d)) := by
    unfold ssecond
    exact spk_physical _ _ (by split <;> omega) (by split <;> omega)
  simp only [sten, gatePhysical_append]
  exact ⟨(hook j pick _).1, firstOK, (hook j pick _).1, lastOK, (hook j pick _).1⟩

private theorem signBody_physical (d : Bool) : GatePhysical (group84SignBody d) := by
  have ord {A B : Program} (a : GatePhysical A) (b : GatePhysical B) :
      GatePhysical (ordered d A B) := by cases d <;> simp [ordered, gatePhysical_append, a, b]
  exact signBody_rel d (fun A _ => GatePhysical A)
    (fun a b => ord a b) (fun j pick lo hi => sten_physical d j lo hi pick)
    (fun j n lo hi => (ot_rgroup_sound d j n lo hi).1)

theorem group84Sign_ok (d : Bool) : Sound (group84Sign d) := by
  refine ⟨?_, ?_⟩
  · have hbody := gatePhysical_rename _ tagSwap.injective _ (signBody_physical d)
    have hnl := egroup_physical d 1 9 (by decide) (by decide)
    have hp := packTag_sound.1
    have hu := unpackTag_sound.1
    cases d <;> simp only [group84Sign, ordered, Bool.false_eq_true, if_false, if_true,
      gatePhysical_append, hbody, hp, hu, hnl, signErase_physical, signBracket_physical, and_self]
  · intro q hq
    rcases Finset.mem_insert.mp (group84Sign_sub d hq) with eq | mem
    · subst q; decide +kernel
    · rcases Finset.mem_union.mp mem with left | payload
      · rcases Finset.mem_union.mp left with old | tag
        · exact (group84_ok d).2 q old
        · exact of_decide_eq_true (List.all_eq_true.mp tagSites_inDom q (List.mem_toFinset.mp tag))
      · exact Or.inl (of_decide_eq_true
          (List.all_eq_true.mp signPayload_range q (List.mem_toFinset.mp payload)))

end ECDSAAdd.Entrant.StairPacket.WindowPhysical

namespace ECDSAAdd.Entrant.StairPacket.WindowSites

open Arithmetic MappedCompressed StairConcreteAssembly StairSiteAvoidance
open WindowFieldCosts
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
attribute [local irreducible] wires group84Sign group84

private theorem signPayload_fit (q : Wire) (hq : q ∈ signPayload) :
    Stair44OuterSites.fit (StairPlaceFast.outerPlaceB q) = true := by
  have band := signPayload_band q hq
  change (21 ≤ q ∧ q < 441) ∨ (1049 ≤ q ∧ q < 1301) ∨ (1645 ≤ q ∧ q < 1813) at band
  dsimp only [Wire] at *
  have good : StairSiteEasy.good39B (StairPlaceFast.outerPlaceB q) = true := by
    rcases band with ⟨lo, hi⟩ | ⟨lo, hi⟩ | ⟨lo, hi⟩
    · exact StairSiteEasy.kbTP1 q (by omega) (by omega)
    · exact StairSiteEasy.kbTP5 q (by omega) hi
    · rcases Nat.lt_or_ge q 1672 with h | h
      · exact StairSiteEasy.kbTP7 q (by omega) h
      · rcases Nat.lt_or_ge q 1673 with h' | h'
        · have e : (q : Nat) = 1672 := Nat.le_antisymm (Nat.le_of_lt_succ h') h
          subst q
          decide +kernel
        · rcases Nat.lt_or_ge q 1812 with h'' | h''
          · exact StairSiteEasy.kbTP8 q h' h''
          · have e : (q : Nat) = 1812 := Nat.le_antisymm (Nat.le_of_lt_succ hi) h''
            subst q
            decide +kernel
  have active : StairPlaceFast.outerPlaceB q ∉ Stair44PointMap.retired := by
    intro h
    simp only [Stair44PointMap.retired, List.mem_cons, List.not_mem_nil, or_false] at h
    have placed : 4835 ≤ StairOuterPlacement.outerPlace q ∧ StairOuterPlacement.outerPlace q ≤ 4839 := by
      rw [StairPlaceFast.outerPlace_eqB]
      dsimp only [Wire] at h ⊢
      omega
    have e := outerPlace_in_4835_4839 q placed
    dsimp only [Wire] at *
    omega
  simp only [Stair44OuterSites.fit, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨good, active⟩

private theorem group84Sign_wire_ok (d : Bool) (q : Wire) (hq : q ∈ wires (group84Sign d)) :
    TP q ∈ StairHoleSupport.recordArena ∧ TP q ∉ StairHoleSupport.oldHoles ∧ TP q ∉ reserved := by
  have fit_ok {w : Wire} (h : Stair44OuterSites.fit (StairPlaceFast.outerPlaceB w) = true) :
      TP w ∈ StairHoleSupport.recordArena ∧ TP w ∉ StairHoleSupport.oldHoles ∧ TP w ∉ reserved := by
    rw [← StairPlaceFast.outerPlace_eqB] at h
    exact singleton_ok h
  rcases Finset.mem_insert.mp (group84Sign_sub d hq) with pin | h
  · subst q
    exact fit_ok (by decide +kernel)
  · rcases Finset.mem_union.mp h with h | payload
    · rcases Finset.mem_union.mp h with old | tag
      · have ok := group84_ok d
        exact ⟨(ok.1 q old).1, (ok.1 q old).2, ok.2 q old⟩
      · exact fit_ok (List.all_eq_true.mp tagSites_fit q (List.mem_toFinset.mp tag))
    · exact fit_ok (signPayload_fit q (List.mem_toFinset.mp payload))

theorem group84Sign_ok (d : Bool) : PieceOK reserved TP (group84Sign d) :=
  ⟨fun q hq => ⟨(group84Sign_wire_ok d q hq).1, (group84Sign_wire_ok d q hq).2.1⟩,
    fun q hq => (group84Sign_wire_ok d q hq).2.2⟩

end ECDSAAdd.Entrant.StairPacket.WindowSites


namespace ECDSAAdd.Entrant.StairPacket.WindowPhysical
open Arithmetic MappedCompressed Baselines StairPhysicalV3 StairRestSupport StairConcreteAssembly
variable {p : StairSchedule.StairPrimitives}
set_option maxRecDepth 14000
set_option maxHeartbeats 1200000
private theorem callerDomain_inDom {q : Wire} (h : q ∈ StairSemanticFinal.callerDomain) : InDom q := by
  rw [StairSemanticFinal.callerDomain, List.mem_toFinset, List.mem_map] at h
  obtain ⟨i, hi, rfl⟩ := h
  simp only [StairSemanticFinal.callerIndices, List.mem_append, List.mem_range'_1, List.mem_cons,
    List.not_mem_nil, or_false] at hi
  unfold InDom InDomN MappedCompressed.base
  rcases hi with h1 | h2 | h3 | h4 | h5
  · exact Or.inl ⟨by omega, by omega⟩
  · subst h2; exact Or.inr (by decide)
  · subst h3; exact Or.inr (by decide)
  · subst h4; exact Or.inr (by decide)
  · subst h5; exact Or.inr (by decide)

private theorem oddSound1542 (divide : Bool) (d f c : Nat) (hd : d ≤ 44) (hfc : f + c ≤ 102) :
    Sound (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 divide d f c) :=
  ⟨OddFullPass.P1LifeLoan.hostedGroup_physical OddFullPass.P1LifeLoan.hostPlan1542 divide d f c hfc,
   fun _ hq => callerDomain_inDom (OddFullPass.P1LifeLoan.hostedGroup_wires_sub_1542 divide d f c hd hfc hq)⟩

theorem sound_entryTailPrefix (_H : LoanHyp) (P : PrimitiveSlots p) (_hs : HostSlots hostPlan) :
    Sound (WindowCallerCosts.entryTailPrefix p) := by
  have g0 := group84Sign_ok true
  have g14 := oddSound1542 true 14 85 5 (by decide) (by decide)
  have g23 := oddSound1542 true 23 90 3 (by decide) (by decide)
  have g31 := oddSound1542 true 31 93 3 (by decide) (by decide)
  have g37 := oddSound1542 true 37 96 2 (by decide) (by decide)
  have g42 := oddSound1542 true 42 98 2 (by decide) (by decide)
  have s1 := sound_forwardSegment P 87 62 425 450 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega)
  have s2 := sound_forwardSegment P 62 47 450 465 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega)
  have s3 := sound_forwardSegment P 47 32 465 480 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega)
  have s4 := sound_forwardSegment P 32 22 480 490 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega)
  have s5 := sound_forwardSegment P 22 12 490 500 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by omega) (by omega)
  have sl := sound_forwardLast P
  unfold WindowCallerCosts.entryTailPrefix
  exact sound_append (sound_append (sound_append (sound_append (sound_append
    (sound_append (sound_append (sound_append (sound_append (sound_append
    (sound_append g0 s1) g14) s2) g23) s3) g31) s4) g37) s5) g42) sl

theorem sound_exitHeadSuffix (_H : LoanHyp) (P : PrimitiveSlots p) (_hs : HostSlots hostPlan) :
    Sound (WindowCallerCosts.exitHeadSuffix p) := by
  have g0 := group84Sign_ok false
  let Pc := StairPhysicalV3.primitiveSlots_v3 StairPhysicalV3.primitiveChecks
  have cut0 := PackCutOddExit.cutRow0_sound
    (oddSound1542 false 14 85 5 (by decide) (by decide))
    (sound_reverseSegment Pc 87 62 425 450 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega))
  have cut1 := PackCutOddExit.cutRow1_sound
    (oddSound1542 false 23 90 3 (by decide) (by decide))
    (sound_reverseSegment Pc 62 47 450 465 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega))
  have cut2 := PackCutOddExit.cutRow2_sound
    (oddSound1542 false 31 93 3 (by decide) (by decide))
    (sound_reverseSegment Pc 47 32 465 480 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega))
  have cut3 := PackCutOddExit.cutRow3_sound
    (oddSound1542 false 37 96 2 (by decide) (by decide))
    (sound_reverseSegment Pc 32 22 480 490 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega))
  have cut4 := PackCutOddExit.cutRow4_sound
    (oddSound1542 false 42 98 2 (by decide) (by decide))
    (sound_reverseSegment Pc 22 12 490 500 (by decide) (by decide) (by decide) (by decide) (by decide) (by omega) (by omega))
  have rl := sound_reverseLast P
  unfold WindowCallerCosts.exitHeadSuffix
  exact sound_append (sound_append (sound_append (sound_append (sound_append
    (sound_append rl cut4) cut3) cut2) cut1) cut0) g0

private theorem sound_firstPacketOdd (divide : Bool) :
    Sound (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf divide) := by
  refine ⟨JointOdd1588.placedFirstPacketOdd_physical WindowCallerCosts.oddFirstHalf divide
      (WindowCallerCosts.oddFirstHalf_physical divide), ?_⟩
  intro q hq
  have hsup := StairWireCheck.allSites_sound StairWireCheck.fpSup _
    (JointOdd1588.placedFirstPacketOdd_passSup WindowCallerCosts.oddFirstHalf divide
      (WindowCallerCosts.oddFirstHalf_support divide)) q hq
  rcases WindowCallerCosts.fpSup_bounds q hsup with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (by rw [h2]; decide)

attribute [local irreducible] ECDSAAdd.wires OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan
  OddFullPass.InverseTailCOdd.endPacket760OddLoan44 CompareDecoder.BoundaryLoan.endPacket760DivLoan
  StairEndpointLoan44.endPacket760Loan44 in
theorem sound_entryFieldHosted (H : LoanHyp) (P : PrimitiveSlots p) (B : BoundarySlots)
    (hs : HostSlots hostPlan) :
    Sound (WindowCallerCosts.entryFieldHosted p) := by
  have first := sound_rebindMany _ _ exclusiveRoles_indom (hs.firstPacket true)
    (sound_firstPacketOdd true)
  have pre : Sound (WindowCallerCosts.entryLowPrefix p) := by
    unfold WindowCallerCosts.entryLowPrefix
    exact sound_append (sound_append (sound_append first sound_clearProgram)
      (sound_borrow (sound_entryTailPrefix H P hs))) sound_unprefix
  have tail : Sound (OddFullPass.P1LifeLoan.entryTailSuffixOdd OddFullPass.P1LifeLoan.hostPlan1542) := by
    unfold OddFullPass.P1LifeLoan.entryTailSuffixOdd
    have hdiv : Sound (renameProgram (OB5.sig 511) OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan) := by
      refine ⟨gatePhysical_rename _ (OB5.sig_injective 511 (by decide)) _
        OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan_physical, ?_⟩
      intro q hq
      rw [renameProgram_support] at hq
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
      have hmem : OB5.sig 511 y ∈ wires (renameProgram (OB5.sig 511) CompareDecoder.BoundaryLoan.endPacket760DivLoan) := by
        rw [renameProgram_support]
        exact Finset.mem_image.mpr ⟨y, OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan_wires_sub hy, rfl⟩
      exact (sound_sig 511 (by omega) B.divEndpoint).good _ hmem
    have hcan : Sound OddFullPass.HalfConvertOdd.canon760OddLoan :=
      ⟨OddFullPass.HalfConvertOdd.canon760OddLoan_physical,
       fun q hq => (Finset.mem_union.mp (OddFullPass.HalfConvertOdd.canon760OddLoan_wires_sub hq)).elim
         (B.canon.good q) (sound_copyN.good q)⟩
    exact sound_append (sound_append (sound_append
      (oddSound1542 true 44 100 2 (by decide) (by decide)) hdiv) sound_copyN) hcan
  have suf : Sound (OddFullPass.P1LifeLoan.entryLowSuffixOdd OddFullPass.P1LifeLoan.hostPlan1542) := by
    unfold OddFullPass.P1LifeLoan.entryLowSuffixOdd
    exact sound_append (sound_append sound_clearProgram (sound_borrow tail)) sound_unprefix
  unfold WindowCallerCosts.entryFieldHosted
  exact sound_append (sound_append (sound_append (sound_append (sound_append
    (sound_fieldRename pre) sound_paritySetup) sound_hostedX)
    (sound_fieldRename suf)) sound_hostedX) sound_paritySetup

attribute [local irreducible] ECDSAAdd.wires OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan
  OddFullPass.InverseTailCOdd.endPacket760OddLoan44 CompareDecoder.BoundaryLoan.endPacket760DivLoan
  StairEndpointLoan44.endPacket760Loan44 in
theorem sound_exitFieldHosted (H : LoanHyp) (P : PrimitiveSlots p) (B : BoundarySlots)
    (hs : HostSlots hostPlan) :
    Sound (WindowCallerCosts.exitFieldHosted p) := by
  have head : Sound (OddFullPass.P1LifeLoan.exitHeadPrefixOdd OddFullPass.P1LifeLoan.hostPlan1542) := by
    unfold OddFullPass.P1LifeLoan.exitHeadPrefixOdd
    have hcen : Sound OddFullPass.HalfConvertOdd.center760OddLoan :=
      ⟨OddFullPass.HalfConvertOdd.center760OddLoan_physical,
       fun q hq => (Finset.mem_union.mp (OddFullPass.HalfConvertOdd.center760OddLoan_wires_sub hq)).elim
         (B.center.good q) (sound_copyN.good q)⟩
    have hmul : Sound (renameProgram (OB5.sig 511) OddFullPass.InverseTailCOdd.endPacket760OddLoan44) := by
      refine ⟨gatePhysical_rename _ (OB5.sig_injective 511 (by decide)) _
        OddFullPass.InverseTailCOdd.endPacket760OddLoan44_physical, ?_⟩
      intro q hq
      rw [renameProgram_support] at hq
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
      have hmem : OB5.sig 511 y ∈ wires (renameProgram (OB5.sig 511) (StairEndpointLoan44.endPacket760Loan44 false)) := by
        rw [renameProgram_support]
        exact Finset.mem_image.mpr ⟨y, OddFullPass.InverseTailCOdd.endPacket760OddLoan44_wires_sub hy, rfl⟩
      exact (sound_sig 511 (by omega) B.multEndpoint).good _ hmem
    exact sound_append (sound_append (sound_append hcen sound_copyN) hmul)
      (oddSound1542 false 44 100 2 (by decide) (by decide))
  have pre : Sound (OddFullPass.P1LifeLoan.exitLowPrefixOdd OddFullPass.P1LifeLoan.hostPlan1542) := by
    unfold OddFullPass.P1LifeLoan.exitLowPrefixOdd
    exact sound_append (sound_append sound_clearProgram (sound_borrow head)) sound_unprefix
  have last := sound_rebindMany _ _ exclusiveRoles_indom (hs.firstPacket false)
    (sound_firstPacketOdd false)
  have suf : Sound (WindowCallerCosts.exitLowSuffix p) := by
    unfold WindowCallerCosts.exitLowSuffix
    exact sound_append (sound_append (sound_append sound_clearProgram
      (sound_borrow (sound_exitHeadSuffix H P hs))) sound_unprefix) last
  unfold WindowCallerCosts.exitFieldHosted
  exact sound_append (sound_append (sound_append (sound_append (sound_append
    sound_paritySetup sound_hostedX) (sound_fieldRename pre)) sound_paritySetup)
    sound_hostedX) (sound_fieldRename suf)

end ECDSAAdd.Entrant.StairPacket.WindowPhysical

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowSites
open Arithmetic MappedCompressed StairSiteAvoidance StairSiteEasy StairConcreteAssembly
open StairRestSupport
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000
attribute [local irreducible] wires renameProgram Shadow20.MergeCut.forward Shadow20.MergeCut.reverse
  Rolling1588TickGap.forward Rolling1588.reverse Stair44WalkMap.rest Stair44WalkMap.first

abbrev GoodWindow (p : Program) :=
  ∀ q∈wires p, Stair44PhaseSites.valid (Stair44WalkMap.rest q)=true

theorem native {p : Program} (h : GoodWindow p) :
    PieceOK reserved (fun x => PP (Stair44WalkMap.rest x)) p := by
  apply weaken
  apply Stair44OuterSites.fits
  intro x hx
  change Stair44OuterSites.fit (StairOuterPlacement.phasePlace (Stair44WalkMap.rest x))=true
  rw [StairPlaceFast.phasePlace_eqB]
  exact h x hx

theorem walkFFalse (tail : Nat) (bound : 16+(410+tail)≤506)
    (new : GoodWindow (Shadow20.MergeCut.forward false)) :
    PieceOK reserved PP (WindowWalkCosts.forward false tail) := by
  have old := weaken (Stair44PhaseSites.forward false (410+tail) bound)
  have a := StairRestSupport.forward_append false 29 16 (381+tail)
  have b := StairRestSupport.forward_append false 381 45 tail
  change Rolling1588TickGap.forward false 16 (29+(381+tail)) =
    Rolling1588TickGap.forward false 16 29 ++ Rolling1588TickGap.forward false 45 (381+tail) at a
  rw [b] at a
  have num : 410+tail=29+(381+tail) := by omega
  simp only [Stair44WalkRun.forward,num,a,app,ren] at old
  simp only [WindowWalkCosts.forward,app,ren]
  exact ⟨old.1,⟨old.2.1,native new⟩,old.2.2.2⟩

theorem walkFTrue (new : GoodWindow (Shadow20.MergeCut.forward true)) :
    PieceOK reserved PP (WindowWalkCosts.forward true 0) := by
  have old := weaken (Stair44PhaseSites.forward true 409 (by decide))
  have a := StairRestSupport.forward_append true 29 16 380
  change Rolling1588TickGap.forward true 16 (29+380) =
    Rolling1588TickGap.forward true 16 29 ++ Rolling1588TickGap.forward true 45 380 at a
  have num : (409 : Nat) = 29 + 380 := rfl
  have e0 : Rolling1588TickGap.forward true 426 0 = [] := by unfold Rolling1588TickGap.forward; rfl
  simp only [Stair44WalkRun.forward,num,a,app,ren] at old
  simp only [WindowWalkCosts.forward,e0,List.append_nil,app,ren]
  exact ⟨old.1,old.2.1,native new⟩

theorem walkRFalse (tail : Nat) (bound : 16+(410+tail)≤506)
    (new : GoodWindow (Shadow20.MergeCut.reverse false)) :
    PieceOK reserved PP (WindowWalkCosts.backward false tail) := by
  have old := weaken (Stair44PhaseSites.backward false (410+tail) bound)
  have a := StairRestSupport.reverse_append false 29 16 (381+tail)
  have b := StairRestSupport.reverse_append false 381 45 tail
  change Rolling1588.reverse false 16 (29+(381+tail)) =
    Rolling1588.reverse false 45 (381+tail) ++ Rolling1588.reverse false 16 29 at a
  rw [b] at a
  have num : 410+tail=29+(381+tail) := by omega
  simp only [Stair44WalkRun.backward,num,a,app,ren] at old
  simp only [WindowWalkCosts.backward,app,ren]
  exact ⟨⟨⟨old.1.1.1,native new⟩,old.1.2⟩,old.2⟩

theorem walkRTrue (new : GoodWindow (Shadow20.MergeCut.reverse true)) :
    PieceOK reserved PP (WindowWalkCosts.backward true 0) := by
  have old := weaken (Stair44PhaseSites.backward true 409 (by decide))
  have a := StairRestSupport.reverse_append true 29 16 380
  rw [show (16 : Nat) + 29 = 45 from rfl] at a
  have num : (409 : Nat) = 29 + 380 := by omega
  rw [Stair44WalkRun.backward,num,a,app,ren,app,ren] at old
  rw [WindowWalkCosts.backward,app,ren,app,app,WindowWalkCosts.rev_zero,ren]
  exact ⟨⟨⟨pieceOK_nil _ _,native new⟩,old.1.2⟩,old.2⟩

end ECDSAAdd.Entrant.StairPacket.WindowSites

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowPhysical
open Arithmetic MappedCompressed Secp256k1 Baselines StairPhysicalV3 StairRestSupport
open Stair44Outer StairConcreteAssembly Stair44WalkMap
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000
attribute [local irreducible] wires GatePhysical
theorem parts {P Q : Program} (h : Sound (P ++ Q)) : Sound P ∧ Sound Q :=
  ⟨⟨gp_left h.physical,good_left h.good⟩,⟨gp_right h.physical,good_right h.good⟩⟩

private theorem firstDom (q : Wire) (h : InDom q) : InDom (first q) := by
  unfold first shared
  simp only [Equiv.trans_apply]
  exact indom_swap _ _ (by decide) (by decide) _
    (indom_swap _ _ (by decide) (by decide) _ (indom_swap _ _ (by decide) (by decide) _ h))

private theorem restDom (q : Wire) (h : InDom q) : InDom (rest q) := by
  unfold rest shared
  simp only [Equiv.trans_apply]
  exact indom_swap _ _ (by decide) (by decide) _
    (indom_swap _ _ (by decide) (by decide) _ (indom_swap _ _ (by decide) (by decide) _ h))


theorem dom {p : Program} (cover : PartialSites.Covered p) : Good p := by
  intro q hq
  have h := cover q hq
  simp only [PartialSites.domain,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  unfold InDom InDomN
  left
  constructor
  all_goals omega

theorem fwFalse (tail n : Nat) (hn : 15+(410+tail)=n)
    (ref_ : Sound (Rolling1588TickGap.forward false 1 n))
    (p : GatePhysical (Shadow20.MergeCut.forward false)) : Sound (WindowWalkCosts.forward false tail) := by
  subst n
  rw [forward_append false 15 1 (410+tail)] at ref_
  obtain ⟨early,late⟩ := parts ref_
  change Sound (Rolling1588TickGap.forward false 16 (410+tail)) at late
  rw [show 410+tail=29+(381+tail) by omega,forward_append false 29 16 (381+tail)] at late
  obtain ⟨pre,ms⟩ := parts late
  change Sound (Rolling1588TickGap.forward false 45 (381+tail)) at ms
  rw [forward_append false 381 45 tail] at ms
  have patch : Sound (Shadow20.MergeCut.forward false) := ⟨p,dom (PartialSites.forwardMixed_domain false)⟩
  have last : Sound (Rolling1588TickGap.forward false 426 tail) := (parts ms).2
  exact sound_append (sound_rename _ first.injective firstDom early)
    (sound_rename _ rest.injective restDom (sound_append (sound_append pre patch) last))

theorem fwTrue (ref_ : Sound (Rolling1588TickGap.forward true 1 424))
    (p : GatePhysical (Shadow20.MergeCut.forward true)) : Sound (WindowWalkCosts.forward true 0) := by
  rw [show (424 : Nat) = 15 + 409 from rfl, forward_append true 15 1 409] at ref_
  obtain ⟨early,late⟩ := parts ref_
  change Sound (Rolling1588TickGap.forward true 16 409) at late
  rw [show (409 : Nat) = 29 + 380 from rfl, forward_append true 29 16 380] at late
  obtain ⟨pre,_⟩ := parts late
  have patch : Sound (Shadow20.MergeCut.forward true) := ⟨p,dom (PartialSites.forwardMixed_domain true)⟩
  have e0 : Rolling1588TickGap.forward true 426 0 = [] := rfl
  unfold WindowWalkCosts.forward; rw [e0, List.append_nil]
  exact sound_append (sound_rename _ first.injective firstDom early)
    (sound_rename _ rest.injective restDom (sound_append pre patch))

theorem bwFalse (tail n : Nat) (hn : 15+(410+tail)=n)
    (ref_ : Sound (Rolling1588.reverse false 1 n))
    (p : GatePhysical (Shadow20.MergeCut.reverse false)) : Sound (WindowWalkCosts.backward false tail) := by
  subst n
  rw [reverse_append false 15 1 (410+tail)] at ref_
  obtain ⟨late,early⟩ := parts ref_
  change Sound (Rolling1588.reverse false 16 (410+tail)) at late
  rw [show 410+tail=29+(381+tail) by omega,reverse_append false 29 16 (381+tail)] at late
  obtain ⟨ms,pre⟩ := parts late
  change Sound (Rolling1588.reverse false 45 (381+tail)) at ms
  rw [reverse_append false 381 45 tail] at ms
  have patch : Sound (Shadow20.MergeCut.reverse false) := ⟨p,dom (PartialSites.reverseMixed_domain false)⟩
  have last : Sound (Rolling1588.reverse false 426 tail) := (parts ms).1
  exact sound_append (sound_rename _ rest.injective restDom (sound_append (sound_append last patch) pre))
    (sound_rename _ first.injective firstDom early)

theorem bwTrue (ref_ : Sound (Rolling1588.reverse true 1 424))
    (p : GatePhysical (Shadow20.MergeCut.reverse true)) : Sound (WindowWalkCosts.backward true 0) := by
  rw [show (424 : Nat) = 15 + 409 from rfl, reverse_append true 15 1 409] at ref_
  obtain ⟨late,early⟩ := parts ref_
  change Sound (Rolling1588.reverse true 16 409) at late
  rw [show (409 : Nat) = 29 + 380 from rfl, reverse_append true 29 16 380] at late
  obtain ⟨_,pre⟩ := parts late
  have patch : Sound (Shadow20.MergeCut.reverse true) := ⟨p,dom (PartialSites.reverseMixed_domain true)⟩
  have e0 : Rolling1588.reverse true 426 0 = [] := rfl
  unfold WindowWalkCosts.backward; rw [e0, List.nil_append]
  exact sound_append (sound_rename _ rest.injective restDom (sound_append patch pre))
    (sound_rename _ first.injective firstDom early)
theorem phase {P : Program} (h : Sound P) : GatePhysical (phasePlace P) :=
  rest_physical _ (sound_phaseHost h)

variable (ff : ∀d,GatePhysical (Shadow20.MergeCut.forward d)) (rr : ∀d,GatePhysical (Shadow20.MergeCut.reverse d))

include ff rr in
theorem dividePhysical : GatePhysical WindowCallerCosts.divide := by
  have eq : InverseFive23.lastPhase15 false = reverseEnd ++
      Rolling1588.reverse false 1 505 ++ FrontierEntry1591NativeH.inverse base := by
    simp only [InverseFive23.lastPhase15,InverseFive23.stackReverse15,InverseFive23.reverseTail15,
      reverseEnd,List.append_assoc]
  have h := sound_lastPhase15
  rw [eq] at h
  have ⟨a,native⟩ := parts h
  have ⟨tail,walk⟩ := parts a
  let P := primitiveSlots_v3 primitiveChecks
  have field := PackCutSub.sound_sub WindowCallerCosts.field_sublist
    (sound_entryFieldHosted StairOpenWiring.half760 P boundarySlots_current hostSlots_v3)
  simp only [WindowCallerCosts.divide,gatePhysical_append]
  have hpt : Sound WindowWalkCosts.firstPackTail := (parts (WindowWalkCosts.firstPack_split ▸ P.firstPack)).2
  exact ⟨⟨⟨⟨⟨phase (fwTrue sound_forward424 (ff _)),phase hpt⟩,rest_physical _ field⟩,
    phase tail⟩,phase (bwFalse 80 505 rfl walk (rr _))⟩,phase (sound_rename _ first.injective firstDom native)⟩

include ff rr in
theorem multiplyPhysical (k : Nat) : GatePhysical (WindowCallerCosts.multiply k) := by
  have eq : Rolling1588TickGap.tailPhase false = Rolling1588TickGap.forward false 1 504 ++ forwardEnd := by
    simp only [Rolling1588TickGap.tailPhase,Rolling1588TickGap.stackForward,Six505.stackForward6,
      forwardEnd,List.append_assoc]
  have h := sound_tailPhase
  rw [eq] at h
  have ⟨walk,tail⟩ := parts h
  let P := primitiveSlots_v3 primitiveChecks
  have field := sound_exitFieldHosted StairOpenWiring.half760 P boundarySlots_current hostSlots_v3
  simp only [WindowCallerCosts.multiply,gatePhysical_append]
  have huh : Sound WindowWalkCosts.firstUnpackHead := (parts (WindowWalkCosts.firstUnpack_split ▸ P.firstUnpack)).1
  exact ⟨⟨⟨⟨⟨phase (fwFalse 79 504 rfl walk (ff _)),phase tail⟩,rest_physical _ field⟩,phase huh⟩,
    phase (bwTrue sound_reverse424 (rr _))⟩,
    gatePhysical_rename _ Stair44PointMap.duringX.injective _ (phase (sound_x1N k))⟩

include ff rr in
theorem genericPhysical (cx cy : Fp) : GatePhysical (WindowCallerCosts.generic cx cy) := by
  have g := FlagTop2.genericN_physical cx cy
  simp only [FlagExit.genericN,FlagExit.secondStageN,gatePhysical_append] at g
  simp only [WindowCallerCosts.generic,gatePhysical_append]
  exact ⟨⟨⟨⟨⟨gatePhysical_rename _ Stair44PointMap.duringY.injective _
      (EntryFuseOdd.entryYAllOdd_physical layout layout_widths layout_nodup (-cy)),
    gatePhysical_rename _ Stair44PointMap.duringX.injective _ g.1.1.2⟩,dividePhysical ff rr⟩,
    Stair44Square.physical _⟩,multiplyPhysical ff rr _⟩,
    gatePhysical_rename _ Stair44PointMap.duringY.injective _
      (EntryFuseOdd.exitYAllOdd_physical layout layout_widths layout_nodup cy)⟩

include ff rr in
theorem physical (C : Point) : GatePhysical (WindowCallerCosts.program C) := by
  cases C with
  | zero => simp [WindowCallerCosts.program,GatePhysical]
  | @some cx cy hc =>
    let C : Point := .some hc
    have m := AboveFieldPointDevelop.middle_physical C cx cy
    simp only [AboveFieldPointDevelop.middle,gatePhysical_append] at m
    apply gatePhysical_rename _ (Wrapper5.U layout).injective
    simp only [WindowCallerCosts.finite,gatePhysical_append]
    refine ⟨⟨gatePhysical_rename _ Stair44PointMap.outer.injective _ ?_,?_⟩,
      gatePhysical_rename _ Stair44PointMap.outer.injective _ ?_⟩
    · simp only [gatePhysical_append]
      exact ⟨⟨FlagTop.stageNew_physical hc,m.1.1.1.1⟩,m.1.1.1.2⟩
    · exact gatePhysical_rename _ (Equiv.swap _ _).injective _
        (gatePhysical_rename _ FlagTop.rho_injective _ (genericPhysical ff rr cx cy))
    · simp only [gatePhysical_append]
      exact ⟨⟨m.1.2,m.2⟩,ControlPointEncodingDevelop.borrowOut_physical hc⟩
end ECDSAAdd.Entrant.StairPacket.WindowPhysical

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowSites
open Arithmetic MappedCompressed Secp256k1 Baselines StairSiteAvoidance StairSiteEasy
open StairConcreteAssembly Stair44Outer
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] wires renameProgram

/-- Replacing a child leaves the safety contract on the other children intact. -/
private def SafeChange (f : Wire → Wire) (old new : Program) :=
  PieceOK reserved f old → PieceOK reserved f new
theorem same (f : Wire → Wire) (p : Program) : SafeChange f p p := id
theorem fresh {f : Wire → Wire} {p q : Program} (h : PieceOK reserved f q) :
    SafeChange f p q := fun _ => h
private theorem appendChange {f : Wire → Wire} {a b x y : Program}
    (l : SafeChange f a x) (r : SafeChange f b y) : SafeChange f (a++b) (x++y) :=
  fun old => (l (app.mp old).1).append (r (app.mp old).2)
private theorem renameChange {f g : Wire → Wire} {a b : Program}
    (h : SafeChange (fun x => f (g x)) a b) : SafeChange f (renameProgram g a) (renameProgram g b) :=
  fun old => ren.mpr (h (ren.mp old))

private theorem callerIndices_lt_2428_chk :
    StairSemanticFinal.callerIndices.all (fun i => decide (base i < 2428)) = true := by
  decide +kernel

private theorem roles_736_740_chk :
    ([736, 737, 738, 739, 740] : List Wire).all (fun w => decide (w ∈ StairSchedule.exclusiveRoles)) = true := by
  decide

private theorem tpi_mem_tpList {x : Wire} (h : StairSiteEasy.TPI x) : x ∈ StairSiteEasy.tpList := by
  unfold StairSiteEasy.TPI at h
  simp only [StairSiteEasy.tpList, List.mem_append, List.mem_range'_1, List.mem_cons,
    List.not_mem_nil, or_false]
  dsimp only [Wire] at *
  omega

private theorem pieceOK_of_tpi_avoids_roles {P : Program}
    (htpi : ∀ x ∈ wires P, StairSiteEasy.TPI x)
    (hav : ∀ r ∈ StairSchedule.exclusiveRoles, r ∉ wires P) :
    PieceOK reserved TP P := by
  have h39 := StairSiteEasy.ok39_of_tpi htpi
  refine ⟨h39.1, fun x hx bad => ?_⟩
  have hgood := StairSiteEasy.tpList_good x (tpi_mem_tpList (htpi x hx))
  have hnot39 := hgood.2.2
  unfold StairSiteEasy.Hole39 at hnot39
  rw [reserved, StairPhysicalLayout.physicalHoles_eq_nat] at bad
  simp only [StairPhysicalLayout.newHolesNat, List.mem_append, List.mem_range'_1] at bad
  have hrange : 4835 ≤ StairOuterPlacement.outerPlace x ∧ StairOuterPlacement.outerPlace x ≤ 4839 := by
    change 4835 ≤ TP x ∧ TP x ≤ 4839
    dsimp only [Wire] at *
    omega
  have hxeq := outerPlace_in_4835_4839 x hrange
  have hxm : x ∈ ([736, 737, 738, 739, 740] : List Wire) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    dsimp only [Wire] at *
    omega
  have hrole : x ∈ StairSchedule.exclusiveRoles :=
    decide_eq_true_eq.mp (List.all_eq_true.mp roles_736_740_chk x hxm)
  exact hav x hrole hx

private theorem hostPlan1542_nonrole :
    ([14, 23, 31, 37, 42, 44] : List Nat).all (fun d =>
      let hs := OddFullPass.P1LifeLoan.hostPlan1542.group true d 0 0
      let rs := StairSchedule.exclusiveRoles.drop d
      hs.all (fun h => decide (h ∉ StairSchedule.exclusiveRoles) && StairSiteEasy.k5tpiB h) &&
      decide (rs.length = hs.length) &&
      decide rs.Nodup && decide hs.Nodup &&
      rs.all (fun r => decide (r ∉ hs))) = true := by
  decide +kernel

private theorem tpList_mem_tpi {x : Wire} (h : x ∈ StairSiteEasy.tpList) : StairSiteEasy.TPI x := by
  simp only [StairSiteEasy.tpList, List.mem_append, List.mem_range'_1, List.mem_cons,
    List.not_mem_nil, or_false] at h
  unfold StairSiteEasy.TPI
  dsimp only [Wire] at *
  omega

private theorem hostedGroup1542_ok (divide : Bool) (d f c : Nat)
    (hsched : (d, f, c) ∈ ([(14, 85, 5), (23, 90, 3), (31, 93, 3), (37, 96, 2), (42, 98, 2), (44, 100, 2)] : List (Nat × Nat × Nat))) :
    PieceOK reserved TP (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 divide d f c) := by
  have hdm : d ∈ ([14, 23, 31, 37, 42, 44] : List Nat) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsched ⊢
    rcases hsched with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  have hd : d ≤ 44 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm; omega
  have hf1 : 1 ≤ f := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsched
    rcases hsched with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  have hfc : f + c ≤ 102 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsched
    rcases hsched with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega
  have hchk := List.all_eq_true.mp hostPlan1542_nonrole d hdm
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem] at hchk
  obtain ⟨⟨⟨⟨hnr_h, hlen⟩, hnd_r⟩, hnd_h⟩, hdisj⟩ := hchk
  have hgrp : OddFullPass.P1LifeLoan.hostPlan1542.group divide d f c =
      OddFullPass.P1LifeLoan.hostPlan1542.group true d 0 0 := rfl
  have hfresh : ∀ q ∈ OddFullPass.P1LifeLoan.hostPlan1542.group divide d f c,
      q ∉ wires (StairSchedule.placedGroups StairConcrete.bestLoans divide d f c) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hsched
    rcases hsched with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact StairField13V3Fresh.hosts_fresh_group 62 (by decide) divide 14 85 5 (by decide) (by decide) (by decide)
    · exact StairField13V3Fresh.hosts_fresh_group 47 (by decide) divide 23 90 3 (by decide) (by decide) (by decide)
    · exact StairField13V3Fresh.hosts_fresh_group 32 (by decide) divide 31 93 3 (by decide) (by decide) (by decide)
    · exact StairField13V3Fresh.hosts_fresh_group 22 (by decide) divide 37 96 2 (by decide) (by decide) (by decide)
    · exact StairField13V3Fresh.hosts_fresh_group 12 (by decide) divide 42 98 2 (by decide) (by decide) (by decide)
    · intro q hq; simp [OddFullPass.P1LifeLoan.hostPlan1542] at hq
  have hmem_props : ∀ x ∈ wires (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 divide d f c),
      StairSiteEasy.TPI x ∧ x ∉ StairSchedule.exclusiveRoles := by
    intro x hx
    have hstd := OddFullPass.P1LifeLoan.hostedGroup_wires_sub OddFullPass.P1LifeLoan.hostPlan1542 divide d f c hd hx
    unfold StairHostsSchedule.hostedGroup at hstd
    rw [hgrp] at hstd hfresh
    rcases StairSiteEasy.rebind_mem _ _ _ hfresh (fun y hy => hdisj y hy) hnd_r hnd_h hlen.le x hstd with hh | ⟨hP, hnr⟩
    · exact ⟨StairSiteEasy.k5_tpiB _ (hnr_h x hh).2, (hnr_h x hh).1⟩
    · change x ∈ wires (renameProgram (OB5.sig 511) (StairGroups.groups divide d f c)) at hP
      rw [renameProgram_support] at hP
      obtain ⟨w, hw, hwq⟩ := Finset.mem_image.mp hP
      obtain ⟨j, hj1, hj2, hjw⟩ := StairSiteEasy.seq_mem divide (StairGroups.packet divide d) c f w hw
      unfold StairGroups.packet at hjw
      rw [renameProgram_support] at hjw
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hjw
      have hjr : j ∈ List.range' 1 101 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
      obtain ⟨nt, hr⟩ := StairSiteEasy.basePacket_tgt divide d j hjr hd z hz
      have hnr_all : x ∉ StairSchedule.exclusiveRoles := by
        intro hrole
        rw [← List.take_append_drop d StairSchedule.exclusiveRoles, List.mem_append] at hrole
        exact hrole.elim (fun ht => nt (by change OB5.sig 511 (shifted (Placement5.pi j) z) ∈ _; rw [hwq]; exact ht)) hnr
      rcases hr with hr_role | hr_tpi
      · exact absurd (by rw [← hwq]; exact hr_role) hnr_all
      · exact ⟨by rw [← hwq]; exact hr_tpi, hnr_all⟩
  exact pieceOK_of_tpi_avoids_roles (fun x hx => (hmem_props x hx).1) (fun r hr hmem => (hmem_props r hmem).2 hr)

private theorem callerDomain_lt_2428 {q : Wire} (h : q ∈ StairSemanticFinal.callerDomain) : q < 2428 := by
  rw [StairSemanticFinal.callerDomain, List.mem_toFinset, List.mem_map] at h
  obtain ⟨i, hi, rfl⟩ := h
  exact decide_eq_true_eq.mp (List.all_eq_true.mp callerIndices_lt_2428_chk i hi)

private theorem pieceOK_sub {holes : List Wire} {f : Wire → Wire} {P Q : Program}
    (h : ∀ q ∈ wires P, q ∈ wires Q) (hq : PieceOK holes f Q) : PieceOK holes f P :=
  ⟨fun x hx => hq.1 x (h x hx), fun x hx => hq.2 x (h x hx)⟩

private theorem entryTailSuffixOdd_ok :
    PieceOK reserved TP (OddFullPass.P1LifeLoan.entryTailSuffixOdd OddFullPass.P1LifeLoan.hostPlan1542) := by
  have hsub : ∀ x ∈ reserved, x ∈ StairPhysicalInventory.physicalHoles := fun _ h => h
  have hcopy_ok : PieceOK reserved TP HalfFieldOB5.copyN :=
    StairSiteAvoidance.ok_of_all hsub StairSiteAvoidance.copyN_all
  have hcopy_43 : PieceOK Stair44FieldSites.holes TP HalfFieldOB5.copyN :=
    ⟨hcopy_ok.1, fun x hx bad => hcopy_ok.2 x hx (Stair44FieldSites.hsub _ bad)⟩
  have hdom_all := OddFullPass.P1LifeLoan.entryTailSuffixOdd_caller
  unfold OddFullPass.P1LifeLoan.entryTailSuffixOdd at hdom_all ⊢
  refine (((hostedGroup1542_ok true 44 100 2 (by decide)).append ?_).append hcopy_ok).append ?_
  · apply upgrade44_of_avoids_720
      (pieceOK_sub (fun q hq => by
        rw [StairConcrete.bestLoans_divEndpoint, renameProgram_support]
        rw [renameProgram_support] at hq
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
        exact Finset.mem_image.mpr ⟨y, OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan_wires_sub hy, rfl⟩)
        Stair44FieldSites.endpointD)
      (fun q hq => callerDomain_lt_2428 (hdom_all (by simp [wires_append, hq])))
    intro hmem
    rw [renameProgram_support] at hmem
    obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hmem
    have h720 : base 720 ∈ StairSchedule.exclusiveRoles := by decide +kernel
    have hyEq : y = base 720 := (StairField13V3Clean.sig_pre h720 y).mp hyeq
    subst hyEq
    have hsub_div := OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan_wires_sub hy
    unfold CompareDecoder.BoundaryLoan.endPacket760DivLoan at hsub_div
    rw [renameProgram_support] at hsub_div
    obtain ⟨a, ha, haeq⟩ := Finset.mem_image.mp hsub_div
    have ha720 : a = base 720 := by
      have hfix : Equiv.swap (base 760) (base 717) (base 720) = base 720 := by decide
      exact (Equiv.swap (base 760) (base 717)).injective (haeq.trans hfix.symm)
    subst ha720
    rw [renameProgram_support] at ha
    obtain ⟨b, hb, hbeq⟩ := Finset.mem_image.mp ha
    have hb720 : b = base 720 := by
      have hfix : shifted Placement5.pi0 (base 720) = base 720 := by decide +kernel
      exact (shifted Placement5.pi0).injective (hbeq.trans hfix.symm)
    subst hb720
    rcases Finset.mem_union.mp (ControlLoan1589.loanWindow_support _ _ _ _ hb) with h | h
    · rw [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h <;> exact absurd h (by decide)
    · obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp h
      have hz720 : z = base 720 := by
        have hfix : Equiv.swap (base 719) (base 510) (base 720) = base 720 := by decide
        exact (Equiv.swap (base 719) (base 510)).injective (hzeq.trans hfix.symm)
      subst hz720
      rw [wires_append, Finset.mem_union] at hz
      rcases hz with hz | hz
      · exact StairSiteEasy.k5_loan_avoids (base 720) (by decide +kernel) hz
      · have hc := (InverseEndpointWires.pad_facts 507 (base 512)).2.2.2.1 hz
        rw [Finset.mem_singleton] at hc
        exact absurd hc (by decide)
  · exact upgrade44_of_avoids_720
      (pieceOK_sub (fun q hq => by
        rw [wires_append]
        exact OddFullPass.HalfConvertOdd.canon760OddLoan_wires_sub hq)
        (Stair44FieldSites.canon.append hcopy_43))
      (fun q hq => callerDomain_lt_2428 (hdom_all (by simp [wires_append, hq])))
      OddFullPass.HalfConvertOdd.canon760OddLoan_avoids_720

private theorem exitHeadPrefixOdd_ok :
    PieceOK reserved TP (OddFullPass.P1LifeLoan.exitHeadPrefixOdd OddFullPass.P1LifeLoan.hostPlan1542) := by
  have hsub : ∀ x ∈ reserved, x ∈ StairPhysicalInventory.physicalHoles := fun _ h => h
  have hcopy_ok : PieceOK reserved TP HalfFieldOB5.copyN :=
    StairSiteAvoidance.ok_of_all hsub StairSiteAvoidance.copyN_all
  have hcopy_43 : PieceOK Stair44FieldSites.holes TP HalfFieldOB5.copyN :=
    ⟨hcopy_ok.1, fun x hx bad => hcopy_ok.2 x hx (Stair44FieldSites.hsub _ bad)⟩
  have hdom_all := OddFullPass.P1LifeLoan.exitHeadPrefixOdd_caller
  unfold OddFullPass.P1LifeLoan.exitHeadPrefixOdd at hdom_all ⊢
  refine ((PieceOK.append ?_ hcopy_ok).append ?_).append
      (hostedGroup1542_ok false 44 100 2 (by decide))
  · exact upgrade44_of_avoids_720
      (pieceOK_sub (fun q hq => by
        rw [wires_append]
        exact OddFullPass.HalfConvertOdd.center760OddLoan_wires_sub hq)
        (Stair44FieldSites.center.append hcopy_43))
      (fun q hq => callerDomain_lt_2428 (hdom_all (by simp [wires_append, hq])))
      OddFullPass.HalfConvertOdd.center760OddLoan_avoids_720
  · apply upgrade44_of_avoids_720
      (pieceOK_sub (fun q hq => by
        rw [StairHostsSchedule.hostedEndpoint, StairSchedule.placedEndPacket,
          show StairConcrete.bestLoans.endPacket false 68 = StairEndpointLoan44.endPacket760Loan44 false from by
            simp only [StairConcrete.bestLoans, StairConcrete.endPacket, Bool.false_eq_true, if_false, if_true],
          renameProgram_support]
        rw [renameProgram_support] at hq
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
        exact Finset.mem_image.mpr ⟨y, OddFullPass.InverseTailCOdd.endPacket760OddLoan44_wires_sub hy, rfl⟩)
        Stair44FieldSites.endpointM)
      (fun q hq => callerDomain_lt_2428 (hdom_all (by simp [wires_append, hq])))
    intro hmem
    rw [renameProgram_support] at hmem
    obtain ⟨y, hy, hyeq⟩ := Finset.mem_image.mp hmem
    have h720 : base 720 ∈ StairSchedule.exclusiveRoles := by decide +kernel
    have hyEq : y = base 720 := (StairField13V3Clean.sig_pre h720 y).mp hyeq
    subst hyEq
    exact StairEndpointLoan44.endPacket760Loan44_avoids (base 720) (by decide +kernel)
      (OddFullPass.InverseTailCOdd.endPacket760OddLoan44_wires_sub hy)

private theorem entryField : PieceOK reserved KP
    (WindowCallerCosts.entryFieldHosted checkpointPrimitives) := by
  have hsub : ∀ x ∈ reserved, x ∈ StairPhysicalInventory.physicalHoles := fun _ h => h
  have ps := StairSiteAvoidance.ok_of_all hsub StairSiteAvoidance.paritySetup_all
  have hx := StairSiteAvoidance.ok_of_all hsub StairSiteAvoidance.hostedX_all
  have pk := StairSiteAvoidance.packEnd_rows
  have fpOk : PieceOK reserved lowPlace (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf true) :=
    weaken (JointOdd1588.hostedFirstPacketOdd_pieceOK WindowCallerCosts.oddFirstHalf
      StairPhysicalInventory.physicalHoles (fun _ h => h) true
      (WindowCallerCosts.oddFirstHalf_support true))
  have htail : PieceOK reserved TP (WindowCallerCosts.entryTailPrefix checkpointPrimitives) := by
    unfold WindowCallerCosts.entryTailPrefix
    refine (((((((((((PieceOK.append ?_ ?_).append ?_).append ?_).append ?_).append ?_).append ?_).append
      ?_).append ?_).append ?_).append ?_).append ?_)
    · exact group84Sign_ok true
    · exact StairSiteAvoidance.forwardSegment_ok hsub 87 62 (by decide) (by decide) (by decide) pk.1
    · exact hostedGroup1542_ok true 14 85 5 (by decide)
    · exact StairSiteAvoidance.forwardSegment_ok hsub 62 47 (by decide) (by decide) (by decide) pk.2.1
    · exact hostedGroup1542_ok true 23 90 3 (by decide)
    · exact StairSiteAvoidance.forwardSegment_ok hsub 47 32 (by decide) (by decide) (by decide) pk.2.2.1
    · exact hostedGroup1542_ok true 31 93 3 (by decide)
    · exact StairSiteAvoidance.forwardSegment_ok hsub 32 22 (by decide) (by decide) (by decide) pk.2.2.2.1
    · exact hostedGroup1542_ok true 37 96 2 (by decide)
    · exact StairSiteAvoidance.forwardSegment_ok hsub 22 12 (by decide) (by decide) (by decide) pk.2.2.2.2
    · exact hostedGroup1542_ok true 42 98 2 (by decide)
    · exact StairSiteAvoidance.forwardLast_ok hsub
  unfold WindowCallerCosts.entryFieldHosted
  refine ((((PieceOK.append ?_ ps).append hx).append ?_).append hx).append ps
  · apply StairSiteAvoidance.ok_field
    unfold WindowCallerCosts.entryLowPrefix
    exact ((fpOk.append (StairSiteAvoidance.ok_of_all hsub StairSiteAvoidance.scratchClear_all)).append
      (StairSiteAvoidance.ok_borrow htail)).append (StairSiteAvoidance.ok_of_all hsub StairSiteAvoidance.scratchUnprefix_all)
  · apply StairSiteAvoidance.ok_field
    unfold OddFullPass.P1LifeLoan.entryLowSuffixOdd
    exact ((StairSiteAvoidance.ok_of_all hsub StairSiteAvoidance.scratchClear_all).append
      (StairSiteAvoidance.ok_borrow entryTailSuffixOdd_ok)).append
      (StairSiteAvoidance.ok_of_all hsub StairSiteAvoidance.scratchUnprefix_all)

private theorem exitField : PieceOK reserved KP
    (WindowCallerCosts.exitFieldHosted checkpointPrimitives) := by
  have hsub : ∀ x ∈ reserved, x ∈ StairPhysicalInventory.physicalHoles := fun _ h => h
  have ps := StairSiteAvoidance.ok_of_all hsub StairSiteAvoidance.paritySetup_all
  have hx := StairSiteAvoidance.ok_of_all hsub StairSiteAvoidance.hostedX_all
  have up := StairSiteAvoidance.unpackEnd_rows
  have fpOk : PieceOK reserved lowPlace (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf false) :=
    weaken (JointOdd1588.hostedFirstPacketOdd_pieceOK WindowCallerCosts.oddFirstHalf
      StairPhysicalInventory.physicalHoles (fun _ h => h) false
      (WindowCallerCosts.oddFirstHalf_support false))
  have hrows : PieceOK reserved TP
      (StairSchedule.reverseLast checkpointPrimitives ++
       OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 42 98 2 ++ StairSchedule.reverseSegment checkpointPrimitives 22 12 490 500 ++
       OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 37 96 2 ++ StairSchedule.reverseSegment checkpointPrimitives 32 22 480 490 ++
       OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 31 93 3 ++ StairSchedule.reverseSegment checkpointPrimitives 47 32 465 480 ++
       OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 23 90 3 ++ StairSchedule.reverseSegment checkpointPrimitives 62 47 450 465 ++
       OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 85 5 ++ StairSchedule.reverseSegment checkpointPrimitives 87 62 425 450) := by
    refine ((((((((((PieceOK.append ?_ ?_).append ?_).append ?_).append ?_).append ?_).append ?_).append
      ?_).append ?_).append ?_).append ?_)
    · exact StairSiteAvoidance.reverseLast_ok hsub
    · exact hostedGroup1542_ok false 42 98 2 (by decide)
    · exact StairSiteAvoidance.reverseSegment_ok hsub 22 12 (by decide) (by decide) (by decide) (by decide) up.2.2.2.2
    · exact hostedGroup1542_ok false 37 96 2 (by decide)
    · exact StairSiteAvoidance.reverseSegment_ok hsub 32 22 (by decide) (by decide) (by decide) (by decide) up.2.2.2.1
    · exact hostedGroup1542_ok false 31 93 3 (by decide)
    · exact StairSiteAvoidance.reverseSegment_ok hsub 47 32 (by decide) (by decide) (by decide) (by decide) up.2.2.1
    · exact hostedGroup1542_ok false 23 90 3 (by decide)
    · exact StairSiteAvoidance.reverseSegment_ok hsub 62 47 (by decide) (by decide) (by decide) (by decide) up.2.1
    · exact hostedGroup1542_ok false 14 85 5 (by decide)
    · exact StairSiteAvoidance.reverseSegment_ok hsub 87 62 (by decide) (by decide) (by decide) (by decide) up.1
  have hhead : PieceOK reserved TP (WindowCallerCosts.exitHeadSuffix checkpointPrimitives) := by
    unfold WindowCallerCosts.exitHeadSuffix
    exact (pieceOK_sub (fun q hq => PackCutOddExit.cutRows_sub hq) hrows).append (group84Sign_ok false)
  unfold WindowCallerCosts.exitFieldHosted
  refine ((((ps.append hx).append ?_).append ps).append hx).append ?_
  · apply StairSiteAvoidance.ok_field
    unfold OddFullPass.P1LifeLoan.exitLowPrefixOdd
    exact ((StairSiteAvoidance.ok_of_all hsub StairSiteAvoidance.scratchClear_all).append
      (StairSiteAvoidance.ok_borrow exitHeadPrefixOdd_ok)).append
      (StairSiteAvoidance.ok_of_all hsub StairSiteAvoidance.scratchUnprefix_all)
  · apply StairSiteAvoidance.ok_field
    unfold WindowCallerCosts.exitLowSuffix
    exact (((StairSiteAvoidance.ok_of_all hsub StairSiteAvoidance.scratchClear_all).append
      (StairSiteAvoidance.ok_borrow hhead)).append
      (StairSiteAvoidance.ok_of_all hsub StairSiteAvoidance.scratchUnprefix_all)).append fpOk

private theorem entryFieldCut : PieceOK reserved KP WindowCallerCosts.entryFieldHostedCut :=
  pieceOK_sub (PackCutSub.wires_sub WindowCallerCosts.field_sublist) entryField

theorem phase {P : Program} (v : PieceOK reserved PP P) :
    PieceOK reserved UG (Stair44Outer.phasePlace P) := ok_kernel (ok_phase v)

theorem firstPackTail_ok : PieceOK StairPhysicalInventory.physicalHoles PP WindowWalkCosts.firstPackTail := by
  have h : PieceOK StairPhysicalInventory.physicalHoles PP checkpointPrimitives.firstPack := Stair44FirstRow.pack
  rw [WindowWalkCosts.firstPack_split] at h
  exact (app.mp h).2

theorem firstUnpackHead_ok : PieceOK StairPhysicalInventory.physicalHoles PP WindowWalkCosts.firstUnpackHead := by
  have h : PieceOK StairPhysicalInventory.physicalHoles PP checkpointPrimitives.firstUnpack := Stair44FirstRow.unpack
  rw [WindowWalkCosts.firstUnpack_split] at h
  exact (app.mp h).1

theorem division (f : GoodWindow (Shadow20.MergeCut.forward true))
    (r : GoodWindow (Shadow20.MergeCut.reverse false)) :
    PieceOK reserved UG WindowCallerCosts.divide :=
  (((((phase (walkFTrue f)).append (weaken (ok_kernel (ok_phase firstPackTail_ok)))).append
    (ok_kernel entryFieldCut)).append (weaken (ok_kernel (ok_phase Stair44PhaseSites.reverseTail)))).append
    (phase (walkRFalse 80 (by decide) r))).append (weaken (ok_kernel (ok_phase Stair44PhaseSites.native)))

theorem multiplication (k : Nat) (f : GoodWindow (Shadow20.MergeCut.forward false))
    (r : GoodWindow (Shadow20.MergeCut.reverse true)) :
    PieceOK reserved UG (WindowCallerCosts.multiply k) :=
  (((((phase (walkFFalse 79 (by decide) f)).append (weaken (ok_kernel (ok_phase Stair44PhaseSites.forwardTail)))).append
    (ok_kernel exitField)).append (weaken (ok_kernel (ok_phase firstUnpackHead_ok)))).append
    (phase (walkRTrue r))).append (weaken (Stair44PhaseSites.exitX k))

theorem program_width (C : Point) (f : ∀d, GoodWindow (Shadow20.MergeCut.forward d))
    (r : ∀d,GoodWindow (Shadow20.MergeCut.reverse d)) :
    Challenge.qubits (WindowCallerCosts.program C) ≤ 1542 := by
  apply width
  cases C with
  | zero => exact pieceOK_nil _ _
  | @some cx cy hc =>
    apply ok_wrapper
    exact ((weaken (Stair44OuterSites.initial hc)).append (ok_generic
      ((((((weaken (Stair44OuterSites.entryY (-cy))).append (weaken (Stair44OuterSites.entryX (-cx)))).append
        (division (f _) (r _))).append (weaken (Stair44Release.squareSites (ReflectionE1.correction cx)))).append
          (multiplication cx.val (f _) (r _))).append (weaken (Stair44OuterSites.exitY cy))))).append
      (weaken (Stair44OuterSites.finalPart hc))
end ECDSAAdd.Entrant.StairPacket.WindowSites

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowCallerCosts
open Arithmetic Secp256k1

theorem physical (C : Point) : GatePhysical (program C) :=
  WindowPhysical.physical (fun d => Shadow20.MergeCut.physical d) (fun d => Shadow20.MergeCut.rphysical d) C

end ECDSAAdd.Entrant.StairPacket.WindowCallerCosts

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowCallerCosts
open Secp256k1

theorem qubitBound (C : Point) : Challenge.qubits (program C) ≤ 1542 :=
  WindowSites.program_width C PartialSites.forwardMixed_fits PartialSites.reverseMixed_fits

end ECDSAAdd.Entrant.StairPacket.WindowCallerCosts

end




section


section

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldMask
open Arithmetic MappedCompressed StairArchiveRelease StairArchiveNativeCut StairArchiveInactive
open ArchiveFieldScratch StairArchiveTen CodecBitSliceVerify

attribute [local irreducible] run StairArchiveInactive.packet StairArchiveRelease.fieldHook
  StairArchiveTen.first StairArchiveTen.second StairArchiveTen.ten
  StairArchiveRelease.fieldPort StairArchiveRelease.outputCols StairArchiveRelease.inputCols
  StairArchiveNativeCut.canonical CodecBitSliceVerify.get
set_option maxRecDepth 1200
set_option maxHeartbeats 360000
end ECDSAAdd.Entrant.StairPacket.WindowFieldMask

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowBankCheck
open Arithmetic MappedCompressed ArchiveFieldScratch StairArchiveInactive StairArchiveNativeCut StairArchiveRelease WindowFieldMask
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 100000
private theorem splitRange : List.range' 1 84 = List.range' 1 7 ++ List.range' 8 7 ++ List.range' 15 7 ++ List.range' 22 7 ++ List.range' 29 7 ++ List.range' 36 7 ++ List.range' 43 7 ++ List.range' 50 7 ++ List.range' 57 7 ++ List.range' 64 7 ++ List.range' 71 7 ++ List.range' 78 7 := by decide +kernel
attribute [local irreducible] allowed fieldPort packet cover preimage
private theorem pass55 : (List.range' 1 84).all (allowed 55)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h55_1,h55_8⟩,h55_15⟩,h55_22⟩,h55_29⟩,h55_36⟩,h55_43⟩,h55_50⟩,h55_57⟩,h55_64⟩,h55_71⟩,h55_78⟩
private theorem pass67 : (List.range' 1 84).all (allowed 67)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h67_1,h67_8⟩,h67_15⟩,h67_22⟩,h67_29⟩,h67_36⟩,h67_43⟩,h67_50⟩,h67_57⟩,h67_64⟩,h67_71⟩,h67_78⟩
private theorem pass71 : (List.range' 1 84).all (allowed 71)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h71_1,h71_8⟩,h71_15⟩,h71_22⟩,h71_29⟩,h71_36⟩,h71_43⟩,h71_50⟩,h71_57⟩,h71_64⟩,h71_71⟩,h71_78⟩
private theorem pass74 : (List.range' 1 84).all (allowed 74)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h74_1,h74_8⟩,h74_15⟩,h74_22⟩,h74_29⟩,h74_36⟩,h74_43⟩,h74_50⟩,h74_57⟩,h74_64⟩,h74_71⟩,h74_78⟩
private theorem pass77 : (List.range' 1 84).all (allowed 77)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h77_1,h77_8⟩,h77_15⟩,h77_22⟩,h77_29⟩,h77_36⟩,h77_43⟩,h77_50⟩,h77_57⟩,h77_64⟩,h77_71⟩,h77_78⟩
private theorem pass80 : (List.range' 1 84).all (allowed 80)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h80_1,h80_8⟩,h80_15⟩,h80_22⟩,h80_29⟩,h80_36⟩,h80_43⟩,h80_50⟩,h80_57⟩,h80_64⟩,h80_71⟩,h80_78⟩
private theorem pass83 : (List.range' 1 84).all (allowed 83)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h83_1,h83_8⟩,h83_15⟩,h83_22⟩,h83_29⟩,h83_36⟩,h83_43⟩,h83_50⟩,h83_57⟩,h83_64⟩,h83_71⟩,h83_78⟩
private theorem pass10 : (List.range' 1 84).all (allowed 10)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h10_1,h10_8⟩,h10_15⟩,h10_22⟩,h10_29⟩,h10_36⟩,h10_43⟩,h10_50⟩,h10_57⟩,h10_64⟩,h10_71⟩,h10_78⟩
private theorem pass13 : (List.range' 1 84).all (allowed 13)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h13_1,h13_8⟩,h13_15⟩,h13_22⟩,h13_29⟩,h13_36⟩,h13_43⟩,h13_50⟩,h13_57⟩,h13_64⟩,h13_71⟩,h13_78⟩
private theorem pass16 : (List.range' 1 84).all (allowed 16)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h16_1,h16_8⟩,h16_15⟩,h16_22⟩,h16_29⟩,h16_36⟩,h16_43⟩,h16_50⟩,h16_57⟩,h16_64⟩,h16_71⟩,h16_78⟩
private theorem pass19 : (List.range' 1 84).all (allowed 19)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h19_1,h19_8⟩,h19_15⟩,h19_22⟩,h19_29⟩,h19_36⟩,h19_43⟩,h19_50⟩,h19_57⟩,h19_64⟩,h19_71⟩,h19_78⟩
private theorem pass22 : (List.range' 1 84).all (allowed 22)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h22_1,h22_8⟩,h22_15⟩,h22_22⟩,h22_29⟩,h22_36⟩,h22_43⟩,h22_50⟩,h22_57⟩,h22_64⟩,h22_71⟩,h22_78⟩
private theorem pass25 : (List.range' 1 84).all (allowed 25)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h25_1,h25_8⟩,h25_15⟩,h25_22⟩,h25_29⟩,h25_36⟩,h25_43⟩,h25_50⟩,h25_57⟩,h25_64⟩,h25_71⟩,h25_78⟩
private theorem pass28 : (List.range' 1 84).all (allowed 28)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h28_1,h28_8⟩,h28_15⟩,h28_22⟩,h28_29⟩,h28_36⟩,h28_43⟩,h28_50⟩,h28_57⟩,h28_64⟩,h28_71⟩,h28_78⟩
private theorem pass31 : (List.range' 1 84).all (allowed 31)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h31_1,h31_8⟩,h31_15⟩,h31_22⟩,h31_29⟩,h31_36⟩,h31_43⟩,h31_50⟩,h31_57⟩,h31_64⟩,h31_71⟩,h31_78⟩
private theorem pass43 : (List.range' 1 84).all (allowed 43)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h43_1,h43_8⟩,h43_15⟩,h43_22⟩,h43_29⟩,h43_36⟩,h43_43⟩,h43_50⟩,h43_57⟩,h43_64⟩,h43_71⟩,h43_78⟩
private theorem pass35 : (List.range' 1 84).all (allowed 35)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h35_1,h35_8⟩,h35_15⟩,h35_22⟩,h35_29⟩,h35_36⟩,h35_43⟩,h35_50⟩,h35_57⟩,h35_64⟩,h35_71⟩,h35_78⟩
private theorem pass39 : (List.range' 1 84).all (allowed 39)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h39_1,h39_8⟩,h39_15⟩,h39_22⟩,h39_29⟩,h39_36⟩,h39_43⟩,h39_50⟩,h39_57⟩,h39_64⟩,h39_71⟩,h39_78⟩
private theorem pass47 : (List.range' 1 84).all (allowed 47)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h47_1,h47_8⟩,h47_15⟩,h47_22⟩,h47_29⟩,h47_36⟩,h47_43⟩,h47_50⟩,h47_57⟩,h47_64⟩,h47_71⟩,h47_78⟩
private theorem pass51 : (List.range' 1 84).all (allowed 51)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h51_1,h51_8⟩,h51_15⟩,h51_22⟩,h51_29⟩,h51_36⟩,h51_43⟩,h51_50⟩,h51_57⟩,h51_64⟩,h51_71⟩,h51_78⟩
private theorem pass59 : (List.range' 1 84).all (allowed 59)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h59_1,h59_8⟩,h59_15⟩,h59_22⟩,h59_29⟩,h59_36⟩,h59_43⟩,h59_50⟩,h59_57⟩,h59_64⟩,h59_71⟩,h59_78⟩
private theorem pass63 : (List.range' 1 84).all (allowed 63)=true := by
  rw [splitRange]
  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h63_1,h63_8⟩,h63_15⟩,h63_22⟩,h63_29⟩,h63_36⟩,h63_43⟩,h63_50⟩,h63_57⟩,h63_64⟩,h63_71⟩,h63_78⟩
theorem pass (h : Nat) (hm : h ∈ banks) : (List.range' 1 84).all (allowed h) = true := by
  simp only [banks,List.mem_cons,List.mem_nil_iff,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pass10
  · exact pass13
  · exact pass16
  · exact pass19
  · exact pass22
  · exact pass25
  · exact pass28
  · exact pass31
  · exact pass35
  · exact pass39
  · exact pass43
  · exact pass47
  · exact pass51
  · exact pass55
  · exact pass59
  · exact pass63
  · exact pass67
  · exact pass71
  · exact pass74
  · exact pass77
  · exact pass80
  · exact pass83

theorem packet_free (h k : Nat) (hm : h∈banks) (km : k∈List.range' 1 84)
    (not0 : k≠h) (not1 : k≠h+1) (d : Bool) : avoids (packet d k) (bank h) := by
  have once := List.all_eq_true.mp (pass h hm) k km
  simp only [allowed, decide_eq_false not0, decide_eq_false not1, Bool.false_or] at once
  intro q member used
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp member
  have qmem : fieldPort h i ∈ slots h := List.mem_map.mpr ⟨i,List.mem_range.mpr (Finset.mem_range.mp hi),rfl⟩
  have outside := List.all_eq_true.mp once _ qmem
  have limit := (List.mem_range'_1.mp km).2
  have inside := original d k (by omega) used
  simp [compactCover_present inside] at outside

/-- Bit mask of a wire list (kernel-cheap: `Nat.lor`/`Nat.shiftLeft` are GMP-accelerated). -/
def maskOf (l : List Wire) : Nat := l.foldl (fun acc q => acc ||| (1 <<< (q:Nat))) 0

theorem testBit_maskFold (l : List Wire) (acc q : Nat) :
    (l.foldl (fun acc q => acc ||| (1 <<< (q:Nat))) acc).testBit q = (acc.testBit q || l.contains q) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, List.contains_cons]
    by_cases h : (a:Nat) = q
    · subst h; simp
    · have h' : (q == a) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => h e.symm
      simp [h, h']

theorem testBit_maskOf {l : List Wire} {q : Wire} (h : q ∈ l) : (maskOf l).testBit q = true := by
  rw [maskOf, testBit_maskFold]
  simp [h]

theorem maskOf_testBit (l : List Wire) (q : Wire) : (maskOf l).testBit q = l.contains q := by
  rw [maskOf, testBit_maskFold, Nat.zero_testBit, Bool.false_or]

theorem not_mem_of_maskOf {l : List Wire} {q : Wire} (h : (maskOf l).testBit q = false) : q ∉ l :=
  fun m => by rw [testBit_maskOf m] at h; exact Bool.noConfusion h

/-- Banks `j ≠ h`: no slot of `h` is a field port of `j` (one `&&&` of two masks per pair). -/
private def distinct (j h : Nat) := j=h ||
  ((maskOf (slots h)) &&& (maskOf ((List.range 121).map (fieldPort j))) == 0)
private def commonFieldTail : Nat := maskOf ((List.range' 16 105).map (fieldPort 0))

private theorem maskOf_append (a b : List Wire) : maskOf (a ++ b) = maskOf a ||| maskOf b := by
  apply Nat.eq_of_testBit_eq
  intro q
  simp only [maskOf, testBit_maskFold, Nat.zero_testBit, Bool.false_or,
    Nat.testBit_or, List.contains_append]

private theorem field_mask_split (j : Nat) :
    maskOf ((List.range 121).map (fieldPort j)) = maskOf (slots j) ||| commonFieldTail := by
  have ranges : List.range 121 = List.range 16 ++ List.range' 16 105 := by decide +kernel
  have tail : (List.range' 16 105).map (fieldPort j) = (List.range' 16 105).map (fieldPort 0) := by
    apply List.map_congr_left
    intro q hq
    exact fieldPort_tail j q (List.mem_range'_1.mp hq).1
  unfold slots commonFieldTail
  rw [ranges, List.map_append, maskOf_append, tail]

private theorem prefix_masks_separate : banks.all (fun j => banks.all (fun h =>
    j = h || ((maskOf (slots h)) &&& (maskOf (slots j)) == 0))) = true := by
  decide +kernel

private theorem tail_mask_separate : banks.all (fun h =>
    (maskOf (slots h) &&& commonFieldTail) == 0) = true := by
  decide +kernel

private theorem distinct_ok : banks.all (fun j=>banks.all (distinct j))=true := by
  apply List.all_eq_true.mpr
  intro j hj
  apply List.all_eq_true.mpr
  intro h hh
  by_cases same : j = h
  · simp only [distinct, decide_eq_true same, Bool.true_or]
  · have headClear := List.all_eq_true.mp (List.all_eq_true.mp prefix_masks_separate j hj) h hh
    simp only [decide_eq_false same, Bool.false_or, beq_iff_eq] at headClear
    have tail := beq_iff_eq.mp (List.all_eq_true.mp tail_mask_separate h hh)
    simp only [distinct, decide_eq_false same, Bool.false_or, beq_iff_eq, field_mask_split,
      Nat.and_or_distrib_left, headClear, tail, Nat.or_zero]

theorem separate (j h : Nat) (jm : j∈banks) (hm : h∈banks) (ne : j≠h) :
    ∀ q∈inside j, q∉bank h := by
  have ok := List.all_eq_true.mp (List.all_eq_true.mp distinct_ok j jm) h hm
  simp only [distinct, decide_eq_false ne, Bool.false_or, beq_iff_eq] at ok
  intro q own other
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp other
  have qmem : fieldPort h i ∈ slots h := List.mem_map.mpr ⟨i,List.mem_range.mpr (Finset.mem_range.mp hi),rfl⟩
  have inside' : fieldPort h i ∈ (List.range 121).map (fieldPort j) := by
    obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp own
    exact List.mem_map.mpr ⟨t,List.mem_range.mpr (Finset.mem_range.mp ht),eq⟩
  have b := congrArg (fun n : Nat => n.testBit (fieldPort h i)) ok
  simp only [Nat.testBit_and, testBit_maskOf qmem, testBit_maskOf inside', Bool.and_self, Nat.zero_testBit] at b
  exact Bool.noConfusion b
end ECDSAAdd.Entrant.StairPacket.WindowBankCheck

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldMask
open Arithmetic MappedCompressed StairArchiveRelease StairArchiveNativeCut StairArchiveInactive
open ArchiveFieldScratch StairArchiveTen CodecBitSliceVerify
def bankIds : Finset Nat := {10,13,16,19,22,25,28,31,35,39,43,47,51,55,59,63,67,71,74,77,80,83}
def allBanks : Finset Wire := bankIds.biUnion bank
def others (j : Nat) : Finset Wire := (bankIds.erase j).biUnion bank
def byteFrame (j row : Nat) (cs : Cols) (a : State) := ∀ q∈Finset.range 16,
  a.basis (fieldPort j q) = (get cs q).testBit row
structure Fits (rows : Nat → Nat) (code : Nat → Cols) (a r : State) : Prop where
  phase : a.phase = r.phase
  outside : ∀ q∉allBanks, a.basis q=r.basis q
  bytes : ∀ j∈bankIds, byteFrame j (rows j) (code j) a

set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 100000

theorem decompose (j : Nat) (hj : j∈bankIds) : allBanks=bank j ∪ others j := by
  ext q
  simp only [allBanks,others,Finset.mem_union,Finset.mem_biUnion,Finset.mem_erase]
  constructor
  · rintro ⟨k,hk,hq⟩
    by_cases same : k=j
    · subst k; exact Or.inl hq
    · exact Or.inr ⟨k,⟨same,hk⟩,hq⟩
  · rintro (own|⟨k,⟨_,hk⟩,hq⟩)
    · exact ⟨j,hj,own⟩
    · exact ⟨k,hk,hq⟩

private theorem run_on_bank_complement (P : Program) (B : Finset Wire) (m : List Bool) (a r : State)
    (phase : a.phase = r.phase) (rest : ∀ q ∉ B, a.basis q = r.basis q) (safe : avoids P B) :
    (run P m a).phase = (run P m r).phase ∧ ∀ q ∉ B, (run P m a).basis q = (run P m r).basis q := by
  have same : mask B a r = a := by
    apply congrArg₂ State.mk phase.symm
    funext q
    by_cases member : q ∈ B
    · exact if_pos member
    · exact (if_neg member).trans (rest q member).symm
  have outcome := mask_run P B m a r safe
  rw [same] at outcome
  have matched := congrArg State.phase outcome
  refine ⟨matched, ?_⟩
  intro q outside
  exact (congrArg (fun s : State => s.basis q) outcome).trans (if_neg outside)

theorem plain (P : Program) (rows : Nat→Nat) (code : Nat→Cols) (m : List Bool) (a r : State)
    (h : Fits rows code a r) (safe : avoids P allBanks) : Fits rows code (run P m a) (run P m r) := by
  obtain ⟨phase, outside⟩ := run_on_bank_complement P allBanks m a r h.phase h.outside safe
  refine ⟨phase, outside, ?_⟩
  intro j hj q hq
  have member : fieldPort j q ∈ allBanks := Finset.mem_biUnion.mpr
    ⟨j, hj, Finset.mem_image.mpr ⟨q, hq, rfl⟩⟩
  exact (run_preserves_outside P m a _ (safe _ member)).trans (h.bytes j hj q hq)

private theorem initRest (rev : Bool) :
    (List.range' 16 105).all (fun q => get (inputCols (enter rev)) q == get (StairArchiveNativeCut.canonical (!rev) (!rev)) q) = true := by
  cases rev <;> decide +kernel

attribute [local irreducible] run fieldPort StairArchiveNativeCut.canonical inputCols enter CodecBitSliceVerify.get

theorem beforeFrame (j : Nat) (hj : j∈bankIds) (rows : Nat→Nat) (code : Nat→Cols) (rev : Bool) (a r : State)
    (h : Fits rows code a r) (active : code j=inputCols (enter rev))
    (apart : ∀ q∈inside j, q∉others j) (before_ : frame j (rows j) (StairArchiveNativeCut.canonical (!rev) (!rev)) r)
    (nd : ∀ i∈Finset.range 121,∀ k∈Finset.range 121, fieldPort j i=fieldPort j k→i=k) :
    frame j (rows j) (inputCols (enter rev)) a := by
  intro q hq
  by_cases lo : q<16
  · rw [←active]
    exact h.bytes j hj q (Finset.mem_range.mpr lo)
  · have lq := Finset.mem_range.mp hq
    have own : fieldPort j q ∉ bank j := by
      intro mem
      obtain ⟨k,hk,heq⟩ := Finset.mem_image.mp mem
      have lk := Finset.mem_range.mp hk
      have eq := nd k (Finset.mem_range.mpr (by omega)) q hq heq
      omega
    have outsider : fieldPort j q ∉ allBanks := by
      rw [decompose j hj,Finset.mem_union]
      exact fun hit => hit.elim own (apart _ (Finset.mem_image.mpr ⟨q,hq,rfl⟩))
    have range : q∈List.range' 16 105 := List.mem_range'_1.mpr ⟨by omega,by omega⟩
    have c := beq_iff_eq.mp (List.all_eq_true.mp (initRest rev) q range)
    rw [h.outside _ outsider, before_ q hq, c]
end ECDSAAdd.Entrant.StairPacket.WindowFieldMask

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldMask
open Arithmetic MappedCompressed StairArchiveInactive WindowFieldCosts
attribute [local irreducible] packet run allBanks
def nativeRanges (j n : Nat) := (j=1 ∧ n=9) ∨ (j=12 ∧ n=1) ∨ (j=15 ∧ n=1) ∨ (j=18 ∧ n=1) ∨ (j=21 ∧ n=1) ∨ (j=24 ∧ n=1) ∨ (j=27 ∧ n=1) ∨ (j=30 ∧ n=1) ∨ (j=33 ∧ n=2) ∨ (j=37 ∧ n=2) ∨ (j=41 ∧ n=2) ∨ (j=45 ∧ n=2) ∨ (j=49 ∧ n=2) ∨ (j=53 ∧ n=2) ∨ (j=57 ∧ n=2) ∨ (j=61 ∧ n=2) ∨ (j=65 ∧ n=2) ∨ (j=69 ∧ n=2) ∨ (j=73 ∧ n=1) ∨ (j=76 ∧ n=1) ∨ (j=79 ∧ n=1) ∨ (j=82 ∧ n=1)
private theorem disjointRange {j n k h : Nat} (valid : nativeRanges j n) (hk : j≤k ∧ k<j+n)
    (isBank : h∈bankIds) : k∈List.range' 1 84 ∧ k≠h ∧ k≠h+1 := by
  simp only [bankIds,Finset.mem_insert,Finset.mem_singleton] at isBank
  unfold nativeRanges at valid
  rw [List.mem_range'_1]; omega
private theorem seqSafe (d : Bool) (j n : Nat)
    (h : ∀ k, j≤k → k<j+n → avoids (packet d k) allBanks) :
    avoids (PacketSequence.program d (packet d) j n) allBanks := by
  induction n generalizing j with
  | zero =>
    intro q _ used; simp [PacketSequence.program,wires] at used
  | succ n ih =>
    have head := h j (by omega) (by omega)
    have tail := ih (j+1) (fun k l u=>h k (by omega) (by omega))
    intro q inbank used
    cases d <;> simp only [PacketSequence.program,Bool.false_eq_true,if_false,if_true,
      wires_append,Finset.mem_union] at used
    · exact used.elim (tail q inbank) (head q inbank)
    · exact used.elim (head q inbank) (tail q inbank)
theorem groupSafe (d : Bool) (j n : Nat) (valid : nativeRanges j n) : avoids (group d j n) allBanks := by
  rw [group,distribute]
  apply seqSafe
  intro k lower upper q mem used
  rw [allBanks] at mem
  obtain ⟨h,hm,hq⟩ := Finset.mem_biUnion.mp mem
  have triple := disjointRange valid ⟨lower,upper⟩ hm
  have hlist : h∈WindowBankCheck.banks := by simpa [bankIds,WindowBankCheck.banks] using hm
  exact WindowBankCheck.packet_free h k hlist triple.1 triple.2.1 triple.2.2 d q hq used
end ECDSAAdd.Entrant.StairPacket.WindowFieldMask

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldMask
open Arithmetic MappedCompressed StairArchiveRelease StairArchiveNativeCut StairArchiveInactive
open ArchiveFieldScratch StairArchiveTen CodecBitSliceVerify
set_option maxRecDepth 1600
set_option maxHeartbeats 400000
attribute [local irreducible] run packet fieldPort StairArchiveNativeCut.canonical inputCols outputCols CodecBitSliceVerify.get

private theorem memberList {j : Nat} (h : j∈bankIds) : j∈WindowBankCheck.banks := by
  simpa [bankIds,WindowBankCheck.banks] using h
theorem geometry {j : Nat} (h : j∈bankIds) : j∈ECDSAAdd.Entrant.StairPacket.Shadow20.MixedFieldBanks.mixedBankList ∧ j∈List.range' 1 83 := by
  simp only [bankIds,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
private theorem apart {j : Nat} (hj : j∈bankIds) : ∀ q∈inside j, q∉others j := by
  intro q hi ho
  obtain ⟨k,hk,mem⟩ := Finset.mem_biUnion.mp ho
  obtain ⟨ne,kid⟩ := Finset.mem_erase.mp hk
  exact WindowBankCheck.separate j k (memberList hj) (memberList kid) ne.symm q hi mem
private theorem native_safe (j k : Nat) (hj : j∈bankIds) (which : k=j ∨ k=j+1) (d : Bool) :
    avoids (packet d k) (others j) := by
  intro q ho used
  obtain ⟨h,hm,mem⟩ := Finset.mem_biUnion.mp ho
  obtain ⟨ne,hid⟩ := Finset.mem_erase.mp hm
  apply WindowBankCheck.packet_free h k (memberList hid) _ _ _ d q mem used
  all_goals simp only [bankIds,Finset.mem_insert,Finset.mem_singleton] at hj hid
  · apply List.mem_range'_1.mpr; omega
  all_goals omega
private theorem hook_safe (j : Nat) (hj : j∈bankIds) (s : Stage) :
    avoids (fieldHook j s) (others j) := by
  intro q ho used
  rw [fieldHook,renameProgram_support] at used
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp used
  exact apart hj _ (Finset.mem_image.mpr ⟨i,sub s hi,rfl⟩) ho
private theorem append_safe {P Q : Program} {W : Finset Wire} (p : avoids P W) (q : avoids Q W) :
    avoids (P++Q) W := by
  intro i hi used
  rw [wires_append, Finset.mem_union] at used
  exact used.elim (p i hi) (q i hi)

def update (code : Nat→Cols) (j : Nat) (out : Cols) := fun k => if k=j then out else code k
attribute [local irreducible] inside StairArchiveRelease.fieldHook
  StairArchiveTen.first StairArchiveTen.second StairArchiveTen.ten

end ECDSAAdd.Entrant.StairPacket.WindowFieldMask

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldJourney
open Arithmetic MappedCompressed StairArchiveRelease StairArchiveNativeCut StairArchiveTen
open CodecBitSliceVerify WindowFieldMask WindowFieldCosts ArchiveFieldScratch
attribute [local irreducible] run measurementCount WindowFieldCosts.group StairArchiveTen.ten refExit
  inputCols outputCols StairArchiveNativeCut.canonical enter leave
inductive Leg where
  | native (j n : Nat)
  | paired (j : Nat)
def emitted (d : Bool) : Leg → Program
  | .native j n => group d j n
  | .paired j => ten j (!d)
def stock (d : Bool) (m : List Bool) (r : State) : Leg → State
  | .native j n => run (group d j n) m r
  | .paired j => refExit j (!d) m r
def codes (d : Bool) (c : Nat→Cols) : Leg → Nat→Cols
  | .native _ _ => c
  | .paired j => update c j (outputCols (leave (!d)))
def nextTape (d : Bool) (l : Leg) (m : List Bool) := m.drop (measurementCount (emitted d l))
def concatenate (d : Bool) : List Leg → Program
  | [] => []
  | l::ls => emitted d l ++ concatenate d ls
def destination (d : Bool) : List Leg → List Bool → State → State
  | [],_,r => r
  | l::ls,m,r => destination d ls (nextTape d l m) (stock d m r l)
def finalCode (d : Bool) : List Leg → (Nat→Cols) → Nat→Cols
  | [],c => c
  | l::ls,c => finalCode d ls (codes d c l)
def validLeg (d : Bool) (c : Nat→Cols) : Leg → Prop
  | .native j n => nativeRanges j n
  | .paired j => j∈bankIds ∧ c j=inputCols (enter (!d))
def valid (d : Bool) : List Leg → (Nat→Cols) → Prop
  | [],_ => True
  | l::ls,c => validLeg d c l ∧ valid d ls (codes d c l)
def plan : Bool→List Leg
  | true => [.native 1 9,.paired 10,.native 12 1,.paired 13,.native 15 1,.paired 16,.native 18 1,.paired 19,.native 21 1,.paired 22,.native 24 1,.paired 25,.native 27 1,.paired 28,.native 30 1,.paired 31,.native 33 2,.paired 35,.native 37 2,.paired 39,.native 41 2,.paired 43,.native 45 2,.paired 47,.native 49 2,.paired 51,.native 53 2,.paired 55,.native 57 2,.paired 59,.native 61 2,.paired 63,.native 65 2,.paired 67,.native 69 2,.paired 71,.native 73 1,.paired 74,.native 76 1,.paired 77,.native 79 1,.paired 80,.native 82 1,.paired 83]
  | false => [.paired 83,.native 82 1,.paired 80,.native 79 1,.paired 77,.native 76 1,.paired 74,.native 73 1,.paired 71,.native 69 2,.paired 67,.native 65 2,.paired 63,.native 61 2,.paired 59,.native 57 2,.paired 55,.native 53 2,.paired 51,.native 49 2,.paired 47,.native 45 2,.paired 43,.native 41 2,.paired 39,.native 37 2,.paired 35,.native 33 2,.paired 31,.native 30 1,.paired 28,.native 27 1,.paired 25,.native 24 1,.paired 22,.native 21 1,.paired 19,.native 18 1,.paired 16,.native 15 1,.paired 13,.native 12 1,.paired 10,.native 1 9]
def initialCode (d : Bool) : Nat→Cols := fun _=>inputCols (enter (!d))
theorem valid_plan (d : Bool) : valid d (plan d) (initialCode d) := by
  cases d <;> simp [valid,plan,validLeg,nativeRanges,bankIds,codes,update,initialCode]
end ECDSAAdd.Entrant.StairPacket.WindowFieldJourney

end

section

namespace ECDSAAdd.Entrant.Stair44DivTerm
open ECDSAAdd Arithmetic MappedCompressed Secp256k1 OB5
open Rolling1588.Integer
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] run wires measurementCount Rolling1588.forward Rolling1588.reverse Rolling1588.Integer.forward regularForward

abbrev Z1 : Program :=
  renameProgram (sig 510) (Rolling1588.Integer.decodeBefore base false 510 ++ tickMR8)

abbrev Z2 : Program := renameProgram (sig 507) (W.ReverseCarry.compactReceiverTick base 507)

abbrev Y : Program :=
  (renameProgram (sig 510) (Rolling1588.Integer.decodeBefore base false 510 ++
      W.ReverseCarry.compactReceiverTick base 510) ++
    renameProgram (sig 509) (W.ReverseCarry.compactReceiverTick base 509)) ++
    renameProgram (sig 508) (W.ReverseCarry.compactReceiverTick base 508)

theorem stage_after (x : Nat) (hx0 : 0 < x) (hx : x < p) (s1 : State)
    (first : W.CompactSkywalkStage base (SkywalkRails.encode false false (x:Int) (p:Int)) 1 s1.basis)
    (k : Nat) (hk : 1 + k ≤ 512) (m : List Bool) :
    Rolling1588.Integer.Stage base false x p (1 + k)
      (run (Rolling1588.Integer.regularForward base false 1 k) m s1).basis := by
  obtain ⟨hp0,hpo,hp,cop⟩ := StackOB5.prime_facts x hx0 hx
  have gap : p+2^32 ≤ 2^256 := by norm_num [p]
  exact ((Rolling1588.Integer.regularForward_spec base false base_pool_nodup StackOB5.historyAbove
    x p 1 k hp0 hx0 hpo hp gap hx cop hk) s1 m (Rolling1588.Integer.stage_one base false x p s1 first)).2

abbrev Q2 : Program := renameProgram (sig 506) (W.ReverseCarry.compactReceiverTick base 506)

theorem run_congr_append (A A' B : Program) (s : State)
    (h : ∀ r, run A r s = run A' r s) (hc : measurementCount A = measurementCount A')
    (r : List Bool) : run (A ++ B) r s = run (A' ++ B) r s := by
  rw [run_append, run_append, hc, h]

theorem cZ : measurementCount Z1 = measurementCount Y := by
  decide +kernel

theorem agree_split (u s1 : State) (M : List Bool) (A B : Program)
    (h : Rolling1588.Integer.regularForward base false 1 510 = A ++ B)
    (hu : ∀ q ∈ skywalkPoolWires base,
      u.basis q = (run (Rolling1588.Integer.regularForward base false 1 510) M s1).basis q) :
    ∀ q ∈ skywalkPoolWires base, u.basis q =
      (run B (M.drop (measurementCount A)) (run A (M.take (measurementCount A)) s1)).basis q := by
  intro q hq
  rw [hu q hq, h, run_append]

abbrev Q1 : Program :=
  renameProgram (sig 510) (Rolling1588.unpackAtTick false 510 ++ InverseFour15.candidate15)

theorem PE2 :
    renameProgram (sig 510) (Rolling1588.unpackAtTick false 510 ++ InverseFour15.old15) =
      Z1 ++ Z2 := by
  rw [InverseFour15.unpack51015]
  simp only [Z1, Z2, InverseFour15.same50715, InverseFour15.old15, Six505.rename_append,
    List.append_assoc]

theorem cQ : measurementCount Q1 = measurementCount (Y ++ Z2) := by
  decide +kernel

theorem split507 : Rolling1588.Integer.regularForward base false 1 510 =
    Rolling1588.Integer.regularForward base false 1 506 ++
      ((MorningFour.tick507 ++ tripF) ++ Rolling1588.Integer.packAfter base false 510) := by
  rw [Rolling1588.Integer.regularForward_snoc base false 1 509,show (1:Nat)+509=510 by rfl,
    Rolling1588.Integer.regularForward_snoc base false 1 508,show (1:Nat)+508=509 by rfl,
    Rolling1588.Integer.regularForward_snoc base false 1 507,show (1:Nat)+507=508 by rfl,
    Rolling1588.Integer.regularForward_snoc base false 1 506,show (1:Nat)+506=507 by rfl,
    MorningPlacement.pack507,Rolling1588.Integer.pack508,Rolling1588.Integer.pack509,
    MorningFour.explicit507,tick508ExF_explicit,tick509ExF_explicit,tick510ExF_explicit]
  simp only [tripF,List.append_assoc,List.append_nil]

abbrev P1 : Program :=
  renameProgram (sig 510) (Rolling1588.unpackAtTick false 510 ++ InverseFive23.candidate15)

theorem PE1 :
    renameProgram (sig 510) (Rolling1588.unpackAtTick false 510 ++ TerminalFivePlacement.old) =
      Q1 ++ Q2 := by
  rw [Six505.rename_append, TerminalFivePlacement.old_placed]
  simp only [Q1, Q2, Six505.rename_append, List.append_assoc]
  rfl

theorem split506 : Rolling1588.Integer.regularForward base false 1 510 =
    Rolling1588.Integer.regularForward base false 1 505 ++
      (TerminalFiveBridge.forward ++ Rolling1588.Integer.packAfter base false 510) := by
  rw [Rolling1588.Integer.regularForward_snoc base false 1 509,show (1:Nat)+509=510 by rfl,
    Rolling1588.Integer.regularForward_snoc base false 1 508,show (1:Nat)+508=509 by rfl,
    Rolling1588.Integer.regularForward_snoc base false 1 507,show (1:Nat)+507=508 by rfl,
    Rolling1588.Integer.regularForward_snoc base false 1 506,show (1:Nat)+506=507 by rfl,
    Rolling1588.Integer.regularForward_snoc base false 1 505,show (1:Nat)+505=506 by rfl,
    InverseFive23.pack506,MorningPlacement.pack507,Rolling1588.Integer.pack508,
    Rolling1588.Integer.pack509,
    MorningFour.explicit507,tick508ExF_explicit,tick509ExF_explicit,tick510ExF_explicit]
  simp only [TerminalFiveBridge.forward,tripF,List.append_assoc,List.append_nil]

theorem split508 : Rolling1588.Integer.regularForward base false 1 510 =
    Rolling1588.Integer.regularForward base false 1 507 ++
      (((W.repairedTick base 508 ++ W.repairedTick base 509) ++ W.repairedTick base 510) ++
        Rolling1588.Integer.packAfter base false 510) := by
  rw [Rolling1588.Integer.regularForward_snoc base false 1 509,show (1:Nat)+509=510 from rfl,
    Rolling1588.Integer.regularForward_snoc base false 1 508,show (1:Nat)+508=509 from rfl,
    Rolling1588.Integer.regularForward_snoc base false 1 507,show (1:Nat)+507=508 from rfl,
    Rolling1588.Integer.pack508 false,Rolling1588.Integer.pack509 false]
  simp only [List.append_assoc,List.append_nil]

theorem PE4 : (Y ++ Z2) ++ Q2 = Rolling1588.Integer.reverse false 506 5 := by
  decide +kernel

end ECDSAAdd.Entrant.Stair44DivTerm

end

section

namespace ECDSAAdd.Entrant.Stair44HostedCut
open ECDSAAdd Arithmetic StairField13V3 StairConcreteAssembly
set_option maxRecDepth 30000
attribute [local irreducible] run wires

private theorem takeCuts (pre : State → Prop) (j : Nat) :
    ∀ ps : List Piece, ∀ X : Program, Cuts pre X ps → Cuts pre X (ps.take j) := by
  induction j with
  | zero => intro ps X _; trivial
  | succ j ih =>
    intro ps X hc
    cases ps with
    | nil => trivial
    | cons p ps => exact ⟨hc.1,hc.2.1,ih ps (X ++ p.L) hc.2.2⟩

theorem runPrefix (pre : State → Prop) (ps : List Piece) (j : Nat)
    (loc : ∀ p∈ps,p.Local)
    (cuts : ∀ i (hi : i<ps.length),
      CutClean pre (((ps.take i).map Piece.L).flatten) (ps[i]).moved ∧
      CutClean pre (((ps.take (i+1)).map Piece.L).flatten) (ps[i]).moved)
    (s : State) (hs : pre s) (m : List Bool) :
    run (((ps.take j).map Piece.H).flatten) m s=run (((ps.take j).map Piece.L).flatten) m s := by
  have all := cuts_of_index pre ps [] (fun i hi => by simpa only [List.nil_append] using cuts i hi)
  exact run_eq_of_cuts pre (ps.take j) [] (fun pc h => loc pc (List.mem_of_mem_take h))
    (takeCuts pre j ps [] all) s hs m

theorem entry (j : Nat) (s : State) (hs : EntryPre s) (m : List Bool) :
    let ps := entryPieces checkpointPrimitives hostPlan
    run (((ps.take j).map Piece.H).flatten) m s=run (((ps.take j).map Piece.L).flatten) m s := by
  have c := StairField13V3Clean.entryClean_of_planR StairOpenWiring.entryPlans StairOpenWiring.half760
  have cuts := entrySlotsClean_of _ _ _ (entrySlots_of_v3 (entrySlotsV3_of_parts
    (StairField13V3Fresh.entryParts_of_clean c)))
  exact runPrefix _ _ _ (entryPieces_local _ _) cuts s hs m

theorem exit (k j : Nat) (s : State) (hs : ExitPre k s) (m : List Bool) :
    let ps := exitPieces checkpointPrimitives hostPlan k
    run (((ps.take j).map Piece.H).flatten) m s=run (((ps.take j).map Piece.L).flatten) m s := by
  have c := StairField13V3Clean.exitClean_of_planR StairOpenWiring.exitPlans StairOpenWiring.half760 k
  have cuts := exitSlotsClean_of _ _ _ _ (exitSlots_of_v3 k (exitSlotsV3_of_parts k
    (StairField13V3Fresh.exitParts_of_clean k c)))
  exact runPrefix _ _ _ (exitPieces_local _ _ k) cuts s hs m

end ECDSAAdd.Entrant.Stair44HostedCut

end

section

namespace ECDSAAdd.Entrant.Stair44OuterX
open Arithmetic Secp256k1 ControlledPointLayout MappedCompressed CompressedPointDialog
  CompressedAllocation CompressedFieldSupport DirectSkywalk E1QubitPlacement Baselines
  ParityXEntry FlagEntry ParityEven Stair44PointMap
set_option maxRecDepth 30000
set_option maxHeartbeats 1800000
attribute [local irreducible] run wires layout pmapR
def cleanIndex (i : Nat) : Prop := i < 515 ∨ (1026 ≤ i ∧ i < 1285) ∨ (1540 ≤ i ∧ i < 1798) ∨ i = 721 ∨ i = 722

theorem pool (i : Nat) (hi : cleanIndex i) : pmapR layout (base i) ∈ layout.dialogPool := by
  apply pmap_pool _ layout_widths layout_nodup
  · exact List.mem_toFinset.mpr (E1Merge.in_mSites base (base 2400) i (by unfold cleanIndex at hi; omega))
  · intro h
    obtain ⟨j,hj,e⟩ := List.mem_map.mp h
    simp only [List.mem_range'_1] at hj
    have := base_injective e
    unfold cleanIndex at hi
    omega
  · intro e; have := base_injective e; unfold cleanIndex at hi; omega

private def exitIndices : List Nat := [1542,1541,721,722,500,501,502,503,504,514]

theorem direct (s : State) (m : List Bool) (X : Nat) (hx : regValue layout.point.x s.basis=X)
    (hX : X<p) (hc : regValue layout.dialogPool s.basis=0) (i : Nat) (hi : i∈exitIndices) :
    (run (E1QubitPlacement.tickF layout) m s).basis (pmapR layout (base i)) = false := by
  let f := pmapR layout
  let t := pullState f s
  have cl (j : Nat) (hj : cleanIndex j) : t.basis (base j) = false :=
    (regValue_zero _ _).mp hc _ (pool j hj)
  have blk (a n : Nat) (h : a+n ≤ 515 ∨ (1026 ≤ a ∧ a+n ≤ 1285) ∨ (1540≤a ∧ a+n≤1798)) :
      regValue (wireBlock base a n) t.basis=0 := by
    apply (regValue_zero _ _).mpr
    intro q hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
    simp only [List.mem_range'_1] at hj
    exact cl j (by unfold cleanIndex; omega)
  have Hx : regValue (wireBlock base 770 256) t.basis = X := by
    change regValue (wireBlock base 770 256) (fun q => s.basis (f q)) = X
    rw [regValue_pull,pmap_x layout layout_widths layout_nodup,hx]
  have kv : regValue (E1Merge.kR base) t.basis = X := by
    rw [E1Merge.kR_x base base_pool_nodup, show E1Merge.xR base=wireBlock base 770 256 from rfl,
      Hx,blk 1026 2 (by decide)]
    simp
  have seed : LiteralSkywalkSeedValues (literalSkywalkPoolSeed base) 0 X t.basis :=
    ⟨blk 0 258 (by decide), kv, blk 1540 257 (by decide), cl 1797 (by unfold cleanIndex; decide),
      cl 1028 (by unfold cleanIndex; decide),cl 1797 (by unfold cleanIndex; decide)⟩
  have range : cleanIndex i := by simp [exitIndices] at hi; unfold cleanIndex; omega
  have isS : base i∈S := List.mem_toFinset.mpr (E1Merge.in_mSites base (base 2400) i
    (by unfold cleanIndex at range; omega))
  have phys := run_rename_pool f S (pmap_inj _ layout_widths layout_nodup) _
    forward_S m t s rfl (fun _ _ => rfl)
  rw [E1QubitPlacement.tickF,phys.2 _ isS]
  have out := NativeFirstDirect.forward_spec base base_pool_nodup X hX t m seed
  have cold : base i∉NativeFirstDirect.mutable base :=
    (by decide +kernel : ∀ i ∈ exitIndices,base i∉NativeFirstDirect.mutable base) i hi
  exact (out.2.2.2.2.2 _ cold).trans (cl i range)

theorem tickZero (s : State) (m : List Bool) (X : Nat) (hx : regValue layout.point.x s.basis=X)
    (hX : X<p) (hc : regValue layout.dialogPool s.basis=0) :
    ∀q∈firstClean,(run (E1QubitPlacement.tickF layout) m s).basis q=false := by
  have tab : ∀ q∈firstClean, ∃i∈exitIndices, pmapR layout (base i)=q := by decide +kernel
  intro q hq
  obtain ⟨i,hi,rfl⟩ := tab q hq
  exact direct s m X hx hX hc i hi

private theorem afterAdd (k : Fp) (s : State) (m : List Bool) (X : Fp)
    (hx : regValue layout.point.x s.basis=X.val) (hc : regValue layout.dialogPool s.basis=0)
    (i : Nat) (hi : i∈exitIndices) :
    (run (entryM layout k) m s).basis (pmapR layout (base i)) = false := by
  rw [entry_eq layout layout_widths layout_nodup k s X.val X.isLt _ hx rfl hc m m,run_append]
  let cmd := fastConstAdd layout layout.point.x k
  let s1 := run cmd (m.take (measurementCount cmd)) s
  have facts := fastConstAdd_correct layout layout_widths layout_nodup layout.point.x (Or.inl rfl)
    k X.val _ X.isLt s (m.take (measurementCount cmd)) rfl hx hc
  have fresh : regValue layout.dialogPool s1.basis=0 := by
    exact (regValue_congr _ _ _ (fun q hq => facts.2.2 q
      ((E1QubitPlacement.lay layout layout_widths layout_nodup q).2.1 hq).1)).trans hc
  apply direct s1 _ _ facts.2.1 _ fresh i hi
  exact Nat.mod_lt _ (by decide)

theorem stockExit (X k : Fp) (s : State) (m : List Bool)
    (hx : regValue layout.point.x s.basis=X.val) (hc : regValue layout.dialogPool s.basis=0) :
    ∀ q∈firstClean, (run (entryXNew layout (pkW layout) k) m
      (put s (pkW layout) (if s.basis layout.core.generic then decide (EntryFuseArithmetic.prime ≤ X.val+k.val) else false))).basis q=false := by
  rw [entryXNew_run layout layout_widths layout_nodup _ X k s hx hc (pk_pool layout layout_widths)
    (pk_ne_flag layout layout_widths layout_nodup) (pk_ne_high layout layout_widths layout_nodup)
    (pk_ne_x layout layout_widths layout_nodup) (by rw [pmap_g layout layout_widths layout_nodup]; decide +kernel),
    entryXAll_eq layout layout_widths layout_nodup X k s _ hx hc]
  have mapTable : ∀ q∈firstClean, ∃i∈exitIndices, pmapR layout (base i)=q := by decide +kernel
  intro q hq
  obtain ⟨i,hi,rfl⟩ := mapTable q hq
  exact afterAdd k s _ X hx hc i hi

theorem execute (X k : Fp) (s : State) (m : List Bool)
    (hx : regValue layout.point.x s.basis=X.val) (hc : regValue layout.dialogPool s.basis=0) :
    let P := entryXNew layout (pkW layout) k
    let logical := put s (pkW layout)
      (if s.basis layout.core.generic then decide (EntryFuseArithmetic.prime ≤ X.val+k.val) else false)
    run (switchX P) m (pullState outer.symm logical) = pullState integerFirst.symm (run P m logical) := by
  intro P logical
  have prep : ∀q∈([4836,4629]:List Wire), logical.basis q=false := by
    have table : ∀q∈([4836,4629]:List Wire),q∈layout.dialogPool ∧ q≠pkW layout := by decide +kernel
    intro q hq
    have ⟨member,notFlag⟩ := table q hq
    change (put s (pkW layout) _).basis q = false
    simpa [put,writeBit,Function.update_apply,notFlag] using (regValue_zero _ _).mp hc q member
  have full (e : Equiv.Perm Wire) (a : State) : pullState e (pullState e.symm a) = a := by
    apply State.extensionality
    · rfl
    · funext q; exact congrArg a.basis (e.symm_apply_apply q)
  rw [at_x_input logical prep, ← at_x_output _ (stockExit X k s m hx hc)]
  have r := run_rename duringX duringX.injective P m (pullState duringX.symm logical)
  rw [full] at r
  have e := congrArg (pullState duringX.symm) r
  have back (a : State) : pullState duringX.symm (pullState duringX a)=a := by
    simpa only [Equiv.symm_symm] using full duringX.symm a
  rw [back] at e
  exact e

end ECDSAAdd.Entrant.Stair44OuterX

end

section

namespace ECDSAAdd.Entrant.Stair44WalkCuts
open Arithmetic MappedCompressed Stair44WalkMap
set_option maxRecDepth 8000
attribute [local irreducible] run wires Rolling1588TickGap.forward Rolling1588.Integer.regularForward

theorem release (s : State) (hp : ∀q∈Stair44WalkExit.atExit,s.basis q=false)
    (h : s.basis (base 514)=false) : pullState rest s=s := by
  have a := cleanWireRebind id s s _ _ rfl (hp _ (by decide : base 1026∈Stair44WalkExit.atExit)) h
  have b := cleanWireRebind _ s s _ _ a (hp _ (by decide : base 1541∈Stair44WalkExit.atExit))
    (hp _ (by decide : base (Placement5.H 1)∈Stair44WalkExit.atExit))
  exact cleanWireRebind _ s s _ _ b (hp _ (by decide : base 1542∈Stair44WalkExit.atExit))
    (hp _ (by decide : base (Placement5.H 0)∈Stair44WalkExit.atExit))

theorem cancel (e : Equiv.Perm Wire) {s t : State}
    (h : pullState e s = pullState e t) : s=t := by
  apply State.extensionality
  · have r := congrArg State.phase h
    exact r
  · funext q; simpa only [pullState, Equiv.apply_symm_apply] using congrFun (congrArg State.basis h) (e.symm q)

theorem forward_done (d : Bool) (a x : Nat) (atCut : 1+(15+a) ∈ [425,505,506])
    (hx0 : 0<x) (hx : x<p) (s actual : State) (m : List Bool)
    (hs : Rolling1588.Integer.Stage base d x p 1 s.basis) (input : pullState first actual=s) :
    run (Stair44WalkRun.forward d a) m actual = run (Rolling1588TickGap.forward d 1 (15+a)) m s := by
  let n := 15+a
  have bounds : 1+n ≤ 506 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at atCut; dsimp [n]; omega
  let stock := run (Rolling1588TickGap.forward d 1 n) m s
  let raw := run (Rolling1588.Integer.regularForward base d 1 n) m s
  have zero : pullState (OB5.sig 0) s=s := by
    apply State.extensionality
    · rfl
    · funext q; exact congrArg s.basis (OB5.sig_zero q)
  have eqn := Rolling1588TickGap.forward_gen d x hx0 hx n 1 (by decide) (by omega) s m hs
  rw [show 1-1=0 by decide,zero] at eqn
  have eq' : stock = pullState (OB5.sig (1+n-1)) raw := eqn
  obtain ⟨hp0,hpo,hp,cop⟩ := StackOB5.prime_facts x hx0 hx
  have stage := (Rolling1588.Integer.regularForward_spec base d base_pool_nodup StackOB5.historyAbove x p
    1 n hp0 hx0 hpo hp (by norm_num [p]) hx cop (by omega) s m hs).2
  have flags : ∀q∈Stair44WalkExit.atExit,stock.basis q=false := by
    rw [eq']
    exact Stair44WalkExit.ready d _ x p atCut hp0 hpo raw stage
  have bit := run_preserves_outside _ m s _ (Stair44WalkSites.idle514 d 1 n (by decide) bounds).1
  have fixed := release stock flags (bit.trans (Stair44WalkExit.first_ready d x p s hs 514 (by decide)))
  have out := Stair44WalkRun.forward_run d a x hx0 hx s actual m hs input
  change pullState rest _ = stock at out
  rw [←fixed] at out
  exact cancel rest out

end ECDSAAdd.Entrant.Stair44WalkCuts

end

section

namespace ECDSAAdd.Entrant.StairArchiveNativeRows
open CodecBitSliceVerify StairArchiveGates
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 100000

def chronological (high : Bool) := (List.range 10).map
  (fun q => get integer_load0Trace0In ((if high then 10 else 0)+q))

/-- The literal incumbent's complete encoding program acts on the unmodified chronological
G/S pairs. The byte uses the same eight physical slots for both A and B. -/
theorem stock_code (isA high : Bool) :
    eval ones (Rolling1588.codeEncode isA) (chronological high) = (true, storage (native isA high)) := by
  cases isA <;> cases high <;> decide +kernel

end ECDSAAdd.Entrant.StairArchiveNativeRows

end

section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket SkywalkRails ArchivePortAction
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
attribute [local irreducible] run routed measurementCount body
namespace NativePack270
open ArchiveBoundary270
end NativePack270
end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.WideReference
open Arithmetic MappedCompressed
attribute [local irreducible] run W.compactSkywalkTick

theorem pastOffSpan (i n q:Nat) (bound:i+n≤512) (early:Earlier i q) : q∉wires (span i n) := by
  induction n generalizing i with
  | zero => simp [span,wires]
  | succ n ih =>
    rw [span,wires_append,Finset.mem_union]
    rintro (head|tail)
    · have sub:=W.compactSkywalkTick_support base i (by omega) base_pool_nodup
      exact away (by omega) early (List.mem_toFinset.mp (sub head))
    · exact ih (i+1) (by omega) (earlier_mono (by omega) early) tail

theorem preservePast (i n x p r:Nat) (bound:i+n≤512) (good:Bounds x p) (raw:State)
    (dom:Domain i x p raw) (rOld:r < i) (m:List Bool) :
    let out:=run (span i n) m raw
    out.basis (base r)=raw.basis (base r) ∧ out.basis (base (1028+r))=raw.basis (base (1028+r)) := by
  by_cases old:r+2 ≤ i
  · exact ⟨run_preserves_outside _ _ _ _ (pastOffSpan _ _ _ bound ⟨r,old,Or.inl rfl⟩),
      run_preserves_outside _ _ _ _ (pastOffSpan _ _ _ bound ⟨r,old,Or.inr rfl⟩)⟩
  obtain ⟨ref,same,stage⟩:=dom
  have h1:¬Earlier i (base r) := by
    rintro ⟨k,prev,h|h⟩ <;> simp only [base,Wire] at * <;> omega
  have h2:¬Earlier i (base (1028+r)) := by
    rintro ⟨k,prev,h|h⟩ <;> simp only [base,Wire] at * <;> omega
  have link:=fixed_span i i n (Nat.le_refl _) bound raw ref m same
  have endStage:=full_span i n x p bound good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime ref m stage
  have before:=(W.compactSkywalkStage_fields_iff base _ i (by omega) base_pool_nodup _).mp stage
  have after:=(W.compactSkywalkStage_fields_iff base _ (i+n) bound base_pool_nodup _).mp endStage
  have a:=before.2.2.2.1 r rOld
  have b:=after.2.2.2.1 r (by omega)
  exact ⟨(link.2 _ h1).trans (b.1.trans (a.1.symm.trans (same.2 _ h1).symm)),
    (link.2 _ h2).trans (b.2.trans (a.2.symm.trans (same.2 _ h2).symm))⟩

end ECDSAAdd.Entrant.StairPacket.WideReference

end




section

namespace ECDSAAdd.Entrant.StairPacket.StockCanonicalRow
open Arithmetic ArchivePortAction SkywalkRails IntegerPacket StairArchiveRaw CodecBitSliceVerify StairArchiveTrace
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def key (b:Nat) (z:SkywalkNat.State) (cross:Bool) (trace:List (Bool×Bool)) (q:Nat):Bool:=
  let f:=decide (Shadow.far b 15 z)
  rawBit (read (trace.drop 5)) f (f && afterFlags (decide (z.v<z.u)) (trace.take 5)) (f && cross) q

def Encodes (v:Nat→Bool) (r:Nat):Prop:=∀q:Fin 23,(rawCol q).testBit r=v q
noncomputable def select (v:Nat→Bool):Nat:=by
  classical
  exact if h:∃r<63145,Encodes v r then h.choose else 0
theorem select_spec {v} (h:∃r<63145,Encodes v r):select v<63145 ∧ Encodes v (select v):=by
  classical
  simpa only [select,dif_pos h] using h.choose_spec

theorem frame_key (j:Fin 26) (ps:Ports) (chron:∀i:Fin 20,ps ⟨i,by omega⟩=nativeRawPort j i)
    (r:Nat) (b:Nat) (z:SkywalkNat.State) (g sg cross:Bool) (before out:State)
    (prior:PastFacts j ps b z g sg cross before)
    (kept:∀i:Fin 23,out.basis (ps ⟨i,by omega⟩)=before.basis (ps ⟨i,by omega⟩))
    (frame:Frame ps raw r out):
    Encodes (key b z cross (SkywalkTrace.trace 15 (encode g sg z.u z.v))) r:=by
  intro q
  have same:(rawCol q).testBit r=before.basis (ps ⟨q,by omega⟩):=
    ((congrArg (fun n:Nat=>n.testBit r) (io true true ⟨q,by omega⟩).1).trans (frame ⟨q,by omega⟩).symm).trans (kept q)
  by_cases h:q.val<20
  · have eq:=row_truth j ps chron r z g sg before out prior.records kept frame ⟨q,h⟩
    simpa only [key,rawBit,if_pos h] using eq
  · rcases q with ⟨q,bound⟩
    change ¬q<20 at h
    have cases:q=20 ∨ q=21 ∨ q=22:=by omega
    rcases cases with rfl|rfl|rfl
    · exact same.trans prior.far
    · simpa only [←prior.records] using same.trans prior.suffix
    · exact same.trans prior.crossed

theorem reframe {v r} (limit:r<63145) (eq:Encodes v r) (ps:Ports) (out:State)
    (frame:Frame ps raw r out):Frame ps raw (select v) out:=by
  have ⟨_,selected⟩:=select_spec ⟨r,limit,eq⟩
  intro i
  rw [frame i]
  by_cases old:i.val<23
  · have read:get raw i=rawCol i:=(io true true i).1.symm
    rw [read,eq ⟨i,old⟩,selected ⟨i,old⟩]
  · have empty:get raw i=0:=(blank true true i (by omega)).1
    rw [empty,Nat.zero_testBit,Nat.zero_testBit]
end ECDSAAdd.Entrant.StairPacket.StockCanonicalRow

end

section

namespace ECDSAAdd.Entrant.StairPacket.StockDelayed
open Arithmetic MappedCompressed WideReference Rolling1588.Integer Secp256k1
attribute [local irreducible] run W.compactSkywalkTick
def packs (d:Bool) (i:Nat):Nat→Program
  | 0=>[]
  | n+1=>packAfter base d i ++ packs d (i+1) n

theorem off (d:Bool) (k i n:Nat) (lo:k < i) (hi:i+n≤512):
    Disjoint (wires (packAfter base d k)) (wires (span i n)):=by
  induction n generalizing i with
  | zero=>simp [span,wires]
  | succ n ih=>
    have offPre:=prefix_disjoint_tick base d base_pool_nodup (k+1) i lo (by omega)
    rw [encodePrefix,wires_append] at offPre
    have step:=Disjoint.mono_left (Finset.subset_union_right (s₁:=wires (encodePrefix base d k))) offPre
    have tail:=ih (i+1) (by omega) (by omega)
    rw [span,wires_append,Finset.disjoint_union_right];exact ⟨step,tail⟩

theorem deferred (d:Bool) (i n:Nat) (hi:i+n≤512) (s:State):
    run (compactForward base d i n) [] s=run (packs d i n) [] (run (span i n) [] s):=by
  induction n generalizing i s with
  | zero=>simp only [compactForward,packs,span,run]
  | succ n ih=>
    simp only [compactForward,packs,span,run_append,run_take,List.drop_nil]
    rw [ih (i+1) (by omega),run_disjoint_commute _ _ (off d i (i+1) n (by omega) (by omega))]

theorem window (d:Bool) (x:Nat) (hx0:0<x) (hx:x<p) (i n:Nat) (lo:0 < i) (hi:i+n≤512)
    (s:State) (m:List Bool) (stage:Stage base d x p i s.basis):
    run (Rolling1588TickGap.forward d i n) m (pullState (OB5.sig (i-1)) s)=
      pullState (OB5.sig (i+n-1)) (run (packs d i n) [] (run (span i n) [] s)):=by
  obtain ⟨hp0,odd,cap,cop⟩:=StackOB5.prime_facts x hx0 hx
  rw [Rolling1588TickGap.forward_gen d x hx0 hx n i lo hi s m stage,
    regularForward_eq base d base_pool_nodup StackOB5.historyAbove x p hp0 hx0 odd cap
      (by norm_num [p]) hx cop n i hi s m [] stage,deferred d i n hi]
end ECDSAAdd.Entrant.StairPacket.StockDelayed

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldJourney
open Arithmetic MappedCompressed StairArchiveRelease StairArchiveNativeCut StairArchiveTen
open WindowFieldMask WindowFieldCosts ArchiveFieldScratch StairArchiveInactive
attribute [local irreducible] run measurementCount StairArchiveInactive.packet fieldHook
def joinTapes (P : Program) (m n : List Bool) : List Bool :=
  (m++List.replicate (measurementCount P) false).take (measurementCount P) ++ n
theorem joined (P Q : Program) (m n : List Bool) (s : State) :
    run (P++Q) (joinTapes P m n) s=run Q n (run P m s) := by
  let padded := (m++List.replicate (measurementCount P) false).take (measurementCount P)
  have len : padded.length = measurementCount P := by simp [padded]
  rw [run_append]
  change run Q ((padded++n).drop _) (run P ((padded++n).take _) s)=_
  rw [←len,List.take_left,List.drop_left]
  exact congrArg (run Q n) (TrimSquare.run_padTake P m _ s rfl)
def referenceLeg (d : Bool) : Leg→ Program
  | .native j n => group d j n
  | .paired j => first j (!d) ++ second j (!d)
def legTape (d : Bool) (m : List Bool) : Leg → List Bool
  | .native _ _ => m
  | .paired j => joinTapes (first j (!d)) (tapeA j (!d) m) (tapeB j (!d) m)
def referenceTape0 (d : Bool) : List Leg → List Bool → List Bool
  | [],_ => []
  | l::ls,m => joinTapes (referenceLeg d l) (legTape d m l) (referenceTape0 d ls (nextTape d l m))
/-- the reference tape of the record run, seen from the actual tape `m` of the field group. -/
def referenceTape (d : Bool) (ls : List Leg) (m : List Bool) : List Bool :=
  referenceTape0 d ls (WindowFieldCosts.cellTape d m)

set_option maxRecDepth 8000
set_option maxHeartbeats 900000
private theorem shape' (d : Bool) (p : Nat→Program) : PacketSequence.program d p 1 84 =
  let seq := PacketSequence.program d p
  if d then seq 1 9 ++ ((p 10 ++ p 11) ++ (seq 12 1 ++ ((p 13 ++ p 14) ++ (seq 15 1 ++ ((p 16 ++ p 17) ++ (seq 18 1 ++ ((p 19 ++ p 20) ++ (seq 21 1 ++ ((p 22 ++ p 23) ++ (seq 24 1 ++ ((p 25 ++ p 26) ++ (seq 27 1 ++ ((p 28 ++ p 29) ++ (seq 30 1 ++ ((p 31 ++ p 32) ++ (seq 33 2 ++ ((p 35 ++ p 36) ++ (seq 37 2 ++ ((p 39 ++ p 40) ++ (seq 41 2 ++ ((p 43 ++ p 44) ++ (seq 45 2 ++ ((p 47 ++ p 48) ++ (seq 49 2 ++ ((p 51 ++ p 52) ++ (seq 53 2 ++ ((p 55 ++ p 56) ++ (seq 57 2 ++ ((p 59 ++ p 60) ++ (seq 61 2 ++ ((p 63 ++ p 64) ++ (seq 65 2 ++ ((p 67 ++ p 68) ++ (seq 69 2 ++ ((p 71 ++ p 72) ++ (seq 73 1 ++ ((p 74 ++ p 75) ++ (seq 76 1 ++ ((p 77 ++ p 78) ++ (seq 79 1 ++ ((p 80 ++ p 81) ++ (seq 82 1 ++ ((p 83 ++ p 84) ++ [])))))))))))))))))))))))))))))))))))))))))))
  else (p 84 ++ p 83) ++ (seq 82 1 ++ ((p 81 ++ p 80) ++ (seq 79 1 ++ ((p 78 ++ p 77) ++ (seq 76 1 ++ ((p 75 ++ p 74) ++ (seq 73 1 ++ ((p 72 ++ p 71) ++ (seq 69 2 ++ ((p 68 ++ p 67) ++ (seq 65 2 ++ ((p 64 ++ p 63) ++ (seq 61 2 ++ ((p 60 ++ p 59) ++ (seq 57 2 ++ ((p 56 ++ p 55) ++ (seq 53 2 ++ ((p 52 ++ p 51) ++ (seq 49 2 ++ ((p 48 ++ p 47) ++ (seq 45 2 ++ ((p 44 ++ p 43) ++ (seq 41 2 ++ ((p 40 ++ p 39) ++ (seq 37 2 ++ ((p 36 ++ p 35) ++ (seq 33 2 ++ ((p 32 ++ p 31) ++ (seq 30 1 ++ ((p 29 ++ p 28) ++ (seq 27 1 ++ ((p 26 ++ p 25) ++ (seq 24 1 ++ ((p 23 ++ p 22) ++ (seq 21 1 ++ ((p 20 ++ p 19) ++ (seq 18 1 ++ ((p 17 ++ p 16) ++ (seq 15 1 ++ ((p 14 ++ p 13) ++ (seq 12 1 ++ ((p 11 ++ p 10) ++ (seq 1 9 ++ []))))))))))))))))))))))))))))))))))))))))))) := by
  cases d <;> simp [PacketSequence.program,List.append_assoc]
end ECDSAAdd.Entrant.StairPacket.WindowFieldJourney

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowParityDirty
abbrev Hops := List (Wire×Wire)
/-- Each step adds previous carry times a control into a borrowed bit.
The identical gate on exit restores its original value. -/
def chain (src last target : Wire) : Hops→Program
  | [] => [.CCX src last target]
  | (c,b)::xs => [.CCX src c b] ++ chain b last target xs ++ [.CCX src c b]
def mcx (a b src last t : Wire) (xs : Hops) :=
  chain src last t xs ++ ([Instr.CCX a b src] ++ (chain src last t xs ++ [Instr.CCX a b src]))
inductive Aff where
  | x (dst : Wire)
  | cx (src dst : Wire)
  deriving DecidableEq
def gate : Aff→Instr
  | .x w => .X w
  | .cx c w => .CX c w
end ECDSAAdd.Entrant.StairPacket.WindowParityDirty
namespace ECDSAAdd.Entrant.StairPacket.WindowFieldParity
open Arithmetic MappedCompressed WindowParityDirty
def region : Program := []
def site (j i : Nat) := OB5.sig 511 (NewHistory5.payloadWire base (8*j+i))
def other (j : Nat) := if j=43 then 47 else 43
def port (j q : Nat) : Wire :=
  if q<16 then site j q else if q=16 then FrontierEntry1591Field.host else site (other j) (q-17)
def bankCorrection (j : Nat) := renameProgram (port j) region
def correction := bankCorrection 10 ++ (bankCorrection 13 ++ (bankCorrection 16 ++ (bankCorrection 19 ++ (bankCorrection 22 ++ (bankCorrection 25 ++ (bankCorrection 28 ++ (bankCorrection 31 ++ (bankCorrection 35 ++ (bankCorrection 39 ++ (bankCorrection 43 ++ (bankCorrection 47 ++ (bankCorrection 51 ++ (bankCorrection 55 ++ (bankCorrection 59 ++ (bankCorrection 63 ++ (bankCorrection 67 ++ (bankCorrection 71 ++ (bankCorrection 74 ++ (bankCorrection 77 ++ (bankCorrection 80 ++ (bankCorrection 83)))))))))))))))))))))
def setup := StairSchedule.paritySetup ++ correction
end ECDSAAdd.Entrant.StairPacket.WindowFieldParity

end

section

namespace ECDSAAdd.Entrant.Stair44DivTerm
open ECDSAAdd Arithmetic MappedCompressed Secp256k1 OB5
open Rolling1588.Integer
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] run wires measurementCount Rolling1588.forward Rolling1588.reverse Rolling1588.Integer.forward regularForward

theorem key510 (x : Nat) (hx0 : 0 < x) (hx : x < p) (a u : State)
    (stage : Rolling1588.Integer.Stage base false x p 508 a.basis) (r2 : List Bool)
    (hu : ∀ q ∈ skywalkPoolWires base, u.basis q =
      (run (((W.repairedTick base 508 ++ W.repairedTick base 509) ++ W.repairedTick base 510) ++
        Rolling1588.Integer.packAfter base false 510) r2 a).basis q)
    (r : List Bool) :
    run Z1 r (pullState (sig 510) u) = run Y r (pullState (sig 510) u) := by
  obtain ⟨hp0,hpo,hp,cop⟩ := StackOB5.prime_facts x hx0 hx
  have hgap : p+2^32 ≤ 2^256 := by norm_num [p]
  have pool : ∀ q∈sitesT8,q∈(skywalkPoolWires base).toFinset :=
    fun q hq => List.mem_toFinset.mpr (sitesT8_pool q hq)
  have dec : wires (Rolling1588.Integer.decodeBefore base false 510)⊆(skywalkPoolWires base).toFinset := by
    have d := (History5.pack_support5 base 510 (by omega)).2.trans (History5.integerSites5_pool base)
    rw [←Rolling1588.Integer.decodeBefore_support_eq base false 510] at d
    exact d
  have hB : wires (Rolling1588.Integer.decodeBefore base false 510 ++ tickMR8)⊆(skywalkPoolWires base).toFinset := by
    rw [wires_append,Finset.union_subset_iff]
    exact ⟨dec,fun q hq => pool q (List.mem_toFinset.mp (tickMR8_wires hq))⟩
  have u10 := Rolling1588.Integer.untick_pool base false base_pool_nodup 510 (by omega)
  have u9 := Rolling1588.Integer.untick_pool base false base_pool_nodup 509 (by omega)
  rw [Rolling1588.Integer.decode509 false,List.nil_append] at u9
  have u8 := Rolling1588.Integer.untick_pool base false base_pool_nodup 508 (by omega)
  rw [Rolling1588.Integer.decode508 false,List.nil_append] at u8
  have hO : wires (Rolling1588.Integer.decodeBefore base false 510 ++ ((W.ReverseCarry.compactReceiverTick base 510 ++
      W.ReverseCarry.compactReceiverTick base 509) ++
      W.ReverseCarry.compactReceiverTick base 508))⊆(skywalkPoolWires base).toFinset := by
    rw [←List.append_assoc,←List.append_assoc,wires_append,wires_append,Finset.union_subset_iff,
      Finset.union_subset_iff]
    exact ⟨⟨u10,u9⟩,u8⟩
  have inner (r : List Bool) :
      run (Rolling1588.Integer.decodeBefore base false 510 ++ tickMR8) r u=
        run (Rolling1588.Integer.decodeBefore base false 510 ++ ((W.ReverseCarry.compactReceiverTick base 510 ++
          W.ReverseCarry.compactReceiverTick base 509) ++
          W.ReverseCarry.compactReceiverTick base 508)) r u :=
    Stack5.local_replace _ _ _ hB hO u _ r r
      (fun q hq => hu q (List.mem_toFinset.mp hq))
      (Rolling1588.Integer.blockN_eq_new false x hx0 hx a stage r2 r)
  have s9 := (Rolling1588.Integer.step_spec base false base_pool_nodup StackOB5.historyAbove x p 508 hp0 hx0 hpo hp hgap hx
    cop (by omega) a [] stage).2
  simp only [Rolling1588.Integer.pack508 false,List.append_nil] at s9
  obtain ⟨b8,hb8⟩ : ∃ b8 : State,run (W.repairedTick base 508) [] a=b8 := ⟨_,rfl⟩
  rw [hb8] at s9
  have s10 := (Rolling1588.Integer.step_spec base false base_pool_nodup StackOB5.historyAbove x p 509 hp0 hx0 hpo hp hgap hx
    cop (by omega) b8 [] s9).2
  simp only [Rolling1588.Integer.pack509 false,List.append_nil] at s10
  obtain ⟨b9,hb9⟩ : ∃ b9 : State,run (W.repairedTick base 509) [] b8=b9 := ⟨_,rfl⟩
  rw [hb9] at s10
  have rawE : run (((W.repairedTick base 508 ++ W.repairedTick base 509) ++ W.repairedTick base 510) ++
      Rolling1588.Integer.packAfter base false 510) [] a=
        run (W.repairedTick base 510 ++ Rolling1588.Integer.packAfter base false 510) [] b9 := by
    rw [←hb9,←hb8]
    simp only [List.append_assoc,run_append,List.take_nil,List.drop_nil]
  have hu' : ∀ q∈skywalkPoolWires base,
      u.basis q=(run (W.repairedTick base 510 ++ Rolling1588.Integer.packAfter base false 510) [] b9).basis q := by
    intro q hq
    rw [hu q hq,←rawE]
    exact congrFun (run_basis_records _ a a r2 [] rfl) q
  have z10 := Rolling1588.Integer.stage_zero false x 510 (by omega) b9.basis s10
  have z9 := Rolling1588.Integer.stage_zero false x 509 (by omega) b8.basis s9
  have c9 := Rolling1588.Integer.stage_zero_gen false x 508 509 (by omega) (by omega) a.basis stage
  have c10 := Rolling1588.Integer.stage_zero_gen false x 508 510 (by omega) (by omega) a.basis stage
  have rt10 (r1 : List Bool) := Rolling1588.Integer.oneStep_roundtrip base false base_pool_nodup x p 510 hp0 hx0 hpo hp hgap hx
    cop (by omega) b9 s10 [] r1
  have rt9 (r1 : List Bool) := Rolling1588.Integer.oneStep_roundtrip base false base_pool_nodup x p 509 hp0 hx0 hpo hp hgap hx
    cop (by omega) b8 s9 [] r1
  simp only [Rolling1588.Integer.decode509 false,Rolling1588.Integer.pack509 false,List.nil_append,List.append_nil,hb9] at rt9
  have rt8 (r1 : List Bool) := Rolling1588.Integer.oneStep_roundtrip base false base_pool_nodup x p 508 hp0 hx0 hpo hp hgap hx
    cop (by omega) a stage [] r1
  simp only [Rolling1588.Integer.decode508 false,Rolling1588.Integer.pack508 false,List.nil_append,List.append_nil,hb8] at rt8
  have rn10 := (renameProgram_counts (sig 510)
    (Rolling1588.Integer.decodeBefore base false 510 ++ W.ReverseCarry.compactReceiverTick base 510)).2
  have rn9 := (renameProgram_counts (sig 509) (W.ReverseCarry.compactReceiverTick base 509)).2
  show run (renameProgram (sig 510) (Rolling1588.Integer.decodeBefore base false 510 ++ tickMR8)) r (pullState (sig 510) u)=
        run ((renameProgram (sig 510) (Rolling1588.Integer.decodeBefore base false 510 ++
            W.ReverseCarry.compactReceiverTick base 510) ++
          renameProgram (sig 509) (W.ReverseCarry.compactReceiverTick base 509)) ++
          renameProgram (sig 508) (W.ReverseCarry.compactReceiverTick base 508)) r
          (pullState (sig 510) u)
  rw [OB5.run_rename 510 (by omega),inner r]
  have e : Rolling1588.Integer.decodeBefore base false 510 ++ ((W.ReverseCarry.compactReceiverTick base 510 ++
      W.ReverseCarry.compactReceiverTick base 509) ++ W.ReverseCarry.compactReceiverTick base 508)=
      ((Rolling1588.Integer.decodeBefore base false 510 ++ W.ReverseCarry.compactReceiverTick base 510) ++
        W.ReverseCarry.compactReceiverTick base 509) ++ W.ReverseCarry.compactReceiverTick base 508 := by
    simp only [List.append_assoc]
  rw [e,Rolling1588.Integer.run_append3,Rolling1588.Integer.run_append3,rn10,rn9]
  obtain ⟨r1,hr1⟩ : ∃ r1 : List Bool,r.take (measurementCount (Rolling1588.Integer.decodeBefore base false 510 ++
    W.ReverseCarry.compactReceiverTick base 510))=r1 := ⟨_,rfl⟩
  obtain ⟨r3,hr3⟩ : ∃ r3 : List Bool,(r.drop (measurementCount (Rolling1588.Integer.decodeBefore base false 510 ++
    W.ReverseCarry.compactReceiverTick base 510))).take
      (measurementCount (W.ReverseCarry.compactReceiverTick base 509))=r3 := ⟨_,rfl⟩
  obtain ⟨r5,hr5⟩ : ∃ r5 : List Bool,r.drop (measurementCount (Rolling1588.Integer.decodeBefore base false 510 ++
    W.ReverseCarry.compactReceiverTick base 510)+
      measurementCount (W.ReverseCarry.compactReceiverTick base 509))=r5 := ⟨_,rfl⟩
  rw [hr1,hr3,hr5,OB5.run_rename 510 (by omega)]
  have a1 := OB5.pool_agree _ u10 r1 u _ hu'
  rw [rt10 r1] at a1
  have a2 := OB5.pool_agree _ u9 r3 _ _ a1
  rw [rt9 r3] at a2
  have a3 := OB5.pool_agree _ u8 r5 _ _ a2
  rw [rt8 r5] at a3
  have v1c : (run (Rolling1588.Integer.decodeBefore base false 510 ++ W.ReverseCarry.compactReceiverTick base 510) r1 u).basis
      (base (1028+510))=false :=
    (a1 _ (OB5.base_pool _ (by omega))).trans z10.1
  have v1d : 257 ≤ 510 → (run (Rolling1588.Integer.decodeBefore base false 510 ++ W.ReverseCarry.compactReceiverTick base 510) r1 u).basis
      (base (2053-510))=false :=
    fun big => (a1 _ (OB5.base_pool _ (by omega))).trans (z10.2 big)
  rw [←OB5.pull_step 510 (by omega) _ v1c v1d,OB5.run_rename 509 (by omega)]
  have v2c : (run (W.ReverseCarry.compactReceiverTick base 509) r3
      (run (Rolling1588.Integer.decodeBefore base false 510 ++ W.ReverseCarry.compactReceiverTick base 510) r1 u)).basis
      (base (1028+509))=false :=
    (a2 _ (OB5.base_pool _ (by omega))).trans z9.1
  have v2d : 257 ≤ 509 → (run (W.ReverseCarry.compactReceiverTick base 509) r3
      (run (Rolling1588.Integer.decodeBefore base false 510 ++ W.ReverseCarry.compactReceiverTick base 510) r1 u)).basis
      (base (2053-509))=false :=
    fun big => (a2 _ (OB5.base_pool _ (by omega))).trans (z9.2 big)
  rw [←OB5.pull_step 509 (by omega) _ v2c v2d,OB5.run_rename 508 (by omega)]
  have p9 := OB5.pull_step 509 (by omega) _
    ((a3 _ (OB5.base_pool _ (by omega))).trans c9.1)
    (fun big => (a3 _ (OB5.base_pool _ (by omega))).trans (c9.2 big))
  have p10 := OB5.pull_step 510 (by omega) _
    ((a3 _ (OB5.base_pool _ (by omega))).trans c10.1)
    (fun big => (a3 _ (OB5.base_pool _ (by omega))).trans (c10.2 big))
  exact (p9.trans p10).symm

end ECDSAAdd.Entrant.Stair44DivTerm

end

section

namespace ECDSAAdd.Entrant.Stair44DivisionCut
open ECDSAAdd Arithmetic MappedCompressed Secp256k1
open StairField13V3 StairConcreteAssembly
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
attribute [local irreducible] run wires renameProgram

def beforeClose (pr : StairSchedule.StairPrimitives) (h : StairHostsSchedule.HostPlan) :=
  renameProgram Rolling1588Lifetime.phaseHost (StairSchedule.firstPhase pr) ++
    StairHostsSchedule.entryFieldHosted pr h

theorem selected (pr : StairSchedule.StairPrimitives) (h : StairHostsSchedule.HostPlan) :
    (((entryPieces pr h).take 24).map Piece.H).flatten = beforeClose pr h := by
  simp only [entryPieces,List.take_succ_cons,List.take_zero,groupSlot,firstSlot,lowCommon,common,
    List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,beforeClose,
    StairHostsSchedule.entryFieldHosted,StairHostsSchedule.entryLowPrefix,StairHostsSchedule.entryTailPrefix,
    StairHostsSchedule.entryLowSuffix,StairHostsSchedule.entryTailSuffix,fieldRename_append,rename_append,List.append_assoc]

theorem logical (h : StairHostsSchedule.HostPlan) :
    (((entryPieces checkpointPrimitives h).take 24).map Piece.L).flatten =
      StairLoanField7Cores.entrySelectedArithmeticFor StairConcrete.bestLoans := by
  simp only [entryPieces,List.take_succ_cons,List.take_zero,groupSlot,firstSlot,lowCommon,common,
    List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,
    StairLoanField7Cores.entrySelectedArithmeticFor,StairSchedule.entryFieldHosted,
    StairSchedule.entryLowPrefix,StairSchedule.entryTailPrefix,StairSchedule.entryLowSuffix,
    StairSchedule.entryTailSuffix,fieldRename_append,rename_append,List.append_assoc]

theorem reference {t : State} (F : EntryFrame t) (m : List Bool) :
    run (beforeClose checkpointPrimitives hostPlan) m t =
      run (StairLoanRecordSupport.entryFieldHostedShape StairConcrete.bestLoans) []
        (run (Rolling1588.firstPhase true) [] t) := by
  have bridge := Stair44HostedCut.entry 24 t ⟨F⟩ m
  change run (((entryPieces checkpointPrimitives hostPlan).take 24).map Piece.H).flatten m t =
    run (((entryPieces checkpointPrimitives hostPlan).take 24).map Piece.L).flatten m t at bridge
  rw [selected,logical] at bridge
  have core := StairLoanField7RR.entryCoreR_best StairOpenWiring.half760 StairOpenWiring.entryPlans t ⟨F⟩ m []
  rw [bridge,core,StairLoanField7Cores.entryReferenceArithmeticFor,run_append]
  simp only [List.take_nil,List.drop_nil]
  rw [StairLoanField7Values.first_phase_hosted true F.sharedNodup F.historyAbove F.x _ F.x_pos F.x_lt
    t [] (StairField13V3Clean.entryInput F)]

theorem pool {t : State} (F : EntryFrame t) (m : List Bool) :
    let z := run (beforeClose checkpointPrimitives hostPlan) m t
    let y := run (Rolling1588.firstPhase false) [] t
    z.phase=y.phase ∧ ∀q∈skywalkPoolWires base,z.basis q=y.basis q := by
  rw [reference F]
  have r := StairLoanRecordKernel.shape_entry_boundary StairOpenWiring.half760 F.sharedNodup F.historyAbove
    F.selectorsAway F.transcript F.x F.Y F.x_pos F.x_lt F.source t [] [] F.input F.selectorG_zero
    F.selectorS_zero F.phase F.outsideNumerator F.numerator
  refine ⟨r.1,fun q hq => r.2.2 q (FrontierEntry1591Kernel.pool_away_numerator q hq)⟩

end ECDSAAdd.Entrant.Stair44DivisionCut

end

section

namespace ECDSAAdd.Entrant.Stair44MultiplyCut
open Arithmetic MappedCompressed Secp256k1
open StairConcreteAssembly StairField13V3 StairField13V3Clean
open StairField2V3Replay StairField2V3Delta StairField2V3Couple StairField2V3Entry
open StairField2V3ExitPlan StairField2V3ExitPlanR StairField2V3Final
open StairLoanField7Transport StairLoanField7R StairLoanExitReachX
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
attribute [local irreducible] run wires renameProgram

def lastRows := (XS21 ++ grpFL StairConcrete.bestLoans 0 1 84) ++ lowTail

private theorem reached (k x : Nat) :
    ∃ Q, CRel (XPreX k x) (RowRelL k x 87 (YFL StairConcrete.bestLoans)) lastRows Q := by
  obtain ⟨Q,h⟩ := rch21 k x (StairOpenWiring.exitPlans k x) StairOpenWiring.half760
  have next := sharedL k x 87 (grpFL StairConcrete.bestLoans 0 1 84) ZE
    (away_of_sub _ _ _ exitGroupSub_best.2.2.2.2.2 (grpF_away 87 (by decide) 1 84 (by decide)))
  exact ⟨_,crel_append (crel_append h next)
    (sharedL k x 87 lowTail (ZE ++ grpFL StairConcrete.bestLoans 0 1 84) low_away)⟩

theorem recover (k x : Nat) (u : State) (hp : ExitMiddleX k x u) (rows unpack : List Bool) :
    let a := run (closeSel cp) unpack (run lastRows rows u)
    ∃ (s1 : State) (enc : List Bool),
      W.CompactSkywalkStage base (SkywalkRails.encode false false (x:Int) (p:Int)) 1 s1.basis ∧
      pullState Rolling1588Lifetime.phaseHost a = run (Rolling1588TickGap.forward true 1 424) enc s1 := by
  obtain ⟨Q,h⟩ := reached k x
  obtain ⟨old,rel,ref⟩ := h u u ⟨hp,rfl⟩ rows
  have ordinary := (exitReachTransportR_best StairOpenWiring.half760 k x).f _ ref
  obtain ⟨t0,c,adm,eq⟩ := StairField2V3ExitRecClose.closeRec_of
    StairField2V3JuncSel2.ExtraSel StairField2V3JuncSel2.extraSel_genuine k x _ ordinary
  rw [eq] at rel
  have before := relX_unique x 87 _ _ _ rel (StairField2V3JuncSel2.junc x t0 adm [] c)
  have back := StairField2V3JuncSel2.firstTrip_sel x t0 adm [] unpack
  dsimp only
  rw [before,back]
  exact adm.2.2.2

def beforeClose (h : StairHostsSchedule.HostPlan) :=
  exitReferenceOpening ++ StairHostsSchedule.exitFieldHosted cp h

theorem selected (k : Nat) (h : StairHostsSchedule.HostPlan) :
    (((exitPieces cp h k).take 24).map Piece.H).flatten = beforeClose h := by
  simp only [exitPieces,List.take_succ_cons,List.take_zero,groupSlot,firstSlot,lowCommon,common,
    List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,beforeClose,
    exitReferenceOpening,StairHostsSchedule.exitFieldHosted,StairHostsSchedule.exitLowPrefix,
    StairHostsSchedule.exitHeadPrefix,StairHostsSchedule.exitLowSuffix,StairHostsSchedule.exitHeadSuffix,
    StairHostsSchedule.hostedEndpoint,fieldRename_append,rename_append,List.append_assoc]

theorem logical (k : Nat) :
    (((exitPieces cp hostPlan k).take 24).map Piece.L).flatten = exitReferenceOpening ++ lastRows := by
  change cut (xps k) 24=_
  rw [cut_succ (xps k) 23 (xL k 23 (by decide)),xcut23]
  change (exitReferenceOpening ++ XS23) ++ StairSchedule.fieldRename (Rolling1588.placedFirstPacket false)=_
  simp only [XS23,lastRows,lowTail,fieldRename_append,List.append_assoc]

theorem pool (k : Nat) {t : State} (F : ExitFrame k t) (m tail : List Bool) :
    let a := run (closeSel cp) tail (run (beforeClose hostPlan) m t)
    ∃ (s1 : State) (enc : List Bool),
      W.CompactSkywalkStage base (SkywalkRails.encode false false (F.x:Int) (p:Int)) 1 s1.basis ∧
      pullState Rolling1588Lifetime.phaseHost a = run (Rolling1588TickGap.forward true 1 424) enc s1 := by
  have bridge := Stair44HostedCut.exit k 24 t ⟨F⟩ m
  change run (((exitPieces cp hostPlan k).take 24).map Piece.H).flatten m t =
    run (((exitPieces cp hostPlan k).take 24).map Piece.L).flatten m t at bridge
  rw [selected,logical,run_append exitReferenceOpening lastRows] at bridge
  dsimp only
  rw [bridge]
  exact recover k F.x _ ⟨t,F,rfl,_,rfl⟩ _ tail
end ECDSAAdd.Entrant.Stair44MultiplyCut

end

section

namespace ECDSAAdd.Entrant.Stair44PlacedHead
open Arithmetic MappedCompressed Secp256k1 Baselines ControlledPointLayout CompressedPointDialog
  CompressedAllocation CompressedFieldSupport EntryFuse EntryFuseFinite FlagEntry ParityUniform ParityEven Stair44PointMap
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] run measurementCount

def plain (kx ky : Fp) := OddOuterBridge.plainOdd kx ky
def routed (kx ky : Fp) := OddOuterBridge.routedOdd kx ky

theorem unpull (f : Equiv.Perm Wire) (s : State) : pullState f.symm (pullState f s)=s := by
  apply State.extensionality
  · rfl
  · funext q; exact congrArg s.basis (f.apply_symm_apply q)

theorem encoded_head (X Y kx ky : Fp) (s : State) (m : List Bool)
    (hx : regValue layout.point.x s.basis=X.val) (hy : regValue layout.point.y s.basis=Y.val)
    (clean : regValue layout.dialogPool s.basis=0) :
    let flag := if s.basis layout.core.generic then decide (EntryFuseArithmetic.prime ≤ X.val+kx.val) else false
    let initial := put s (pkW layout) flag
    run (routed kx ky) m (pullState outer.symm initial)=pullState integerFirst.symm (run (plain kx ky) m initial) :=
  OddOuterBridge.encoded_head_odd X Y kx ky s m hx hy clean
    (fun sY mX xc pc => Stair44OuterX.execute X kx sY mX xc pc)

theorem cleanInteger (s : State) (hc : regValue layout.dialogPool s.basis=0) : pullState integerFirst s=s := by
  let pairs : List (Wire × Wire) := [(4835,4615),(4837,4616),(4836,4629)]
  have members : ∀ab∈pairs,ab.1∈layout.dialogPool ∧ ab.2∈layout.dialogPool := by decide +kernel
  apply (clean_chain pairs id s s (fun ab hab => ⟨(regValue_zero _ _).mp hc _ (members ab hab).1,
    (regValue_zero _ _).mp hc _ (members ab hab).2⟩)).mpr
  rfl

theorem encodedTick (s : State) (m : List Bool) (hc : regValue layout.dialogPool s.basis=0) :
    run (renameProgram integerFirst (E1QubitPlacement.tickF layout)) m s=
    pullState integerFirst.symm (run (E1QubitPlacement.tickF layout) m s) := by
  have e := congrArg (pullState integerFirst.symm)
    (run_rename integerFirst integerFirst.injective (E1QubitPlacement.tickF layout) m s)
  rw [unpull,cleanInteger s hc] at e
  exact e

end ECDSAAdd.Entrant.Stair44PlacedHead

end

section

namespace ECDSAAdd.Entrant.Stair44WalkCuts
open Arithmetic MappedCompressed Stair44WalkMap
set_option maxRecDepth 8000
attribute [local irreducible] run wires Rolling1588.reverse Rolling1588TickGap.forward
  Rolling1588.Integer.regularForward Rolling1588.Integer.regularReverse measurementCount
  Rolling1588.Integer.reverse Stair44WalkRun.backward

theorem early514 (d : Bool) (x p : Nat) (s : State)
    (hs : Rolling1588.Integer.Stage base d x p 16 s.basis) : s.basis (base 514)=false := by
  obtain ⟨raw,hraw,bits⟩ := hs
  rw [congrFun bits _, Rolling1588.Integer.encodePrefix_index base d 3]
  have far : base 514 ∉ wires (Rolling1588.allEncode base d 3) := by
    intro used
    have h := List.mem_toFinset.mp (Rolling1588.allEncode_history_support base d 3 (by decide) used)
    rcases List.mem_append.mp h with a|a
    all_goals obtain ⟨t,ht,et⟩ := List.mem_map.mp a
    all_goals have r := List.mem_range'_1.mp ht
    all_goals have e := Nat.add_right_cancel et
    all_goals omega
  rw [run_preserves_outside _ [] raw _ far]
  have exp := (W.compactSkywalkStage_fields_iff base _ 16 (by decide) base_pool_nodup raw.basis).mp hraw
  exact (exp.2.2.2.2.1 256 (by decide) (by decide)).1

theorem backward_start (d : Bool) (a x : Nat) (atCut : 16+a ∈ [425,505,506])
    (hx0 : 0<x) (hx : x<p) (s v : State) (enc m : List Bool)
    (hs : Rolling1588.Integer.Stage base d x p 16 s.basis)
    (agree : ∀q ∈ skywalkPoolWires base,v.basis q=(run (Rolling1588.Integer.regularForward base d 16 a) enc s).basis q) :
    let t := pullState (OB5.sig (16+a-1)) v
    pullState first (run (Stair44WalkRun.backward d a) m t) = run (Rolling1588.reverse d 1 (15+a)) m t := by
  let i := 16+a
  have bound : 16+a ≤ 506 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at atCut; omega
  let raw := run (Rolling1588.Integer.regularForward base d 16 a) enc s
  let t := pullState (OB5.sig (i-1)) v
  let ref := pullState (OB5.sig (i-1)) raw
  obtain ⟨hp0,hpo,hp,cop⟩ := StackOB5.prime_facts x hx0 hx
  have stage := (Rolling1588.Integer.regularForward_spec base d base_pool_nodup StackOB5.historyAbove x p
    16 a hp0 hx0 hpo hp (by norm_num [p]) hx cop (by omega) s enc hs).2
  have flags := Stair44WalkExit.ready d i x p atCut hp0 hpo raw stage
  have inpool : ∀ j∈[425,505,506], ∀ q∈base 514 :: Stair44WalkExit.atExit,
      OB5.sig (j-1) q ∈ skywalkPoolWires base := by decide +kernel
  have same (q : Wire) (hq : q∈base 514 :: Stair44WalkExit.atExit) : t.basis q=ref.basis q :=
    agree _ (inpool _ atCut _ hq)
  have stock := Rolling1588TickGap.forward_gen d x hx0 hx a 16 (by decide) (by omega) s enc hs
  have eqn : run (Rolling1588TickGap.forward d 16 a) enc (pullState (OB5.sig 15) s) = ref := stock
  have bit := run_preserves_outside _ enc (pullState (OB5.sig 15) s) _ (Stair44WalkSites.idle514 d 16 a (by decide) bound).1
  rw [eqn] at bit
  have sig : OB5.sig 15 (base 514)=base 514 := by decide
  have t514 : t.basis (base 514)=false := (same _ (List.mem_cons_self)).trans (bit.trans (by simpa only [pullState,sig] using early514 d x p s hs))
  have fix := release t (fun q hq => (same q (List.mem_cons_of_mem _ hq)).trans (flags q hq)) t514
  exact Stair44WalkRun.backward_run d a x (by omega) hx0 hx s v t enc m hs agree fix

private theorem fsplit (d : Bool) (i n m : Nat) :
    Rolling1588.Integer.regularForward base d i (n+m) =
    Rolling1588.Integer.regularForward base d i n ++ Rolling1588.Integer.regularForward base d (i+n) m := by
  induction n generalizing i with
  | zero => simp [Rolling1588.Integer.regularForward]
  | succ n ih =>
    simp only [Nat.succ_add,Rolling1588.Integer.regularForward,List.append_assoc]
    rw [ih]
    rw [show i+(n+1)=i+1+n by omega]

theorem start16 (d : Bool) (x : Nat) (hx0 : 0<x) (hx : x<p) (s : State) (enc : List Bool)
    (hs : Rolling1588.Integer.Stage base d x p 1 s.basis) :
    Rolling1588.Integer.Stage base d x p 16 (run (Rolling1588.Integer.regularForward base d 1 15) enc s).basis := by
  obtain ⟨hp0,hpo,hp,cop⟩ := StackOB5.prime_facts x hx0 hx
  exact (Rolling1588.Integer.regularForward_spec base d base_pool_nodup StackOB5.historyAbove x p
    1 15 hp0 hx0 hpo hp (by norm_num [p]) hx cop (by decide) s enc hs).2

theorem decompose (d : Bool) (i n a : Nat) (s : State) (enc : List Bool) :
    let pr := Rolling1588.Integer.regularForward base d i n
    let late := Rolling1588.Integer.regularForward base d (i+n) a
    run (Rolling1588.Integer.regularForward base d i (n+a)) enc s =
      run late (enc.drop (measurementCount pr)) (run pr (enc.take (measurementCount pr)) s) := by
  rw [fsplit d i n a]
  exact run_append _ _ _ _

theorem restore_raw (d : Bool) (a x : Nat) (atCut : 16+a ∈ [425,505,506])
    (hx0 : 0<x) (hx : x<p) (s v : State) (enc m : List Bool)
    (hs : Rolling1588.Integer.Stage base d x p 1 s.basis)
    (agree : ∀q ∈ skywalkPoolWires base,v.basis q=(run (Rolling1588.Integer.regularForward base d 1 (15+a)) enc s).basis q) :
    let t := pullState (OB5.sig (16+a-1)) v
    ∀q∈skywalkPoolWires base,(run (Rolling1588.reverse d 1 (15+a)) m t).basis q=s.basis q := by
  have bound : 1+(15+a)≤512 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at atCut; omega
  have r := Rolling1588.Integer.reverse_gen d x hx0 hx (15+a) 1 (by decide) bound s enc v m hs agree
  rw [Rolling1588.Integer.reverse_eq_packets] at r
  change ∀q∈skywalkPoolWires base,(run (Rolling1588.reverse d 1 (15+a)) m (pullState (OB5.sig (16+a-1)) v)).basis q=s.basis q
  rw [show 16+a-1=1+(15+a)-1 by omega,r.1]
  intro q hq
  change (run _ _ _).basis (OB5.sig 0 q)=_
  rw [OB5.sig_zero]
  exact r.2 q hq

end ECDSAAdd.Entrant.Stair44WalkCuts

end

section

namespace ECDSAAdd.Entrant.StairPacket.StockArchiveByte
open Arithmetic Rolling1588 StairArchiveRows StairArchiveHandoff StairArchiveNativeRows StairArchiveRaw CodecBitSliceVerify ArchiveFieldScratch
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000
theorem geom (d:Bool):wires (codeEncode d)=Finset.range 10:=by cases d <;> decide +kernel
private theorem cols (hi:Bool):∀q:Fin 10,get (chronological hi) q=rawCol ((if hi then 10 else 0)+q.val):=by
  cases hi <;> decide +kernel
theorem run_byte (d hi:Bool) (row:Nat) (hr:row<63145) (f:Fin 10→Wire) (inj:Function.Injective f)
    (s:State) (m:List Bool)
    (data:∀q:Fin 10,s.basis (f q)=(rawCol ((if hi then 10 else 0)+q.val)).testBit row):
    (run (codeEncodeAt d f) m s).phase=s.phase ∧ ∀q:Fin 10,
      (run (codeEncodeAt d f) m s).basis (f q)=(get (storage (native d hi)) q).testBit row:=by
  let map:=MeasuredCodec5.label f
  let t:=pullState map s
  let x:=value (chronological hi) row
  have rel:Rel (chronological hi) x row:=value_rel _ _
  have checked:=stock_code d hi
  have active:ones.testBit row=true:=by
    rw [ones,Nat.testBit_two_pow_sub_one];exact decide_eq_true hr
  have bounds:∀a∈codeEncode d,target a<(chronological hi).length:=by cases d <;> cases hi <;> decide +kernel
  have eqs(q:Nat)(hq:q∈wires (codeEncode d)):t.basis q=x.testBit q:=by
    have lt:q<10:=Finset.mem_range.mp ((geom d) ▸ hq)
    let i:Fin 10:=⟨q,lt⟩
    have h:map q=f i:=by simp [map,MeasuredCodec5.label,lt,i]
    exact (congrArg s.basis h).trans ((data i).trans ((congrArg (fun n:Nat=>n.testBit row) (cols hi i)).symm.trans (rel q).symm))
  have result:=run_row (codeEncode d) ones row x m t _ _ active bounds rel checked eqs
  have placed:=run_rename_pool map (Finset.range 10) (FirstNonzeroCodec.label_inj' f inj) (codeEncode d)
    (by rw [geom]) m t s rfl (fun _ _=>rfl)
  refine ⟨placed.1.trans result.1,?_⟩
  intro j
  have ge:j.val∈wires (codeEncode d):=(geom d).symm ▸ Finset.mem_range.mpr j.isLt
  have lay:map j.val=f j:=by simp [map,MeasuredCodec5.label,j.isLt]
  exact (congrArg (run (codeEncodeAt d f) m s).basis lay).symm.trans ((placed.2 j.val (Finset.mem_range.mpr j.isLt)).trans (result.2.1 j.val ge))
end ECDSAAdd.Entrant.StairPacket.StockArchiveByte

end



-- ==== w4: build-w4b B2-b selected_receipt (b2b/Main_SelectedReceipt.lean) ====
-- BEGIN build-w4b NativeJ.selected_receipt (B2-b part 4)
-- Main (w4r): next to dadon's `NativePack{240,255}.selected_receipt` (after `StockCanonicalRow`, Main ~5436).
section

namespace ECDSAAdd.Entrant.StairPacket.NativeJ7
open Arithmetic MappedCompressed IntegerPacket SkywalkRails ArchivePortAction StairArchiveTrace StockCanonicalRow Partial
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] run Shadow7.onRails Shadow7.routed measurementCount Shadow7.body

/-- dadon's `NativePack{s}.selected_receipt`, generic: block `j` keeps the previous block's archive at the row
`select` picks from the recorded key. -/
theorem selected_receipt (j : Fin 26) (h2 : 1≤j.val) (h19 : j.val≤24) (d:Bool) (raw s:State) (m:List Bool)
    (z:SkywalkNat.State) (G S:Bool) (odd:z.v%2=1) (small:Shadow7.SmallIfFar (Shadow7.sbP (start j)) 15 z)
    (cut:PackedCut (EnterJ7.lowerPairs j) (EnterJ7.upperPairs j) (EnterJ7.gate j) (EnterJ7.flagN j) (EnterJ7.flagF j)
      (EnterJ7.flagU j) (PortalValues.negative S z.u)
      (decide (Shadow.far (Shadow7.sbP (start j)) 15 z)) (decide (Shadow.far (Shadow7.sbP (start j)) 15 z ∧ 2^(Shadow7.sbP (start j))≤z.u))
      (pullState (EnterJ7.pull j) raw) (eraseSites (EnterJ7.pending j) s))
    (input:SkywalkIntegerInput (EnterJ7.lay j) (encode G S z.u z.v).a (encode G S z.u z.v).b G raw.basis)
    (hist:∀r:Fin 15,raw.basis (EnterJ7.pull j (windowNet j (IntegerPacket.ports (Shadow7.shape j) r).history))=false)
    (scratch:∀k:Fin 157,23≤k.val →
      let pre:=run (Shadow7.enterP j) m s
      let tape:=m.drop (measurementCount (Shadow7.enterP j))
      (run (program j d) (tape.drop (measurementCount (Shadow7.routed j 0 1))) (run (Shadow7.routed j 0 1) tape pre)).basis
        (ArchiveJ7.rawPorts (prev j) k)=false)
    (past:SkywalkNat.State) (pg ps cross:Bool) (po:past.v%2=1) (pm:Shadow7.SmallIfFar (Shadow7.sbP (start (prev j))) 15 past)
    (prior:PastFacts (prev j) (ArchiveJ7.rawPorts (prev j)) (Shadow7.sbP (start (prev j))) past pg ps cross s) :
    let out:=run (nextWindow j d) m s
    let v:=key (Shadow7.sbP (start (prev j))) past cross (SkywalkTrace.trace 15 (encode pg ps past.u past.v))
    select v<63145 ∧ Encodes v (select v) ∧ Kept (ArchiveJ7.codePorts (prev j)) d (select v) out:=by
  let pre:=run (Shadow7.enterP j) m s
  let tape:=m.drop (measurementCount (Shadow7.enterP j))
  let T:=Shadow.reduced (Shadow7.sbP (start j)) 15 z
  let Z:=encode G S T.u T.v
  have to':T.v%2=1:=shadow_odd_shadow7 (Shadow7.sbP (start j)) z small odd
  have parity:(Z.a+Z.b)%2=1:=encode_odd_sum G S _ _ (by omega)
  have ready:=EnterJ7.ready_pending_at j raw s z G S m small cut input hist
  obtain ⟨_,row,limit,frame⟩:=admits j (by omega) (by omega) d s m tape (tape.drop (measurementCount (Shadow7.routed j 0 1))) Z parity
    ready.2.1 scratch past pg ps cross po pm prior
  have held:=bank_kept j (by omega) (by omega) d s m tape (tape.drop (measurementCount (Shadow7.routed j 0 1))) Z parity ready.2.1
  have all:=frame_key (prev j) (ArchiveJ7.rawPorts (prev j))
    (ArchiveJ7.chronological_all (prev j) (by simp only [prev]; omega)) row (Shadow7.sbP (start (prev j))) past pg ps cross s _
    prior held frame
  have spec:=select_spec ⟨row,limit,all⟩
  have final:=receipt j (by omega) (by omega) d pre tape _ spec.1 (reframe limit all (ArchiveJ7.rawPorts (prev j)) _ frame)
  dsimp only [nextWindow,window]
  simp only [run_append,run_take]
  exact ⟨spec.1,spec.2,final.1⟩

end ECDSAAdd.Entrant.StairPacket.NativeJ7

end
-- END build-w4b NativeJ.selected_receipt
-- ==== w4: end selected_receipt ====

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack270
open Arithmetic MappedCompressed Secp256k1 IntegerPacket ArchivePortAction ArchiveBoundary270
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
attribute [local irreducible] run
open StockCanonicalRow ArchiveBoundary270 ParkEndpoint Portal270Flag Secp256k1 SkywalkRails StairArchiveTrace
end ECDSAAdd.Entrant.StairPacket.NativePack270

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowParityCaller
open Arithmetic MappedCompressed Secp256k1 BalancedField Baselines DirectSkywalk OB5
open StairConcreteAssembly Stair44Resources StairHostsSchedule
def entryFieldHosted (p : StairSchedule.StairPrimitives)
     : Program :=
  StairSchedule.fieldRename (WindowCallerCosts.entryLowPrefix p) ++
    WindowFieldParity.setup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename (OddFullPass.P1LifeLoan.entryLowSuffixOdd OddFullPass.P1LifeLoan.hostPlan1542) ++
    StairSchedule.hostedX ++ WindowFieldParity.setup

def exitFieldHosted (p : StairSchedule.StairPrimitives)
     : Program :=
  WindowFieldParity.setup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename (OddFullPass.P1LifeLoan.exitLowPrefixOdd OddFullPass.P1LifeLoan.hostPlan1542) ++
    WindowFieldParity.setup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename (WindowCallerCosts.exitLowSuffix p)

/-- Window place of the five-product prefix-sign circuit: local wires `0..11` on the scratch
    window, local wire `12` on the parity host. -/
def winPlace (q : Nat) : Wire :=
  if q = 12 then FrontierEntry1591Field.host else FourScratchWindow.label q

/-- Parity of the decoded packet-0 controls read from the packed window into the parity host,
    with the seven packed wires' own contribution (already added by the setup) cancelled. -/
def signWin : Program :=
  renameProgram winPlace WindowFieldCosts.prefixSignCircuit ++
    ParityHost5.setup WindowFieldCosts.p0Sites FrontierEntry1591Field.host

/-- `exitHeadPrefixOdd` without `center760OddLoan`: the register already holds `oddWord (Y / 2)`. -/
def exitHeadPrefixOddNC (h : StairHostsSchedule.HostPlan) : Program :=
  HalfFieldOB5.copyN ++ renameProgram (OB5.sig 511) OddFullPass.InverseTailCOdd.endPacket760OddLoan44 ++
    OddFullPass.P1LifeLoan.hostedGroup h false 44 100 2

def exitLowPrefixOddNC (h : StairHostsSchedule.HostPlan) : Program :=
  FourScratchWindow.clearProgram ++ renameProgram Prefix1590.borrow (exitHeadPrefixOddNC h) ++
    FourScratchWindow.unprefix

/-- `exitLowPrefixOddNC` without its trailing `unprefix` (the window stays packed). -/
def exitLowPrefixOddNCU (h : StairHostsSchedule.HostPlan) : Program :=
  FourScratchWindow.clearProgram ++ renameProgram Prefix1590.borrow (exitHeadPrefixOddNC h)

/-- The multiplication kernel with the window decoded and re-encoded around the second setup. -/
def exitFieldHostedNC0 (p : StairSchedule.StairPrimitives) : Program :=
  WindowFieldParity.setup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename (exitLowPrefixOddNC OddFullPass.P1LifeLoan.hostPlan1542) ++
    WindowFieldParity.setup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename (WindowCallerCosts.exitLowSuffix p)

/-- The multiplication kernel: the window stays packed across the second setup, and `signWin`
    replaces `unprefix` / `clearProgram` there. -/
def exitFieldHostedNC (p : StairSchedule.StairPrimitives) : Program :=
  WindowFieldParity.setup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename (exitLowPrefixOddNCU OddFullPass.P1LifeLoan.hostPlan1542) ++
    WindowFieldParity.setup ++ StairSchedule.hostedX ++ signWin ++
    StairSchedule.fieldRename (WindowCallerCosts.exitLowSuffixU p)

def entryFieldHostedCut : Program :=
  StairSchedule.fieldRename WindowCallerCosts.entryLowPrefixCut ++
    WindowFieldParity.setup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename (OddFullPass.P1LifeLoan.entryLowSuffixOdd OddFullPass.P1LifeLoan.hostPlan1542) ++
    StairSchedule.hostedX ++ WindowFieldParity.setup

/-- `OddFullPass.P1LifeLoan.entryTailSuffixOdd` without the trailing `canon760OddLoan`: the
    division leaves `λ` as `oddWord (λ / 2)` on its numerator register. -/
def entryTailSuffixOddNC (h : StairHostsSchedule.HostPlan) : Program :=
  OddFullPass.P1LifeLoan.hostedGroup h true 44 100 2 ++
    renameProgram (OB5.sig 511) OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan ++
    HalfFieldOB5.copyN

def entryLowSuffixOddNC (h : StairHostsSchedule.HostPlan) : Program :=
  FourScratchWindow.clearProgram ++
    renameProgram Prefix1590.borrow (entryTailSuffixOddNC h) ++
    FourScratchWindow.unprefix

/-- `entryLowSuffixOddNC` without its leading `clearProgram` (the window arrives packed). -/
def entryLowSuffixOddNCU (h : StairHostsSchedule.HostPlan) : Program :=
  renameProgram Prefix1590.borrow (entryTailSuffixOddNC h) ++
    FourScratchWindow.unprefix

/-- The division kernel with the window decoded and re-encoded around the first setup. -/
def entryFieldHostedCutNC0 : Program :=
  StairSchedule.fieldRename WindowCallerCosts.entryLowPrefixCut ++
    WindowFieldParity.setup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename (entryLowSuffixOddNC OddFullPass.P1LifeLoan.hostPlan1542) ++
    StairSchedule.hostedX ++ WindowFieldParity.setup

/-- The division kernel: the window stays packed across the first setup, and `signWin`
    replaces `unprefix` / `clearProgram` there. -/
def entryFieldHostedCutNC : Program :=
  StairSchedule.fieldRename WindowCallerCosts.entryLowPrefixCutU ++
    WindowFieldParity.setup ++ StairSchedule.hostedX ++ signWin ++
    StairSchedule.fieldRename (entryLowSuffixOddNCU OddFullPass.P1LifeLoan.hostPlan1542) ++
    StairSchedule.hostedX ++ WindowFieldParity.setup

theorem entryTailSuffixOdd_eqNC (h : StairHostsSchedule.HostPlan) :
    OddFullPass.P1LifeLoan.entryTailSuffixOdd h =
      entryTailSuffixOddNC h ++ OddFullPass.HalfConvertOdd.canon760OddLoan := rfl

theorem field_sublist : entryFieldHostedCut.Sublist (entryFieldHosted checkpointPrimitives) := by
  have f : (StairSchedule.fieldRename WindowCallerCosts.entryLowPrefixCut).Sublist
      (StairSchedule.fieldRename (WindowCallerCosts.entryLowPrefix checkpointPrimitives)) :=
    PackCutSub.rename_sub _ (PackCutSub.rename_sub _ WindowCallerCosts.low_sublist)
  unfold entryFieldHostedCut entryFieldHosted
  exact ((((f.append (List.Sublist.refl _)).append (List.Sublist.refl _)).append (List.Sublist.refl _)).append
    (List.Sublist.refl _)).append (List.Sublist.refl _)

open Stair44Outer

def divide : Program :=
  phasePlace (WindowWalkCosts.forward true 0) ++ phasePlace WindowWalkCosts.firstPackTail ++
    kernelPlace entryFieldHostedCut ++
    phasePlace reverseEnd ++ phasePlace (WindowWalkCosts.backward false 80) ++
    phasePlace (renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base))

def divideNC : Program :=
  phasePlace (WindowWalkCosts.forward true 0) ++ phasePlace WindowWalkCosts.firstPackTail ++
    kernelPlace entryFieldHostedCutNC ++
    phasePlace reverseEnd ++ phasePlace (WindowWalkCosts.backward false 80) ++
    phasePlace (renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base))

def multiply (k : Nat) : Program :=
  phasePlace (WindowWalkCosts.forward false 79) ++ phasePlace forwardEnd ++
    kernelPlace (exitFieldHosted checkpointPrimitives) ++
    phasePlace WindowWalkCosts.firstUnpackHead ++ phasePlace (WindowWalkCosts.backward true 0) ++
    Stair44PointMap.switchX (phasePlace (ParityXExitInverse23Kernel.x1N k))

/-- `multiply` with the multiplication kernel that reads its input in odd-word form. -/
def multiplyNC (k : Nat) : Program :=
  phasePlace (WindowWalkCosts.forward false 79) ++ phasePlace forwardEnd ++
    kernelPlace (exitFieldHostedNC checkpointPrimitives) ++
    phasePlace WindowWalkCosts.firstUnpackHead ++ phasePlace (WindowWalkCosts.backward true 0) ++
    Stair44PointMap.switchX (phasePlace (ParityXExitInverse23Kernel.x1N k))

/-- The square reading `λ` in odd-word form (`SquareOdd.program`). -/
def squareNC (k : Fp) : Program := SquareOdd.program k

/-- `generic` with both field converters deleted: `divideNC`, `squareNC`, `multiplyNC`. -/
def genericNC (cx cy : Fp) : Program :=
  Stair44PointMap.encodeY (EntryFuseOdd.entryYAllOdd layout (-cy)) ++
    Stair44PointMap.switchX (FlagEntry.entryXNew layout (FlagEntry.pkW layout) (-cx)) ++
    divideNC ++ squareNC (ReflectionE1.correction cx) ++ multiplyNC cx.val ++
    Stair44PointMap.encodeY (EntryFuseOdd.exitYAllOdd layout cy)

/-- The circuit: both field converters deleted (`divideNC`, `multiplyNC`) and the square reading
    the slope in odd-word form (`squareNC`). -/
def generic (cx cy : Fp) : Program := genericNC cx cy

def borrowGenericNC (cx cy : Fp) := renameProgram (Equiv.swap layout.doubleSelect layout.control)
  (renameProgram (FlagTop.rho layout) (genericNC cx cy))

def finiteNC (C : Point) (cx cy : Fp) : Program :=
  Stair44PointMap.encode (FlagTop.stageNew layout C (FlagEntry.pkW layout) ++
    AboveFieldPointDevelop.encode C ++ AboveFieldPointDevelop.eraseB) ++
    borrowGenericNC cx cy ++ Stair44PointMap.encode (AboveFieldPointDevelop.loadB ++
      AboveFieldPointDevelop.decode C ++ ControlPointEncodingDevelop.borrowOut C)

def programNC (C : Point) : Program := match C with
  | .zero => []
  | @WeierstrassCurve.Affine.Point.some _ _ _ cx cy hc =>
      renameProgram (Wrapper5.U layout) (finiteNC (.some hc) cx cy)

/-- The circuit before the switch (with the two field converters), kept for the cost comparison. -/
def genericOld (cx cy : Fp) : Program :=
  Stair44PointMap.encodeY (EntryFuseOdd.entryYAllOdd layout (-cy)) ++
    Stair44PointMap.switchX (FlagEntry.entryXNew layout (FlagEntry.pkW layout) (-cx)) ++
    divide ++ Stair44Square.program (ReflectionE1.correction cx) ++ multiply cx.val ++
    Stair44PointMap.encodeY (EntryFuseOdd.exitYAllOdd layout cy)

def borrowGenericOld (cx cy : Fp) := renameProgram (Equiv.swap layout.doubleSelect layout.control)
  (renameProgram (FlagTop.rho layout) (genericOld cx cy))

def finiteOld (C : Point) (cx cy : Fp) : Program :=
  Stair44PointMap.encode (FlagTop.stageNew layout C (FlagEntry.pkW layout) ++
    AboveFieldPointDevelop.encode C ++ AboveFieldPointDevelop.eraseB) ++
    borrowGenericOld cx cy ++ Stair44PointMap.encode (AboveFieldPointDevelop.loadB ++
      AboveFieldPointDevelop.decode C ++ ControlPointEncodingDevelop.borrowOut C)

def programOld (C : Point) : Program := match C with
  | .zero => []
  | @WeierstrassCurve.Affine.Point.some _ _ _ cx cy hc =>
      renameProgram (Wrapper5.U layout) (finiteOld (.some hc) cx cy)

def borrowGeneric (cx cy : Fp) := renameProgram (Equiv.swap layout.doubleSelect layout.control)
  (renameProgram (FlagTop.rho layout) (generic cx cy))

def finite (C : Point) (cx cy : Fp) : Program :=
  Stair44PointMap.encode (FlagTop.stageNew layout C (FlagEntry.pkW layout) ++
    AboveFieldPointDevelop.encode C ++ AboveFieldPointDevelop.eraseB) ++
    borrowGeneric cx cy ++ Stair44PointMap.encode (AboveFieldPointDevelop.loadB ++
      AboveFieldPointDevelop.decode C ++ ControlPointEncodingDevelop.borrowOut C)

def program (C : Point) : Program := match C with
  | .zero => []
  | @WeierstrassCurve.Affine.Point.some _ _ _ cx cy hc =>
      renameProgram (Wrapper5.U layout) (finite (.some hc) cx cy)

end ECDSAAdd.Entrant.StairPacket.WindowParityCaller

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowParityDirty
set_option linter.unusedSimpArgs false
def flip (q : Wire) (v : Bool) (s : State) : State :=
  ⟨s.phase, writeBit s.basis q (s.basis q ^^ v)⟩
@[simp] theorem at_flip (s : State) (q : Wire) (v : Bool) : (flip q v s).basis q = (s.basis q ^^ v) := by simp [flip,writeBit]
theorem at_other (s : State) (q t : Wire) (v : Bool) (ne : q≠t) : (flip t v s).basis q=s.basis q := by simp [flip,writeBit,ne]
theorem flip_twice (s : State) (t : Wire) (a b : Bool) : flip t b (flip t a s) = flip t (a^^b) s := by
  apply congrArg₂ State.mk rfl; funext q
  by_cases e : q=t
  · subst q; simp [flip,writeBit,Bool.xor_assoc]
  · simp [flip,writeBit,e]
@[simp] theorem flip_zero (s : State) (t : Wire) : flip t false s=s := by
  apply congrArg₂ State.mk rfl; funext q
  by_cases e : q=t <;> simp [flip,writeBit,e]
def outside (q last : Wire) (xs : Hops) := q≠last ∧ ∀ e∈xs,q≠e.1 ∧ q≠e.2
def safe (last target : Wire) : Wire→Hops→Prop
  | src,[] => src≠target ∧ last≠target
  | src,(c,b)::xs => src≠target ∧ c≠target ∧ b≠target ∧ src≠b ∧ c≠b ∧ outside b last xs ∧ safe last target b xs

end ECDSAAdd.Entrant.StairPacket.WindowParityDirty

end

section

namespace ECDSAAdd.Entrant.Stair44DivTerm
open ECDSAAdd Arithmetic MappedCompressed Secp256k1 OB5
open Rolling1588.Integer
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
attribute [local irreducible] run wires measurementCount Rolling1588.forward Rolling1588.reverse Rolling1588.Integer.forward regularForward

theorem head_chain (x : Nat) (hx0 : 0 < x) (hx : x < p) (s1 : State)
    (first : W.CompactSkywalkStage base (SkywalkRails.encode false false (x:Int) (p:Int)) 1 s1.basis)
    (M : List Bool) (u : State)
    (hu : ∀ q ∈ skywalkPoolWires base,
      u.basis q = (run (Rolling1588.Integer.regularForward base false 1 510) M s1).basis q)
    (mD : List Bool) :
    run P1 mD (pullState (sig 510) u) =
      run (Rolling1588.Integer.reverse false 506 5) mD (pullState (sig 510) u) := by
  have st6 := stage_after x hx0 hx s1 first 505 (by omega)
    (M.take (measurementCount (Rolling1588.Integer.regularForward base false 1 505)))
  have ag6 := agree_split u s1 M _ _ split506 hu
  have st7 := stage_after x hx0 hx s1 first 506 (by omega)
    (M.take (measurementCount (Rolling1588.Integer.regularForward base false 1 506)))
  have ag7 := agree_split u s1 M _ _ split507 hu
  have st8 := stage_after x hx0 hx s1 first 507 (by omega)
    (M.take (measurementCount (Rolling1588.Integer.regularForward base false 1 507)))
  have ag8 := agree_split u s1 M _ _ split508 hu
  have hb : ∀ r, run P1 r (pullState (sig 510) u) = run (Q1 ++ Q2) r (pullState (sig 510) u) := by
    intro r
    rw [← PE1]
    show run (renameProgram (sig 510) (Rolling1588.unpackAtTick false 510 ++ InverseFive23.candidate15)) r
      (pullState (sig 510) u) = _
    rw [InverseFour15.unpack51015, OB5.run_rename 510 (by omega), OB5.run_rename 510 (by omega),
      InverseFive23.decoded_replace_pool15 false x hx0 hx _ u st6 _ r ag6]
  have hc : ∀ r, run Q1 r (pullState (sig 510) u) = run (Z1 ++ Z2) r (pullState (sig 510) u) := by
    intro r
    rw [← PE2]
    exact InverseFour15.placed_block15 false x hx0 hx _ u st7 _ r ag7
  have hd : ∀ r, run Z1 r (pullState (sig 510) u) = run Y r (pullState (sig 510) u) :=
    key510 x hx0 hx _ u st8 _ ag8
  have hQ : ∀ r, run Q1 r (pullState (sig 510) u) = run (Y ++ Z2) r (pullState (sig 510) u) :=
    fun r => (hc r).trans (run_congr_append Z1 Y Z2 _ hd cZ r)
  have hP : ∀ r, run P1 r (pullState (sig 510) u) =
      run ((Y ++ Z2) ++ Q2) r (pullState (sig 510) u) :=
    fun r => (hb r).trans (run_congr_append Q1 (Y ++ Z2) Q2 _ hQ cQ r)
  rw [hP mD, PE4]

end ECDSAAdd.Entrant.Stair44DivTerm

end

section

namespace ECDSAAdd.Entrant.Stair44WalkCuts
open Arithmetic MappedCompressed Stair44WalkMap Rolling1588.Integer
set_option maxRecDepth 12000
attribute [local irreducible] run wires measurementCount Rolling1588.reverse
  Rolling1588TickGap.forward regularForward Stair44WalkRun.backward

theorem backward_record (d : Bool) (a x : Nat) (atCut : 16+a ∈ [425,505,506])
    (hx0 : 0<x) (hx : x<p) (s v : State) (enc m : List Bool)
    (hs : Stage base d x p 1 s.basis)
    (agree : ∀q ∈ skywalkPoolWires base,v.basis q=(run (regularForward base d 1 (15+a)) enc s).basis q) :
    let t := pullState (OB5.sig (16+a-1)) v
    pullState first (run (Stair44WalkRun.backward d a) m t) = run (Rolling1588.reverse d 1 (15+a)) m t := by
  obtain ⟨mid,hm⟩ : ∃ u : State,run (regularForward base d 1 15)
    (enc.take (measurementCount (regularForward base d 1 15))) s=u := ⟨_,rfl⟩
  have st := start16 d x hx0 hx s (enc.take (measurementCount (regularForward base d 1 15))) hs
  rw [hm] at st
  have cut := decompose d 1 15 a s enc
  dsimp only at cut
  rw [hm,show (1:Nat)+15=16 by decide] at cut
  obtain ⟨post,he⟩ : ∃ z : List Bool,enc.drop (measurementCount (regularForward base d 1 15))=z := ⟨_,rfl⟩
  rw [he] at cut
  have pool (q : Wire) (hq : q∈skywalkPoolWires base) : v.basis q=(run (regularForward base d 16 a) post mid).basis q :=
    (agree q hq).trans (congrArg (fun w : State => w.basis q) cut)
  exact backward_start d a x atCut hx0 hx mid v post m st pool
end ECDSAAdd.Entrant.Stair44WalkCuts

end

section

namespace ECDSAAdd.Entrant.StairPacket.ArchiveHistoryCompare
open Arithmetic MappedCompressed WideReference
attribute [local irreducible] run W.compactSkywalkTick

def Except (qs:List Wire) (s t:State) := ∀q∉qs,s.basis q=t.basis q

theorem runEq {qs:List Wire} (P:Program) (s t:State) (m n:List Bool) (initial:Except qs s t)
    (off:∀q∈qs,q∉wires P) : Except qs (run P m s) (run P n t) := by
  let aligned:State:=⟨s.phase,t.basis⟩
  have localEq:=run_measured_locality P (wires P) (Finset.Subset.refl _) s aligned m rfl
    (fun q used=>initial q (fun mem=>off q mem used))
  have records:=StairDivLoanTop.run_basis_records P m n aligned t rfl
  intro q hq
  by_cases used:q∈wires P
  · exact (localEq.2 q used).trans (congrFun records q)
  · rw [run_preserves_outside _ _ _ _ used,run_preserves_outside _ _ _ _ used]
    exact initial q hq

theorem spanAppend (i n k:Nat) : span i (n+k)=span i n++span (i+n) k := by
  induction n generalizing i with
  | zero=>simp [span]
  | succ n ih=>rw [Nat.succ_add,span,span,ih (i+1),List.append_assoc];simp [Nat.succ_add,Nat.add_assoc]

theorem moveEarlier (i n:Nat) (lim:i+n≤512) (P:Program) (old:∀q∈wires P,Earlier i q) (s:State) :
    run (span i n) [] (run P [] s)=run P [] (run (span i n) [] s) := by
  have disjoint:Disjoint (wires P) (wires (span i n)) :=
    Finset.disjoint_left.mpr (fun _ h=>pastOffSpan _ _ _ lim (old _ h))
  exact (run_disjoint_commute _ _ disjoint [] [] s).symm

theorem join {old added:List Wire} {s a b:State} (h:Except added s a) (k:Except old a b):
    Except (old++added) s b := by
  intro q off
  exact (h q (fun hit=>off (List.mem_append.mpr (Or.inr hit)))).trans (k q (fun hit=>off (List.mem_append.mpr (Or.inl hit))))

/-- Move earlier encoders past the untouched tick span and then add this window's encoder. -/
theorem extend (i n:Nat) (lim:i+n≤512) (old added:List Wire) (prefixProgram nextProgram:Program)
    (raw reference out:State) (pre:Except old raw (run prefixProgram [] reference))
    (window:Except added out (run nextProgram [] (run (span i n) [] raw)))
    (priorOld:∀q∈old,Earlier i q) (opsOld:∀q∈wires prefixProgram,Earlier i q)
    (avoid:∀q∈old,q∉wires nextProgram) :
    Except (old++added) out (run (prefixProgram++nextProgram) [] (run (span i n) [] reference)) := by
  have stable:=runEq (span i n) raw (run prefixProgram [] reference) [] [] pre
    (fun q mem=>pastOffSpan _ _ _ lim (priorOld q mem))
  rw [moveEarlier _ _ lim _ opsOld reference] at stable
  have next:=runEq nextProgram _ _ [] [] stable avoid
  rw [run_append,run_take,List.drop_nil]
  exact join window next

end ECDSAAdd.Entrant.StairPacket.ArchiveHistoryCompare

end

section

namespace ECDSAAdd.Entrant.StairPacket.ArchiveOrdinaryFive
open Arithmetic MappedCompressed Rolling1588
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
attribute [local irreducible] run

theorem stock_relocated (d:Bool) (f g:Fin 10→Wire) (inj:Function.Injective f) (inj':Function.Injective g)
    (s t:State) (m n:List Bool) (initial:∀i,s.basis (f i)=t.basis (g i)) (i:Fin 10) :
    (run (codeEncodeAt d f) m s).basis (f i)=(run (codeEncodeAt d g) n t).basis (g i) := by
  let a:=MeasuredCodec5.label f
  let b:=MeasuredCodec5.label g
  let src:=pullState a s
  let dst:State:=⟨t.phase,src.basis⟩
  have footprint:wires (codeEncode d)⊆Finset.range 10:=by cases d <;> decide +kernel
  have input (q:Nat) (hq:q∈Finset.range 10) : dst.basis q=t.basis (b q) := by
    have lt:=Finset.mem_range.mp hq
    simpa [dst,src,pullState,a,b,MeasuredCodec5.label,lt] using initial ⟨q,lt⟩
  have srcStep:=run_rename_pool a _ (FirstNonzeroCodec.label_inj' _ inj) _ footprint m src s rfl (fun _ _=>rfl)
  have dstStep:=run_rename_pool b _ (FirstNonzeroCodec.label_inj' _ inj') _ footprint n dst t rfl input
  have basis:=StairDivLoanTop.run_basis_records (codeEncode d) m n src dst rfl
  have h: i.val∈Finset.range 10:=Finset.mem_range.mpr i.isLt
  have srcBit:=srcStep.2 _ h
  have dstBit:=dstStep.2 _ h
  change (run (codeEncodeAt d f) m s).basis (a i.val)=_ at srcBit
  change (run (codeEncodeAt d g) n t).basis (b i.val)=_ at dstBit
  simpa only [a,b,MeasuredCodec5.label,dif_pos i.isLt] using
    srcBit.trans ((congrFun basis i.val).trans dstBit.symm)
end ECDSAAdd.Entrant.StairPacket.ArchiveOrdinaryFive

end

section

namespace ECDSAAdd.Entrant.StairPacket.StockArchiveTruth
open Arithmetic MappedCompressed WideReference SkywalkRails StairArchiveTrace StairArchiveRaw StairArchiveNativeRows CodecBitSliceVerify
attribute [local irreducible] run SkywalkNat.step span WideReference.canonical StairArchiveRaw.rawCol SkywalkTrace.trace
private theorem nextCanon (k j x p:Nat):SkywalkTrace.next^[j] (WideReference.canonical k x p)=WideReference.canonical (k+j) x p:=by
  unfold WideReference.canonical
  rw [Nat.add_comm k j]
  exact (Function.iterate_add_apply _ j k _).symm

theorem observedLabel (k x p row:Nat) (truth:ArchiveStockRows.Chronology k x p row) (e:Fin 20):
    (rawCol e).testBit row=letterBit (SkywalkTrace.code (WideReference.canonical (k+(5+e.val/2)) x p)) e:=by
  have h:=truth e
  have drop (cs:List (Bool×Bool)):read (cs.drop 5) (e.val/2)=read cs (5+e.val/2):=by simp only [StairArchiveRaw.read,List.getElem?_drop]
  rw [drop,read_trace _ _ (by omega),nextCanon] at h
  exact h

end ECDSAAdd.Entrant.StairPacket.StockArchiveTruth

end

end
section

namespace ECDSAAdd.Entrant.StairPacket.OrdinaryJ
open Arithmetic MappedCompressed IntegerPacket Partial WideReference
set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
attribute [local irreducible] run Shadow7.body Shadow7.routed measurementCount

/-! Generic history hand-off of an interior window block `j` (par-c2; dadon's `Ordinary{s}Exit`, `Ordinary{s}Native`,
`Logical{s}Exit`). The block's pack re-encodes the cells of ticks `s-15..s-11` exactly as the stock encoder of
group `s-15` does, and the logical end state differs from the stock run only on the archived cells of ticks
`s-10..s-1` (`newBank`). Interior: `oldStart s = s-15` (par-a's `oldStart_interior`). Blocks `1 ≤ j ≤ 21`. -/

def plain (j : Fin 26) : Fin 10 → Wire := History5.historyMap base (start j-15)
def newBank (j : Fin 26) : List Wire := (List.range' (start j-10) 10).flatMap (fun r=>[base r,base (1028+r)])

theorem plain_cell (j : Fin 26) (i : Fin 10) :
    (i.val%2=0 ∧ (plain j i:Nat)=start j-15+i.val/2+16) ∨ (i.val%2≠0 ∧ (plain j i:Nat)=start j-15+i.val/2+1044) := by
  simp only [plain,History5.historyMap,History5.historyId,base,Wire]
  split
  · left; constructor; assumption; omega
  · right; constructor; assumption; omega
theorem plain_inj (j : Fin 26) : Function.Injective (plain j) := by
  intro a b e
  have ha:=a.isLt; have hb:=b.isLt
  have ca:=plain_cell j a; have cb:=plain_cell j b
  have e':(plain j a:Nat)=plain j b:=e
  apply Fin.ext
  simp only [Wire] at ca cb e'
  omega
/-- `OB5.sig s` and `OB5.sig (s+14)` agree on these cells (both swap the moved history cells). -/
theorem sig_same (j : Fin 26) (i : Fin 10) :
    (OB5.sig (start j) (plain j i):Nat)=OB5.sig (start j+14) (plain j i) := by
  have c:=plain_cell j i
  have hj:=j.isLt; have hi:=i.isLt
  simp only [OB5.sig,Wire]
  simp only [start,Wire] at *
  split <;> split <;> omega

/-- Cells of the stock encoder of group `t`: ticks `t..t+4`. -/
theorem encode_cells (d:Bool) (t:Nat) : ∀q∈wires (Rolling1588.encodeAt base d t),
    ∃r,t≤r ∧ r≤t+4 ∧ (q=r+16 ∨ q=r+1044) := by
  intro q h
  change q∈wires (renameProgram (MeasuredCodec5.label (History5.historyMap base t)) (Rolling1588.codeEncode d)) at h
  rw [renameProgram_support] at h
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp h
  rw [(Rolling1588.code_support d).1,Finset.mem_range] at ha
  refine ⟨t+a/2,by omega,by omega,?_⟩
  simp only [MeasuredCodec5.label,ha,dif_pos,History5.historyMap,History5.historyId,base,Wire]
  split <;> omega

theorem heads_all : ∀ j : Fin 26, 1≤j.val → j.val≤24 → ∀i:Fin 10,
    oldRange (start j+1) (windowNet j (NativeJ7.history j i)) ∧
    NativeJ7.history j i∉ArchiveJ7.rawHead (NativeJ7.prev j) ∧ ArchiveJ7.Band (start (NativeJ7.prev j)+15) (NativeJ7.history j i) ∧
    NativeJ7.history j i∉EnterJ7.pending j ∧ NativeJ7.history j i≠EnterJ7.flagN j ∧ NativeJ7.history j i≠EnterJ7.flagF j ∧
    NativeJ7.history j i≠EnterJ7.flagU j ∧ NativeJ7.history j i∉RailPair.sites (EnterJ7.upperPairs j) ∧
    EnterJ7.pull j (NativeJ7.history j i)=plain j i := by
  have hc : ∀ j : Fin 26, 1≤j.val → j.val≤24 → ∀i:Fin 10,
      oldRange (start j+1) (windowNet j (NativeJ7.history j i)) ∧
      (WindowBankCheck.maskOf (ArchiveJ7.rawHead (NativeJ7.prev j))).testBit (NativeJ7.history j i) = false ∧
      ArchiveJ7.Band (start (NativeJ7.prev j)+15) (NativeJ7.history j i) ∧
      (WindowBankCheck.maskOf (EnterJ7.pending j)).testBit (NativeJ7.history j i) = false ∧
      NativeJ7.history j i≠EnterJ7.flagN j ∧ NativeJ7.history j i≠EnterJ7.flagF j ∧
      NativeJ7.history j i≠EnterJ7.flagU j ∧
      (WindowBankCheck.maskOf (RailPair.sites (EnterJ7.upperPairs j))).testBit (NativeJ7.history j i) = false ∧
      EnterJ7.pull j (NativeJ7.history j i)=plain j i := by
    decide +kernel
  intro j h1 h2 i
  obtain ⟨a, b, c, d, e, f, g, h, k⟩ := hc j h1 h2 i
  exact ⟨a, WindowBankCheck.not_mem_of_maskOf b, c, WindowBankCheck.not_mem_of_maskOf d, e, f, g,
    WindowBankCheck.not_mem_of_maskOf h, k⟩

theorem kept (j:Fin 26) (admin:Program) (m:List Bool) (s:State) (q:Wire) (early:oldRange (start j+1) (windowNet j q)) :
    (run (Shadow7.body j admin) m s).basis q=
      (run admin (m.drop (measurementCount (Shadow7.routed j 0 1))) (run (Shadow7.routed j 0 1) m s)).basis q := by
  simp only [Shadow7.body,run_append,run_take]
  exact Shadow7.route_outside j 1 14 (by decide) q (Shadow7.old_clear (by decide) early) _ _

theorem pastInput (j : Fin 26) (h1 : 1≤j.val) (h21 : j.val≤24) (x p:Nat) (good:Bounds x p) (raw:State)
    (dom:Domain (start j) x p raw) (i:Fin 10) :
    raw.basis (plain j i)=(run (span (start j) 15) [] raw).basis (plain j i) := by
  have pp:=preservePast (start j) 15 x p (start j-15+i.val/2) (by simp only [start]; omega) good raw dom
    (by simp only [start]; omega) []
  rcases plain_cell j i with ⟨-,e⟩|⟨-,e⟩
  · rw [e]; exact pp.1.symm
  · rw [e,show start j-15+i.val/2+1044=base (1028+(start j-15+i.val/2)) by simp only [base]; omega]; exact pp.2.symm

theorem encode (j : Fin 26) (h1 : 1≤j.val) (d:Bool) (a b:State) (tape:List Bool)
    (agree:∀i,a.basis (NativeJ7.history j i)=b.basis (plain j i)) (i:Fin 10) :
    (run (NativeJ7.program j d) tape a).basis (NativeJ7.history j i)=
      (run (Rolling1588.encodeAt base d (start j-15)) [] b).basis (plain j i) := by
  rw [(NativeJ7.equals j (by omega) d).1]
  exact ArchiveOrdinaryFive.stock_relocated d (NativeJ7.history j) (plain j) (NativeJ7.histInj j) (plain_inj j) a b tape [] agree i

theorem readback (j : Fin 26) (h1 : 1≤j.val) (h21 : j.val≤24) (d:Bool) (raw pre wide out:State) (tape:List Bool)
    (input:∀i,pre.basis (NativeJ7.history j i)=raw.basis (plain j i))
    (stable:∀i,raw.basis (plain j i)=wide.basis (plain j i))
    (last:∀i,out.basis (NativeJ7.history j i)=(run (NativeJ7.withArchive j d) tape pre).basis (NativeJ7.history j i)) (i:Fin 10) :
    out.basis (NativeJ7.history j i)=(run (Rolling1588.encodeAt base d (start j-15)) [] wide).basis (plain j i) := by
  apply (last i).trans
  rw [NativeJ7.withArchive,run_append,run_take]
  have hp:(NativeJ7.prev j).val≤23:=by simp only [NativeJ7.prev]; omega
  obtain ⟨-,offHead,band,-⟩:=heads_all j (by omega) h21 i
  have off:NativeJ7.history j i∉ArchiveJ7.rawPortsList (NativeJ7.prev j):=by
    rw [ArchiveJ7.raw_split,List.mem_append]
    rintro (h|h)
    · exact offHead h
    · obtain ⟨k,hk,eq⟩:=List.mem_map.mp h
      exact ArchiveJ7.band_off _ (ArchiveJ.tick_lt _) (List.mem_range.mp hk) band eq
  rw [run_preserves_outside (Shadow7.archiveLoadP (NativeJ7.prev j) d) _ _ _
    (fun h=>off (List.mem_toFinset.mp (ArchiveJ7.load_cover (NativeJ7.prev j) (by omega) d h)))]
  exact encode j (by omega) d pre wide tape (fun k=>(input k).trans (stable k)) i

/-- `Ordinary{s}Exit.result` for every interior block. -/
theorem result (j : Fin 26) (h1 : 1≤j.val) (h21 : j.val≤24) (d:Bool) (raw s:State) (m:List Bool) (x p:Nat)
    (good:Bounds x p) (dom:Domain (start j) x p raw)
    (input:∀i,(run (Shadow7.routed j 0 1) m s).basis (NativeJ7.history j i)=raw.basis (plain j i)) :
    ∀i,(run (Shadow7.body j (NativeJ7.withArchive j d)) m s).basis (NativeJ7.history j i)=
      (run (Rolling1588.encodeAt base d (start j-15)) [] (run (span (start j) 15) [] raw)).basis (plain j i) :=
  readback j (by omega) h21 d raw (run (Shadow7.routed j 0 1) m s) (run (span (start j) 15) [] raw) _ _ input
    (pastInput j (by omega) h21 x p good raw dom) (fun i=>kept j _ m s _ (heads_all j (by omega) h21 i).1)

/-- `Logical{s}Exit.window` for every interior block (par-a's `Fixed`-free `endRaw_*_gen`). -/
theorem window (j : Fin 26) (h1 : 1≤j.val) (h21 : j.val≤24)
    (interior:oldStart (start j)=start j-15 ∧ oldCount (start j)=15) (d:Bool) (raw historyState:State)
    (ordinaryBits:∀i,historyState.basis (NativeJ7.history j i)=
      (run (Rolling1588.encodeAt base d (start j-15)) [] (run (span (start j) 15) [] raw)).basis (plain j i))
    (q:Wire) (ordinarySite:q∉newBank j) :
    (endRaw (start j) raw historyState).basis q=
      (run (Rolling1588.encodeAt base d (start j-15)) [] (run (span (start j) 15) [] raw)).basis q := by
  have bound:start j+14≤511:=by simp only [start]; omega
  have s15:15≤start j:=by simp only [start]; omega
  by_cases inside:q∈oldSites (start j)
  · obtain ⟨r,r1,r2,hq⟩:=old_cell inside
    rw [interior.1] at r1 r2
    rw [interior.2] at r2
    have young:r<start j-10:=by
      by_contra hr
      apply ordinarySite
      simp only [newBank,List.mem_flatMap,List.mem_range'_1,List.mem_cons,List.not_mem_nil,or_false,base]
      simp only [Wire] at *
      exact ⟨r,⟨by omega,by omega⟩,by omega⟩
    have ex:∃i:Fin 10,q=plain j i:=by
      simp only [Wire] at *
      rcases hq with hq|hq
      · refine ⟨⟨2*(r-(start j-15)),by omega⟩,?_⟩
        rcases plain_cell j ⟨2*(r-(start j-15)),by omega⟩ with ⟨-,e⟩|⟨od,-⟩
        · rw [e]; dsimp only; omega
        · exfalso; simp only at od; omega
      · refine ⟨⟨2*(r-(start j-15))+1,by omega⟩,?_⟩
        rcases plain_cell j ⟨2*(r-(start j-15))+1,by omega⟩ with ⟨ev,-⟩|⟨-,e⟩
        · exfalso; simp only at ev; omega
        · rw [e]; dsimp only; omega
    obtain ⟨i,rfl⟩:=ex
    rw [endRaw_inside_gen _ bound _ _ _ inside,← sig_same j i]
    exact ordinaryBits i
  · rw [endRaw_outside_gen _ bound _ _ _ inside]
    apply (run_preserves_outside _ _ _ q _).symm
    intro used
    obtain ⟨r,r1,r2,hq⟩:=encode_cells d _ q used
    apply inside
    simp only [oldSites,interior.1,interior.2,List.mem_flatMap,List.mem_range'_1,List.mem_cons,List.not_mem_nil,
      or_false,base]
    simp only [Wire] at *
    exact ⟨r,⟨by omega,by omega⟩,by omega⟩

/-- `Ordinary{s}Native.result`: block `j`'s window agrees with the stock run except on `newBank j`
(par-d2's `OrdinaryChainW` step for an interior block). -/
theorem native (j : Fin 26) (h1 : 1≤j.val) (h21 : j.val≤24)
    (interior:oldStart (start j)=start j-15 ∧ oldCount (start j)=15) (d:Bool) (x p:Nat) (good:Bounds x p)
    (raw s:State) (domain:Domain (start j) x p raw) (a b:List Bool) (neg far long:Bool)
    (cut:PackedCut (EnterJ7.lowerPairs j) (EnterJ7.upperPairs j) (EnterJ7.gate j) (EnterJ7.flagN j) (EnterJ7.flagF j)
      (EnterJ7.flagU j) neg far long (pullState (EnterJ7.pull j) raw) (eraseSites (EnterJ7.pending j) s))
    (z:SkywalkRails.State) (odd:(z.a+z.b)%2=1) (active:Shadow7.onRails j 0 z (run (Shadow7.enterP j) a s).basis) :
    let historyState:=run (Shadow7.body j (NativeJ7.withArchive j d)) b (run (Shadow7.enterP j) a s)
    ArchiveHistoryCompare.Except (newBank j) (endRaw (start j) raw historyState)
      (run (Rolling1588.encodeAt base d (start j-15)) [] (run (span (start j) 15) [] raw)) := by
  let e:=run (Shadow7.enterP j) a s
  have input:∀i,(run (Shadow7.routed j 0 1) b e).basis (NativeJ7.history j i)=raw.basis (plain j i) := by
    intro i
    have kept0:=NativeJ7.prefix_kept j (by omega) h21 s a b z odd active i
    obtain ⟨-,-,-,notTag,hn,hf,hu,hi,same⟩:=heads_all j (by omega) h21 i
    exact kept0.trans (by simpa only [eraseSites,if_neg notTag,pullState,same] using cut.unchanged _ hn hf hu hi)
  exact fun q hq=>window j (by omega) h21 interior d raw _ (result j (by omega) h21 d raw e b x p good domain input) q hq

end ECDSAAdd.Entrant.StairPacket.OrdinaryJ

end

-- ==== end PrizeTail8dd9f9e60 ====

-- ==== begin PrizeTail05e06b1e9 ====
section

section

namespace ECDSAAdd.Entrant.StairPacket.StockStrongChain
open Arithmetic MappedCompressed Secp256k1 IntegerPacket WideReference StockWindowTicket StockCanonicalRow Partial ArchivePortAction ArchiveStockRows
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
attribute [local irreducible] run measurementCount Partial.leave225 Partial.leave240 Partial.leave255
  NativePack270.lastWindow
noncomputable def value (x p i b:Nat) (c:SkywalkNat.State→Bool):Nat→Bool:=
  key b (unsigned i x p) (c (unsigned i x p)) (SkywalkTrace.trace 15 (WideReference.canonical i x p))
def SavedKey (v:Nat→Bool) (ps:Ports) (d:Bool) (s:State):Prop:= select v<63145 ∧ Encodes v (select v) ∧ Kept ps d (select v) s

attribute [local irreducible] key select WideReference.canonical
theorem kept_frame (ps:Ports) (d:Bool) (r:Nat) (s:State) (h:Frame ps (code d) r s):
    Kept ps d r s:=fun j=>h ⟨j,by omega⟩
end ECDSAAdd.Entrant.StairPacket.StockStrongChain

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowParityCaller
open Arithmetic MappedCompressed Secp256k1 Baselines Challenge Stair44Resources Stair44Outer
open StairConcreteAssembly WindowFieldParity
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
private theorem setup_eq : setup = StairSchedule.paritySetup := by
  have empty : correction = [] := rfl
  rw [setup, empty, List.append_nil]

theorem programOld_eq (C : Point) : programOld C = WindowCallerCosts.program C := by
  cases C with
  | zero => rfl
  | @some cx cy hc =>
    simp only [programOld, WindowCallerCosts.program, finiteOld, WindowCallerCosts.finite,
      borrowGenericOld, WindowCallerCosts.borrowGeneric, genericOld, WindowCallerCosts.generic,
      divide, WindowCallerCosts.divide, multiply, WindowCallerCosts.multiply,
      entryFieldHosted, WindowCallerCosts.entryFieldHosted, entryFieldHostedCut,
      WindowCallerCosts.entryFieldHostedCut, exitFieldHosted,
      WindowCallerCosts.exitFieldHosted, setup_eq]

theorem metricsOld (C : Point) : toffoliCount (programOld C) ≤ 2007140 ∧
    measurementCount (programOld C) ≤ 1446082 ∧ gateSlots (programOld C) ≤ 67994166 := by
  rw [programOld_eq]
  exact ⟨(WindowCallerCosts.totals C).1, (WindowCallerCosts.totals C).2, WindowSlots.slotBound C⟩

end ECDSAAdd.Entrant.StairPacket.WindowParityCaller

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowParityDirty
set_option linter.unusedSimpArgs false
attribute [local irreducible] run chain

end ECDSAAdd.Entrant.StairPacket.WindowParityDirty

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowParityCaller
open Arithmetic MappedCompressed Secp256k1 Baselines Stair44Outer StairConcreteAssembly WindowFieldParity
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
end ECDSAAdd.Entrant.StairPacket.WindowParityCaller

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowParityCaller
open Arithmetic MappedCompressed Secp256k1 Challenge Baselines Stair44Outer WindowFieldParity
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
end ECDSAAdd.Entrant.StairPacket.WindowParityCaller

end

section

namespace ECDSAAdd.Entrant.Stair44DivTerm
open Arithmetic MappedCompressed Secp256k1 OB5 Rolling1588.Integer
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000
attribute [local irreducible] run wires measurementCount regularForward Rolling1588.reverse
def head := renameProgram (sig 511) tickR ++ P1

theorem after_head (x : Nat) (hx0 : 0<x) (hx : x<p) (s1 : State)
    (first : W.CompactSkywalkStage base (SkywalkRails.encode false false (x:Int) (p:Int)) 1 s1.basis)
    (M : List Bool) (t5 : State) (agree : ∀q∈skywalkPoolWires base,
      t5.basis q=(run (regularForward base false 1 511) M s1).basis q) (mD : List Bool) :
    ∃ raw : State, run head mD (pullState (sig 511) t5)=pullState (sig 505) raw ∧
      ∀q∈skywalkPoolWires base,raw.basis q=(run (regularForward base false 1 505) M s1).basis q := by
  obtain ⟨hp0,hpo,hp,cop⟩ := StackOB5.prime_facts x hx0 hx
  have hgap : p+2^32  ≤  2^256 := by norm_num [p]
  have aStage : Stage base false x p 511
      (run (regularForward base false 1 510)
        (M.take (measurementCount (regularForward base false 1 510))) s1).basis :=
    ((regularForward_spec base false base_pool_nodup StackOB5.historyAbove x p 1 510
      hp0 hx0 hpo hp hgap hx cop (by omega)) s1 _ (stage_one base false x p s1 first)).2
  have whole : run (regularForward base false 1 510)
      (M.take (measurementCount (regularForward base false 1 510))) s1=
        run (regularForward base false 1 510) M s1 := run_take _ M s1
  have last : run (regularForward base false 1 511) M s1=
      run (W.repairedTick base 511) (M.drop (measurementCount (regularForward base false 1 510)))
        (run (regularForward base false 1 510)
          (M.take (measurementCount (regularForward base false 1 510))) s1) := by
    rw [regularForward_snoc base false 1 510,show (1:Nat)+510=511 by rfl,regular_pack511,List.append_nil,run_append]
  rw [last] at agree
  generalize run (regularForward base false 1 510)
    (M.take (measurementCount (regularForward base false 1 510))) s1=a at aStage whole agree
  obtain ⟨G,bits⟩ := stage511_bits false x hx0 hx a aStage
  rw [repaired511_forced G a bits] at agree
  have post : ∀q∈tickSites,t5.basis q=postBits G q := by
    intro q hq
    rw [agree q (tickSites_pool q hq)]
    exact tickF_post G a bits q hq
  have uAgree : ∀q∈skywalkPoolWires base,(run tickR [] t5).basis q=a.basis q := by
    intro q hq
    by_cases ht : q∈tickSites
    · rw [site_run tickR tickSites tickR_wires t5 ⟨false,postBits G⟩ post [] q ht,tickR_pre G q ht]
      exact (bits q ht).symm
    · have hr : q∉wires tickR := fun h => ht (List.mem_toFinset.mp (tickR_wires h))
      have hf : q∉wires tickF := fun h => ht (List.mem_toFinset.mp (tickF_wires h))
      rw [run_preserves_outside tickR [] t5 q hr,agree q hq,run_preserves_outside tickF [] a q hf]
  have z := stage_zero false x 511 (by omega) a.basis aStage
  have move : pullState (sig 511) (run tickR [] t5)=pullState (sig 510) (run tickR [] t5) :=
    (OB5.pull_step 511 (by omega) _
      ((uAgree _ (StackOB5Base.base_pool _ (by omega))).trans z.1)
      (fun big => (uAgree _ (StackOB5Base.base_pool _ (by omega))).trans (z.2 big))).symm
  have hu (q : Wire) (hq : q∈skywalkPoolWires base) : (run tickR [] t5).basis q =
      (run (regularForward base false 1 510) M s1).basis q :=
    (uAgree q hq).trans (congrArg (fun w : State => w.basis q) whole)
  let pr := regularForward base false 1 505
  obtain ⟨s6,e6⟩ : ∃ u : State,run pr (M.take (measurementCount pr)) s1=u := ⟨_,rfl⟩
  have stage6 := stage_after x hx0 hx s1 first 505 (by decide) (M.take (measurementCount pr))
  change Stage base false x p 506 (run pr (M.take (measurementCount pr)) s1).basis at stage6
  rw [e6] at stage6
  have split := Stair44WalkCuts.decompose false 1 505 5 s1 M
  change run (regularForward base false 1 510) M s1 =
    run (regularForward base false 506 5) (M.drop (measurementCount pr)) (run pr (M.take (measurementCount pr)) s1) at split
  rw [e6] at split
  have hb (q : Wire) (hq : q∈skywalkPoolWires base) :=
    (hu q hq).trans (congrArg (fun w : State => w.basis q) split)
  have rg := reverse_gen false x hx0 hx 5 506 (by decide) (by decide) s6 (M.drop (measurementCount pr))
    (run tickR [] t5) mD stage6 hb
  refine ⟨run (regularReverse base false 506 5) mD (run tickR [] t5),?_,?_⟩
  · have cn := (renameProgram_counts (sig 511) tickR).2.trans tickR_counts.2
    rw [head,run_append,cn]
    simp only [List.take_zero,List.drop_zero]
    rw [OB5.run_rename 511 (by decide),tickR_run,move,head_chain x hx0 hx s1 first M _ hu mD]
    simpa only [Rolling1588.Integer.reverse_eq_packets] using rg.1
  · intro q hq
    exact (rg.2 q hq).trans (congrArg (fun w : State => w.basis q) (e6.symm.trans (run_take pr M s1)))

end ECDSAAdd.Entrant.Stair44DivTerm

end




section

namespace ECDSAAdd.Entrant.StairPacket.Ordinary270Terminal
open Arithmetic MappedCompressed NativePack270 ArchivePortAction ArchiveBoundary270 ParkEndpoint CodecBitSliceVerify
set_option maxRecDepth 40000
set_option maxHeartbeats 3800000
attribute [local irreducible] run
end ECDSAAdd.Entrant.StairPacket.Ordinary270Terminal

end


section

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldHistory
open Arithmetic Secp256k1 MappedCompressed BalancedField Rolling1588 StairArchiveRaw StairArchiveTrace
open CodecBitSliceVerify StairArchiveNativeRows StairField2V3Seg
attribute [local irreducible] run wires rawCol CodecBitSliceVerify.get SkywalkTrace.next
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 1400
set_option maxHeartbeats 400000

/-- Identify the 20 row columns with real raw field history at a ten-cell suffix. -/
theorem originBits (j x row : Nat) (jb : 5*j+10≤512) (lb : 5≤5*j) (origin : BasisState)
    (tr : TraceOK x origin) (record : ArchiveStockRows.Chronology (5*j-5) x ECDSAAdd.p row)
    (hi : Bool) (q : Fin 10) :
    origin (History5.historyMap base (5*(j+(if hi then 1 else 0))) q) =
      (rawCol ((if hi then 10 else 0)+q.val)).testBit row := by
  let u : Nat := (if hi then 10 else 0)+q.val
  have ql := q.isLt
  have u20 : u<20 := by cases hi <;> simp [u] <;> omega
  let start := 5*(j+(if hi then 1 else 0))
  let tick := start+q.val/2
  have plus : tick=5*j+u/2 := by cases hi <;> simp [tick,start,u] <;> omega
  have full : (5*j-5)+(5+u/2)=tick := by omega
  have small : tick<512 := by omega
  have bits := StairField2V3Trace.origin_letters x origin tr tick small
  have col := StockArchiveTruth.observedLabel (5*j-5) x ECDSAAdd.p row record ⟨u,u20⟩
  change (rawCol u).testBit row=letterBit (SkywalkTrace.code (WideReference.canonical ((5*j-5)+(5+u/2)) x ECDSAAdd.p)) u at col
  rw [full] at col
  unfold WideReference.canonical at col
  change origin (base (if q.val%2=0 then start+q.val/2 else 1028+start+q.val/2))=(rawCol u).testBit row
  rw [col]; unfold letterBit
  have parity : u%2=q.val%2 := by cases hi <;> simp [u] <;> omega
  rw [parity]
  split
  · exact bits.1
  · simpa only [tick,Nat.add_assoc] using bits.2

end ECDSAAdd.Entrant.StairPacket.WindowFieldHistory

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowParityDirty
set_option linter.unusedSimpArgs false
def lawful (t : Wire) : Aff→Prop
  | .x w => w≠t
  | .cx c w => c≠w ∧ c≠t ∧ w≠t
end ECDSAAdd.Entrant.StairPacket.WindowParityDirty

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowParityRelease
open Arithmetic Secp256k1 Challenge Baselines

end ECDSAAdd.Entrant.StairPacket.WindowParityRelease

end

section

namespace ECDSAAdd.Entrant.Stair44DivTerm
open Arithmetic MappedCompressed Secp256k1 OB5 DirectSkywalk Rolling1588.Integer
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
attribute [local irreducible] run wires measurementCount regularForward Rolling1588.reverse

theorem sig_pool (i : Nat) (hi : i≤511) (q : Wire) (hq : q∈skywalkPoolWires base) :
    sig i q∈skywalkPoolWires base := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
  have b := List.mem_range'_1.mp hj
  rw [sig_base i j hi]
  apply OB5.base_pool
  split <;> omega

theorem host_pool (q : Wire) (hq : q∈skywalkPoolWires base) :
    Rolling1588Lifetime.phaseHost q∈skywalkPoolWires base := by
  simp only [Rolling1588Lifetime.phaseHost,Equiv.trans_apply,Equiv.swap_apply_def]
  split_ifs <;> first | assumption | exact OB5.base_pool _ (by decide)

theorem raw511 (hn : (skywalkSharedWires base).Nodup) (d : Bool) (x : Nat) (hx0 : 0<x) (hx : x<p) (s : State) (m : List Bool)
    (first : W.CompactSkywalkStage base (SkywalkRails.encode false false (x:Int) (p:Int)) 1 s.basis) :
    run (Rolling1588TickGap.stackForward d) m s = pullState (sig 511) (run (regularForward base d 1 511) m s) := by
  rw [Rolling1588TickGap.stackForward_run_eq d x hx0 hx s m first,
    ←Rolling1588.Integer.stackForward_eq_packets,
    Rolling1588.Integer.stackForwardT_run d hn StackOB5.historyAbove x hx0 hx s m first,
    Rolling1588.Integer.forward_run d x hx0 hx s m first]

theorem reverse_input (x y : Nat) (hx0 : 0<x) (hx : x<p) (hn : (skywalkSharedWires base).Nodup)
    (s v : State) (input : SkywalkArithmeticInput base x y s.basis)
    (matchP : v.phase=(run (Rolling1588TickGap.firstPhase false) [] s).phase)
    (matchB : ∀q∈skywalkPoolWires base,v.basis q=(run (Rolling1588TickGap.firstPhase false) [] s).basis q)
    (m : List Bool) :
    let one := run (FrontierEntry1591Native.forward base) [] s
    ∃ raw : State, run (skywalkArithmeticClear base ++ head) m v = pullState (sig 505) raw ∧
      ∀q∈skywalkPoolWires base,raw.basis q=(run (regularForward base false 1 505) [] one).basis q := by
  dsimp only
  obtain ⟨one,eo⟩ : ∃ u : State,run (FrontierEntry1591Native.forward base) [] s=u := ⟨_,rfl⟩
  rw [eo]
  have st := FrontierEntry1591Native.caller_first_stageW base hn x y hx0 hx s [] input
  rw [eo] at st
  obtain ⟨ref,er⟩ : ∃ z : State,run (regularForward base false 1 511) [] one=z := ⟨_,rfl⟩
  let C := skywalkArithmeticClear base
  let w := run C [] v
  have orig : run (Rolling1588TickGap.firstPhase false) [] s = run C [] (pullState (sig 511) ref) := by
    simp only [Rolling1588TickGap.firstPhase,Rolling1588TickGap.tailPhase,run_append,List.take_nil,List.drop_nil]
    rw [eo,raw511 hn false x hx0 hx _ [] st,er]
  rw [orig] at matchP matchB
  have same := pool_run_agrees C (skywalkPoolWires base).toFinset EntryFuse.clear_pool5 [] v _ matchP
    (fun q hq => matchB q (List.mem_toFinset.mp hq))
  have twice : run C [] (run C [] (pullState (sig 511) ref))=pullState (sig 511) ref := by
    exact skywalkTerminalClear_twice (base 511) (base 512) (base 770) (arith_clear_gates base hn) _ [] []
  rw [twice] at same
  let v5 := pullState (sig 511) w
  have eq5 : w=pullState (sig 511) v5 := by
    apply State.extensionality
    · rfl
    · funext q; exact congrArg w.basis (sig_invol 511 (by decide) q).symm
  have eqb (q : Wire) (hq : q∈skywalkPoolWires base) : v5.basis q=ref.basis q := by
    have r := same.2 _ (List.mem_toFinset.mpr (sig_pool 511 (by decide) q hq))
    simpa only [pullState,sig_invol 511 (by decide)] using r
  have noM : measurementCount (skywalkArithmeticClear base)=0 := by simp [skywalkArithmeticClear,skywalkTerminalClear,measurementCount]
  rw [run_append,noM,List.take_zero,List.drop_zero]
  change ∃ raw,run head m w=pullState (sig 505) raw ∧ _
  rw [eq5]
  rw [←er] at eqb
  exact after_head x hx0 hx one st [] v5 eqb m

end ECDSAAdd.Entrant.Stair44DivTerm

end






section

namespace ECDSAAdd.Entrant.StairPacket.StockBaseline
open Arithmetic MappedCompressed WideReference Secp256k1
attribute [local irreducible] run Rolling1588TickGap.forward Rolling1588.Integer.regularForward
theorem forward_phase (d:Bool) (x:Nat) (good:Bounds x p) (i n:Nat) (lo:1 ≤ i) (hi:i+n≤512) (s:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p i s.basis):
    (run (Rolling1588TickGap.forward d i n) m (pullState (OB5.sig (i-1)) s)).phase=s.phase:=by
  have spec:=Rolling1588TickGap.forward_gen d x good.nonzero good.small n i lo hi s m stage
  obtain ⟨hp0,odd,cap,cop⟩:=StackOB5.prime_facts x good.nonzero good.small
  have ph:=(Rolling1588.Integer.regularForward_spec base d base_pool_nodup StackOB5.historyAbove x p i n hp0 good.nonzero odd cap (by norm_num [p]) good.small cop hi s m stage).1
  exact (congrArg State.phase spec).trans ph
end ECDSAAdd.Entrant.StairPacket.StockBaseline

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldView
open Arithmetic Secp256k1 MappedCompressed BalancedField Rolling1588 StairArchiveRaw StairArchiveTrace
open CodecBitSliceVerify StairArchiveNativeRows StairArchiveNativeCut StairArchiveRelease
open WindowFieldMask ArchiveFieldScratch StairField2V3Seg
def wire (q : Wire) := StairArchiveInactive.host (OB5.sig 511 q)
theorem injective : Function.Injective wire :=
  StairArchiveInactive.host.injective.comp (OB5.sig_injective 511 (by decide))
def high (q : Nat) := decide (8≤q)
def lane (q : Nat) : Fin 10 := ⟨if q%8<5 then q%8 else q%8+1,by split <;> omega⟩
def histPort (j q : Nat) := History5.historyMap base (5*(j+(if high q then 1 else 0))) (lane q)
def physical (j : Nat) := ((List.range 16).all (fun q=>fieldPort j q == wire (histPort j q))) &&
  (fieldPort j 16 == base 720) &&
  (List.range' 17 104).all (fun q=>fieldPort j q == wire (base (Placement5.H (8+(q-17)))))
/-- A product of swaps fixes every wire outside both of its lists. -/
theorem rebinder_fix : ∀ (rs hs : List Wire) (x : Wire), x ∉ rs → x ∉ hs →
    StairArchiveInactive.rebinder rs hs x = x
  | r :: rs, h :: hs, x, hr, hh => by
    simp only [List.mem_cons, not_or] at hr hh
    simp only [StairArchiveInactive.rebinder, Equiv.trans_apply]
    rw [rebinder_fix rs hs x hr.2 hh.2]
    exact Equiv.swap_apply_of_ne_of_ne hr.1 hh.1
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl

/-- The 352 history images avoid the rebinder's lists, so `wire` needs no swap chain here. -/
private theorem physicalHead :
    WindowBankCheck.banks.all (fun j => (List.range 16).all (fun q=>fieldPort j q == wire (histPort j q)))=true := by
  have hc : WindowBankCheck.banks.all (fun j => (List.range 16).all (fun q =>
      fieldPort j q == OB5.sig 511 (histPort j q) &&
      !(StairLoan.maskOf StairSchedule.exclusiveRoles).testBit (OB5.sig 511 (histPort j q)) &&
      !(StairLoan.maskOf (StairPhysicalLayout.hosts 87)).testBit (OB5.sig 511 (histPort j q)))) = true := by
    decide +kernel
  rw [List.all_eq_true] at hc ⊢
  intro j hj
  rw [List.all_eq_true]
  intro q hq
  have h := List.all_eq_true.mp (hc j hj) q hq
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨e, hr⟩, hh⟩ := h
  rw [beq_iff_eq, e, wire, StairArchiveInactive.host,
    rebinder_fix _ _ _ (StairLoan.not_mem_of_maskOf hr) (StairLoan.not_mem_of_maskOf hh)]
private theorem physicalTail : ((fieldPort 0 16 == base 720) &&
    (List.range' 17 104).all (fun q=>fieldPort 0 q == wire (base (Placement5.H (8+(q-17))))))=true := by
  have hc : ((fieldPort 0 16 == base 720) && (List.range' 17 104).all (fun q =>
      fieldPort 0 q == OB5.sig 511 (base (Placement5.H (8+(q-17)))) &&
      !(StairLoan.maskOf StairSchedule.exclusiveRoles).testBit (OB5.sig 511 (base (Placement5.H (8+(q-17))))) &&
      !(StairLoan.maskOf (StairPhysicalLayout.hosts 87)).testBit
        (OB5.sig 511 (base (Placement5.H (8+(q-17))))))) = true := by
    decide +kernel
  rw [Bool.and_eq_true] at hc ⊢
  refine ⟨hc.1, ?_⟩
  rw [List.all_eq_true] at hc ⊢
  intro q hq
  have h := hc.2 q hq
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨e, hr⟩, hh⟩ := h
  rw [beq_iff_eq, e, wire, StairArchiveInactive.host,
    rebinder_fix _ _ _ (StairLoan.not_mem_of_maskOf hr) (StairLoan.not_mem_of_maskOf hh)]
private theorem physical_ok : WindowBankCheck.banks.all physical=true := by
  rw [List.all_eq_true]
  intro j hj
  have hh := List.all_eq_true.mp physicalHead j hj
  have tl := physicalTail
  simp only [physical, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hh tl ⊢
  refine ⟨⟨hh, by rw [fieldPort_tail j 16 (le_refl _)]; exact tl.1⟩, fun q hq => ?_⟩
  rw [fieldPort_tail j q (by have := List.mem_range'_1.mp hq; omega)]
  exact tl.2 q hq
def lookup (l h : Bool) := (List.range 16).all (fun q=>
  CodecBitSliceVerify.get (StairArchiveNativeCut.canonical l h) q == CodecBitSliceVerify.get (storage (native (if high q then h else l) (high q))) (lane q))
private theorem lookup_ok (l h : Bool) : lookup l h=true := by cases l <;> cases h <;> decide +kernel
private theorem upper_zero (l h : Bool) : (List.range' 16 105).all (fun q=>CodecBitSliceVerify.get (StairArchiveNativeCut.canonical l h) q == 0)=true := by
  cases l <;> cases h <;> decide +kernel
set_option maxRecDepth 4000
set_option maxHeartbeats 600000
attribute [local irreducible] run wire StairArchiveNativeCut.canonical StairArchiveRelease.fieldPort CodecBitSliceVerify.get
def boundaryCols (j c : Nat) := StairArchiveNativeCut.canonical (decide (c≤j)) (decide (c≤j+1))

end ECDSAAdd.Entrant.StairPacket.WindowFieldView

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowParityDirty
set_option maxRecDepth 3000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] run mcx chain

instance (t : Wire) (g : Aff) : Decidable (lawful t g) := by cases g <;> unfold lawful <;> infer_instance
instance (q j : Wire) (xs : Hops) : Decidable (outside q j xs) := by unfold outside; infer_instance
instance dsafe (last target src : Wire) (xs : Hops) : Decidable (safe last target src xs) := by
  cases xs with
  | nil => unfold safe; infer_instance
  | cons pair tail =>
    obtain ⟨c,b⟩ := pair
    letI := dsafe last target b tail
    unfold safe; infer_instance

end ECDSAAdd.Entrant.StairPacket.WindowParityDirty

end

section

namespace ECDSAAdd.Entrant.Stair44DivTerm
open Arithmetic MappedCompressed Secp256k1 OB5 DirectSkywalk Rolling1588.Integer Stair44WalkMap
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
attribute [local irreducible] run wires measurementCount regularForward Rolling1588.reverse
  Stair44WalkRun.backward FrontierEntry1591NativeH.inverse FrontierEntry1591Native.forward

private def firstSites := [1026,514,1541,501,1542,500]
theorem fixed (s : State) (z : ∀j∈firstSites,s.basis (base j)=false) : pullState first s=s := by
  have a := cleanWireRebind id s s _ _ rfl (z 1026 (by decide)) (z 514 (by decide))
  have b := cleanWireRebind _ s s _ _ a (z 1541 (by decide)) (z 501 (by decide))
  exact cleanWireRebind _ s s _ _ b (z 1542 (by decide)) (z 500 (by decide))

private theorem input_zero (x y : Nat) (s : State) (input : SkywalkArithmeticInput base x y s.basis) :
    ∀j∈firstSites,s.basis (base j)=false := by
  have chk : ∀j∈firstSites,base j∈skywalkSharedWires base ∧ base j∉skywalkArithmeticDivisor base ∧
      base j∉skywalkArithmeticNumerator base := by decide +kernel
  intro j hj
  obtain ⟨a,b,c⟩ := chk j hj
  exact input.2.2 _ a b c

private theorem byPool {P : Program} (bound : wires P ⊆ (skywalkPoolWires base).toFinset)
    (t u : State) (bits : ∀q∈skywalkPoolWires base,t.basis q=u.basis q)
    (m : List Bool) : ∀q∈skywalkPoolWires base,(run P m t).basis q=(run P m u).basis q := by
  let v : State := ⟨t.phase,u.basis⟩
  have h := pool_run_agrees P _ bound m t v rfl (fun q hq => bits q (List.mem_toFinset.mp hq))
  intro q hq
  exact (h.2 q (List.mem_toFinset.mpr hq)).trans (congrFun (run_basis_records P v u m m rfl) q)

theorem inverse_end (x y : Nat) (hx : x<p) (hn : (skywalkSharedWires base).Nodup)
    (s logical actual : State) (input : SkywalkArithmeticInput base x y s.basis)
    (eq : pullState first actual=logical)
    (hb : ∀q∈skywalkPoolWires base,logical.basis q=(run (FrontierEntry1591Native.forward base) [] s).basis q)
    (m : List Bool) :
    run (renameProgram first (FrontierEntry1591NativeH.inverse base)) m actual =
      run (FrontierEntry1591NativeH.inverse base) m logical := by
  have bd := (FrontierEntry1591NativeH.wires_sub base base_pool_nodup).trans
    (FrontierEntry1591Native.native_pool base base_pool_nodup).2
  have keep := byPool bd logical _ hb m
  have orig := FrontierEntry1591NativeH.inverse_roundtrip base hn x y hx s [] m input
  rw [orig] at keep
  have z (j : Nat) (hj : j∈firstSites) : (run (FrontierEntry1591NativeH.inverse base) m logical).basis (base j)=false :=
    (keep _ (OB5.base_pool _ (by simp [firstSites] at hj; omega))).trans (input_zero x y s input _ hj)
  apply MappedCompressed.pullState_perm_injective first
  rw [run_rename _ first.injective,eq]
  exact (fixed _ z).symm

def routedClose := (skywalkArithmeticClear base ++ head) ++
  (Stair44WalkRun.backward false 490 ++ renameProgram first (FrontierEntry1591NativeH.inverse base))

theorem close (x y : Nat) (hx0 : 0<x) (hx : x<p) (hn : (skywalkSharedWires base).Nodup)
    (s v : State) (input : SkywalkArithmeticInput base x y s.basis)
    (phase : v.phase=(run (Rolling1588TickGap.firstPhase false) [] s).phase)
    (pool : ∀q∈skywalkPoolWires base,v.basis q=(run (Rolling1588TickGap.firstPhase false) [] s).basis q)
    (m : List Bool) :
    run routedClose m v=run (InverseFive23.lastPhase15 false) m v := by
  let C := skywalkArithmeticClear base ++ head
  let tape := m.drop (measurementCount C)
  let B := Stair44WalkRun.backward false 490
  let R := Rolling1588.reverse false 1 505
  let I := FrontierEntry1591NativeH.inverse base
  have sh : InverseFive23.lastPhase15 false=C ++ (R ++ I) := by
    simp only [C,head,R,I,InverseFive23.lastPhase15,InverseFive23.stackReverse15,
      InverseFive23.reverseTail15,P1,List.append_assoc]
  rw [sh,routedClose,run_append,run_append C]
  change run (B ++ renameProgram first I) tape (run C (m.take (measurementCount C)) v) =
    run (R ++ I) tape (run C (m.take (measurementCount C)) v)
  obtain ⟨a,ha,hb⟩ := reverse_input x y hx0 hx hn s v input phase pool (m.take (measurementCount C))
  change run C _ v=pullState (sig 505) a at ha
  rw [ha,run_append,run_append]
  have bm : measurementCount B=measurementCount R := (Stair44WalkRun.metrics false 490).2.2.1
  rw [bm]
  obtain ⟨one,eo⟩ : ∃ st : State,run (FrontierEntry1591Native.forward base) [] s=st := ⟨_,rfl⟩
  rw [eo] at hb
  have st := FrontierEntry1591Native.caller_first_stageW base hn x y hx0 hx s [] input
  rw [eo] at st
  have h1 := stage_one base false x p one st
  let ws := tape.take (measurementCount R)
  have rr := Stair44WalkCuts.backward_record false 490 x (by decide) hx0 hx one a [] ws h1 hb
  have rp := Stair44WalkCuts.restore_raw false 490 x (by decide) hx0 hx one a [] ws h1 hb
  apply inverse_end x y hx hn s _ _ input rr
  simpa only [eo] using rp

end ECDSAAdd.Entrant.Stair44DivTerm

end





section

namespace ECDSAAdd.Entrant.StairPacket.PartialSites
open Arithmetic MappedCompressed Partial
set_option maxRecDepth 20000
attribute [local irreducible] wires domain
theorem reverse_domain (d : Bool) : ∀ q ∈ wires (Shadow20.MergeCut.reverse d), domain q = true := by
  intro q h
  rw [domain_eq]
  exact Shadow20.MergeCut.rcovered d q h

theorem inside (n:Nat) (use:domain n=true):(16:Nat)≤n ∧ n≤1812:=by
  simp only [domain,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc] at use
  rcases use with ⟨lo,hi⟩|⟨lo,hi⟩|⟨lo,hi⟩|⟨lo,hi⟩
  all_goals exact ⟨Nat.le_trans (by decide) lo,Nat.le_trans hi (by decide)⟩
theorem range_pool (n:Nat) (lo:16 ≤ n) (hi:n≤1812):n∈skywalkPoolWires base:=by
  have hit:=StackOB5Base.base_pool (n-16) (by omega)
  simpa only [base,Nat.sub_add_cancel lo] using hit
theorem pool_partial (d:Bool):wires (Shadow20.MergeCut.reverse d)⊆(skywalkPoolWires base).toFinset:=by
  intro q h
  have b:=inside q (reverse_domain d q h)
  exact List.mem_toFinset.mpr (range_pool q b.1 b.2)
theorem pool_old (d:Bool) (i n:Nat) (lo:1 ≤ i) (hi:i+n≤512):wires (Rolling1588.reverse d i n)⊆(skywalkPoolWires base).toFinset:=by
  intro q h
  rw [Rolling1588.reverse_support_eq,NewStackOB5.reverse_support_eq] at h
  obtain ⟨k,rfl,range⟩:=StackOB5Base.integerSites_mem q |>.mp ((StackOB5.support_gen i n lo hi).2 q h)
  exact List.mem_toFinset.mpr (StackOB5Base.base_pool k (by omega))
end ECDSAAdd.Entrant.StairPacket.PartialSites

end

section

namespace ECDSAAdd.Entrant.StairPacket.StockRowVector
open Arithmetic MappedCompressed Secp256k1 StockCanonicalRow StockStrongChain
open StairArchiveRaw WideReference ArchiveStockSuffix ArchivePortAction
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

theorem historical (b i x p:Nat) (c:SkywalkNat.State→Bool) (r:Nat)
    (labels:Encodes (value x p i b c) r):ArchiveStockRows.Chronology i x p r:=by
  intro j
  have bit:=labels ⟨j,by omega⟩
  simpa only [value,key,rawBit,j.isLt,if_true] using bit

end ECDSAAdd.Entrant.StairPacket.StockRowVector

end

section

namespace ECDSAAdd.Entrant.StairPacket.StockWalkPrefix
open Arithmetic MappedCompressed Secp256k1 WideReference
set_option maxRecDepth 8500
set_option maxHeartbeats 2000000
attribute [local irreducible] run Rolling1588TickGap.forward Rolling1588.Integer.regularForward measurementCount renameProgram
def first (d:Bool):Program:=Stair44WalkRun.forward d 29
def regular (d:Bool) (s:State) (m:List Bool):State:=run (Rolling1588.Integer.regularForward base d 1 44) m s
theorem cut120 (d:Bool) (x:Nat) (good:Bounds x p) (s a:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 1 s.basis) (input:pullState Stair44WalkMap.first a=s):
    Rolling1588.Integer.Stage base d x p 45 (regular d s m).basis ∧
    pullState Stair44WalkMap.rest (run (first d) m a)=pullState (OB5.sig 44) (regular d s m):=by
  obtain ⟨hp0,odd,cap,cop⟩:=StackOB5.prime_facts x good.nonzero good.small
  have spec:=Rolling1588.Integer.regularForward_spec base d base_pool_nodup StackOB5.historyAbove x p 1 44 hp0 good.nonzero odd cap (by norm_num [p]) good.small cop (by decide) s m stage
  refine ⟨spec.2,?_⟩
  have entry:=Stair44WalkRun.forward_run d 29 x good.nonzero good.small s a m stage input
  have logical:=Rolling1588TickGap.forward_gen d x good.nonzero good.small 44 1 (by decide) (by decide) s m stage
  have init:pullState (OB5.sig 0) s=s:=by
    apply State.extensionality _ s
    · rfl
    · funext q;exact congrArg s.basis (OB5.sig_zero q)
  rw [show 1-1=0 from rfl,init] at logical
  exact entry.trans logical

def forwardEnd (d:Bool) (n:Nat):Program:=Shadow20.MergeCut.forward d++Rolling1588TickGap.forward d 426 n
theorem split (d:Bool) (n:Nat):WindowWalkCosts.forward d n=first d++renameProgram Stair44WalkMap.rest (forwardEnd d n):=by
  simp only [WindowWalkCosts.forward,first,Stair44WalkRun.forward,forwardEnd,renameProgram,List.map_append,List.append_assoc]
theorem placed (d:Bool) (n x:Nat) (good:Bounds x p) (s a:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 1 s.basis) (input:pullState Stair44WalkMap.first a=s):
    pullState Stair44WalkMap.rest (run (WindowWalkCosts.forward d n) m a)=
      run (forwardEnd d n) (m.drop (measurementCount (first d))) (pullState (OB5.sig 44) (regular d s m)):=by
  rw [split,run_append,run_take,run_rename _ Stair44WalkMap.rest.injective,(cut120 d x good s a m stage input).2]
end ECDSAAdd.Entrant.StairPacket.StockWalkPrefix

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldView
open Arithmetic Secp256k1 MappedCompressed BalancedField StairArchiveTen StairArchiveInactive
open StairArchiveNativeCut ArchiveFieldScratch WindowFieldMask WindowFieldCosts StairField2V3Seg
attribute [local irreducible] run wires measurementCount wire group StairArchiveInactive.packet
set_option maxRecDepth 2600
set_option maxHeartbeats 500000

def surface : Finset Wire := ((Finset.Icc 1 84).biUnion (fun j=>wires (packet false j) ∪ wires (packet true j))) ∪ bankIds.biUnion inside
def tracks (actual ideal : State) := ∀q∈surface,q≠base 720→actual.basis q=ideal.basis q
def StockCut (c : Nat) (origin : BasisState) (r : State) : Prop :=
  r.basis (base 720)=false ∧ ∃ (X Y : Fp) (ideal : State),
    Rolling1588.CutFrame c origin X Y (pullState wire ideal) ∧ tracks r ideal

private def allowedTag (k : Nat) := !(cover k).contains (preimage k (base 720))
theorem tagged : (List.range' 1 84).all allowedTag=true :=
  List.all_eq_true.mpr fun k hk =>
    ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp WindowSites.opk_both_chk k hk)).1
private theorem packetUses (d : Bool) (k : Nat) (lo : 1≤k) (hi : k≤84) {q : Wire} (h : q∈wires (packet d k)) :
    q∈surface ∧ q≠base 720 := by
  constructor
  · apply Finset.mem_union_left
    apply Finset.mem_biUnion.mpr
    refine ⟨k,Finset.mem_Icc.mpr ⟨lo,hi⟩,?_⟩
    cases d
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h
  · rintro rfl
    have yes := original d k (by omega) h
    have no := List.all_eq_true.mp tagged k (List.mem_range'_1.mpr ⟨lo,by omega⟩)
    simp [allowedTag,yes] at no

private theorem follow (P : Program) (m : List Bool) (a b : State) (h : tracks a b) (tag : a.basis (base 720)=false)
    (incl : ∀q∈wires P,q∈surface ∧ q≠base 720) :
    tracks (run P m a) (run P m b) ∧ (run P m a).basis (base 720)=false := by
  have bound := Arithmetic.run_local_increment P a b m (fun q hq=>h q (incl q hq).1 (incl q hq).2)
  constructor
  · intro q use off
    by_cases gate : q∈wires P
    · exact bound.2 q gate
    · rw [run_preserves_outside _ _ _ _ gate,run_preserves_outside _ _ _ _ gate,h q use off]
  · rw [run_preserves_outside _ _ _ _ (fun use=>(incl _ use).2 rfl),tag]

end ECDSAAdd.Entrant.StairPacket.WindowFieldView

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldParity
open Arithmetic MappedCompressed CodecBitSliceVerify StairArchiveNativeRows WindowParityDirty
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 100000
set_option linter.unusedSimpArgs false
def parity (cs : Cols) := ((List.range 16).map (get cs)).foldr (· ^^^ ·) 0
theorem matchedParity (d : Bool) :
    parity (ArchivePortAction.code d) = parity (StairArchiveNativeCut.canonical d d) := by
  cases d <;> decide +kernel
theorem region_run (d : Bool) (row : Nat) (_rb : row<63145) (m : List Bool) (s : State)
    (_data : ∀i<16,s.basis i=(get (ArchivePortAction.code d) i).testBit row) :
    run region m s = flip 16 (((parity (ArchivePortAction.code d)).testBit row) ^^
      ((parity (StairArchiveNativeCut.canonical d d)).testBit row)) s := by
  simp [region, run, matchedParity]
end ECDSAAdd.Entrant.StairPacket.WindowFieldParity

end

section

namespace ECDSAAdd.Entrant.Stair44Kernel
open Arithmetic MappedCompressed Secp256k1 OB5 DirectSkywalk Rolling1588.Integer Stair44WalkMap
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
attribute [local irreducible] run wires measurementCount regularForward Rolling1588TickGap.forward
  Stair44WalkRun.forward FrontierEntry1591Native.forward

def firstR := renameProgram first (FrontierEntry1591Native.forward base)
def openR (d : Bool) (a : Nat) := firstR ++ Stair44WalkRun.forward d a
def openS (d : Bool) (a : Nat) := FrontierEntry1591Native.forward base ++ Rolling1588TickGap.forward d 1 (15+a)

private theorem inFix (x y : Nat) (s : State) (h : SkywalkArithmeticInput base x y s.basis) : pullState first s=s := by
  let l := [1026,514,1541,501,1542,500]
  have tab : ∀j∈l,base j∈skywalkSharedWires base ∧ base j∉skywalkArithmeticDivisor base ∧
      base j∉skywalkArithmeticNumerator base := by decide +kernel
  have z (j : Nat) (hj : j∈l) := h.2.2 _ (tab j hj).1 (tab j hj).2.1 (tab j hj).2.2
  have a := cleanWireRebind id s s _ _ rfl (z 1026 (by decide)) (z 514 (by decide))
  have b := cleanWireRebind _ s s _ _ a (z 1541 (by decide)) (z 501 (by decide))
  exact cleanWireRebind _ s s _ _ b (z 1542 (by decide)) (z 500 (by decide))

theorem open_count (d : Bool) (a : Nat) : measurementCount (openR d a)=measurementCount (openS d a) := by
  rw [openR,openS,measurementCount_append,measurementCount_append,firstR,(renameProgram_counts _ _).2,
    (Stair44WalkRun.metrics d a).1.2.1]

theorem open_run (d : Bool) (a x y : Nat) (atCut : 1+(15+a)∈[425,505,506]) (hx0 : 0<x) (hx : x<p)
    (hn : (skywalkSharedWires base).Nodup) (s : State) (input : SkywalkArithmeticInput base x y s.basis)
    (m : List Bool) : run (openR d a) m s=run (openS d a) m s := by
  rw [openR,openS,run_append,run_append,firstR,(renameProgram_counts _ _).2]
  let N := FrontierEntry1591Native.forward base
  let mn := m.take (measurementCount N)
  have r := run_rename first first.injective N mn s
  rw [inFix x y s input] at r
  have st := stage_one base d x p _ (FrontierEntry1591Native.caller_first_stageW base hn x y hx0 hx s mn input)
  exact Stair44WalkCuts.forward_done d a x atCut hx0 hx _ _ _ st r

theorem with_tail (d : Bool) (a x y : Nat) (atCut : 1+(15+a)∈[425,505,506]) (hx0 : 0<x) (hx : x<p)
    (hn : (skywalkSharedWires base).Nodup) (s : State) (input : SkywalkArithmeticInput base x y s.basis)
    (T : Program) (m : List Bool) :
    run (openR d a ++ T) m s=run (openS d a ++ T) m s := by
  rw [run_append,run_append,open_count,open_run d a x y atCut hx0 hx hn s input]

end ECDSAAdd.Entrant.Stair44Kernel

end




section

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldView
open Arithmetic MappedCompressed BalancedField Secp256k1 StairArchiveRelease StairArchiveInactive
open StairArchiveNativeCut ArchiveFieldScratch WindowFieldMask StairField2V3RecScratch StairPhysicalLayout
set_option maxRecDepth 2200
set_option maxHeartbeats 500000

def regular (z : Wire) := !(EP.contains z) && !((futurePayload 87).contains z)
private def archiveGood (j : Nat) := (List.range 121).all (fun q => q==16 || regular (host.symm (fieldPort j q)))
/-- `physicalHead` already pins `fieldPort j q = wire (histPort j q)`, so `host.symm` cancels and only
`regular` is evaluated. -/
private theorem portsHead :
    WindowBankCheck.banks.all (fun j => (List.range 16).all (fun q => regular (host.symm (fieldPort j q))))=true := by
  have hr : WindowBankCheck.banks.all (fun j =>
      (List.range 16).all (fun q => regular (OB5.sig 511 (histPort j q)))) = true := by
    have hm : WindowBankCheck.banks.all (fun j => (List.range 16).all (fun q =>
        !(WindowBankCheck.maskOf EP).testBit (OB5.sig 511 (histPort j q)) &&
        !(WindowBankCheck.maskOf (futurePayload 87)).testBit (OB5.sig 511 (histPort j q)))) = true := by
      decide +kernel
    simpa only [regular, WindowBankCheck.maskOf_testBit] using hm
  rw [List.all_eq_true] at hr ⊢
  intro j hj
  rw [List.all_eq_true]
  intro q hq
  have e := List.all_eq_true.mp (List.all_eq_true.mp physicalHead j hj) q hq
  rw [beq_iff_eq] at e
  rw [e, wire, Equiv.symm_apply_apply]
  exact List.all_eq_true.mp (hr j hj) q hq
private theorem portsTail :
    (List.range' 16 105).all (fun q => q==16 || regular (host.symm (fieldPort 0 q)))=true := by
  have hr : (List.range' 17 104).all (fun q => regular (OB5.sig 511 (base (Placement5.H (8+(q-17)))))) = true := by
    have hm : (List.range' 17 104).all (fun q =>
        !(WindowBankCheck.maskOf EP).testBit (OB5.sig 511 (base (Placement5.H (8+(q-17))))) &&
        !(WindowBankCheck.maskOf (futurePayload 87)).testBit
          (OB5.sig 511 (base (Placement5.H (8+(q-17)))))) = true := by
      decide +kernel
    simpa only [regular, WindowBankCheck.maskOf_testBit] using hm
  have tl := physicalTail
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at tl
  rw [List.all_eq_true]
  intro q hq
  by_cases h16 : q = 16
  · subst h16; rfl
  · have hq' : q ∈ List.range' 17 104 := by
      have := List.mem_range'_1.mp hq; exact List.mem_range'_1.mpr ⟨by omega, by omega⟩
    rw [tl.2 q hq', wire, Equiv.symm_apply_apply, List.all_eq_true.mp hr q hq', Bool.or_true]
private theorem portsCheck : WindowBankCheck.banks.all archiveGood=true := by
  rw [List.all_eq_true]
  intro j hj
  have hh := List.all_eq_true.mp portsHead j hj
  rw [archiveGood, List.all_eq_true]
  intro q hq
  have hq' := List.mem_range.mp hq
  by_cases lo : q < 16
  · have e := List.all_eq_true.mp hh q (List.mem_range.mpr lo)
    simp only [e, Bool.or_true]
  · have e := List.all_eq_true.mp portsTail q (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    rw [fieldPort_tail j q (by omega)]
    exact e
private theorem cleanPort (j q : Nat) (jb : j∈bankIds) (qb : q<121) (ne : fieldPort j q≠base 720) :
    Off (host.symm (fieldPort j q)) ∧ host.symm (fieldPort j q)∉futurePayload 87 := by
  have jm : j∈WindowBankCheck.banks := by simpa [bankIds,WindowBankCheck.banks] using jb
  have ok := List.all_eq_true.mp (List.all_eq_true.mp portsCheck _ jm) q (List.mem_range.mpr qb)
  have eq16 : fieldPort j 16=base 720 := by
    simp only [bankIds,Finset.mem_insert,Finset.mem_singleton] at jb
    rcases jb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have qne : q≠16 := fun h=>ne (h ▸ eq16)
  simp only [beq_iff_eq,Bool.or_eq_true,regular,Bool.and_eq_true,Bool.not_eq_true'] at ok
  rcases ok with h|⟨f,g⟩
  · contradiction
  · refine ⟨off_of_not_EP _ ?_,?_⟩
    · intro h; simp [h] at f
    · intro h; simp [h] at g

private theorem packet_original (d : Bool) (k : Nat) :
    packet d k=renameProgram host (renameProgram (OB5.sig 511) (Rolling1588.packet d k)) := by
  rw [packet,hosts_eq,StairGroups.packet_zero]; rfl

private theorem groupOne (d : Bool) (k : Nat) : Rolling1588.groups d k 1=Rolling1588.packet d k := by
  cases d <;> simp only [Rolling1588.groups,PacketSequence.program,Bool.false_eq_true,if_true,if_false,
    List.nil_append,List.append_nil]
attribute [local irreducible] surface StairArchiveInactive.host OB5.sig wires Rolling1588.packet Rolling1588.groups StairArchiveInactive.packet futurePayload Off
theorem reliable {q : Wire} (use : q∈surface) (ntag : q≠base 720) :
    Off (host.symm q) ∧ host.symm q∉futurePayload 87 := by
  rw [surface,Finset.mem_union] at use
  rcases use with packet_|archive_
  · obtain ⟨k,hk,dirs⟩ := Finset.mem_biUnion.mp packet_
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hk
    have both (d : Bool) (used : q∈wires (packet d k)) : Off (host.symm q) ∧ host.symm q∉futurePayload 87 := by
      rw [packet_original,renameProgram_support] at used
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp used
      rw [Equiv.symm_apply_apply]
      rw [←groupOne d k] at hv
      constructor
      · cases d
        · exact StairField2V3ExitRec.groupsF_off k 1 lo (by omega) v hv
        · exact groups_off k 1 lo (by omega) v hv
      · intro bad
        exact StairField2V3Groups.groups_avoid_payload d 87 (by decide) 1 k
          (by change k+1≤85; omega) v bad hv
    exact (Finset.mem_union.mp dirs).elim (both false) (both true)
  · obtain ⟨j,hj,hq⟩ := Finset.mem_biUnion.mp archive_
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact cleanPort j i hj (Finset.mem_range.mp hi) ntag

theorem from_record (c : Nat) (origin : BasisState) (X Y : Fp) (r s : State)
    (cut : Rolling1588.CutFrame c origin X Y (pullState (OB5.sig 511) s))
    (tag : r.basis (base 720)=false)
    (hosted : ∀q, r.basis (host q)=r.basis q)
    (agrees : ∀ q, Off q → q∉futurePayload 87 → r.basis q=s.basis q) :
    StockCut c origin r := by
  let b := pullState host.symm s
  have back : pullState wire b=pullState (OB5.sig 511) s := by
    apply State.extensionality; · rfl
    funext q; change s.basis (host.symm (host (OB5.sig 511 q)))=_
    rw [Equiv.symm_apply_apply]; rfl
  refine ⟨tag,X,Y,b,back.symm ▸ cut,?_⟩
  intro q hq ntag
  have ready := reliable hq ntag
  have fixed := hosted (host.symm q)
  rw [Equiv.apply_symm_apply] at fixed
  exact fixed.trans (agrees _ ready.1 ready.2)

theorem host_fixed (r : State) (zero : ∀q∈StairSchedule.exclusiveRoles++hosts 87,r.basis q=false) :
    ∀q,r.basis (host q)=r.basis q := by
  have general (rs hs : List Wire) (clean : ∀q∈rs++hs,r.basis q=false) :
      ∀q,r.basis (rebinder rs hs q)=r.basis q := by
    induction rs generalizing hs with
    | nil => cases hs <;> intro q <;> rfl
    | cons a rest ih =>
      cases hs with
      | nil => intro q; rfl
      | cons b tail =>
        intro q
        have a0 := clean a (by simp)
        have b0 := clean b (by simp)
        have tails := ih tail (fun q h => clean q (by simpa only [List.mem_append,List.mem_cons] using (show (q=a ∨ q∈rest) ∨ q=b ∨ q∈tail from by rcases List.mem_append.mp h with left|right; exact Or.inl (Or.inr left); exact Or.inr (Or.inr right))))
        change r.basis ((Equiv.swap a b) (rebinder rest tail q)) = _
        rw [←tails q]; generalize rebinder rest tail q=v
        by_cases av : v=a
        · subst v; simp [a0,b0]
        by_cases bv : v=b
        · subst v; simp [a0,b0]
        rw [Equiv.swap_apply_of_ne_of_ne av bv]
  rw [host]; exact general _ _ zero
end ECDSAAdd.Entrant.StairPacket.WindowFieldView

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldView
open Arithmetic Secp256k1 MappedCompressed BalancedField StairArchiveTen StairArchiveInactive
open StairArchiveNativeCut ArchiveFieldScratch WindowFieldMask WindowFieldCosts StairField2V3Seg WindowFieldJourney
attribute [local irreducible] run group ten measurementCount packet surface
  ArchiveStockRows.Chronology Rolling1588.CutFrame StairArchiveNativeCut.canonical
set_option maxRecDepth 1600
set_option maxHeartbeats 400000

def span : Leg → Nat×Nat
  | .native j n => (j,n)
  | .paired j => (j,2)
def next (d : Bool) (l : Leg) := if d then (span l).1+(span l).2 else (span l).1
def prev (d : Bool) (l : Leg) := if d then (span l).1 else (span l).1+(span l).2
def feasible : Leg→Prop
  | .native j n => 1≤j ∧ j+n≤85
  | .paired j => j∈bankIds
def path (d : Bool) : Nat→List Leg→Prop
  | _,[] => True
  | c,l::ls => c=prev d l ∧ feasible l ∧ path d (next d l) ls
end ECDSAAdd.Entrant.StairPacket.WindowFieldView

end

-- oddten:begin SEM
section



namespace ECDSAAdd.Entrant.StairArchiveInactive
set_option maxHeartbeats 900000
set_option maxRecDepth 22000
attribute [local irreducible] StairPacket.WindowFieldCosts.opk wires preimage cover savedSites

/-- oddten: dadon's `packet_avoids` for the field group's own packets (through the record footprint). -/
theorem ot_packet_avoids (j : Nat) (hj : j∈ECDSAAdd.Entrant.StairPacket.Shadow20.MixedFieldBanks.mixedBankList) (d second : Bool)
    (q : Wire) (save : q∈savedSites j second) :
    q∉wires (StairPacket.WindowFieldCosts.opk d (if second then j+1 else j)) :=
  fun used => ECDSAAdd.Entrant.StairPacket.Shadow20.MixedFieldBanks.packet_avoids_mixed j hj d second q save (StairPacket.WindowFieldCosts.ot_opk_sub d _ used)

/-- oddten: dadon's `advance`, packet := the field group's own packet. -/
theorem ot_advance (start : Nat) (hs : start∈ECDSAAdd.Entrant.StairPacket.Shadow20.MixedFieldBanks.mixedBankList) (d second : Bool) (m : List Bool)
    (reference actual : State)
    (same : ∀ q ∉ savedSites start second, actual.basis q = reference.basis q) :
    let p := StairPacket.WindowFieldCosts.opk d (if second then start+1 else start)
    ((run p m actual).phase ^^ actual.phase) = ((run p m reference).phase ^^ reference.phase) ∧
    (∀ q ∉ savedSites start second, (run p m actual).basis q = (run p m reference).basis q) ∧
    (∀ q ∈ savedSites start second, (run p m actual).basis q = actual.basis q) := by
  let p := StairPacket.WindowFieldCosts.opk d (if second then start+1 else start)
  have unchanged := ot_packet_avoids start hs d second
  have act := Arithmetic.run_local_increment p actual reference m
    (fun q hq => same q (fun h => unchanged q h hq))
  refine ⟨act.1, ?_, fun q hq => run_preserves_outside p m actual q (unchanged q hq)⟩
  intro q keep
  by_cases used : q∈wires p
  · exact act.2 q used
  · exact (run_preserves_outside p m actual q used).trans ((same q keep).trans
      (run_preserves_outside p m reference q used).symm)

end ECDSAAdd.Entrant.StairArchiveInactive
end

section
namespace ECDSAAdd.Entrant.StairArchiveNativeCut
open Arithmetic CodecBitSliceVerify StairArchiveRelease StairArchiveSlots StairArchiveNativeRows
open StairArchiveInactive
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
attribute [local irreducible] run StairPacket.WindowFieldCosts.opk fieldHook fieldPort inputCols outputCols CodecBitSliceVerify.get savedSites

theorem ot_xor_cancel (a b c : Bool) (h : (a ^^ c)=(b ^^ c)) : a=b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- oddten: dadon's `stage_packet` (one hook, then the field group's own packet). -/
theorem ot_stage_packet (j : Nat) (hstart : j∈ECDSAAdd.Entrant.StairPacket.Shadow20.MixedFieldBanks.mixedBankList) (hj : j∈List.range' 1 83)
    (rev last : Bool) (row : Nat) (hr : row<63145) (m n : List Bool) (a ref : State)
    (change : frame j row (inputCols (fromStage rev last)) a)
    (out : exterior j a ref) (phase : a.phase=ref.phase)
    (entryFrame : frame j row (before rev last) ref)
    (endFrame : frame j row (after rev last)
      (run (StairPacket.WindowFieldCosts.opk (!rev) (if rev ^^ last then j+1 else j)) n ref)) :
    let c := run (fieldHook j (fromStage rev last)) m a
    let p := StairPacket.WindowFieldCosts.opk (!rev) (if rev ^^ last then j+1 else j)
    let s := run p n c
    let t := run p n ref
    s.phase=t.phase ∧ exterior j s t ∧ frame j row (inputCols (toStage rev last)) s := by
  let active := rev ^^ last
  let fromC := outputCols (fromStage rev last)
  let toC := inputCols (toStage rev last)
  let c := run (fieldHook j (fromStage rev last)) m a
  let p := StairPacket.WindowFieldCosts.opk (!rev) (if active then j+1 else j)
  have admin := StairArchiveAllPorts.field_run j hj _ row hr m a change
  have hchecks := all_checks rev last
  change (agrees active false fromC (before rev last) &&
    agrees active false toC (after rev last) && agrees active true fromC toC)=true at hchecks
  simp only [Bool.and_eq_true] at hchecks
  have same : ∀ z∉savedSites j active, c.basis z=ref.basis z := by
    intro z hz
    by_cases hz' : z∈inside j
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hz'
      have hh : q∉held active := fun h => hz ((held_at j hj active q hq).mpr h)
      exact (admin.2.1 q hq).trans ((congrArg (fun v : Nat => v.testBit row)
        (column _ _ _ _ hchecks.1.1 q hq (decide_eq_false hh))).trans (entryFrame q hq).symm)
    · exact (admin.2.2 z hz').trans (out z hz')
  have body :
      ((run p n c).phase ^^ c.phase) = ((run p n ref).phase ^^ ref.phase) ∧
      (∀ z ∉ savedSites j active, (run p n c).basis z = (run p n ref).basis z) ∧
      (∀ z ∈ savedSites j active, (run p n c).basis z = c.basis z) :=
    ot_advance j hstart (!rev) active n ref c same
  have cphase : c.phase=ref.phase := admin.1.trans phase
  change (run p n c).phase = (run p n ref).phase ∧ exterior j (run p n c) (run p n ref) ∧ frame j row toC (run p n c)
  refine ⟨?_, ?_, ?_⟩
  · have v := body.1
    change ((run p n c).phase ^^ c.phase) = ((run p n ref).phase ^^ ref.phase) at v
    rw [cphase] at v
    exact ot_xor_cancel _ _ _ v
  · intro z hz
    apply body.2.1 z
    intro h
    rw [held_eq j hj active] at h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact hz (Finset.mem_image.mpr ⟨q,held_bounded _ hq,rfl⟩)
  · intro q hq
    by_cases hold : q∈held active
    · exact (body.2.2 _ ((held_at j hj active q hq).mpr hold)).trans
        ((admin.2.1 q hq).trans (congrArg (fun v : Nat => v.testBit row)
          (column _ _ _ _ hchecks.2 q hq (decide_eq_true hold))))
    · exact (body.2.1 _ (fun z => hold ((held_at j hj active q hq).mp z))).trans
        ((endFrame q hq).trans (congrArg (fun v : Nat => v.testBit row)
          (column _ _ _ _ hchecks.1.2 q hq (decide_eq_false hold))).symm)

end ECDSAAdd.Entrant.StairArchiveNativeCut
end

section
namespace ECDSAAdd.Entrant.StairArchiveTen
open CodecBitSliceVerify StairArchiveRelease StairArchiveNativeCut StairArchiveInactive
open ArchiveFieldScratch StairPacket.WindowFieldCosts

def otapeS (j : Nat) (rev : Bool) (m : List Bool) := (tapeA j rev m).drop (measurementCount (ofirst j rev))
def otapeB (j : Nat) (rev : Bool) (m : List Bool) := (otapeS j rev m).drop (measurementCount (fieldHook j (shift rev)))
def otapeL (j : Nat) (rev : Bool) (m : List Bool) := (otapeB j rev m).drop (measurementCount (osecond j rev))
def orefMiddle (j : Nat) (rev : Bool) (m : List Bool) (s : State) :=
  run (ofirst j rev) (tapeA j rev m) s
def orefExit (j : Nat) (rev : Bool) (m : List Bool) (s : State) :=
  run (osecond j rev) (otapeB j rev m) (orefMiddle j rev m s)

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

/-- oddten: dadon's `ten_run` around the field group's own packets. -/
theorem ot_ten_run (j : Nat) (hs : j∈ECDSAAdd.Entrant.StairPacket.Shadow20.MixedFieldBanks.mixedBankList) (hj : j∈List.range' 1 83)
    (rev : Bool) (row : Nat) (hr : row<63145) (m : List Bool) (a r : State)
    (arch : frame j row (inputCols (enter rev)) a)
    (same : exterior j a r) (ph : a.phase = r.phase)
    (before_ : frame j row (canonical (!rev) (!rev)) r)
    (middle_ : frame j row middle (orefMiddle j rev m r))
    (after_ : frame j row (canonical rev rev) (orefExit j rev m r)) :
    let actual := run (oten j rev) m a
    let final := orefExit j rev m r
    actual.phase=final.phase ∧ exterior j actual final ∧ frame j row (outputCols (leave rev)) actual := by
  let a0 := run (fieldHook j (enter rev)) m a
  let a1 := run (ofirst j rev) (tapeA j rev m) a0
  let a2 := run (fieldHook j (shift rev)) (otapeS j rev m) a1
  let a3 := run (osecond j rev) (otapeB j rev m) a2
  let a4 := run (fieldHook j (leave rev)) (otapeL j rev m) a3
  have f : a1.phase=(orefMiddle j rev m r).phase ∧ exterior j a1 (orefMiddle j rev m r) ∧
      frame j row (inputCols (shift rev)) a1 := by
    simpa only [fromStage, toStage, before, after, Bool.false_eq_true, if_false, Bool.xor_false,
      ofirst, orefMiddle] using ot_stage_packet j hs hj rev false row hr m (tapeA j rev m) a r
        arch same ph before_ (by simpa only [after, Bool.false_eq_true, if_false, Bool.xor_false, ofirst, orefMiddle] using middle_)
  have z : a3.phase=(orefExit j rev m r).phase ∧ exterior j a3 (orefExit j rev m r) ∧
      frame j row (inputCols (leave rev)) a3 := by
    have eq : (if rev ^^ true then j+1 else j) = (if rev then j else j+1) := by cases rev <;> rfl
    simpa only [fromStage, toStage, before, after, if_true, eq, osecond, orefExit] using
      ot_stage_packet j hs hj rev true row hr (otapeS j rev m) (otapeB j rev m) a1 (orefMiddle j rev m r)
        f.2.2 f.2.1 f.1 middle_ (by simpa only [after, if_true, eq, osecond, orefExit] using after_)
  have last := StairArchiveAllPorts.field_run j hj (leave rev) row hr (otapeL j rev m) a3 z.2.2
  have shape : run (oten j rev) m a = a4 := by
    simp only [oten, run_append, run_take]
    rfl
  rw [shape]
  exact ⟨last.1.trans z.1, fun q hq => (last.2.2 q hq).trans (z.2.1 q hq), last.2.1⟩

end ECDSAAdd.Entrant.StairArchiveTen
end

section
namespace ECDSAAdd.Entrant.StairPacket.WindowFieldMask
open Arithmetic MappedCompressed StairArchiveRelease StairArchiveNativeCut StairArchiveInactive
open ArchiveFieldScratch StairArchiveTen CodecBitSliceVerify WindowFieldCosts

attribute [local irreducible] run StairArchiveInactive.packet StairArchiveRelease.fieldHook
  WindowFieldCosts.ofirst WindowFieldCosts.osecond WindowFieldCosts.oten
  StairArchiveRelease.fieldPort StairArchiveRelease.outputCols StairArchiveRelease.inputCols
  StairArchiveNativeCut.canonical CodecBitSliceVerify.get
set_option maxRecDepth 1200
set_option maxHeartbeats 360000
set_option linter.constructorNameAsVariable false
/-- oddten: dadon's `ten_masked` around the field group's own packets. -/
theorem ot_ten_masked (j : Nat) (hs : j ∈ ECDSAAdd.Entrant.StairPacket.Shadow20.MixedFieldBanks.mixedBankList) (hj : j ∈ List.range' 1 83)
    (rev : Bool) (row : Nat) (hr : row < 63145) (m : List Bool) (a r : State)
    (other : Finset Wire) (apart : ∀ q ∈ inside j, q ∉ other)
    (ha : avoids (ofirst j rev) other) (hb : avoids (osecond j rev) other)
    (arch : frame j row (inputCols (enter rev)) a) (same : offBanks (bank j) other a r)
    (ph : a.phase = r.phase)
    (before_ : frame j row (StairArchiveNativeCut.canonical (!rev) (!rev)) r)
    (middle_ : frame j row middle (orefMiddle j rev m r))
    (after_ : frame j row (StairArchiveNativeCut.canonical rev rev) (orefExit j rev m r)) :
    let next := run (oten j rev) m a
    let final := orefExit j rev m r
    next.phase = final.phase ∧ offBanks (bank j) other next final ∧
      frame j row (outputCols (leave rev)) next := by
  let shadow := mask other a r
  have mid : orefMiddle j rev m shadow = mask other a (orefMiddle j rev m r) := by
    exact mask_run (ofirst j rev) other _ a r ha
  have fin : orefExit j rev m shadow = mask other a (orefExit j rev m r) := by
    unfold orefExit
    rw [mid, mask_run]
    exact hb
  have outer : exterior j a shadow := by
    intro q hq
    by_cases qmem : q ∈ other
    · simp [shadow, mask, qmem]
    · have qbank : q ∉ bank j := by
        intro bad
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp bad
        exact hq (Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),rfl⟩)
      simpa [shadow,mask,qmem] using same q qbank qmem
  have mm : frame j row middle (orefMiddle j rev m shadow) := mid ▸ mask_frame _ _ _ _ _ _ apart middle_
  have ff : frame j row (StairArchiveNativeCut.canonical rev rev) (orefExit j rev m shadow) := fin ▸ mask_frame _ _ _ _ _ _ apart after_
  have result := ot_ten_run j hs hj rev row hr m a shadow arch outer ph
    (mask_frame _ _ _ _ _ _ apart before_) mm ff
  obtain ⟨phase,ext,stored⟩ := result
  refine ⟨?_,?_,stored⟩
  · rw [fin] at phase
    exact phase
  · intro q notbank notother
    by_cases qin : q ∈ inside j
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp qin
      have lower : 16 ≤ k := by
        by_contra! h
        exact notbank (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr h, rfl⟩)
      have upper := Finset.mem_range.mp hk
      have kn : k ∈ List.range' 16 105 := List.mem_range'_1.mpr ⟨lower,by omega⟩
      have col := beq_iff_eq.mp (List.all_eq_true.mp (restored rev) k kn)
      rw [stored k hk,after_ k hk,col]
    · have x := ext q qin
      rw [fin] at x
      simpa [mask, notother] using x

end ECDSAAdd.Entrant.StairPacket.WindowFieldMask
end

section
namespace ECDSAAdd.Entrant.StairPacket.WindowFieldMask
open Arithmetic MappedCompressed StairArchiveRelease StairArchiveNativeCut StairArchiveInactive
open ArchiveFieldScratch StairArchiveTen CodecBitSliceVerify WindowFieldCosts
set_option maxRecDepth 1600
set_option maxHeartbeats 400000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] run packet fieldPort StairArchiveNativeCut.canonical inputCols outputCols CodecBitSliceVerify.get
attribute [local irreducible] inside StairArchiveRelease.fieldHook WindowFieldCosts.ofirst WindowFieldCosts.osecond
  WindowFieldCosts.oten WindowFieldCosts.opk WindowFieldCosts.ogroup WindowFieldCosts.group allBanks wires

private theorem ot_native_safe (j k : Nat) (hj : j∈bankIds) (which : k=j ∨ k=j+1) (d : Bool) :
    avoids (opk d k) (others j) :=
  fun q ho used => native_safe j k hj which d q ho (WindowFieldCosts.ot_opk_sub d k used)

/-- oddten: dadon's `stepTen` around the field group's own packets. -/
theorem ot_stepTen (j : Nat) (hj : j∈bankIds) (rows : Nat→Nat) (code : Nat→Cols) (rev : Bool)
    (bound : rows j < 63145) (m : List Bool) (a r : State) (h : Fits rows code a r)
    (active : code j=inputCols (enter rev))
    (before_ : frame j (rows j) (StairArchiveNativeCut.canonical (!rev) (!rev)) r)
    (middle_ : frame j (rows j) middle (orefMiddle j rev m r))
    (after_ : frame j (rows j) (StairArchiveNativeCut.canonical rev rev) (orefExit j rev m r)) :
    Fits rows (update code j (outputCols (leave rev))) (run (oten j rev) m a) (orefExit j rev m r) := by
  have ⟨hs,hr⟩ := geometry hj
  have fa : avoids (ofirst j rev) (others j) := by
    rw [ofirst]; apply ot_native_safe _ _ hj; cases rev <;> simp
  have sa : avoids (osecond j rev) (others j) := by
    rw [osecond]; apply ot_native_safe _ _ hj; cases rev <;> simp
  have ea : avoids (oten j rev) (others j) := by
    rw [oten]; exact append_safe (hook_safe j hj _)
      (append_safe fa (append_safe (hook_safe j hj _) (append_safe sa (hook_safe j hj _))))
  have same : offBanks (bank j) (others j) a r := by
    intro q a0 a1; apply h.outside; rw [decompose j hj,Finset.mem_union]; exact fun hit => hit.elim a0 a1
  have result := ot_ten_masked j hs hr rev (rows j) bound m a r (others j) (apart hj) fa sa
    (beforeFrame j hj rows code rev a r h active (apart hj) before_ (field_inj j hr)) same h.phase before_ middle_ after_
  refine ⟨result.1,?_,?_⟩
  · intro q off
    rw [decompose j hj,Finset.mem_union] at off
    exact result.2.1 q (fun a=>off (Or.inl a)) (fun b=>off (Or.inr b))
  · intro k hk i hi
    by_cases eq : k=j
    · subst k
      simpa only [update,if_pos rfl] using result.2.2 i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
    · have ho : fieldPort k i∈others j := Finset.mem_biUnion.mpr
        ⟨k,Finset.mem_erase.mpr ⟨eq,hk⟩,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩
      rw [run_preserves_outside _ m a _ (ea _ ho)]
      simpa only [update,if_neg eq] using h.bytes k hk i hi

theorem ot_groupSafe (d : Bool) (j n : Nat) (valid : nativeRanges j n) : avoids (ogroup d j n) allBanks :=
  fun q hq used => groupSafe d j n valid q hq (WindowFieldCosts.ot_ogroup_sub d j n used)

theorem tag_not_bank : base 720∉allBanks := by
  have chk : WindowBankCheck.banks.all (fun b =>
      (List.range 16).all (fun k => StairArchiveRelease.fieldPort b k != base 720))=true := by decide +kernel
  intro hb
  rw [allBanks,Finset.mem_biUnion] at hb
  obtain ⟨j,hj,hjb⟩ := hb
  rw [bank,Finset.mem_image] at hjb
  obtain ⟨k,hk,heq⟩ := hjb
  have jm : j∈WindowBankCheck.banks := by simpa [bankIds,WindowBankCheck.banks] using hj
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp chk j jm) k (List.mem_range.mpr (Finset.mem_range.mp hk))
  rw [heq] at h1
  simp at h1

theorem ot_rgroupSafe (d : Bool) (j n : Nat) (valid : nativeRanges j n) :
    avoids (WindowFieldCosts.rgroup d j n) allBanks :=
  fun q hq => WindowFieldCosts.rgroup_avoids d q j n (fun e => tag_not_bank (e ▸ hq)) (ot_groupSafe d j n valid q hq)

end ECDSAAdd.Entrant.StairPacket.WindowFieldMask
end

section
namespace ECDSAAdd.Entrant.StairPacket.WindowFieldHistory
open Arithmetic Secp256k1 MappedCompressed BalancedField Rolling1588 StairArchiveRaw StairArchiveTrace
open CodecBitSliceVerify StairArchiveNativeRows StairField2V3Seg
attribute [local irreducible] run wires rawCol CodecBitSliceVerify.get SkywalkTrace.next
set_option linter.unnecessarySeqFocus false
set_option maxRecDepth 1400
set_option maxHeartbeats 400000

/-- oddten: `cut_byte` for any word code of the field registers (the bytes are history letters). -/
theorem ot_cut_byte (w : Fp → Nat) (cut j x row : Nat) (positive : 1≤j) (bound : j+2≤102)
    (rowBound : row<63145) (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (tr : TraceOK x origin) (record : ArchiveStockRows.Chronology (5*j-5) x ECDSAAdd.p row)
    (X Y : Fp) (s : State) (fr : RouteA.Rolling1588.CutFrame w w cut origin X Y s) (hi : Bool) (q : Fin 10) :
    let k := j+(if hi then 1 else 0)
    s.basis (History5.historyMap base (5*k) q) =
      (CodecBitSliceVerify.get (storage (native (decide (cut≤k)) hi)) q).testBit row := by
  let k := j+(if hi then 1 else 0)
  have boundK : k<102 := by cases hi <;> simp [k] <;> omega
  have posK : k≠0 := by cases hi <;> simp [k] <;> omega
  change s.basis (History5.historyMap base (5*k) q) = (CodecBitSliceVerify.get (storage (native (decide (cut≤k)) hi)) q).testBit row
  obtain ⟨raw,_,pair,eq⟩ := fr
  rw [eq,allEncodeCut_factor base cut base_pool_nodup 102 k (by decide) boundK raw]
  rw [run_preserves_outside _ _ _ _ (StairField2V3LastRecXPar.other_away base cut k
    base_pool_nodup 102 (by decide) boundK q),encodeGroup,if_neg posK,encodeAt]
  apply (StockArchiveByte.run_byte (decide (cut≤k)) hi row rowBound (History5.historyMap base (5*k))
    (History5.historyMap_injective base base_pool_nodup _ (by omega)) raw [] ?_).2 q
  intro i
  have away := History5.history_words_away base (base 2409) ctx.hn (ctx.hp _ (by simp))
    (5*k) (by omega) i
  rw [pair.2.2 _ away.1 away.2]
  exact originBits j x row (by omega) (by omega) origin tr record hi i
end ECDSAAdd.Entrant.StairPacket.WindowFieldHistory
end

section
namespace ECDSAAdd.Entrant.StairPacket.WindowFieldView
open Arithmetic Secp256k1 MappedCompressed BalancedField Rolling1588 StairArchiveRaw StairArchiveTrace
open CodecBitSliceVerify StairArchiveNativeRows StairArchiveNativeCut StairArchiveRelease
open WindowFieldMask ArchiveFieldScratch StairField2V3Seg
set_option maxRecDepth 4000
set_option maxHeartbeats 600000
attribute [local irreducible] run wire StairArchiveNativeCut.canonical StairArchiveRelease.fieldPort CodecBitSliceVerify.get

/-- oddten: `observed` for any word code of the field registers. -/
theorem oobserved (w : Fp → Nat) (j c x row : Nat) (hj : j∈WindowBankCheck.banks) (rb : row<63145) (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (tr : TraceOK x origin)
    (history : ArchiveStockRows.Chronology (5*j-5) x ECDSAAdd.p row)
    (X Y : Fp) (ideal actual : State) (cf : RouteA.Rolling1588.CutFrame w w c origin X Y (pullState wire ideal))
    (tag : actual.basis (base 720)=false)
    (view : ∀q∈inside j,q≠base 720→actual.basis q=ideal.basis q) :
    frame j row (boundaryCols j c) actual := by
  have geometry := List.all_eq_true.mp physical_ok j hj
  simp only [physical,Bool.and_eq_true,beq_iff_eq] at geometry
  have jBounds : 1≤j ∧ j+2≤102 := by
    simp only [WindowBankCheck.banks,List.mem_cons,List.mem_nil_iff,or_false] at hj; omega
  intro q hq
  have upper := Finset.mem_range.mp hq
  have eq16 := geometry.1.2
  have nd := field_inj j (List.mem_range'_1.mpr (by
      simp only [WindowBankCheck.banks,List.mem_cons,List.mem_nil_iff,or_false] at hj; omega))
  by_cases isTag : q=16
  · subst q
    rw [eq16,tag]
    have zero := beq_iff_eq.mp (List.all_eq_true.mp (upper_zero (decide (c≤j)) (decide (c≤j+1))) 16 (by decide))
    simp [boundaryCols,zero]
  · have off : fieldPort j q ≠ base 720 := fun he=>isTag (nd _ hq 16 (by decide) (he.trans eq16.symm))
    rw [view _ (Finset.mem_image.mpr ⟨q,hq,rfl⟩) off]
    by_cases low : q<16
    · have loc := beq_iff_eq.mp (List.all_eq_true.mp geometry.1.1 q (List.mem_range.mpr low))
      rw [loc]
      have byte := WindowFieldHistory.ot_cut_byte w c j x row jBounds.1 jBounds.2 rb origin ctx tr history X Y
        (pullState wire ideal) cf (high q) (lane q)
      change ideal.basis (wire (histPort j q))=_ at byte
      rw [byte]
      have col := beq_iff_eq.mp (List.all_eq_true.mp (lookup_ok (decide (c≤j)) (decide (c≤j+1))) q (List.mem_range.mpr low))
      unfold boundaryCols; rw [col]
      cases high q <;> simp
    · have member : q∈List.range' 17 104 := List.mem_range'_1.mpr ⟨by omega,by omega⟩
      have loc := beq_iff_eq.mp (List.all_eq_true.mp geometry.2 q member)
      rw [loc]
      have clean := RouteA.Rolling1588.cutFrame_zero_region w w c origin ctx X Y _ cf (Placement5.H (8+(q-17)))
        (Or.inr (Placement5.H_region (8+(q-17)) (by omega)))
      change ideal.basis (wire (base (Placement5.H (8+(q-17)))))=false at clean
      have zero := beq_iff_eq.mp (List.all_eq_true.mp (upper_zero (decide (c≤j)) (decide (c≤j+1))) q
        (List.mem_range'_1.mpr ⟨by omega,by omega⟩))
      simp only [boundaryCols,zero,clean,Nat.zero_testBit]
end ECDSAAdd.Entrant.StairPacket.WindowFieldView
end

section
namespace ECDSAAdd.Entrant.StairPacket.WindowFieldView
open Arithmetic Secp256k1 MappedCompressed BalancedField CompressedFieldSupport StairArchiveTen StairArchiveInactive
open StairArchiveNativeCut ArchiveFieldScratch WindowFieldMask WindowFieldCosts StairField2V3Seg
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] run wires measurementCount StairArchiveInactive.packet WindowFieldCosts.opk
  WindowFieldCosts.ogroup

/-- the word code of the field registers at cut `c` (odd words on cuts 1..85). -/
def oddCutWord (c : Nat) : Fp → Nat := if 1≤c ∧ c≤85 then P1Life.oddWord else centerWord
theorem oddCutWord_odd {c : Nat} (h1 : 1≤c) (h2 : c≤85) : oddCutWord c=P1Life.oddWord := if_pos ⟨h1,h2⟩
theorem oddCutWord_center {c : Nat} (h : c<1 ∨ 85<c) : oddCutWord c=centerWord := if_neg (by omega)

/-- `StockCut` with the cut's word code. -/
def OCut (c : Nat) (origin : BasisState) (r : State) : Prop :=
  r.basis (base 720)=false ∧ ∃ (X Y : Fp) (ideal : State),
    RouteA.Rolling1588.CutFrame (oddCutWord c) (oddCutWord c) c origin X Y (pullState wire ideal) ∧ tracks r ideal

theorem ocut_of_stock (c : Nat) (hc : c<1 ∨ 85<c) (origin : BasisState) (r : State)
    (h : StockCut c origin r) : OCut c origin r := by
  obtain ⟨zero,X,Y,ideal,cf,view⟩ := h
  refine ⟨zero,X,Y,ideal,?_,view⟩
  rw [oddCutWord_center hc]
  exact cf

/-- division-kernel packet `k` of the family between its cut frames. -/
theorem pk_frame_div (k : Nat) (lo : 1≤k) (hi : k≤84)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400)=true) (X Y : Fp) :
    ECDSAAdd.Entrant.Rolling1588.StateTriple (RouteA.Rolling1588.CutFrame (oddCutWord k) (oddCutWord k) k origin X Y)
      (oddPk true k)
      (fun state => let V := directionalPayload false (mixedTranscriptControls origin (base 2400) (Replay5.letters k)) (X,Y)
        RouteA.Rolling1588.CutFrame (oddCutWord (k+1)) (oddCutWord (k+1)) (k+1) origin V.1 V.2 state) := by
  rcases (show (1≤k ∧ k<84) ∨ k=84 ∨ 84<k by omega) with ⟨h1,h2⟩|h|h
  · rw [oddPk_mid true k h1 h2,oddCutWord_odd h1 (by omega),oddCutWord_odd (c := k+1) (by omega) (by omega)]
    exact RouteA.Rolling1588.packet_cut_frame true k lo (by omega) (fun _ => by omega) origin ctx enabled X Y
  · subst h
    rw [oddPk_end,oddCutWord_odd (c := 84) (by omega) (by omega),oddCutWord_odd (c := 84+1) (by omega) (by omega)]
    have h0eq := WindowFieldCosts.half760OddLoan_zero_eq true
    intro state records input
    have raw := RouteA.Rolling1588.cut_window_frame P1Life.oddWord P1Life.oddWord P1Life.oddWord P1Life.oddWord 84 85 84 (by decide) origin X Y _ _
      (OddFullPass.P1LifeLoan.basePacket true 0 84) (ECDSAAdd.Entrant.Rolling1588.otherEncodeCut_step base 84 102)
      (ECDSAAdd.Entrant.Rolling1588.otherEncodeCut_body_disjoint 84 84 (by decide) origin ctx _
        (by
          have hsub : wires (OddFullPass.P1LifeLoan.basePacket true 0 84) ⊆ wires (ECDSAAdd.Entrant.Rolling1588.basePacket true 84) := by
            have hp := OddFullPass.P1LifeLoan.packet_wires_sub true 0 84 (by decide)
            rw [OddFullPass.P1LifeLoan.packet,StairGroups.packet_zero,ECDSAAdd.Entrant.Rolling1588.packet,
              renameProgram_support,renameProgram_support] at hp
            intro q hq
            have hi := Finset.mem_image.mp (hp (Finset.mem_image.mpr ⟨q,hq,rfl⟩))
            obtain ⟨v,hv,eq⟩ := hi; exact (Equiv.injective _ eq) ▸ hv
          exact hsub.trans (ECDSAAdd.Entrant.Rolling1588.basePacket_read_support true 84 (by decide))))
      (fun current tape frame => by
        have hcEq : ∀ a b, OddFullPass.P1LifeLoan.cell true 0 84 a b = RouteA.Rolling1588.cell true 84 a b := by
          intro a b; simp only [OddFullPass.P1LifeLoan.cell,RouteA.Rolling1588.cell,
            OddFullPass.P1LifeLoan.halfWindow,RouteA.Rolling1588.halfWindow,RouteA.Rolling1588.halfWindowWith,if_true,h0eq]
        have normalized : RouteA.Rolling1588.CodeFrame P1Life.oddWord P1Life.oddWord
            (ECDSAAdd.Entrant.Rolling1588.codeEncodeAt true (History5.historyMap base (5*84))) origin X Y current := by
          simpa [ECDSAAdd.Entrant.Rolling1588.encodeGroup] using frame
        let Frame (k : Nat) (V : Fp×Fp) :=
          RouteA.Rolling1588.CodeFrame P1Life.oddWord P1Life.oddWord
            (ECDSAAdd.Entrant.Rolling1588.stageCodeAt true k (History5.historyMap base (5*84))) origin V.1 V.2
        have opening (V : Fp×Fp) : ECDSAAdd.Entrant.Rolling1588.StateTriple
            (RouteA.Rolling1588.CodeFrame P1Life.oddWord P1Life.oddWord
              (ECDSAAdd.Entrant.Rolling1588.codeEncodeAt true (History5.historyMap base (5*84))) origin V.1 V.2)
            (ECDSAAdd.Entrant.Rolling1588.onPacket 84 ECDSAAdd.Entrant.Rolling1588.stageOpen) (Frame 0 V) :=
          fun s r h => RouteA.Rolling1588.regular_open_frame P1Life.oddWord P1Life.oddWord true 84 (by decide) origin ctx V.1 V.2 s r h
        have step (k logical physical : Nat) (hk : k<3) (used : (logical,physical)∈ECDSAAdd.Entrant.Rolling1588.activeSlots true k) (V : Fp×Fp) :
            ECDSAAdd.Entrant.Rolling1588.StateTriple (Frame k V) (RouteA.Rolling1588.cell true 84 physical 2)
              (Frame k (ECDSAAdd.Entrant.Rolling1588.regularStep true 84 origin logical V)) :=
          fun s r h => RouteA.Rolling1588.regular_cell_frame true 84 k logical physical (by decide) hk used origin ctx enabled V.1 V.2 s r h
        have transfer (k : Nat) (hk : k<2) (V : Fp×Fp) :
            ECDSAAdd.Entrant.Rolling1588.StateTriple (Frame k V)
              (ECDSAAdd.Entrant.Rolling1588.onPacket 84 (ECDSAAdd.Entrant.Rolling1588.stageTransition true k)) (Frame (k+1) V) :=
          fun s r h => RouteA.Rolling1588.regular_transition_frame P1Life.oddWord P1Life.oddWord true 84 k (by decide) hk origin ctx V.1 V.2 s r h
        have closing (V : Fp×Fp) : ECDSAAdd.Entrant.Rolling1588.StateTriple (Frame 2 V)
            (ECDSAAdd.Entrant.Rolling1588.onPacket 84 ECDSAAdd.Entrant.Rolling1588.stageClose)
            (RouteA.Rolling1588.CodeFrame P1Life.oddWord P1Life.oddWord
              (ECDSAAdd.Entrant.Rolling1588.codeEncodeAt false (History5.historyMap base (5*84))) origin V.1 V.2) :=
          fun s r h => RouteA.Rolling1588.regular_close_frame P1Life.oddWord P1Life.oddWord true 84 (by decide) origin ctx V.1 V.2 s r h
        let V1 := ECDSAAdd.Entrant.Rolling1588.regularStep true 84 origin 0 (X,Y)
        let V2 := ECDSAAdd.Entrant.Rolling1588.regularStep true 84 origin 1 V1
        let V3 := ECDSAAdd.Entrant.Rolling1588.regularStep true 84 origin 2 V2
        let V4 := ECDSAAdd.Entrant.Rolling1588.regularStep true 84 origin 3 V3
        let V5 := ECDSAAdd.Entrant.Rolling1588.regularStep true 84 origin 4 V4
        have hres := (opening (X,Y)).seq
          ((step 0 0 3 (by decide) (by decide) (X,Y)).seq
          ((step 0 1 4 (by decide) (by decide) V1).seq
          ((transfer 0 (by decide) V2).seq
          ((step 1 2 4 (by decide) (by decide) V2).seq
          ((step 1 3 3 (by decide) (by decide) V3).seq
          ((transfer 1 (by decide) V4).seq
          ((step 2 4 4 (by decide) (by decide) V4).seq (closing V5))))))))
        have hstep := hres current tape normalized
        rw [show V5 = ECDSAAdd.Entrant.Rolling1588.regularPayload true 84 origin (X,Y) from by
              simp only [V5,V4,V3,V2,V1,ECDSAAdd.Entrant.Rolling1588.regularPayload,if_true],
            ECDSAAdd.Entrant.Rolling1588.regularPayload_eq true 84 (by decide) origin enabled] at hstep
        simpa only [OddFullPass.P1LifeLoan.basePacket,hcEq,ECDSAAdd.Entrant.Rolling1588.stageOpen,
          ECDSAAdd.Entrant.Rolling1588.stageClose,ECDSAAdd.Entrant.Rolling1588.stageTransition,
          if_true,if_false,List.append_assoc,ECDSAAdd.Entrant.Rolling1588.encodeGroup] using hstep)
      state records input
    have same := Replay5.placed_eq (Placement5.pi 84) (OddFullPass.P1LifeLoan.basePacket true 0 84)
      (fun q hq => Placement5.pi_outside 84 q (by decide) hq) state records
      (RouteA.Rolling1588.cutFrame_zero_region P1Life.oddWord P1Life.oddWord _ origin ctx X Y state input)
      (RouteA.Rolling1588.cutFrame_zero_region P1Life.oddWord P1Life.oddWord _ origin ctx _ _ _ raw.2)
    change run (OddFullPass.P1LifeLoan.packet true 0 84) records state = run (OddFullPass.P1LifeLoan.basePacket true 0 84) records state at same
    rw [same]; exact raw
  · rw [oddPk_std true k h,oddCutWord_center (c := k) (by omega),oddCutWord_center (c := k+1) (by omega)]
    exact ECDSAAdd.Entrant.Rolling1588.packet_cut_frame true k lo (by omega) origin ctx enabled X Y

/-- multiplication-kernel packet `k` of the family between its cut frames. -/
theorem pk_frame_mul (k : Nat) (lo : 1≤k) (hi : k≤84)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400)=true) (X Y : Fp) :
    ECDSAAdd.Entrant.Rolling1588.StateTriple (RouteA.Rolling1588.CutFrame (oddCutWord (k+1)) (oddCutWord (k+1)) (k+1) origin X Y)
      (oddPk false k)
      (fun state => let V := directionalPayload true (mixedTranscriptControls origin (base 2400) (Replay5.letters k)) (X,Y)
        RouteA.Rolling1588.CutFrame (oddCutWord k) (oddCutWord k) k origin V.1 V.2 state) := by
  rcases (show (1≤k ∧ k<84) ∨ k=84 ∨ 84<k by omega) with ⟨h1,h2⟩|h|h
  · rw [oddPk_mid false k h1 h2,oddCutWord_odd (c := k+1) (by omega) (by omega),oddCutWord_odd h1 (by omega)]
    exact RouteA.Rolling1588.packet_cut_frame false k lo (by omega) (fun e => absurd e Bool.false_ne_true) origin ctx enabled X Y
  · subst h
    rw [oddPk_end,oddCutWord_odd (c := 84+1) (by omega) (by omega),oddCutWord_odd (c := 84) (by omega) (by omega)]
    have h0eq : OddFullPass.P1LifeLoan.packet false 0 84 = RouteA.Rolling1588.packet false 84 := by
      have hh := WindowFieldCosts.half760OddLoan_zero_eq false
      simp only [OddFullPass.P1LifeLoan.packet,RouteA.Rolling1588.packet,
        OddFullPass.P1LifeLoan.basePacket,RouteA.Rolling1588.basePacket,
        OddFullPass.P1LifeLoan.cell,RouteA.Rolling1588.cell,
        OddFullPass.P1LifeLoan.halfWindow,RouteA.Rolling1588.halfWindow,RouteA.Rolling1588.halfWindowWith,
        hh,Bool.false_eq_true,if_false,if_true]
    rw [h0eq]
    exact RouteA.Rolling1588.packet_cut_frame false 84 (by decide) (by decide) (fun e => absurd e Bool.false_ne_true) origin ctx enabled X Y
  · rw [oddPk_std false k h,oddCutWord_center (c := k+1) (by omega),oddCutWord_center (c := k) (by omega)]
    exact ECDSAAdd.Entrant.Rolling1588.packet_cut_frame false k lo (by omega) origin ctx enabled X Y

private theorem ofield_cut_frame_mul' (j n : Nat) (first : 1≤j) (bound : j+n≤85)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400)=true) (X Y : Fp) :
    ECDSAAdd.Entrant.Rolling1588.StateTriple
      (RouteA.Rolling1588.CutFrame (oddCutWord (j+n)) (oddCutWord (j+n)) (j+n) origin X Y)
      (PacketSequence.program false (oddPk false) j n)
      (fun state => let V := PacketSequence.payload false (fun k V => directionalPayload true (mixedTranscriptControls origin (base 2400) (Replay5.letters k)) V) j n (X,Y)
        RouteA.Rolling1588.CutFrame (oddCutWord j) (oddCutWord j) j origin V.1 V.2 state) :=
  RouteA.Rolling1588.route_cut_sequence_frame false (oddPk false)
    (fun k V => directionalPayload true (mixedTranscriptControls origin (base 2400) (Replay5.letters k)) V)
    (fun k (V : Fp×Fp) => RouteA.Rolling1588.CutFrame (oddCutWord k) (oddCutWord k) k origin V.1 V.2) 85
    (fun k hk kb V => pk_frame_mul k hk (by omega) origin ctx enabled V.1 V.2) j n first bound (X,Y)

/-- the multiplication field packets `j+n-1..j` between cut frames. -/
theorem ofield_cut_frame_mul (j n : Nat) (first : 1≤j) (bound : j+n≤85)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400)=true) (X Y : Fp) :
    ECDSAAdd.Entrant.Rolling1588.StateTriple
      (RouteA.Rolling1588.CutFrame (oddCutWord (j+n)) (oddCutWord (j+n)) (j+n) origin X Y)
      (PacketSequence.program false (oddPk false) j n)
      (fun state => let V := Replay5.groupsPayload false origin j n (X,Y)
        RouteA.Rolling1588.CutFrame (oddCutWord j) (oddCutWord j) j origin V.1 V.2 state) :=
  ofield_cut_frame_mul' j n first bound origin ctx enabled X Y

/-- the division packet law in the exact shape `route_cut_sequence_frame` instantiates (payload as a redex). -/
private theorem lawDiv (k : Nat) (hk : 1≤k) (kb : k<85) (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400)=true) (V : Fp×Fp) :
    ECDSAAdd.Entrant.Rolling1588.StateTriple
      ((fun k (V : Fp×Fp) => RouteA.Rolling1588.CutFrame (oddCutWord k) (oddCutWord k) k origin V.1 V.2) (if true then k else k+1) V)
      (oddPk true k)
      ((fun k (V : Fp×Fp) => RouteA.Rolling1588.CutFrame (oddCutWord k) (oddCutWord k) k origin V.1 V.2) (if true then k+1 else k)
        ((fun k (V : Fp×Fp) => directionalPayload false (mixedTranscriptControls origin (base 2400) (Replay5.letters k)) V) k V)) := by
  have h : (fun k (V : Fp×Fp) => directionalPayload false (mixedTranscriptControls origin (base 2400) (Replay5.letters k)) V) k V =
      directionalPayload false (mixedTranscriptControls origin (base 2400) (Replay5.letters k)) (V.1,V.2) := rfl
  rw [h]
  exact pk_frame_div k hk (by omega) origin ctx enabled V.1 V.2

private theorem ofield_cut_frame_div' (j n : Nat) (first : 1≤j) (bound : j+n≤85)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400)=true) (X Y : Fp) :
    ECDSAAdd.Entrant.Rolling1588.StateTriple
      (RouteA.Rolling1588.CutFrame (oddCutWord j) (oddCutWord j) j origin X Y)
      (PacketSequence.program true (oddPk true) j n)
      (fun state => let V := PacketSequence.payload true (fun k V => directionalPayload false (mixedTranscriptControls origin (base 2400) (Replay5.letters k)) V) j n (X,Y)
        RouteA.Rolling1588.CutFrame (oddCutWord (j+n)) (oddCutWord (j+n)) (j+n) origin V.1 V.2 state) :=
  RouteA.Rolling1588.route_cut_sequence_frame true (oddPk true)
    (fun k (V : Fp×Fp) => directionalPayload false (mixedTranscriptControls origin (base 2400) (Replay5.letters k)) V)
    (fun k (V : Fp×Fp) => RouteA.Rolling1588.CutFrame (oddCutWord k) (oddCutWord k) k origin V.1 V.2) 85
    (fun k hk kb V => lawDiv k hk kb origin ctx enabled V) j n first bound (X,Y)

/-- the division field packets `j..j+n-1` between cut frames. -/
theorem ofield_cut_frame_div (j n : Nat) (first : 1≤j) (bound : j+n≤85)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400)=true) (X Y : Fp) :
    ECDSAAdd.Entrant.Rolling1588.StateTriple
      (RouteA.Rolling1588.CutFrame (oddCutWord j) (oddCutWord j) j origin X Y)
      (PacketSequence.program true (oddPk true) j n)
      (fun state => let V := Replay5.groupsPayload true origin j n (X,Y)
        RouteA.Rolling1588.CutFrame (oddCutWord (j+n)) (oddCutWord (j+n)) (j+n) origin V.1 V.2 state) :=
  ofield_cut_frame_div' j n first bound origin ctx enabled X Y

/-- the odd field packets 1..84 run directly between odd-word cut frames at cuts 1 and 85. -/
theorem ofield_cut_frame_odd (d : Bool) (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400)=true) (X Y : Fp) :
    ECDSAAdd.Entrant.Rolling1588.StateTriple
      (RouteA.Rolling1588.CutFrame P1Life.oddWord P1Life.oddWord (if d then 1 else 85) origin X Y)
      (PacketSequence.program d (oddPk d) 1 84)
      (fun state => let V := Replay5.groupsPayload d origin 1 84 (X,Y)
        RouteA.Rolling1588.CutFrame P1Life.oddWord P1Life.oddWord (if d then 85 else 1) origin V.1 V.2 state) := by
  have c1 : oddCutWord 1=P1Life.oddWord := oddCutWord_odd (by decide) (by decide)
  have c85 : oddCutWord (1+84)=P1Life.oddWord := oddCutWord_odd (by decide) (by decide)
  cases d
  · simpa only [Bool.false_eq_true,if_false,c1,c85] using
      ofield_cut_frame_mul 1 84 (by decide) (by decide) origin ctx enabled X Y
  · simpa only [if_true,c1,c85] using
      ofield_cut_frame_div 1 84 (by decide) (by decide) origin ctx enabled X Y

end ECDSAAdd.Entrant.StairPacket.WindowFieldView
end

section
namespace ECDSAAdd.Entrant.StairPacket.WindowFieldView
open Arithmetic Secp256k1 MappedCompressed BalancedField CompressedFieldSupport StairArchiveTen StairArchiveInactive
open StairArchiveNativeCut ArchiveFieldScratch WindowFieldMask WindowFieldCosts StairField2V3Seg WindowFieldJourney
set_option maxRecDepth 2600
set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] run wires measurementCount wire group StairArchiveInactive.packet WindowFieldCosts.opk
  WindowFieldCosts.ogroup

theorem ot_opk_map (d : Bool) (k : Nat) : opk d k=renameProgram wire (oddPk d k) := by
  unfold opk
  calc
    _ = renameProgram StairArchiveInactive.host (renameProgram (OB5.sig 511) (oddPk d k)) :=
      StairArchiveInactive.hosts_eq _ _ _
    _ = _ := by rw [renameProgram_comp]; unfold wire; rfl

/-- oddten: dadon's `step` for the field group's own packet, multiplication kernel (packet `k`: cut `k+1` to cut `k`). -/
theorem ostep_mul (k : Nat) (lo : 1≤k) (hi : k≤84)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (enabled : origin (base 2400)=true)
    (r : State) (m : List Bool) (initial : OCut (k+1) origin r) :
    OCut k origin (run (opk false k) m r) := by
  have uses : ∀ q∈wires (opk false k), q∈surface ∧ q≠base 720 :=
    fun q h => packetUses false k lo hi (WindowFieldCosts.ot_opk_sub false k h)
  obtain ⟨zero,X,Y,b,fr,match_⟩ := initial
  obtain ⟨same,afterZero⟩ := follow _ m r b match_ zero uses
  have actual := pk_frame_mul k lo hi origin ctx enabled X Y _ m fr
  refine ⟨afterZero,(directionalPayload true (mixedTranscriptControls origin (base 2400) (Replay5.letters k)) (X,Y)).1,
    (directionalPayload true (mixedTranscriptControls origin (base 2400) (Replay5.letters k)) (X,Y)).2,
    run (opk false k) m b,?_,same⟩
  rw [ot_opk_map,run_rename wire injective]; exact actual.2

/-- oddten: dadon's `step` for the field group's own packet, division kernel (packet `k`: cut `k` to cut `k+1`). -/
theorem ostep_div (k : Nat) (lo : 1≤k) (hi : k≤84)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (enabled : origin (base 2400)=true)
    (r : State) (m : List Bool) (initial : OCut k origin r) :
    OCut (k+1) origin (run (opk true k) m r) := by
  have uses : ∀ q∈wires (opk true k), q∈surface ∧ q≠base 720 :=
    fun q h => packetUses true k lo hi (WindowFieldCosts.ot_opk_sub true k h)
  obtain ⟨zero,X,Y,b,fr,match_⟩ := initial
  obtain ⟨same,afterZero⟩ := follow _ m r b match_ zero uses
  have actual := pk_frame_div k lo hi origin ctx enabled X Y _ m fr
  refine ⟨afterZero,(directionalPayload false (mixedTranscriptControls origin (base 2400) (Replay5.letters k)) (X,Y)).1,
    (directionalPayload false (mixedTranscriptControls origin (base 2400) (Replay5.letters k)) (X,Y)).2,
    run (opk true k) m b,?_,same⟩
  rw [ot_opk_map,run_rename wire injective]; exact actual.2

/-- oddten: dadon's `step` for the field group's own packet. -/
theorem ostep (d : Bool) (k : Nat) (lo : 1≤k) (hi : k≤84)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (enabled : origin (base 2400)=true)
    (r : State) (m : List Bool) (initial : OCut (if d then k else k+1) origin r) :
    OCut (if d then k+1 else k) origin (run (opk d k) m r) := by
  cases d
  · exact ostep_mul k lo hi origin ctx enabled r m initial
  · exact ostep_div k lo hi origin ctx enabled r m initial

/-- oddten: dadon's `selected` for the field group's own packets. -/
theorem oselected (d : Bool) (j n : Nat) (lo : 1≤j) (hi : j+n≤85)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (enabled : origin (base 2400)=true)
    (r : State) (m : List Bool) (initial : OCut (if d then j else j+n) origin r) :
    OCut (if d then j+n else j) origin (run (ogroup d j n) m r) := by
  rw [ogroup]
  induction n generalizing j r m with
  | zero =>
    simpa only [PacketSequence.program,run,Nat.add_zero] using initial
  | succ n ih =>
    cases d with
    | false =>
      simp only [Bool.false_eq_true,if_false] at initial ⊢
      simp only [PacketSequence.program,Bool.false_eq_true,if_false,run_append,run_take]
      apply ostep false j lo (by omega) origin ctx enabled
      apply ih (j+1) (by omega) (by omega) r m
      simpa only [Nat.add_assoc,Nat.add_comm 1 n] using initial
    | true =>
      simp only [if_true] at initial ⊢
      simp only [PacketSequence.program,if_true,run_append,run_take]
      have first := ostep true j lo (by omega) origin ctx enabled r m initial
      have last := ih (j+1) (by omega) (by omega) _ (m.drop (measurementCount (opk true j))) first
      simpa only [if_true,Nat.add_assoc,Nat.add_comm 1 n] using last

end ECDSAAdd.Entrant.StairPacket.WindowFieldView
end

section
namespace ECDSAAdd.Entrant.StairPacket.WindowFieldView
open Arithmetic Secp256k1 MappedCompressed BalancedField CompressedFieldSupport StairArchiveTen StairArchiveInactive
open StairArchiveNativeCut ArchiveFieldScratch WindowFieldMask WindowFieldCosts StairField2V3Seg
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] run wires measurementCount StairArchiveInactive.packet WindowFieldCosts.opk
  WindowFieldCosts.ogroup

/-- `CutFrame` determines the complete basis state. -/
theorem cutFrame_basis_unique (w : Fp → Nat) (c : Nat) (origin : BasisState) (X Y : Fp) (s1 s2 : State)
    (h1 : RouteA.Rolling1588.CutFrame w w c origin X Y s1)
    (h2 : RouteA.Rolling1588.CutFrame w w c origin X Y s2) : s1.basis=s2.basis := by
  obtain ⟨raw1,_,f1,e1⟩ := h1
  obtain ⟨raw2,_,f2,e2⟩ := h2
  have same := PairFrame.unique _ _ origin _ _ raw1.basis raw2.basis f1 f2
  rw [e1,e2]
  exact Arithmetic.run_basis_records _ raw1 raw2 [] [] same

/-- The retired carry `base 760` is clean in every cut frame. -/
theorem cutFrame_760 (w : Fp → Nat) (c : Nat) (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (X Y : Fp) (s : State) (h : RouteA.Rolling1588.CutFrame w w c origin X Y s) : s.basis (base 760)=false := by
  obtain ⟨raw,_,f,e⟩ := h
  have clean := Q6EndpointCell.clean_of_env base origin ctx.env ctx.parity
  have away := Rolling1588Lifetime.half_work_away (base 760) RouteA.Rolling1588.host760_work
  have support : wires (Rolling1588.allEncodeCut base c 102)⊆
      (wireBlock base 0 512++wireBlock base 1028 512).toFinset := by
    rw [Rolling1588.allEncodeCut_support_eq]
    exact NewHistory5.allEncode_history_support base 102 (by decide)
  have notEnc : base 760∉wires (Rolling1588.allEncodeCut base c 102) := by
    intro used
    have member := support used
    simp only [List.mem_toFinset,List.mem_append] at member
    rcases member with low|high
    · exact OwnPlusHost.not_block 760 0 512 (by omega) low
    · exact OwnPlusHost.not_block 760 1028 512 (by omega) high
  rw [e,run_preserves_outside _ _ _ _ notEnc]
  exact (f.2.2 _ away.1 away.2).trans (clean _ RouteA.Rolling1588.host760_work)

/-- Two runs that agree from `b` agree from any `a` that matches `b` on a common footprint. -/
theorem lift_on (P Q : Program) (F : Finset Wire) (hP : wires P⊆F) (hQ : wires Q⊆F) (m n : List Bool)
    (a b : State) (agree : ∀ q∈F, a.basis q=b.basis q) (same : run P m b=run Q n b) :
    run P m a=run Q n a := by
  have hp := Arithmetic.run_local_increment P a b m (fun q hq => agree q (hP hq))
  have hq := Arithmetic.run_local_increment Q a b n (fun q hq => agree q (hQ hq))
  apply State.extensionality
  · have e1 := hp.1
    rw [same] at e1
    have e := e1.trans hq.1.symm
    revert e
    generalize (run P m a).phase = x
    generalize (run Q n a).phase = y
    generalize a.phase = z
    cases x <;> cases y <;> cases z <;> decide
  · funext q
    by_cases inP : q∈wires P
    · by_cases inQ : q∈wires Q
      · rw [hp.2 q inP,same,← hq.2 q inQ]
      · rw [hp.2 q inP,same,run_preserves_outside Q n b q inQ,run_preserves_outside Q n a q inQ,
          agree q (hP inP)]
    · by_cases inQ : q∈wires Q
      · rw [run_preserves_outside P m a q inP,agree q (hQ inQ),← run_preserves_outside P m b q inP,
          same,← hq.2 q inQ]
      · rw [run_preserves_outside P m a q inP,run_preserves_outside Q n a q inQ]

theorem pull_injective_of_surjective (f : Wire → Wire) (hs : Function.Surjective f) :
    Function.Injective (pullState f) := by
  intro s t h
  apply State.extensionality
  · have e := congrArg State.phase h
    exact e
  · funext p
    obtain ⟨q,rfl⟩ := hs p
    exact congrArg (fun x : State => x.basis q) h

theorem opk_surface (d : Bool) (k : Nat) (lo : 1≤k) (hi : k≤84) {q : Wire} (h : q∈wires (opk d k)) :
    q∈surface := by
  apply Finset.mem_union_left
  apply Finset.mem_biUnion.mpr
  refine ⟨k,Finset.mem_Icc.mpr ⟨lo,hi⟩,?_⟩
  have h' := WindowFieldCosts.ot_opk_sub d k h
  cases d
  · exact Finset.mem_union_left _ h'
  · exact Finset.mem_union_right _ h'

theorem wire_760 : wire (base 760)=base 760 := by decide +kernel

theorem rpk_map (d : Bool) (k : Nat) (h : 10≤k) (h' : k≤84) :
    rpk d k=renameProgram (fun q => rawSwap (wire q)) (RouteA.Rolling1588.rawPacket d k) := by
  rw [rpk,if_pos ⟨h,h'⟩,StairArchiveInactive.hosts_eq,renameProgram_comp,renameProgram_comp]
  unfold wire
  rfl

/-- On a reference cut state (archive tag clean), the fully decoded packet runs exactly as the
regular packet, for any pair of measurement tapes. -/
theorem rpk_run_eq (d : Bool) (k : Nat) (lo : 10≤k) (hi : k≤84)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (enabled : origin (base 2400)=true)
    (r : State) (m m' : List Bool) (initial : OCut (if d then k else k+1) origin r) :
    run (rpk d k) m r=run (opk d k) m' r := by
  obtain ⟨zero,X,Y,b,fr,match_⟩ := initial
  let φ : Wire → Wire := fun q => rawSwap (wire q)
  have φinj : Function.Injective φ := rawSwap.injective.comp injective
  have φsurj : Function.Surjective φ := by
    intro p
    refine ⟨OB5.sig 511 (StairArchiveInactive.host.symm (rawSwap p)),?_⟩
    simp only [φ,wire,OB5.sig_invol 511 (by decide),Equiv.apply_symm_apply,rawSwap,Equiv.swap_apply_self]
  have no760 := WindowFieldCosts.opk_avoid760 d k (by omega) hi
  have no720 := WindowFieldCosts.opk_avoid720 d k (by omega) hi
  have fixOn : ∀ q∈wires (oddPk d k), φ q=wire q := by
    intro q hq
    have hw : wire q∈wires (opk d k) := by
      rw [ot_opk_map,renameProgram_support]; exact Finset.mem_image_of_mem _ hq
    exact Equiv.swap_apply_of_ne_of_ne (fun e => no760 (e ▸ hw)) (fun e => no720 (e ▸ hw))
  have opkφ : opk d k=renameProgram φ (oddPk d k) :=
    (ot_opk_map d k).trans (RouteA.Rolling1588.renameProgram_congr_on _ _ _ (fun q hq => (fixOn q hq).symm))
  let t := pullState wire b
  let u := pullState φ r
  have wordIn : oddCutWord (if d then k else k+1)=P1Life.oddWord :=
    oddCutWord_odd (by split <;> omega) (by split <;> omega)
  have wordOut : oddCutWord (if d then k+1 else k)=P1Life.oddWord :=
    oddCutWord_odd (by split <;> omega) (by split <;> omega)
  rw [wordIn] at fr
  have idealEq : run (RouteA.Rolling1588.rawPacket d k) m t=run (oddPk d k) m' t := by
    have rawStep := RouteA.Rolling1588.rawPacket_cut_frame d k (by omega) (by omega) origin ctx enabled X Y t m fr
    cases d
    · have oddStep := pk_frame_mul k (by omega) hi origin ctx enabled X Y t m'
        (by simpa only [Bool.false_eq_true,if_false,oddCutWord_odd (c := k+1) (by omega) (by omega)] using fr)
      simp only [Bool.false_eq_true,if_false,Bool.not_false] at rawStep wordOut
      rw [wordOut] at oddStep
      exact State.extensionality _ _ (rawStep.1.trans oddStep.1.symm)
        (cutFrame_basis_unique _ _ _ _ _ _ _ rawStep.2 oddStep.2)
    · have oddStep := pk_frame_div k (by omega) hi origin ctx enabled X Y t m'
        (by simpa only [if_true,oddCutWord_odd (c := k) (by omega) (by omega)] using fr)
      simp only [if_true,Bool.not_true] at rawStep wordOut
      rw [wordOut] at oddStep
      exact State.extensionality _ _ (rawStep.1.trans oddStep.1.symm)
        (cutFrame_basis_unique _ _ _ _ _ _ _ rawStep.2 oddStep.2)
  have rawSub : wires (RouteA.Rolling1588.rawPacket d k)⊆insert (base 760) (wires (oddPk d k)) := by
    rw [WindowFieldCosts.oddPk_regular d k (by omega) hi]
    exact RouteA.Rolling1588.rawPacket_wires d k (by omega)
  have agree : ∀ q∈insert (base 760) (wires (oddPk d k)), u.basis q=t.basis q := by
    intro q hq
    rcases Finset.mem_insert.mp hq with e|member
    · subst e
      have a : u.basis (base 760)=r.basis (base 720) := by
        change r.basis (rawSwap (wire (base 760)))=_
        rw [wire_760,rawSwap,Equiv.swap_apply_left]
      rw [a,zero]
      exact (cutFrame_760 _ _ _ ctx _ _ _ fr).symm
    · have hw : wire q∈wires (opk d k) := by
        rw [ot_opk_map,renameProgram_support]; exact Finset.mem_image_of_mem _ member
      change r.basis (φ q)=b.basis (wire q)
      rw [fixOn q member]
      exact match_ _ (opk_surface d k (by omega) hi hw) (fun e => no720 (e ▸ hw))
  have lifted := lift_on _ _ _ rawSub (Finset.subset_insert _ _) m m' u t agree idealEq
  apply pull_injective_of_surjective φ φsurj
  rw [rpk_map d k lo hi,run_rename φ φinj,opkφ,run_rename φ φinj]
  exact lifted

theorem gpk_map (d : Bool) (k : Nat) :
    gpk d k=renameProgram (fun q => rawSwap (wire q)) (RouteA.Rolling1588.rawPacket d k) := by
  rw [gpk,StairArchiveInactive.hosts_eq,renameProgram_comp,renameProgram_comp]
  unfold wire
  rfl

/-- On a reference cut state (archive tag clean), the fully decoded packet runs exactly as the
regular packet, for any pair of measurement tapes. -/
theorem gpk_run_eq (d : Bool) (k : Nat) (lo : 1≤k) (hi : k≤84)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (enabled : origin (base 2400)=true)
    (r : State) (m m' : List Bool) (initial : OCut (if d then k else k+1) origin r) :
    run (gpk d k) m r=run (opk d k) m' r := by
  obtain ⟨zero,X,Y,b,fr,match_⟩ := initial
  let φ : Wire → Wire := fun q => rawSwap (wire q)
  have φinj : Function.Injective φ := rawSwap.injective.comp injective
  have φsurj : Function.Surjective φ := by
    intro p
    refine ⟨OB5.sig 511 (StairArchiveInactive.host.symm (rawSwap p)),?_⟩
    simp only [φ,wire,OB5.sig_invol 511 (by decide),Equiv.apply_symm_apply,rawSwap,Equiv.swap_apply_self]
  have no760 := WindowFieldCosts.opk_avoid760 d k (by omega) hi
  have no720 := WindowFieldCosts.opk_avoid720 d k (by omega) hi
  have fixOn : ∀ q∈wires (oddPk d k), φ q=wire q := by
    intro q hq
    have hw : wire q∈wires (opk d k) := by
      rw [ot_opk_map,renameProgram_support]; exact Finset.mem_image_of_mem _ hq
    exact Equiv.swap_apply_of_ne_of_ne (fun e => no760 (e ▸ hw)) (fun e => no720 (e ▸ hw))
  have opkφ : opk d k=renameProgram φ (oddPk d k) :=
    (ot_opk_map d k).trans (RouteA.Rolling1588.renameProgram_congr_on _ _ _ (fun q hq => (fixOn q hq).symm))
  let t := pullState wire b
  let u := pullState φ r
  have wordIn : oddCutWord (if d then k else k+1)=P1Life.oddWord :=
    oddCutWord_odd (by split <;> omega) (by split <;> omega)
  have wordOut : oddCutWord (if d then k+1 else k)=P1Life.oddWord :=
    oddCutWord_odd (by split <;> omega) (by split <;> omega)
  rw [wordIn] at fr
  have idealEq : run (RouteA.Rolling1588.rawPacket d k) m t=run (oddPk d k) m' t := by
    have rawStep := RouteA.Rolling1588.rawPacket_cut_frame d k (by omega) (by omega) origin ctx enabled X Y t m fr
    cases d
    · have oddStep := pk_frame_mul k (by omega) hi origin ctx enabled X Y t m'
        (by simpa only [Bool.false_eq_true,if_false,oddCutWord_odd (c := k+1) (by omega) (by omega)] using fr)
      simp only [Bool.false_eq_true,if_false,Bool.not_false] at rawStep wordOut
      rw [wordOut] at oddStep
      exact State.extensionality _ _ (rawStep.1.trans oddStep.1.symm)
        (cutFrame_basis_unique _ _ _ _ _ _ _ rawStep.2 oddStep.2)
    · have oddStep := pk_frame_div k (by omega) hi origin ctx enabled X Y t m'
        (by simpa only [if_true,oddCutWord_odd (c := k) (by omega) (by omega)] using fr)
      simp only [if_true,Bool.not_true] at rawStep wordOut
      rw [wordOut] at oddStep
      exact State.extensionality _ _ (rawStep.1.trans oddStep.1.symm)
        (cutFrame_basis_unique _ _ _ _ _ _ _ rawStep.2 oddStep.2)
  have rawSub : wires (RouteA.Rolling1588.rawPacket d k)⊆insert (base 760) (wires (oddPk d k)) := by
    rw [WindowFieldCosts.oddPk_regular d k (by omega) hi]
    exact RouteA.Rolling1588.rawPacket_wires d k (by omega)
  have agree : ∀ q∈insert (base 760) (wires (oddPk d k)), u.basis q=t.basis q := by
    intro q hq
    rcases Finset.mem_insert.mp hq with e|member
    · subst e
      have a : u.basis (base 760)=r.basis (base 720) := by
        change r.basis (rawSwap (wire (base 760)))=_
        rw [wire_760,rawSwap,Equiv.swap_apply_left]
      rw [a,zero]
      exact (cutFrame_760 _ _ _ ctx _ _ _ fr).symm
    · have hw : wire q∈wires (opk d k) := by
        rw [ot_opk_map,renameProgram_support]; exact Finset.mem_image_of_mem _ member
      change r.basis (φ q)=b.basis (wire q)
      rw [fixOn q member]
      exact match_ _ (opk_surface d k (by omega) hi hw) (fun e => no720 (e ▸ hw))
  have lifted := lift_on _ _ _ rawSub (Finset.subset_insert _ _) m m' u t agree idealEq
  apply pull_injective_of_surjective φ φsurj
  rw [gpk_map d k,run_rename φ φinj,opkφ,run_rename φ φinj]
  exact lifted


end ECDSAAdd.Entrant.StairPacket.WindowFieldView
end

section
namespace ECDSAAdd.Entrant.StairPacket.WindowFieldView
open Arithmetic Secp256k1 MappedCompressed BalancedField CompressedFieldSupport StairArchiveTen StairArchiveInactive
open StairArchiveNativeCut ArchiveFieldScratch WindowFieldMask WindowFieldCosts StairField2V3Seg
set_option maxRecDepth 4000
set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] run wires measurementCount StairArchiveInactive.packet WindowFieldCosts.opk

/-- A body leg of fully decoded packets runs exactly as the regular leg from a reference cut. -/
theorem rgroup_run_eq (d : Bool) (j n : Nat) (lo : 10≤j) (hi : j+n≤85)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (enabled : origin (base 2400)=true)
    (r : State) (m m' : List Bool) (initial : OCut (if d then j else j+n) origin r) :
    run (rgroup d j n) m r=run (ogroup d j n) m' r := by
  unfold rgroup ogroup
  induction n generalizing j r m m' with
  | zero => simp only [PacketSequence.program,run]
  | succ n ih =>
    cases d with
    | true =>
      simp only [if_true] at initial
      simp only [PacketSequence.program,if_true,run_append]
      have first := rpk_run_eq true j lo (by omega) origin ctx enabled r
        (m.take (measurementCount (rpk true j))) (m'.take (measurementCount (opk true j)))
        (by simpa only [if_true] using initial)
      rw [first]
      have next := ostep true j (by omega) (by omega) origin ctx enabled r
        (m'.take (measurementCount (opk true j))) (by simpa only [if_true] using initial)
      exact ih (j+1) (by omega) (by omega) _ _ _
        (by simpa only [if_true] using next)
    | false =>
      simp only [Bool.false_eq_true,if_false] at initial
      simp only [PacketSequence.program,Bool.false_eq_true,if_false,run_append]
      have start : OCut (if false then j+1 else j+1+n) origin r := by
        simpa only [Bool.false_eq_true,if_false,Nat.add_assoc,Nat.add_comm 1 n] using initial
      have rest := ih (j+1) (by omega) (by omega) r
        (m.take (measurementCount (PacketSequence.program false (rpk false) (j+1) n)))
        (m'.take (measurementCount (PacketSequence.program false (opk false) (j+1) n))) start
      rw [rest]
      have mid := oselected false (j+1) n (by omega) (by omega) origin ctx enabled r
        (m'.take (measurementCount (PacketSequence.program false (opk false) (j+1) n))) start
      exact rpk_run_eq false j lo (by omega) origin ctx enabled _ _ _
        (by simpa only [ogroup,Bool.false_eq_true,if_false] using mid)

end ECDSAAdd.Entrant.StairPacket.WindowFieldView
end

section
namespace ECDSAAdd.Entrant.StairPacket.WindowFieldView
open Arithmetic Secp256k1 MappedCompressed BalancedField CompressedFieldSupport StairArchiveTen StairArchiveInactive
open StairArchiveNativeCut ArchiveFieldScratch WindowFieldMask WindowFieldCosts StairField2V3Seg WindowFieldJourney
set_option maxRecDepth 1600
set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] run group ten measurementCount packet surface ArchiveStockRows.Chronology
  Rolling1588.CutFrame StairArchiveNativeCut.canonical WindowFieldCosts.opk

theorem osee (j c x row : Nat) (hj : j∈bankIds) (rb : row<63145) (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (tr : TraceOK x origin)
    (history : ArchiveStockRows.Chronology (5*j-5) x ECDSAAdd.p row)
    (r : State) (state : OCut c origin r) : frame j row (boundaryCols j c) r := by
  obtain ⟨zero,X,Y,model,fr,view⟩ := state
  have list : j∈WindowBankCheck.banks := by simpa [WindowBankCheck.banks,bankIds] using hj
  apply oobserved (oddCutWord c) j c x row list rb origin ctx tr history X Y model r fr zero
  intro q inside_ off
  exact view q (by rw [surface];exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hj,inside_⟩)) off

/-- oddten: dadon's `pair_cuts` for the field group's own packets. -/
theorem opair_cuts (d : Bool) (j x row : Nat) (hj : j∈bankIds) (rb : row<63145) (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (en : origin (base 2400)=true) (tr : TraceOK x origin)
    (history : ArchiveStockRows.Chronology (5*j-5) x ECDSAAdd.p row)
    (r : State) (m : List Bool) (state : OCut (if d then j else j+2) origin r) :
    (frame j row (StairArchiveNativeCut.canonical d d) r ∧ frame j row middle (orefMiddle j (!d) m r) ∧
      frame j row (StairArchiveNativeCut.canonical (!d) (!d)) (orefExit j (!d) m r)) ∧
    OCut (if d then j+2 else j) origin (orefExit j (!d) m r) := by
  have bounds : 1≤j ∧ j+1≤84 := by simp only [bankIds,Finset.mem_insert,Finset.mem_singleton] at hj; omega
  let observe := fun c t (h : OCut c origin t) => osee j c x row hj rb origin ctx tr history t h
  have lo : boundaryCols j j=StairArchiveNativeCut.canonical true true := by simp [boundaryCols]
  have mid : boundaryCols j (j+1)=middle := by simp [boundaryCols,middle]
  have hi : boundaryCols j (j+2)=StairArchiveNativeCut.canonical false false := by simp [boundaryCols]
  cases d
  · have one : OCut (j+1) origin (orefMiddle j true m r) :=
      ostep false (j+1) (by omega) (by omega) origin ctx en r _ state
    have two : OCut j origin (orefExit j true m r) :=
      ostep false j (by omega) (by omega) origin ctx en _ _ one
    exact ⟨⟨hi ▸ observe _ _ state,mid ▸ observe _ _ one,lo ▸ observe _ _ two⟩,two⟩
  · have one : OCut (j+1) origin (orefMiddle j false m r) :=
      ostep true j (by omega) (by omega) origin ctx en r _ state
    have two : OCut (j+2) origin (orefExit j false m r) :=
      ostep true (j+1) (by omega) (by omega) origin ctx en _ _ one
    exact ⟨⟨lo ▸ observe _ _ state,mid ▸ observe _ _ one,hi ▸ observe _ _ two⟩,two⟩

end ECDSAAdd.Entrant.StairPacket.WindowFieldView
end

section
namespace ECDSAAdd.Entrant.StairPacket.WindowFieldJourney
open Arithmetic MappedCompressed StairArchiveRelease StairArchiveNativeCut StairArchiveTen
open CodecBitSliceVerify WindowFieldMask WindowFieldCosts ArchiveFieldScratch
attribute [local irreducible] run measurementCount WindowFieldCosts.ogroup WindowFieldCosts.oten orefExit
  inputCols outputCols StairArchiveNativeCut.canonical enter leave WindowFieldCosts.opk
set_option linter.constructorNameAsVariable false

def oemitted (d : Bool) : Leg → Program
  | .native j n => rgroup d j n
  | .paired j => oten j (!d)
def ostock (d : Bool) (m : List Bool) (r : State) : Leg → State
  | .native j n => run (ogroup d j n) m r
  | .paired j => orefExit j (!d) m r
def onextTape (d : Bool) (l : Leg) (m : List Bool) := m.drop (measurementCount (oemitted d l))
def oconcatenate (d : Bool) : List Leg → Program
  | [] => []
  | l::ls => oemitted d l ++ oconcatenate d ls
def odestination (d : Bool) : List Leg → List Bool → State → State
  | [],_,r => r
  | l::ls,m,r => odestination d ls (onextTape d l m) (ostock d m r l)
def OCuts (d : Bool) (row : Nat→Nat) (m : List Bool) (r : State) : Leg → Prop
  | .native j n => 10≤j → run (rgroup d j n) m r=run (ogroup d j n) m r
  | .paired j => frame j (row j) (StairArchiveNativeCut.canonical d d) r ∧
      frame j (row j) middle (orefMiddle j (!d) m r) ∧ frame j (row j) (StairArchiveNativeCut.canonical (!d) (!d)) (orefExit j (!d) m r)
def ONativeTrail (d : Bool) (row : Nat→Nat) : List Leg → List Bool → State → Prop
  | [],_,_ => True
  | l::ls,m,r => OCuts d row m r l ∧ ONativeTrail d row ls (onextTape d l m) (ostock d m r l)

theorem otravel (d : Bool) (row : Nat→Nat) (bounded : ∀j∈bankIds,row j<63145)
    (ls : List Leg) (m : List Bool) (a r : State) (c : Nat→Cols)
    (shape : valid d ls c) (cuts : ONativeTrail d row ls m r) (initial : Fits row c a r) :
    Fits row (finalCode d ls c) (run (oconcatenate d ls) m a) (odestination d ls m r) := by
  induction ls generalizing c m a r with
  | nil =>
    simpa only [oconcatenate,run,finalCode,odestination] using initial
  | cons l ls ih =>
    obtain ⟨loc,tail⟩ := shape
    obtain ⟨here,rest⟩ := cuts
    have one : Fits row (codes d c l) (run (oemitted d l) m a) (ostock d m r l) := by
      cases l with
      | native j n =>
        by_cases big : 10≤j
        · have p := plain (rgroup d j n) row c m a r initial (ot_rgroupSafe d j n loc)
          have same : run (rgroup d j n) m r=run (ogroup d j n) m r := here big
          rw [same] at p
          exact p
        · have low : j=1 ∧ n=9 := by
            have v : nativeRanges j n := loc
            unfold nativeRanges at v
            omega
          obtain ⟨rfl,rfl⟩ := low
          have p := plain (ogroup d 1 9) row c m a r initial (ot_groupSafe d 1 9 (Or.inl ⟨rfl,rfl⟩))
          change Fits row c (run (rgroup d 1 9) m a) (run (ogroup d 1 9) m r)
          rw [rgroup_low]
          exact p
      | paired j =>
        exact ot_stepTen j loc.1 row c (!d) (bounded j loc.1) m a r initial loc.2
          (by simpa only [Bool.not_not] using here.1) here.2.1 here.2.2
    rw [oconcatenate,run_append,run_take]
    exact ih _ _ _ _ tail rest one

theorem oemits_raw (d : Bool) : group84Raw d=oconcatenate d (plan d) := by
  cases d <;> simp only [group84Raw,group84Body,ordered,oconcatenate,oemitted,plan,if_true,if_false,Bool.false_eq_true,
    List.append_assoc,List.append_nil,rgroup_low]

/-- The 44-leg body plan (`plan d` without the `.native 1 9` leg). -/
def planBody (d : Bool) : List Leg :=
  if d then (plan true).tail else (plan false).dropLast

theorem plan_split_true : plan true = Leg.native 1 9 :: planBody true := rfl
theorem plan_split_false : plan false = planBody false ++ [Leg.native 1 9] := rfl

theorem oemits_body (d : Bool) : group84Body d = oconcatenate d (planBody d) := by
  cases d <;> simp only [group84Body,ordered,oconcatenate,oemitted,planBody,plan,if_true,if_false,Bool.false_eq_true,
    List.tail_cons,List.dropLast,List.append_assoc,List.append_nil]

theorem ogroup_run (d : Bool) (row : Nat→Nat) (bounded : ∀j∈bankIds,row j<63145)
    (m : List Bool) (a r : State) (initial : Fits row (initialCode d) a r)
    (native : ONativeTrail d row (plan d) m r) :
    Fits row (finalCode d (plan d) (initialCode d)) (run (group84Raw d) m a) (odestination d (plan d) m r) := by
  rw [oemits_raw]
  exact otravel d row bounded _ m a r _ (valid_plan d) native initial

end ECDSAAdd.Entrant.StairPacket.WindowFieldJourney
end

section
namespace ECDSAAdd.Entrant.StairPacket.WindowFieldJourney
open Arithmetic MappedCompressed StairArchiveRelease StairArchiveNativeCut StairArchiveTen
open WindowFieldMask WindowFieldCosts ArchiveFieldScratch StairArchiveInactive
set_option linter.constructorNameAsVariable false
attribute [local irreducible] run measurementCount StairArchiveInactive.packet fieldHook WindowFieldCosts.opk
set_option maxRecDepth 8000
set_option maxHeartbeats 900000

def oreferenceLeg (d : Bool) : Leg → Program
  | .native j n => ogroup d j n
  | .paired j => ofirst j (!d) ++ osecond j (!d)
def olegTape (d : Bool) (m : List Bool) : Leg → List Bool
  | .native _ _ => m
  | .paired j => joinTapes (ofirst j (!d)) (tapeA j (!d) m) (otapeB j (!d) m)
theorem olocalTape (d : Bool) (m : List Bool) (s : State) (l : Leg) :
    ostock d m s l = run (oreferenceLeg d l) (olegTape d m l) s := by
  cases l with
  | native j n => rfl
  | paired j => exact (joined _ _ _ _ _).symm
def oreferenceProgram (d : Bool) : List Leg → Program
  | [] => []
  | l::ls => oreferenceLeg d l ++ oreferenceProgram d ls
def oreferenceTape (d : Bool) : List Leg → List Bool → List Bool
  | [],_ => []
  | l::ls,m => joinTapes (oreferenceLeg d l) (olegTape d m l) (oreferenceTape d ls (onextTape d l m))
theorem oref_run (d : Bool) (ls : List Leg) (m : List Bool) (r : State) :
    odestination d ls m r = run (oreferenceProgram d ls) (oreferenceTape d ls m) r := by
  induction ls generalizing m r with
  | nil => simp only [odestination,oreferenceProgram,oreferenceTape,run]
  | cons l ls ih => rw [odestination,oreferenceProgram,oreferenceTape,joined,←olocalTape,←ih]

theorem oreference_eq (d : Bool) : oreferenceProgram d (plan d)=PacketSequence.program d (opk d) 1 84 := by
  rw [shape' d (opk d)]
  cases d <;> simp only [oreferenceProgram,plan,oreferenceLeg,ofirst,osecond,ogroup,
    Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false]

/-- Reference tape for the 1542-qubit `group84 d` (strips the 51+51 measurement bits of `packTag`/`unpackTag`). -/
def oreferenceTape1542 (d : Bool) (m : List Bool) : List Bool :=
  if d then
    let m19 := m.take (measurementCount (ogroup true 1 9))
    let mTail := m.drop (measurementCount (ogroup true 1 9))
    let mBody := (mTail.drop (measurementCount packTag)).take (measurementCount (group84Body true))
    joinTapes (ogroup true 1 9) m19 (oreferenceTape true (planBody true) mBody)
  else
    let mBody := (m.drop (measurementCount packTag)).take (measurementCount (group84Body false))
    let m19 := m.drop (measurementCount (packTag ++ renameProgram tagSwap (group84Body false) ++ unpackTag))
    joinTapes (oreferenceProgram false (planBody false)) (oreferenceTape false (planBody false) mBody) m19

end ECDSAAdd.Entrant.StairPacket.WindowFieldJourney
end

section
namespace ECDSAAdd.Entrant.StairPacket.WindowFieldView
open Arithmetic Secp256k1 MappedCompressed BalancedField CompressedFieldSupport StairArchiveTen StairArchiveInactive
open StairArchiveNativeCut ArchiveFieldScratch WindowFieldMask WindowFieldCosts StairField2V3Seg WindowFieldJourney
set_option maxRecDepth 1600
set_option maxHeartbeats 800000
set_option linter.constructorNameAsVariable false
attribute [local irreducible] run group ten measurementCount packet surface ArchiveStockRows.Chronology
  Rolling1588.CutFrame StairArchiveNativeCut.canonical WindowFieldCosts.opk

/-- oddten: dadon's `trail` for the field group's own packets. -/
theorem otrail (d : Bool) (x : Nat) (rows : Nat→Nat) (rb : ∀j∈bankIds,rows j<63145)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (en : origin (base 2400)=true) (tr : TraceOK x origin)
    (history : ∀j∈bankIds,ArchiveStockRows.Chronology (5*j-5) x ECDSAAdd.p (rows j))
    (c : Nat) (ls : List Leg) (m : List Bool) (r : State) (route : path d c ls) (start : OCut c origin r) :
    ONativeTrail d rows ls m r := by
  induction ls generalizing c m r with
  | nil => trivial
  | cons l ls ih =>
    obtain ⟨rfl,good,more⟩ := route
    cases l with
    | native j n =>
      have post := oselected d j n good.1 good.2 origin ctx en r m start
      exact ⟨fun big => rgroup_run_eq d j n big good.2 origin ctx en r m m start,ih _ _ _ more post⟩
    | paired j =>
      have event := opair_cuts d j x (rows j) good (rb _ good) origin ctx en tr (history _ good) r m start
      exact ⟨event.1,ih _ _ _ more event.2⟩

/-- two runs that agree from `b` agree from any `a` that matches `b` on the larger footprint. -/
theorem ot_lift (P Q : Program) (sub : wires P⊆wires Q) (m n : List Bool) (a b : State)
    (agree : ∀ q∈wires Q, a.basis q=b.basis q) (same : run P m b=run Q n b) :
    run P m a=run Q n a := by
  have hp := Arithmetic.run_local_increment P a b m (fun q hq => agree q (sub hq))
  have hq := Arithmetic.run_local_increment Q a b n agree
  apply State.extensionality
  · have e1 := hp.1
    rw [same] at e1
    have e := e1.trans hq.1.symm
    revert e
    generalize (run P m a).phase = x
    generalize (run Q n a).phase = y
    generalize a.phase = z
    cases x <;> cases y <;> cases z <;> decide
  · funext q
    by_cases inQ : q∈wires Q
    · rw [hq.2 q inQ]
      by_cases inP : q∈wires P
      · rw [hp.2 q inP,same]
      · rw [run_preserves_outside P m a q inP,agree q inQ,←run_preserves_outside P m b q inP,same]
    · have inP : q∉wires P := fun h => inQ (sub h)
      rw [run_preserves_outside P m a q inP,run_preserves_outside Q n a q inQ]

set_option linter.unusedSimpArgs false in
theorem ot_seqWires (d : Bool) (p : Nat→Program) (j n : Nat) {q : Wire}
    (h : q∈wires (PacketSequence.program d p j n)) : ∃ k, j≤k ∧ k<j+n ∧ q∈wires (p k) := by
  induction n generalizing j with
  | zero => simp [PacketSequence.program,wires] at h
  | succ n ih =>
    cases d <;> simp only [PacketSequence.program,Bool.false_eq_true,if_false,if_true,
      wires_append,Finset.mem_union] at h
    · rcases h with h|h
      · obtain ⟨k,l,u,hk⟩ := ih (j+1) h
        exact ⟨k,by omega,by omega,hk⟩
      · exact ⟨j,Nat.le_refl j,by omega,h⟩
    · rcases h with h|h
      · exact ⟨j,Nat.le_refl j,by omega,h⟩
      · obtain ⟨k,l,u,hk⟩ := ih (j+1) h
        exact ⟨k,by omega,by omega,hk⟩

theorem ot_groupUses (d : Bool) {q : Wire} (h : q∈wires (group d 1 84)) : q∈surface ∧ q≠base 720 := by
  rw [WindowFieldCosts.group,WindowFieldCosts.distribute,WindowFieldCosts.distributed] at h
  obtain ⟨k,l,u,hk⟩ := ot_seqWires d _ 1 84 h
  exact packetUses d k (by omega) (by omega) hk

theorem ot_group_map (d : Bool) (j n : Nat) : group d j n=renameProgram wire (Rolling1588.groups d j n) := by
  rw [WindowFieldCosts.ot_group_eq,StairArchiveInactive.hosts_eq,renameProgram_comp]
  have g := StairGroups.groups_zero d j n
  unfold StairGroups.groups at g
  rw [g]
  unfold wire
  rfl

theorem ot_ogroup_map (d : Bool) (j n : Nat) :
    PacketSequence.program d (opk d) j n=renameProgram wire (PacketSequence.program d (oddPk d) j n) := by
  have ren (f : Wire → Wire) (a b : Program) : renameProgram f (a++b)=renameProgram f a++renameProgram f b :=
    List.map_append
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    cases d <;> simp only [PacketSequence.program,if_true,if_false,Bool.false_eq_true,ren,ih,ot_opk_map]

theorem ofield_sub (d : Bool) :
    wires (PacketSequence.program d (oddPk d) 1 84) ⊆ wires (Rolling1588.groups d 1 84) :=
  StairLoanGroupSupport.sequence_sub d _ _ (fun k => oddPk_sub d k) 1 84

-- `ofinal` retired: `othree_run` directly relates `group84 d` to `PacketSequence.program d (opk d) 1 84` on `OCut`.

end ECDSAAdd.Entrant.StairPacket.WindowFieldView
end
-- oddten:end SEM

section

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldView
open Arithmetic Secp256k1 MappedCompressed BalancedField StairArchiveTen StairArchiveInactive
open StairArchiveNativeCut ArchiveFieldScratch WindowFieldMask WindowFieldCosts StairField2V3Seg WindowFieldJourney
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

/-- Archive-coupled field-group runner directly between odd-word `OCut` endpoints (cuts 1 and 85). -/
theorem othree_run_raw (d : Bool) (x : Nat) (rows : Nat→Nat) (rb : ∀j∈bankIds,rows j<63145)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin) (en : origin (base 2400)=true) (tr : TraceOK x origin)
    (history : ∀j∈bankIds,ArchiveStockRows.Chronology (5*j-5) x ECDSAAdd.p (rows j))
    (m : List Bool) (a r : State) (initial : Fits rows (initialCode d) a r)
    (start : OCut (if d then 1 else 85) origin r) :
    Fits rows (finalCode d (plan d) (initialCode d)) (run (group84Raw d) m a)
      (run (PacketSequence.program d (opk d) 1 84) (oreferenceTape d (plan d) m) r) := by
  have route : path d (if d then 1 else 85) (plan d) := by cases d <;> simp [path,plan,prev,next,span,feasible,bankIds]
  have all := ogroup_run d rows rb m a r initial (otrail d x rows rb origin ctx en tr history _ _ m r route start)
  rwa [oref_run,oreference_eq] at all

/-- TagPack1542 preconditions at the start of `group84`: `rest87A < 87` and `p0Sites ∈ used7`. -/
def TagReady (s : State) : Prop :=
  regValue rest87A s.basis < 87 ∧ regValue p0Sites s.basis ∈ TagPack1542.used7

theorem tagSites_disjoint_allBanks : ∀ q ∈ tagSites, q ∉ allBanks := by
  intro q hq hb
  rw [allBanks, Finset.mem_biUnion] at hb
  obtain ⟨j, hj, hjb⟩ := hb
  rw [bank, Finset.mem_image] at hjb
  obtain ⟨i, hi, rfl⟩ := hjb
  have hchk : let ts := tagSites
      WindowBankCheck.banks.all (fun b =>
        (List.range 16).all (fun k => !ts.contains (StairArchiveRelease.fieldPort b k))) = true := by
    have hm : WindowBankCheck.banks.all (fun b => (List.range 16).all (fun k =>
        !(WindowBankCheck.maskOf tagSites).testBit (StairArchiveRelease.fieldPort b k))) = true := by
      decide +kernel
    simpa only [WindowBankCheck.maskOf_testBit] using hm
  have jm : j ∈ WindowBankCheck.banks := by simpa [bankIds, WindowBankCheck.banks] using hj
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk j jm) i (List.mem_range.mpr (Finset.mem_range.mp hi))
  simp [hq] at h1

/-- The 14 field-side tag wires: their preimage is packet-independent, and it avoids every cover. -/
private theorem rest87A_p0_avoids_opk_chk :
    let fc := [base 2400, base 2409, base 2410] ++ Q6EndpointCell.ids.map base
    (rest87A ++ p0Sites).all (fun q =>
      let x := OB5.sig 511 (StairArchiveInactive.host.symm q)
      decide (16 ≤ x) && !decide (Placement5.workRegion (x - 16)) &&
      !decide (Placement5.holeRegion (x - 16)) &&
      (List.range' 10 75).all (fun k =>
        !fc.contains x &&
        (List.finRange 10).all (fun j => History5.historyMap base (5 * k) j != x))) = true := by
  decide +kernel

private theorem pkSites_avoids_fixedCover_chk :
    let fc := [base 2400, base 2409, base 2410] ++ Q6EndpointCell.ids.map base
    (List.range 9).all (fun k1 =>
      (List.finRange 8).all (fun p1 =>
        let x := History5.historyMap base (5 * (k1 + 1)) (NewHistory5.payloadPort p1)
        !fc.contains x)) = true := by
  have hm : (List.range 9).all (fun k1 =>
      (List.finRange 8).all (fun p1 =>
        !(WindowBankCheck.maskOf ([base 2400, base 2409, base 2410] ++ Q6EndpointCell.ids.map base)).testBit
          (History5.historyMap base (5 * (k1 + 1)) (NewHistory5.payloadPort p1)))) = true := by
    decide +kernel
  simpa only [WindowBankCheck.maskOf_testBit] using hm

private theorem pkSites_fixed_by_pi (k1 k : Nat) (hk1_lo : 1 ≤ k1) (hk1_hi : k1 ≤ 9)
    (hk : k < 102) (p1 : Fin 8) :
    (shifted (Placement5.pi k)).symm (History5.historyMap base (5 * k1) (NewHistory5.payloadPort p1)) =
    History5.historyMap base (5 * k1) (NewHistory5.payloadPort p1) := by
  apply (Equiv.symm_apply_eq (shifted (Placement5.pi k))).mpr
  change _ = shifted (Placement5.pi k) (base (History5.historyId (5 * k1) (NewHistory5.payloadPort p1)))
  rw [shifted_base, Placement5.pi_outside k _ hk]
  · rfl
  · unfold Placement5.zeroRegion Placement5.workRegion Placement5.holeRegion
      History5.historyId NewHistory5.payloadPort
    have hp := p1.isLt
    dsimp only
    by_cases hlt : p1.val < 5
    · rw [if_pos hlt]; split <;> omega
    · rw [if_neg hlt]; split <;> omega

private theorem pkSites_avoids_hist (k1 k : Nat) (hk1_lo : 1 ≤ k1) (hk1_hi : k1 ≤ 9)
    (hk_lo : 10 ≤ k) (hk_hi : k ≤ 84) (p1 : Fin 8) (j : Fin 10) :
    History5.historyMap base (5 * k) j ≠ History5.historyMap base (5 * k1) (NewHistory5.payloadPort p1) := by
  intro heq
  have h1 : History5.historyId (5 * k) j = History5.historyId (5 * k1) (NewHistory5.payloadPort p1) :=
    base_injective heq
  unfold History5.historyId NewHistory5.payloadPort at h1
  have hp := p1.isLt
  have hj := j.isLt
  dsimp only at h1
  by_cases hlt : p1.val < 5
  · rw [if_pos hlt] at h1; split at h1 <;> split at h1 <;> omega
  · rw [if_neg hlt] at h1; split at h1 <;> split at h1 <;> omega

private theorem bridge7_payload_in_wires : ∀ p : Fin 8, (NewHistory5.payloadPort p).val ∈ wires Rolling1588.bridge7 := by
  decide +kernel

private theorem tagPort_anc_wire_chk :
    (List.range' 86 19).all (fun i => tagPort i == wire (base (Placement5.H (8 + (i - 86))))) = true := by
  decide +kernel

private theorem tagPort_anc_port_chk :
    (List.range' 86 19).all (fun i => tagPort i == StairArchiveRelease.fieldPort 10 (17 + (i - 86))) = true := by
  decide +kernel

private theorem tagPort_anc_ne720_chk :
    (List.range' 86 19).all (fun i => tagPort i != base 720) = true := by
  decide +kernel

theorem fieldPort_ne720_chk :
    WindowBankCheck.banks.all (fun b =>
      (List.range 16).all (fun k => StairArchiveRelease.fieldPort b k != base 720)) = true := by
  decide +kernel

attribute [local irreducible] ECDSAAdd.wires WindowFieldCosts.opk WindowFieldCosts.rpk surface oddCutWord

private theorem tagData_avoids_opk (d : Bool) (i : Nat) (hi : i < 86) (k : Nat) (hk1 : 10 ≤ k) (hk2 : k ≤ 84) :
    tagPort i ∉ wires (opk d k) := by
  intro hw
  have yes := StairArchiveInactive.original d k (by omega) (WindowFieldCosts.ot_opk_sub d k hw)
  have hi' : i < tagSites.length := by rw [tagSites_length]; omega
  have hlen14 : (rest87A ++ p0Sites).length = 14 := by decide
  have hlen72 : pkSites.length = 72 := by decide
  have hlen86 : ((rest87A ++ p0Sites) ++ pkSites).length = 86 := by rw [List.length_append, hlen14, hlen72]
  by_cases h14 : i < 14
  · have hmem : tagPort i ∈ rest87A ++ p0Sites := by
      have heq : tagPort i = (rest87A ++ p0Sites)[i]'(by omega) := by
        rw [tagPort, List.getElem?_eq_getElem hi', Option.getD_some]
        simp only [tagSites,
          List.getElem_append_left (by omega : i < ((rest87A ++ p0Sites) ++ pkSites).length),
          List.getElem_append_left (by omega : i < (rest87A ++ p0Sites).length)]
      rw [heq]; exact List.getElem_mem _
    have h0 := List.all_eq_true.mp rest87A_p0_avoids_opk_chk (tagPort i) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h0
    obtain ⟨⟨⟨h16, hw⟩, hh⟩, h1⟩ := h0
    rw [WindowSites.preimage_const k (by omega) _ h16 hw hh] at yes
    have h2 := List.all_eq_true.mp h1 k (List.mem_range'_1.mpr ⟨hk1, by omega⟩)
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, bne_iff_ne] at h2
    rw [StairArchiveInactive.cover, List.mem_append] at yes
    rcases yes with hfc | hhist
    · have hc := List.contains_iff_mem.mpr hfc
      rw [hc] at h2
      exact Bool.noConfusion h2.1
    · obtain ⟨j, hj_mem, hj⟩ := List.mem_map.mp hhist
      exact h2.2 j hj_mem hj
  · have hmem : tagPort i ∈ pkSites := by
      have heq : tagPort i = pkSites[i - 14]'(by omega) := by
        rw [tagPort, List.getElem?_eq_getElem hi', Option.getD_some]
        simp only [tagSites,
          List.getElem_append_left (by omega : i < ((rest87A ++ p0Sites) ++ pkSites).length),
          List.getElem_append_right (by omega : (rest87A ++ p0Sites).length ≤ i), hlen14]
      rw [heq]; exact List.getElem_mem _
    simp only [pkSites, List.mem_flatMap, List.mem_range'_1, pkSitesOf, List.mem_map,
      List.mem_finRange, true_and] at hmem
    obtain ⟨k1', ⟨hk1_lo, hk1_hi⟩, p1, heq⟩ := hmem
    rw [← heq] at yes
    simp only [StairArchiveInactive.preimage, Equiv.symm_apply_apply, OB5.sig_invol 511 (by decide)] at yes
    have hfix := pkSites_fixed_by_pi k1' k hk1_lo (by omega) (by omega) p1
    rw [hfix, StairArchiveInactive.cover, List.mem_append] at yes
    rcases yes with hfc | hhist
    · have h1 := List.all_eq_true.mp (List.all_eq_true.mp pkSites_avoids_fixedCover_chk
        (k1' - 1) (List.mem_range.mpr (by omega))) p1 (List.mem_finRange p1)
      have hk1_eq : k1' - 1 + 1 = k1' := by omega
      rw [hk1_eq] at h1
      dsimp only at h1
      have hmem_c : ([base 2400, base 2409, base 2410] ++ Q6EndpointCell.ids.map base).contains
          (History5.historyMap base (5 * k1') (NewHistory5.payloadPort p1)) = true :=
        List.contains_iff_mem.mpr hfc
      rw [hmem_c] at h1
      exact Bool.noConfusion h1
    · obtain ⟨j, _, hj⟩ := List.mem_map.mp hhist
      exact pkSites_avoids_hist k1' k hk1_lo (by omega) hk1 hk2 p1 j hj

/-- Membership through two bit masks (built once) instead of 2662 list scans. -/
private theorem tagData_avoids_hook_chk :
    WindowBankCheck.banks.all (fun b =>
      (StairArchiveRelease.fieldSites b).all (fun w =>
        !(rest87A ++ p0Sites).contains w && !pkSites.contains w)) = true := by
  have hm : WindowBankCheck.banks.all (fun b =>
      (StairArchiveRelease.fieldSites b).all (fun w =>
        !(WindowBankCheck.maskOf (rest87A ++ p0Sites)).testBit w &&
        !(WindowBankCheck.maskOf pkSites).testBit w)) = true := by
    decide +kernel
  simpa only [WindowBankCheck.maskOf_testBit] using hm

private theorem tagPort_mem_take86 (i : Nat) (hi : i < 86) :
    tagPort i ∈ rest87A ++ p0Sites ∨ tagPort i ∈ pkSites := by
  have hi' : i < tagSites.length := by rw [tagSites_length]; omega
  have hlen14 : (rest87A ++ p0Sites).length = 14 := by decide
  have hlen72 : pkSites.length = 72 := by decide
  have hlen86 : ((rest87A ++ p0Sites) ++ pkSites).length = 86 := by rw [List.length_append, hlen14, hlen72]
  by_cases h14 : i < 14
  · left
    have heq : tagPort i = (rest87A ++ p0Sites)[i]'(by omega) := by
      rw [tagPort, List.getElem?_eq_getElem hi', Option.getD_some]
      simp only [tagSites,
        List.getElem_append_left (by omega : i < ((rest87A ++ p0Sites) ++ pkSites).length),
        List.getElem_append_left (by omega : i < (rest87A ++ p0Sites).length)]
    rw [heq]; exact List.getElem_mem _
  · right
    have heq : tagPort i = pkSites[i - 14]'(by omega) := by
      rw [tagPort, List.getElem?_eq_getElem hi', Option.getD_some]
      simp only [tagSites,
        List.getElem_append_left (by omega : i < ((rest87A ++ p0Sites) ++ pkSites).length),
        List.getElem_append_right (by omega : (rest87A ++ p0Sites).length ≤ i), hlen14]
    rw [heq]; exact List.getElem_mem _

theorem tagData_avoids_group84Body (d : Bool) (i : Nat) (hi : i < 86) :
    tagPort i ∉ wires (group84Body d) := by
  have hpk : ∀ k, 10 ≤ k → k ≤ 84 → tagPort i ∉ wires (opk d k) :=
    fun k hk1 hk2 => tagData_avoids_opk d i hi k hk1 hk2
  have hhk : ∀ j ∈ WindowBankCheck.banks, ∀ op, tagPort i ∉ wires (StairArchiveRelease.fieldHook j op) := by
    intro j hj op hw
    have hspan : j ∈ List.range' 1 83 := by
      simp only [WindowBankCheck.banks, List.mem_cons, List.not_mem_nil, or_false] at hj
      apply List.mem_range'_1.mpr; omega
    rw [StairArchiveRelease.fieldHook, renameProgram_support] at hw
    obtain ⟨x, hx, hxeq⟩ := Finset.mem_image.mp hw
    have len : (StairArchiveRelease.fieldSites j).length = 121 := by
      have hh := (ArchiveFieldScratch.layout_frame j hspan).2
      rwa [← StairArchiveRelease.field_layout, List.length_map] at hh
    have lt : x < (StairArchiveRelease.fieldSites j).length :=
      len ▸ (Finset.mem_range.mp (StairArchiveRelease.sub op hx))
    have hmem : StairArchiveRelease.fieldPort j x ∈ StairArchiveRelease.fieldSites j := by
      simp only [StairArchiveRelease.fieldPort, List.getElem?_eq_getElem lt, Option.getD_some, List.getElem_mem]
    rw [hxeq] at hmem
    have h1 := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp tagData_avoids_hook_chk j hj) (tagPort i) hmem)
    rcases tagPort_mem_take86 i hi with hm | hm
    · simp [hm] at h1
    · simp [hm] at h1
  have hot : ∀ j ∈ WindowBankCheck.banks, tagPort i ∉ wires (oten j (!d)) := by
    intro j hj hw
    have jb : 10 ≤ j ∧ j ≤ 83 := by
      simp only [WindowBankCheck.banks, List.mem_cons, List.not_mem_nil, or_false] at hj; omega
    simp only [oten, wires_append, Finset.mem_union] at hw
    rcases hw with h | h | h | h | h
    · exact hhk j hj _ h
    · cases d <;> simp only [ofirst, Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true] at h
      · exact hpk (j + 1) (by omega) (by omega) h
      · exact hpk j (by omega) (by omega) h
    · exact hhk j hj _ h
    · cases d <;> simp only [osecond, Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true] at h
      · exact hpk j (by omega) (by omega) h
      · exact hpk (j + 1) (by omega) (by omega) h
    · exact hhk j hj _ h
  have hog : ∀ j n, 10 ≤ j → j + n ≤ 85 → tagPort i ∉ wires (ogroup d j n) := by
    intro j n hlo hhi
    unfold ogroup
    induction n generalizing j with
    | zero => intro h; simp [PacketSequence.program, wires] at h
    | succ n ih =>
      intro h
      cases d <;> simp only [PacketSequence.program, Bool.false_eq_true, if_false, if_true,
        wires_append, Finset.mem_union] at h
      · rcases h with h1 | h2
        · exact ih (j + 1) (by omega) (by omega) h1
        · exact hpk j hlo (by omega) h2
      · rcases h with h1 | h2
        · exact hpk j hlo (by omega) h1
        · exact ih (j + 1) (by omega) (by omega) h2
  have hord : ∀ {a b : Program}, tagPort i ∉ wires a → tagPort i ∉ wires b → tagPort i ∉ wires (ordered d a b) := by
    intro a b ha hb
    cases d <;> simp only [ordered, if_true, if_false, Bool.false_eq_true, wires_append, Finset.mem_union]
    · exact fun h => h.elim hb ha
    · exact fun h => h.elim ha hb
  have hne : tagPort i ≠ base 720 := by
    have lt : i < tagSites.length := by rw [tagSites_length]; omega
    have hmem : tagPort i ∈ tagSites := by
      simp only [tagPort, List.getElem?_eq_getElem lt, Option.getD_some, List.getElem_mem]
    exact fun h => (by decide +kernel : base 720 ∉ tagSites) (h ▸ hmem)
  have hrg : ∀ j n, 10 ≤ j → j + n ≤ 85 → tagPort i ∉ wires (rgroup d j n) :=
    fun j n hlo hhi => rgroup_avoids d (tagPort i) j n hne (hog j n hlo hhi)
  have hrpk : ∀ k, 10 ≤ k → k ≤ 84 → tagPort i ∉ wires (rpk d k) :=
    fun k hk1 hk2 h => (Finset.mem_insert.mp (rpk_sub d k h)).elim hne (hpk k hk1 hk2)
  unfold group84Body
  repeat (first | apply hord | exact hot _ (by decide) | exact hrg _ _ (by decide) (by decide) | exact hrpk _ (by decide) (by decide))

theorem tagData_avoids_group84Body_ref (d : Bool) (i : Nat) (hi : i < 86) :
    tagPort i ∉ wires (oreferenceProgram d (planBody d)) := by
  have hpk : ∀ k, 10 ≤ k → k ≤ 84 → tagPort i ∉ wires (opk d k) :=
    fun k hk1 hk2 => tagData_avoids_opk d i hi k hk1 hk2
  have hog : ∀ j n, 10 ≤ j → j + n ≤ 85 → tagPort i ∉ wires (ogroup d j n) := by
    intro j n hlo hhi
    unfold ogroup
    induction n generalizing j with
    | zero => intro h; simp [PacketSequence.program, wires] at h
    | succ n ih =>
      intro h
      cases d <;> simp only [PacketSequence.program, Bool.false_eq_true, if_false, if_true,
        wires_append, Finset.mem_union] at h
      · rcases h with h1 | h2
        · exact ih (j + 1) (by omega) (by omega) h1
        · exact hpk j hlo (by omega) h2
      · rcases h with h1 | h2
        · exact hpk j hlo (by omega) h1
        · exact ih (j + 1) (by omega) (by omega) h2
  have hleg : ∀ l ∈ planBody d, tagPort i ∉ wires (oreferenceLeg d l) := by
    intro l hl
    have hchk_b : (planBody d).all (fun leg => match leg with
        | .native j n => decide (10 ≤ j ∧ j + n ≤ 85)
        | .paired j => decide (10 ≤ j ∧ j ≤ 83)) = true := by
      cases d <;> decide +kernel
    have hb := List.all_eq_true.mp hchk_b l hl
    cases l with
    | native j n =>
      simp only [decide_eq_true_eq] at hb
      exact hog j n hb.1 hb.2
    | paired j =>
      simp only [decide_eq_true_eq] at hb
      simp only [oreferenceLeg, wires_append, Finset.mem_union]
      intro hw
      rcases hw with h | h
      · cases d <;> simp only [ofirst, Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true] at h
        · exact hpk (j + 1) (by omega) (by omega) h
        · exact hpk j (by omega) (by omega) h
      · cases d <;> simp only [osecond, Bool.not_false, Bool.not_true, if_true, if_false, Bool.false_eq_true] at h
        · exact hpk j (by omega) (by omega) h
        · exact hpk (j + 1) (by omega) (by omega) h
  have hgo : ∀ ls : List Leg, (∀ l ∈ ls, tagPort i ∉ wires (oreferenceLeg d l)) →
      tagPort i ∉ wires (oreferenceProgram d ls) := by
    intro ls hls
    induction ls with
    | nil => intro h; simp [oreferenceProgram, wires] at h
    | cons l ls ih =>
      intro h
      simp only [oreferenceProgram, wires_append, Finset.mem_union] at h
      exact h.elim (hls l List.mem_cons_self) (ih (fun l' hl' => hls l' (List.mem_cons_of_mem _ hl')))
  exact hgo (planBody d) hleg

theorem ogroup19_avoids_rest87A_p0 (d : Bool) (q : Wire) (hq : q ∈ rest87A ++ p0Sites) :
    q ∉ wires (ogroup d 1 9) := by
  have hchk : (rest87A ++ p0Sites).all (fun w =>
      (List.range' 1 9).all (fun k => !(StairArchiveInactive.cover k).contains (StairArchiveInactive.preimage k w))) = true := by
    decide +kernel
  have h1 := List.all_eq_true.mp hchk q hq
  have hpk : ∀ k, 1 ≤ k → k ≤ 9 → q ∉ wires (opk d k) := by
    intro k hk1 hk2 hw
    have h2 := List.all_eq_true.mp h1 k (List.mem_range'_1.mpr ⟨hk1, by omega⟩)
    have yes := StairArchiveInactive.original d k (by omega) (WindowFieldCosts.ot_opk_sub d k hw)
    simp [yes] at h2
  unfold ogroup
  have hgo : ∀ j n, 1 ≤ j → j + n ≤ 10 → q ∉ wires (PacketSequence.program d (opk d) j n) := by
    intro j n hlo hhi
    induction n generalizing j with
    | zero => intro h; simp [PacketSequence.program, wires] at h
    | succ n ih =>
      intro h
      cases d <;> simp only [PacketSequence.program, Bool.false_eq_true, if_false, if_true,
        wires_append, Finset.mem_union] at h
      · rcases h with h1 | h2
        · exact ih (j + 1) (by omega) (by omega) h1
        · exact hpk j hlo (by omega) h2
      · rcases h with h1 | h2
        · exact hpk j hlo (by omega) h1
        · exact ih (j + 1) (by omega) (by omega) h2
  exact hgo 1 9 (by decide) (by decide)

private theorem parityEncode_used8_and_safe_chk :
    (List.range 1024).all (fun x =>
      !MeasuredCodec5.legalNat x ||
      (MeasuredCodec5.safe (Rolling1588.codeEncode false) x &&
        let y := MeasuredCodec5.bitRun (Rolling1588.codeEncode false) x
        let v := (([0, 1, 2, 3, 4, 6, 7, 8] : List Nat).zipIdx).foldl
          (fun acc p => if y.testBit p.1 then acc + 2 ^ p.2 else acc) 0
        TagPack1542.used8.contains v)) = true := by
  decide +kernel

private theorem parityEncode_in_used8 :
    ∀ x < 1024, MeasuredCodec5.legalNat x = true →
      let y := MeasuredCodec5.bitRun (Rolling1588.codeEncode false) x
      let v := (([0, 1, 2, 3, 4, 6, 7, 8] : List Nat).zipIdx).foldl
        (fun acc p => if y.testBit p.1 then acc + 2 ^ p.2 else acc) 0
      TagPack1542.used8.contains v = true := by
  intro x hx hleg
  have h := List.all_eq_true.mp parityEncode_used8_and_safe_chk x (List.mem_range.mpr hx)
  simp only [hleg, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.2

private theorem codeEncode_false_safe :
    ∀ x < 1024, MeasuredCodec5.legalNat x = true →
      MeasuredCodec5.safe (Rolling1588.codeEncode false) x = true := by
  intro x hx hleg
  have h := List.all_eq_true.mp parityEncode_used8_and_safe_chk x (List.mem_range.mpr hx)
  simp only [hleg, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.1

private theorem codeEncode_false_wires_lt :
    wires (Rolling1588.codeEncode false) ⊆ Finset.range 10 := by
  decide +kernel

set_option maxRecDepth 8000 in
theorem ocut_pk_in_used8 (c : Nat) (hc : 10 ≤ c) (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (tr : TraceOK x origin)
    (r : State) (hcut : OCut c origin r) (k : Nat) (hk : k < 9) :
    regValue (pkSitesOf (k + 1)) r.basis ∈ TagPack1542.used8 := by
  obtain ⟨_, X, Y, ideal, cf, htr⟩ := hcut
  -- Every wire in `pkSitesOf (k + 1)` is in `surface` and `≠ base 720`, so `r.basis` agrees with `ideal.basis`.
  -- In `CutFrame c origin X Y (pullState wire ideal)` with `k + 1 < c`, packet `k + 1` is encoded by
  -- `ParityCodec5New.encode` on a `RawLegal` 10-bit word (`tr.2.2.2`), whose 8 payload bits lie in `used8`.
  have hmem_surf : ∀ i : Fin 8,
      wire (History5.historyMap base (5 * (k + 1)) (NewHistory5.payloadPort i)) ∈ surface ∧
      wire (History5.historyMap base (5 * (k + 1)) (NewHistory5.payloadPort i)) ≠ base 720 := by
    intro i
    have hchk : (List.range 9).all (fun k' =>
        (List.finRange 8).all (fun i' =>
          wire (History5.historyMap base (5 * (k' + 1)) (NewHistory5.payloadPort i')) != base 720)) = true := by
      decide +kernel
    have hne : wire (History5.historyMap base (5 * (k + 1)) (NewHistory5.payloadPort i)) ≠ base 720 := by
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk k (List.mem_range.mpr hk)) i (List.mem_finRange i)
      simpa using h1
    refine ⟨?_, hne⟩
    -- Packet `k + 1` uses all 8 payload wires of `History5.historyMap base (5 * (k + 1))`
    -- via `Rolling1588.dp` inside `packet true (k + 1)`.
    rw [surface]
    apply Finset.mem_union_left
    apply Finset.mem_biUnion.mpr
    refine ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Finset.mem_union_right _ ?_⟩
    rw [packet_original, renameProgram_support]
    refine Finset.mem_image.mpr ⟨OB5.sig 511 (History5.historyMap base (5 * (k + 1)) (NewHistory5.payloadPort i)), ?_, rfl⟩
    rw [renameProgram_support]
    refine Finset.mem_image.mpr ⟨History5.historyMap base (5 * (k + 1)) (NewHistory5.payloadPort i), ?_, rfl⟩
    have hbase : History5.historyMap base (5 * (k + 1)) (NewHistory5.payloadPort i) ∈
        wires (Rolling1588.onPacket (k + 1) Rolling1588.bridge7) := by
      rw [Rolling1588.onPacket, renameProgram_support]
      exact Finset.mem_image.mpr ⟨(NewHistory5.payloadPort i).val, bridge7_payload_in_wires i, by simp [MeasuredCodec5.label]⟩
    rw [Rolling1588.packet, renameProgram_support]
    have hfix : shifted (Placement5.pi (k + 1)) (History5.historyMap base (5 * (k + 1)) (NewHistory5.payloadPort i)) =
        History5.historyMap base (5 * (k + 1)) (NewHistory5.payloadPort i) := by
      have hchk2 : (List.range 9).all (fun k' =>
          (List.finRange 8).all (fun i' =>
            shifted (Placement5.pi (k' + 1)) (History5.historyMap base (5 * (k' + 1)) (NewHistory5.payloadPort i')) ==
              History5.historyMap base (5 * (k' + 1)) (NewHistory5.payloadPort i'))) = true := by
        decide +kernel
      have h2 := List.all_eq_true.mp (List.all_eq_true.mp hchk2 k (List.mem_range.mpr hk)) i (List.mem_finRange i)
      simpa using h2
    refine Finset.mem_image.mpr ⟨History5.historyMap base (5 * (k + 1)) (NewHistory5.payloadPort i), ?_, hfix⟩
    simp only [Rolling1588.basePacket, if_true, wires_append, Finset.mem_union]
    exact Or.inl (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hbase))))))
  have hagree : ∀ q ∈ pkSitesOf (k + 1), r.basis q = ideal.basis q := by
    intro q hq
    simp only [pkSitesOf, List.mem_map, List.mem_finRange, true_and] at hq
    obtain ⟨i, rfl⟩ := hq
    exact htr _ (hmem_surf i).1 (hmem_surf i).2
  rw [Arithmetic.regValue_congr (pkSitesOf (k + 1)) r.basis ideal.basis hagree]
  -- Now evaluate `pkSitesOf (k + 1)` on `ideal` = `pullState wire ideal` at `History5.historyMap base (5*(k+1))`
  obtain ⟨raw, _, pair, eq⟩ := cf
  have hle : ¬ (c ≤ k + 1) := by omega
  have hbits : ∀ i : Fin 8,
      ideal.basis (wire (History5.historyMap base (5 * (k + 1)) (NewHistory5.payloadPort i))) =
      (run (Rolling1588.codeEncode false) [] ⟨false, fun p =>
        if h : p < 10 then origin (History5.historyMap base (5 * (k + 1)) ⟨p, h⟩) else false⟩).basis
        (NewHistory5.payloadPort i).val := by
    intro i
    change (pullState wire ideal).basis (History5.historyMap base (5 * (k + 1)) (NewHistory5.payloadPort i)) = _
    rw [eq, Rolling1588.allEncodeCut_factor base c base_pool_nodup 102 (k + 1) (by decide) (by omega) raw,
        run_preserves_outside _ _ _ _ (StairField2V3LastRecXPar.other_away base c (k + 1)
          base_pool_nodup 102 (by decide) (by omega) (NewHistory5.payloadPort i)),
        Rolling1588.encodeGroup, if_neg (by omega : k + 1 ≠ 0), Rolling1588.encodeAt,
        decide_eq_false hle, Rolling1588.codeEncodeAt]
    have hpool := run_rename_pool (MeasuredCodec5.label (History5.historyMap base (5 * (k + 1))))
      (Finset.range 10)
      (FirstNonzeroCodec.label_inj' _ (History5.historyMap_injective base base_pool_nodup _ (by omega)))
      (Rolling1588.codeEncode false) codeEncode_false_wires_lt []
      ⟨raw.phase, fun p => if h : p < 10 then origin (History5.historyMap base (5 * (k + 1)) ⟨p, h⟩) else false⟩
      raw rfl (fun p hp => by
        have hlt : p < 10 := Finset.mem_range.mp hp
        simp only [hlt, ↓reduceDIte, MeasuredCodec5.label]
        have haway := History5.history_words_away base (base 2409) ctx.hn (ctx.hp _ (by simp))
          (5 * (k + 1)) (by omega) ⟨p, hlt⟩
        exact (pair.2.2 _ haway.1 haway.2).symm)
    have h2 := hpool.2 (NewHistory5.payloadPort i).val (Finset.mem_range.mpr (NewHistory5.payloadPort i).isLt)
    simp only [MeasuredCodec5.label, (NewHistory5.payloadPort i).isLt, ↓reduceDIte] at h2
    have hi_eq : (⟨(NewHistory5.payloadPort i).val, (NewHistory5.payloadPort i).isLt⟩ : Fin 10) = NewHistory5.payloadPort i := Fin.eta _ _
    rw [hi_eq] at h2
    rw [h2]
    exact congrFun (run_basis_records (Rolling1588.codeEncode false) _ _ [] [] rfl) _
  let x10 := regValue ((List.finRange 10).map (History5.historyMap base (5 * (k + 1)))) origin
  have hx10_lt : x10 < 1024 := by
    have hlt := Arithmetic.regValue_lt ((List.finRange 10).map (History5.historyMap base (5 * (k + 1)))) origin
    simpa [x10] using hlt
  have hx10_leg : MeasuredCodec5.legalNat x10 = true := by
    have hraw := tr.2.2.2 (k + 1) (by omega)
    rw [MeasuredCodec5.legalAt_iff] at hraw
    have hbit : ∀ j : Fin 10, x10.testBit j.val = origin (History5.historyMap base (5 * (k + 1)) j) := by
      intro j
      have hb := Arithmetic.regValue_bit ((List.finRange 10).map (History5.historyMap base (5 * (k + 1)))) j.val 0 origin (by simp)
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange] at hb
      change (origin (History5.historyMap base (5 * (k + 1)) j)).toNat = x10 / 2 ^ j.val % 2 at hb
      rw [Nat.testBit_eq_decide_div_mod_eq, ← hb]
      cases origin (History5.historyMap base (5 * (k + 1)) j) <;> simp
    have h0 := hraw ⟨0, by decide⟩; have h1 := hraw ⟨1, by decide⟩
    have h2 := hraw ⟨2, by decide⟩; have h3 := hraw ⟨3, by decide⟩
    have h4 := hraw ⟨4, by decide⟩
    dsimp only at h0 h1 h2 h3 h4
    simp only [MeasuredCodec5.legalNat, hbit ⟨0, by decide⟩, hbit ⟨1, by decide⟩,
      hbit ⟨2, by decide⟩, hbit ⟨3, by decide⟩, hbit ⟨4, by decide⟩, hbit ⟨5, by decide⟩,
      hbit ⟨6, by decide⟩, hbit ⟨7, by decide⟩, hbit ⟨8, by decide⟩, hbit ⟨9, by decide⟩]
    rw [h0, h1, h2, h3, h4]; rfl
  have hfin := parityEncode_in_used8 x10 hx10_lt hx10_leg
  have hsim := MeasuredCodec5.run_sim (Rolling1588.codeEncode false) [] false x10
  have hsafe : MeasuredCodec5.safe (Rolling1588.codeEncode false) x10 = true :=
    codeEncode_false_safe x10 hx10_lt hx10_leg
  rw [MeasuredCodec5.sim_safe _ _ hsafe] at hsim
  have hst_eq : (⟨false, fun p => if h : p < 10 then origin (History5.historyMap base (5 * (k + 1)) ⟨p, h⟩) else false⟩ : State) =
      ⟨false, MeasuredCodec5.bitsOf x10⟩ := by
    congr 1; funext p
    by_cases hp : p < 10
    · simp only [hp, ↓reduceDIte, MeasuredCodec5.bitsOf]
      have hb := Arithmetic.regValue_bit ((List.finRange 10).map (History5.historyMap base (5 * (k + 1)))) p 0 origin (by simp [hp])
      rw [List.getD_eq_getElem _ _ (by simp [hp]), List.getElem_map, List.getElem_finRange] at hb
      simp only [Fin.cast_mk] at hb
      rw [Nat.testBit_eq_decide_div_mod_eq, ← hb]
      cases hb_val : origin (History5.historyMap base (5 * (k + 1)) ⟨p, hp⟩) <;> simp
    · simp only [hp, ↓reduceDIte, MeasuredCodec5.bitsOf]
      have h10p : 10 ≤ p := by dsimp only [Wire] at hp ⊢; omega
      have hpow : 2 ^ 10 ≤ 2 ^ p := Nat.pow_le_pow_right (by decide : 0 < 2) h10p
      exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le hx10_lt hpow)).symm
  have hval_eq : regValue (pkSitesOf (k + 1)) ideal.basis =
      (([0, 1, 2, 3, 4, 6, 7, 8] : List Nat).zipIdx).foldl
        (fun acc p => if (MeasuredCodec5.bitRun (Rolling1588.codeEncode false) x10).testBit p.1 then acc + 2 ^ p.2 else acc) 0 := by
    have hbit_i : ∀ i : Fin 8,
        ideal.basis (wire (History5.historyMap base (5 * (k + 1)) (NewHistory5.payloadPort i))) =
        (MeasuredCodec5.bitRun (Rolling1588.codeEncode false) x10).testBit (NewHistory5.payloadPort i).val := by
      intro i
      rw [hbits i, hst_eq, hsim]
      rfl
    have hlist : pkSitesOf (k + 1) =
        [ wire (History5.historyMap base (5 * (k + 1)) (NewHistory5.payloadPort ⟨0, by decide⟩))
        , wire (History5.historyMap base (5 * (k + 1)) (NewHistory5.payloadPort ⟨1, by decide⟩))
        , wire (History5.historyMap base (5 * (k + 1)) (NewHistory5.payloadPort ⟨2, by decide⟩))
        , wire (History5.historyMap base (5 * (k + 1)) (NewHistory5.payloadPort ⟨3, by decide⟩))
        , wire (History5.historyMap base (5 * (k + 1)) (NewHistory5.payloadPort ⟨4, by decide⟩))
        , wire (History5.historyMap base (5 * (k + 1)) (NewHistory5.payloadPort ⟨5, by decide⟩))
        , wire (History5.historyMap base (5 * (k + 1)) (NewHistory5.payloadPort ⟨6, by decide⟩))
        , wire (History5.historyMap base (5 * (k + 1)) (NewHistory5.payloadPort ⟨7, by decide⟩)) ] := rfl
    rw [hlist]
    simp only [regValue, List.foldr_cons, List.foldr_nil]
    rw [hbit_i ⟨0, by decide⟩, hbit_i ⟨1, by decide⟩, hbit_i ⟨2, by decide⟩, hbit_i ⟨3, by decide⟩,
        hbit_i ⟨4, by decide⟩, hbit_i ⟨5, by decide⟩, hbit_i ⟨6, by decide⟩, hbit_i ⟨7, by decide⟩]
    simp only [NewHistory5.payloadPort]
    have hfold : ∀ (idxs : List Nat) (f : Nat → Bool) (acc k : Nat),
        (idxs.zipIdx k).foldl (fun a p => if f p.1 = true then a + 2 ^ p.2 else a) acc =
        acc + 2 ^ k * List.foldr (fun idx a => (if f idx = true then 1 else 0) + 2 * a) 0 idxs := by
      intro idxs; induction idxs with
      | nil => intro f acc k; simp
      | cons idx idxs ih =>
        intro f acc k
        simp only [List.zipIdx_cons, List.foldl_cons, List.foldr_cons, ih]
        cases f idx <;> simp [Nat.pow_succ] <;> ring
    have h := hfold [0, 1, 2, 3, 4, 6, 7, 8] (MeasuredCodec5.bitRun (Rolling1588.codeEncode false) x10).testBit 0 0
    simpa [List.foldr_cons, List.foldr_nil] using h.symm
  rw [hval_eq]
  exact List.contains_iff_mem.mp hfin

theorem mask_phase (S : Finset Wire) (r a : State) : (mask S r a).phase = a.phase := rfl
theorem pullState_phase (f : Wire → Wire) (a : State) : (pullState f a).phase = a.phase := rfl

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8000 in
theorem ocut_anc_zero (c : Nat) (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (r : State) (hcut : OCut c origin r) (a : Nat) (ha1 : 86 ≤ a) (ha2 : a < 105) :
    r.basis (tagPort a) = false := by
  obtain ⟨_, X, Y, ideal, cf, htr⟩ := hcut
  have hwire : tagPort a = wire (base (Placement5.H (8 + (a - 86)))) :=
    beq_iff_eq.mp (List.all_eq_true.mp tagPort_anc_wire_chk a (List.mem_range'_1.mpr ⟨ha1, by omega⟩))
  have hsurf : tagPort a ∈ surface ∧ tagPort a ≠ base 720 := by
    have h10 : 10 ∈ bankIds := by decide
    have hport : tagPort a = StairArchiveRelease.fieldPort 10 (17 + (a - 86)) :=
      beq_iff_eq.mp (List.all_eq_true.mp tagPort_anc_port_chk a (List.mem_range'_1.mpr ⟨ha1, by omega⟩))
    have hne : tagPort a ≠ base 720 := by
      simpa using List.all_eq_true.mp tagPort_anc_ne720_chk a (List.mem_range'_1.mpr ⟨ha1, by omega⟩)
    refine ⟨?_, hne⟩
    rw [surface]; apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨10, h10, Finset.mem_image.mpr ⟨17 + (a - 86), Finset.mem_range.mpr (by omega), hport.symm⟩⟩
  have hpull : ∀ (s : State) (q : Wire), s.basis (wire q) = (pullState wire s).basis q := fun _ _ => rfl
  rw [htr _ hsurf.1 hsurf.2, hwire, hpull]
  exact RouteA.Rolling1588.cutFrame_zero_region (oddCutWord c) (oddCutWord c) c origin ctx X Y
    (pullState wire ideal) cf
    (Placement5.H (8 + (a - 86))) (Or.inr (Placement5.H_region (8 + (a - 86)) (by omega)))

private theorem oreferenceProgram_cons (d : Bool) (l : Leg) (ls : List Leg) :
    oreferenceProgram d (l :: ls) = oreferenceLeg d l ++ oreferenceProgram d ls := rfl

private theorem oreferenceProgram_append (d : Bool) (l1 l2 : List Leg) :
    oreferenceProgram d (l1 ++ l2) = oreferenceProgram d l1 ++ oreferenceProgram d l2 := by
  induction l1 with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, oreferenceProgram_cons, oreferenceProgram_cons, ih, List.append_assoc]

theorem finalCode_native_cons (d : Bool) (j n : Nat) (ls : List Leg) (c : Nat → CodecBitSliceVerify.Cols) :
    finalCode d (Leg.native j n :: ls) c = finalCode d ls c := rfl

theorem href_eq_true :
    PacketSequence.program true (opk true) 1 84 =
      ogroup true 1 9 ++ oreferenceProgram true (planBody true) := by
  rw [← oreference_eq true, plan_split_true, oreferenceProgram_cons]
  rfl

theorem href_eq_false :
    PacketSequence.program false (opk false) 1 84 =
      oreferenceProgram false (planBody false) ++ ogroup false 1 9 := by
  rw [← oreference_eq false, plan_split_false, oreferenceProgram_append, oreferenceProgram_cons]
  change oreferenceProgram false (planBody false) ++ (ogroup false 1 9 ++ []) = _
  rw [List.append_nil]

theorem orefBody_false_eq :
    oreferenceProgram false (planBody false) = ogroup false 10 75 := by
  have hfull := href_eq_false
  have hsp : PacketSequence.program false (opk false) 1 84 = ogroup false 10 75 ++ ogroup false 1 9 := by
    have hgo : ∀ n j, PacketSequence.program false (opk false) j (n + 75) =
        PacketSequence.program false (opk false) (j + n) 75 ++ PacketSequence.program false (opk false) j n := by
      intro n; induction n with
      | zero => intro j; simp [PacketSequence.program]
      | succ n ih =>
        intro j
        rw [Nat.succ_add, PacketSequence.program, if_neg Bool.false_ne_true, ih (j + 1)]
        simp only [List.append_assoc, show j + 1 + n = j + (n + 1) by omega]
        simp only [PacketSequence.program, Bool.false_eq_true, if_false]
    simpa [ogroup] using hgo 9 1
  rw [hsp] at hfull
  exact (List.append_cancel_right hfull).symm
