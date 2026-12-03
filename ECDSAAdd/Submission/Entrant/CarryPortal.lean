import ECDSAAdd.Submission.Entrant.MainW2A
import ECDSAAdd.Submission.Entrant.CarryReadout
import ECDSAAdd.Arithmetic.DisjointPrograms

namespace ECDSAAdd.Entrant.StairPacket.PortalCut.Readout
open ECDSAAdd Arithmetic Challenge Secp256k1 StairPacket PortalCut PortalCut.A2
open ECDSAAdd.Entrant.CarryReadout
open WindowFieldCosts W2A_Cert W2A_Peephole SignLoanCore SignLoanCore_h31
open HeldAnd (Go Gk Gt Gk_app ren_app fr_app Sim)
open OneCtl (mrg)
open Arithmetic Baselines MappedCompressed Secp256k1 BalancedField DirectSkywalk OB5
open StairConcreteAssembly Stair44Resources StairHostsSchedule Stair44Outer WindowParityCaller

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

/-- Exact savings of the single-readout window, including its two discarded measurements. -/
structure Reduction (new old : Program) : Prop where
  sim : Sim new old
  cov : ∀ i ∈ new, i ∈ old ∨ instructionValid i
  wsub : wires new ⊆ wires old
  tof : toffoliCount new + 1 = toffoliCount old
  mcount : measurementCount new + 2 = measurementCount old
  slots : gateSlots new + 6 = gateSlots old

theorem Reduction.frame {new old : Program} (h : Reduction new old) (before after : Program) :
    Reduction (before ++ (new ++ after)) (before ++ (old ++ after)) where
  sim := (HeldAnd.Sim.refl before).append (h.sim.append (HeldAnd.Sim.refl after))
  cov := by
    intro i hi
    simp only [List.mem_append] at hi ⊢
    rcases hi with hb | hn | ha
    · exact Or.inl (Or.inl hb)
    · rcases h.cov i hn with ho | hv <;> tauto
    · tauto
  wsub := by
    simp only [wires_append]
    exact Finset.union_subset_union (Finset.Subset.refl _) (Finset.union_subset_union h.wsub (Finset.Subset.refl _))
  tof := by simp only [toffoliCount_append]; have := h.tof; omega
  mcount := by simp only [measurementCount_append]; have := h.mcount; omega
  slots := by simp only [gateSlots_append]; have := h.slots; omega

def rawPorts : Ports := ![871,1588,1589,1590,873,872,1614,527]
def placeWire (q : Wire) : Wire := StairPlaceFast.outerPlaceB (TailB2.phiSeg87' q)
def mapped (p : Program) : Program := Baselines.normalizeProgram (renameProgram placeWire p)

private theorem mapped_eq (p : Program) : PhiP p = mapped p := by
  rw [PhiP, HeldAnd.Gk_eq]
  simp only [mapped, StairSchedule.fieldRename, StairSchedule.parityRename, renameProgram_comp]
  exact congrArg (fun f : Wire → Wire => Baselines.normalizeProgram (renameProgram f p))
    (funext fun q => StairPlaceFast.outerPlace_eqB (TailB2.phiSeg87' q))

def port (i : Fin 8) : Wire := placeWire (rawPorts i)
private theorem distinct : Function.Injective port := by
  intro i j; fin_cases i <;> fin_cases j <;> decide +kernel

def placedPortal := mapped portalCut
def pre := Wp ++ placedPortal.take 441
def mid := (placedPortal.drop 446).take 98
def rest := placedPortal.drop 545
def edited := placedPortal.take 441 ++ (readout port ++ (mid ++ rest))

private theorem shape : placedPortal = placedPortal.take 441 ++
    (oldHead port ++ (mid ++ ([late port] ++ rest))) := by decide +kernel

private theorem middle : Middle port mid where
  shift_eq m d s := Arithmetic.run_phaseShift mid m d s
  reset_eq m s := HeldAnd.run_write_outside' mid (port 5) (by decide +kernel) s m false
  keep m s i hi := by
    apply HeldAnd.run_keep
    fin_cases i <;> norm_num at hi <;> decide +kernel

private theorem data_zero (m : List Bool) (s : State) : (run pre m s).basis (port 5) = false := by
  have e : pullP (placedPortal.take 441) (false,[port 5]) =
      pullP ((mapped portalRaw).take 442) (false,[5403]) := by decide +kernel
  have old := c442
  rw [mapped_eq] at old
  simp only [constOK, pullS_rev, pullP_append] at old
  apply constOK_sound pre (port 5) false _ m s
  simpa only [pre, constOK, pullS_rev, pullP_append, e] using old

private theorem cleanPre (m : List Bool) (s : State) : Clean port (run pre m s) := by
  refine ⟨?_, ?_, data_zero m s⟩
  all_goals
    rw [pre, run_append]
    apply constOK_sound
    decide +kernel

private theorem localCut : Reduction (pre ++ (readout port ++ mid))
    (pre ++ (oldHead port ++ (mid ++ [late port]))) where
  sim := transport_prefix port distinct mid pre middle HeldAnd.run_pad cleanPre
  cov := by
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact Or.inl (List.mem_append_left _ h)
    rcases List.mem_append.mp h with h | h
    · right
      have e : j = _ := List.mem_singleton.mp h
      subst j
      simp [instructionValid, correctionValid, distinct.eq_iff]
    · exact Or.inl (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))
  wsub := by
    have h : wires (readout port) ⊆ wires (oldHead port) ∪ wires [late port] := by decide +kernel
    simp only [wires_append]
    intro q hq
    simp only [Finset.mem_union] at hq ⊢
    rcases hq with hp | he | hm
    · exact Or.inl hp
    · rcases Finset.mem_union.mp (h he) with x | x <;> tauto
    · tauto
  tof := by simp only [toffoliCount_append]; have h := (price port).1; rw [toffoliCount_append] at h; omega
  mcount := by simp only [measurementCount_append]; have h := (price port).2.1; rw [measurementCount_append] at h; omega
  slots := by simp only [gateSlots_append]; have h := (price port).2.2; rw [gateSlots_append] at h; omega

theorem portalSavings : Reduction (Wp ++ edited) (Wp ++ placedPortal) := by
  conv in (Wp ++ placedPortal) => rw [shape]
  simpa only [edited, pre, List.nil_append, List.append_assoc] using localCut.frame [] rest

def editedRaw := portalCut.take 441 ++
  (readout rawPorts ++ ((portalCut.drop 446).take 98 ++ portalCut.drop 545))

private theorem mappedEdited : PhiP editedRaw = edited := by
  have placed : PhiP (readout rawPorts) = readout port := by rw [mapped_eq]; decide +kernel
  simp only [editedRaw, edited, mid, rest, placedPortal, ← mapped_eq, PhiP_append, PhiP_take, PhiP_drop, placed]

def rawDivision : Program :=
  StairSchedule.fieldRename (StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket true)
      (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf true)) ++
    (StairSchedule.fieldRename FourScratchWindow.clearProgram ++
      StairSchedule.fieldRename (renameProgram Prefix1590.borrow (WindowFieldCosts.group84Sign true ++
        (checkpointPrimitives.unpack 87 ++ renameProgram TailB2.phiSeg87' (editedRaw ++ coreRest)))))

def division := Gk rawDivision

private theorem division_cut : Reduction division (Gk XDf_P4) := by
  obtain ⟨G0, hG0⟩ := WindowFieldCosts.group_suffix
  have eN : Gk XDf_P4 =
      (Gk (StairSchedule.fieldRename (StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket true)
        (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf true))) ++
       (Gk (StairSchedule.fieldRename FourScratchWindow.clearProgram) ++
        Gk (StairSchedule.fieldRename (renameProgram Prefix1590.borrow G0)))) ++
      ((Wp ++ PhiP portalCut) ++ PhiP coreRest) := by
    rw [XDf_P4, ← hG0, coreFHeadOC_P4]
    simp only [Wp, PhiP, fr_app, ren_app, Gk_app, List.append_assoc]
  have eNew : Gk rawDivision =
      (Gk (StairSchedule.fieldRename (StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket true)
        (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf true))) ++
       (Gk (StairSchedule.fieldRename FourScratchWindow.clearProgram) ++
        Gk (StairSchedule.fieldRename (renameProgram Prefix1590.borrow G0)))) ++
      ((Wp ++ PhiP editedRaw) ++ PhiP coreRest) := by
    rw [rawDivision, ← hG0]
    simp only [Wp, PhiP, fr_app, ren_app, Gk_app, List.append_assoc]
  rw [division, eNew, eN, mappedEdited, mapped_eq portalCut]
  exact portalSavings.frame _ _

def first (C : Point) (cx cy : Fp) : Program :=
  Gt (HeldAnd.encA C) ++ Go (HeldAnd.preG cx cy) ++
    (division ++ (mrg (KDp_h31.take 2429) 81 RKD_h31 ++ (sdEdits SDa_h31 ++ Gk YDfB_Sign))) ++
    HeldAnd.Gd.take 1921

def entry : Challenge.Entry := fun C => match C with
  | .zero => []
  | @WeierstrassCurve.Affine.Point.some _ _ _ cx cy hc =>
    first (.some hc) cx cy ++ (HeldAnd.M1 ++ (W2_Final cx ++ (HeldAnd.M2 ++ Z2_P12 (.some hc) cx cy)))

theorem finiteCut {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    Reduction (entry (.some hc)) (entryP12 (.some hc)) := by
  let C : Point := .some hc
  let start := Gt (HeldAnd.encA C) ++ Go (HeldAnd.preG cx cy)
  let endDiv := mrg (KDp_h31.take 2429) 81 RKD_h31 ++ (sdEdits SDa_h31 ++ Gk YDfB_Sign)
  let tail := HeldAnd.M1 ++ (W2_Final cx ++ (HeldAnd.M2 ++ Z2_P12 C cx cy))
  simpa only [entry, entryP12, first, W1_P12, start, endDiv, tail, C, List.append_assoc] using
    division_cut.frame start (endDiv ++ (HeldAnd.Gd.take 1921 ++ tail))

def bounds : Challenge.Bounds := ⟨2003726, 1444872, 1542, 72899994⟩

theorem certificate : Challenge.Certificate entry bounds where
  correct C b R := by
    cases C with
    | zero => exact certificateP12.correct .zero b R
    | @some cx cy hc => exact HeldAnd.Sim.triple (finiteCut hc).sim (certificateP12.correct _ b R)
  physical C i hi := by
    cases C with
    | zero => simp [entry] at hi
    | @some cx cy hc =>
      rcases (finiteCut hc).cov i hi with h | h
      · exact certificateP12.physical _ i h
      · exact h
  toffoli_le C := by
    cases C with
    | zero => change toffoliCount [] ≤ _; unfold toffoliCount; exact Nat.zero_le _
    | @some cx cy hc =>
      have h1 := (finiteCut hc).tof
      have h2 := certificateP12.toffoli_le (.some hc)
      simp only [boundsP12] at h2
      show toffoliCount (entry (.some hc)) ≤ 2003726
      omega
  measurements_le C := by
    cases C with
    | zero => change measurementCount [] ≤ _; unfold measurementCount; exact Nat.zero_le _
    | @some cx cy hc =>
      have h1 := (finiteCut hc).mcount
      have h2 := certificateP12.measurements_le (.some hc)
      simp only [boundsP12] at h2
      show measurementCount (entry (.some hc)) ≤ 1444872
      omega
  qubits_le C := by
    cases C with
    | zero => exact certificateP12.qubits_le .zero
    | @some cx cy hc =>
      have h2 := certificateP12.qubits_le (.some hc)
      exact le_trans (Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl _) (finiteCut hc).wsub)) h2
  gateSlots_le C := by
    cases C with
    | zero => change 0 ≤ 72899994; exact Nat.zero_le _
    | @some cx cy hc =>
      have h := (finiteCut hc).slots
      have limit := certificateP12.gateSlots_le (.some hc)
      change gateSlots (entryP12 (.some hc)) ≤ 72900000 at limit
      show gateSlots (entry (.some hc)) ≤ 72899994
      omega

end ECDSAAdd.Entrant.StairPacket.PortalCut.Readout
