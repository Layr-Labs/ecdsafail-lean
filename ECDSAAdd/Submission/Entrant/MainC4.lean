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
import ECDSAAdd.Submission.Entrant.MainC3
-- (split from 6c298856 Main.lean lines 25851-36973; scoped state replayed)
section
section
section
set_option autoImplicit false
section

namespace ECDSAAdd.Entrant.OddStockLockstep

open ECDSAAdd Arithmetic RecordedQuantum Challenge MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3Couple StairField2V3Entry StairField2V3RecScratch StairField2V3ExitRec
open StairField2V3LastRecX StairField2V3EntryPlanR StairField2V3ExitPlanR
open StairField13V3 StairField13V3Clean StairOuterPlacement StairPhysicalLayout
open StairLoanExitReachX StairPacket

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

attribute [local irreducible] run measurementCount wires renameProgram

theorem phase_eq_of_xor {a b c d e f : Bool}
    (h1 : (a ^^ c) = (e ^^ f)) (h2 : (b ^^ d) = (e ^^ f)) (h3 : c = d) : a = b := by
  subst h3
  cases a <;> cases b <;> cases c <;> cases e <;> cases f <;> simp_all

theorem phase_eq_of_xor2 {a b c d e1 e2 f1 f2 : Bool}
    (h1 : (a ^^ c) = (e1 ^^ f1)) (h2 : (b ^^ d) = (e2 ^^ f2))
    (he : e1 = f1) (hf : e2 = f2) (hcd : c = d) : a = b := by
  subst he; subst hf; subst hcd
  cases a <;> cases b <;> cases c <;> cases e1 <;> cases e2 <;> simp_all

theorem base_not_ryWires_of_zeroRegion (q : Nat) (hq : Placement5.zeroRegion q) :
    base q ∉ ryWires := by
  apply (notRY_iff _).mp
  simp only [notRY, notFieldR, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  change ¬ (2072 ≤ q + 16 ∧ q + 16 < 2328) ∧ ¬ (786 ≤ q + 16 ∧ q + 16 < 1042)
  rcases hq with ⟨h1, h2⟩ | ⟨h1, h2, _⟩ <;> omega

/-! ## Section 3: Uniform hosted group step & `from_record_odd` -/

theorem from_record_odd (c : Nat) (hc1 : 1 ≤ c) (hc2 : c ≤ 85) (origin : BasisState) (X Y : Fp)
    (r s : State)
    (cut : RouteA.Rolling1588.CutFrame P1Life.oddWord P1Life.oddWord c origin X Y (pullState (OB5.sig 511) s))
    (tag : r.basis (base 720) = false)
    (hosted : ∀ q, r.basis (StairArchiveInactive.host q) = r.basis q)
    (agrees : ∀ q, Off q → q ∉ futurePayload 87 → r.basis q = s.basis q) :
    WindowFieldView.OCut c origin r := by
  let b := pullState StairArchiveInactive.host.symm s
  have back : pullState WindowFieldView.wire b = pullState (OB5.sig 511) s := by
    have hgen : ∀ (e : Equiv.Perm Wire) (f : Wire → Wire),
        pullState (fun q => e (f q)) (pullState e.symm s) = pullState f s := fun e f => by
      apply State.extensionality
      · rfl
      · funext q; change s.basis (e.symm (e (f q))) = s.basis (f q); rw [e.symm_apply_apply]
    exact hgen StairArchiveInactive.host (OB5.sig 511)
  refine ⟨tag, X, Y, b, ?_, ?_⟩
  · rw [WindowFieldView.oddCutWord_odd hc1 hc2, back]; exact cut
  · intro q hq ntag
    have ready := WindowFieldView.reliable hq ntag
    have fixed := hosted (StairArchiveInactive.host.symm q)
    rw [Equiv.apply_symm_apply] at fixed
    exact fixed.trans (agrees _ ready.1 ready.2)

/-- Uniform lockstep across ANY hosted group `(d, def_, start, len)` on `OddFullPass.P1LifeLoan.hostedGroup`
versus the logical stock group `liftF (renameProgram (OB5.sig 511) (StairGroups.groups d def_ start len))`. -/
theorem odd_hostedGroup_step (d : Bool) (dOdd def_ start len B x : Nat)
    (hpOdd : StairHostsSchedule.HostPlan := OddFullPass.P1LifeLoan.hostPlan1542)
    (hdefOdd : dOdd ≤ 44) (hdef : def_ ≤ 43) (hlo : 1 ≤ start) (hhi : start + len ≤ 102)
    (hB_mem : B = 0 ∨ B ∈ budgets)
    (havoid_payload : B ≠ 0 → ∀ q ∈ futurePayload B,
      q ∉ wires (renameProgram (OB5.sig 511) (Rolling1588.groups d start len)))
    (a b record : State) (m : List Bool)
    (hrel : OddRel P1Life.oddWord P1Life.oddWord a b)
    (hframe : FrameAt x (if d then start else start + len) record)
    (hagree : if B = 0 then b = record else AgreeOutside (Δv B) b record)
    (hcleanIn : ∀ q ∈ (StairSchedule.exclusiveRoles.drop dOdd ++ hpOdd.group d dOdd start len).map lowMap,
      b.basis q = false)
    (hcleanOut : ∀ q ∈ (StairSchedule.exclusiveRoles.drop dOdd).map lowMap,
      (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups d def_ start len))) m b).basis q = false)
    (hhosts_notRY : ∀ q ∈ hpOdd.group d dOdd start len, q ∉ ryWires)
    (hfresh : ∀ q ∈ hpOdd.group d dOdd start len,
      q ∉ wires (renameProgram (OB5.sig 511) (OddFullPass.P1LifeLoan.groups d dOdd start len))) :
    OddRel P1Life.oddWord P1Life.oddWord
      (run (renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup hpOdd d dOdd start len)) m a)
      (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups d def_ start len))) m b) := by
  let P_odd := renameProgram (OB5.sig 511) (OddFullPass.P1LifeLoan.groups d dOdd start len)
  let P_std := renameProgram (OB5.sig 511) (StairGroups.groups d def_ start len)
  let P_rec := renameProgram (OB5.sig 511) (Rolling1588.groups d start len)
  have hsub_odd : wires P_odd ⊆ wires P_rec := by
    have h1 : wires (OddFullPass.P1LifeLoan.groups d dOdd start len) ⊆ wires (StairGroups.groups d dOdd start len) :=
      StairLoanGroupSupport.sequence_sub _ _ _ (fun k => OddFullPass.P1LifeLoan.packet_wires_sub d dOdd k hdefOdd) _ _
    have h2 := StairLoanGroupSupport.groups_sub d dOdd (by omega) start len
    rw [show P_odd = renameProgram (OB5.sig 511) _ from rfl,
        show P_rec = renameProgram (OB5.sig 511) _ from rfl,
        renameProgram_support, renameProgram_support]
    exact Finset.image_subset_image (h1.trans h2)
  have hsub_std : wires P_std ⊆ wires P_rec := by
    rw [show P_std = renameProgram (OB5.sig 511) _ from rfl,
        show P_rec = renameProgram (OB5.sig 511) _ from rfl,
        renameProgram_support, renameProgram_support]
    exact Finset.image_subset_image (StairLoanGroupSupport.groups_sub d def_ (by omega) start len)
  have hrec_off : ∀ q ∈ wires P_rec, Off q := by
    cases d
    · exact StairField2V3ExitRec.groupsF_off start len hlo hhi
    · exact groups_off start len hlo hhi
  obtain ⟨origin, X, Y, s_rec, ctx, en, tr, cut_rec, agree_rec⟩ := hframe
  -- Agreement between `pullIn b` and `s_rec` on `Off` outside `futurePayload B`
  have hpb_rec : ∀ q, Off q → (B ≠ 0 → q ∉ futurePayload B) → (pullIn b).basis q = s_rec.basis q := by
    intro q hq hnp
    have hbr : (pullIn b).basis q = (pullIn record).basis q := by
      by_cases hB0 : B = 0
      · simp only [hB0, if_true] at hagree; rw [hagree]
      · simp only [hB0, if_false] at hagree
        change b.basis (fieldPlace q) = record.basis (fieldPlace q)
        apply hagree.2
        intro hmem
        simp only [Δv, List.mem_toFinset, List.mem_map] at hmem
        obtain ⟨r, hr, heq⟩ := hmem
        have qr : r = q := by
          have := congrArg fieldPlaceInv heq
          rwa [inv_fieldPlace, inv_fieldPlace] at this
        exact hnp hB0 (qr ▸ hr)
    exact hbr.trans (agree_rec q hq)
  -- Extract `(centerWord X, centerWord Y)` on `b`
  have hb_vals : regValue fieldR b.basis = centerWord X ∧ regValue fieldY b.basis = centerWord Y := by
    have hrec_vals := cutFrame_std_values _ origin X Y _ cut_rec
    rw [pullState_sig511_regValue_R, pullState_sig511_regValue_Y] at hrec_vals
    have hEq_ry : ∀ q ∈ ryWires, (pullIn b).basis q = s_rec.basis q := by
      intro q hq
      apply hpb_rec q (ryWires_off q hq)
      intro hB0 hfp
      rcases hB_mem with rfl | hBm
      · exact hB0 rfl
      · exact futurePayload_not_ryWires B hBm q hfp hq
    constructor
    · rw [← pullIn_regValue_R]
      exact (regValue_congr _ _ _ (fun q hq => hEq_ry q ((mem_ryWires_iff q).mpr (Or.inl hq)))).trans hrec_vals.1
    · rw [← pullIn_regValue_Y]
      exact (regValue_congr _ _ _ (fun q hq => hEq_ry q ((mem_ryWires_iff q).mpr (Or.inr hq)))).trans hrec_vals.2
  have ha_vals : regValue fieldR a.basis = P1Life.oddWord X ∧ regValue fieldY a.basis = P1Life.oddWord Y :=
    ⟨hrel.2.1 X hb_vals.1, hrel.2.2 Y hb_vals.2⟩
  -- Splice `pullIn a` onto `s_rec`
  let s_odd : State := spliceRY (pullIn a) s_rec
  have hcut_odd : RouteA.Rolling1588.CutFrame P1Life.oddWord P1Life.oddWord
      (if d then start else start + len) origin X Y (pullState (OB5.sig 511) s_odd) :=
    cutFrame_spliceRY P1Life.oddWord P1Life.oddWord _ origin X Y (pullIn a) s_rec cut_rec
      (by rw [pullIn_regValue_R]; exact ha_vals.1) (by rw [pullIn_regValue_Y]; exact ha_vals.2)
  -- Run `groups_oddLoan_cut_frame` on `s_odd` and `StairLoanReplay.groups_cut_frame` on `s_rec`
  have hrun_odd := OddFullPassBridge.groups_oddLoan_cut_frame dOdd d hdefOdd start len hlo hhi
    origin ctx en X Y (pullState (OB5.sig 511) s_odd) m hcut_odd
  have hrun_std := StairLoanReplay.groups_cut_frame StairOpenWiring.half760 d def_ start len (by omega)
    hlo hhi origin ctx en X Y (pullState (OB5.sig 511) s_rec) m cut_rec
  have hconj (P : Program) (u : State) :
      pullState (OB5.sig 511) (run (renameProgram (OB5.sig 511) P) m u) =
        run P m (pullState (OB5.sig 511) u) := by
    rw [run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide))]
  -- Transfer `run P_odd m (pullIn a)` to `run P_odd m s_odd` via `run_local_increment`
  have hpa_sodd : ∀ q ∈ wires P_odd, (pullIn a).basis q = s_odd.basis q := by
    intro q hq
    by_cases hry : q ∈ ryWires
    · simp only [s_odd, spliceRY, hry, if_true]
    · simp only [s_odd, spliceRY, hry, if_false]
      have h1 := (pullIn_agreeRY hrel.1).2 q hry
      have h2 := hpb_rec q (hrec_off q (hsub_odd hq)) (fun hB0 hfp => havoid_payload hB0 q hfp (hsub_odd hq))
      exact h1.trans h2
  have hpb_srec : ∀ q ∈ wires P_std, (pullIn b).basis q = s_rec.basis q := fun q hq =>
    hpb_rec q (hrec_off q (hsub_std hq)) (fun hB0 hfp => havoid_payload hB0 q hfp (hsub_std hq))
  have hinc_odd := Arithmetic.run_local_increment P_odd (pullIn a) s_odd m hpa_sodd
  have hinc_std := Arithmetic.run_local_increment P_std (pullIn b) s_rec m hpb_srec
  -- Outputs of `P_odd` on `s_odd` and `P_std` on `s_rec` satisfy `AgreeRY` and have oddWord / centerWord of `V`
  have hout_s_ag : AgreeRY (run P_odd m s_odd) (run P_std m s_rec) := by
    have hph : (pullState (OB5.sig 511) (run P_odd m s_odd)).phase =
        (pullState (OB5.sig 511) (run P_std m s_rec)).phase := by
      rw [hconj, hconj, hrun_odd.1, hrun_std.1]; rfl
    have h1 := cutFrame_agreeRY P1Life.oddWord P1Life.oddWord _ origin _ _ _ _ _ _ hph
      (by rw [hconj]; exact hrun_odd.2) (by rw [hconj]; exact hrun_std.2)
    have h2 := pullState_sig511_agreeRY h1
    rwa [StairReplay.pullState_involutive (OB5.sig 511) (OB5.sig_invol 511 (by decide)),
         StairReplay.pullState_involutive (OB5.sig 511) (OB5.sig_invol 511 (by decide))] at h2
  -- Hence `run P_odd m (pullIn a)` and `run P_std m (pullIn b)` satisfy `AgreeRY`!
  have hout_ag : AgreeRY (run P_odd m (pullIn a)) (run P_std m (pullIn b)) := by
    have hph : (run P_odd m (pullIn a)).phase = (run P_std m (pullIn b)).phase := by
      have hp1 : (run P_odd m s_odd).phase = s_odd.phase := by
        have := hrun_odd.1; rw [← hconj] at this; exact this
      have hp2 : (run P_std m s_rec).phase = s_rec.phase := by
        have := hrun_std.1; rw [← hconj] at this; exact this
      exact phase_eq_of_xor2 hinc_odd.1 hinc_std.1 hp1 hp2 hrel.1.1
    refine ⟨hph, fun q hq => ?_⟩
    by_cases h1 : q ∈ wires P_odd
    · by_cases h2 : q ∈ wires P_std
      · rw [hinc_odd.2 q h1, hinc_std.2 q h2]; exact hout_s_ag.2 q hq
      · rw [hinc_odd.2 q h1, run_preserves_outside P_std m (pullIn b) q h2]
        have h3 := hout_s_ag.2 q hq
        rw [run_preserves_outside P_std m s_rec q h2] at h3
        exact h3.trans (hpb_rec q (hrec_off q (hsub_odd h1))
          (fun hB0 hfp => havoid_payload hB0 q hfp (hsub_odd h1))).symm
    · rw [run_preserves_outside P_odd m (pullIn a) q h1]
      by_cases h2 : q ∈ wires P_std
      · rw [hinc_std.2 q h2]
        have h3 := hout_s_ag.2 q hq
        rw [run_preserves_outside P_odd m s_odd q h1] at h3
        have h4 : (pullIn a).basis q = s_odd.basis q := by
          simp only [s_odd, spliceRY, hq, if_false]
          exact ((pullIn_agreeRY hrel.1).2 q hq).trans
            (hpb_rec q (hrec_off q (hsub_std h2)) (fun hB0 hfp => havoid_payload hB0 q hfp (hsub_std h2)))
        exact h4.trans h3
      · rw [run_preserves_outside P_std m (pullIn b) q h2]
        exact (pullIn_agreeRY hrel.1).2 q hq
  -- Drop `rebindMany` on `pullIn a`!
  have hclean_a_in : ∀ q ∈ StairSchedule.exclusiveRoles.drop dOdd ++ hpOdd.group d dOdd start len,
      (pullIn a).basis q = false := by
    intro q hq
    have hnot : q ∉ ryWires := by
      rcases List.mem_append.mp hq with hr | hh
      · exact exclusiveRoles_not_ryWires q (List.mem_of_mem_drop hr)
      · exact hhosts_notRY q hh
    have h1 := (pullIn_agreeRY hrel.1).2 q hnot
    have h2 : (pullIn b).basis q = false := hcleanIn (lowMap q) (List.mem_map.mpr ⟨q, hq, rfl⟩)
    exact h1.trans h2
  have hclean_a_out : ∀ q ∈ StairSchedule.exclusiveRoles.drop dOdd ++ hpOdd.group d dOdd start len,
      (run P_odd m (pullIn a)).basis q = false := by
    intro q hq
    rcases List.mem_append.mp hq with hr | hh
    · have hnot : q ∉ ryWires := exclusiveRoles_not_ryWires q (List.mem_of_mem_drop hr)
      have h1 := hout_ag.2 q hnot
      have h2 := hcleanOut (lowMap q) (List.mem_map.mpr ⟨q, hr, rfl⟩)
      have h3 : (pullIn (run (liftF P_std) m b)).basis q = false := h2
      rw [pullIn_liftF] at h3
      exact h1.trans h3
    · rw [run_preserves_outside P_odd m (pullIn a) q (hfresh q hh)]
      exact hclean_a_in q (List.mem_append_right _ hh)
  have hrebind : run (OddFullPass.P1LifeLoan.hostedGroup hpOdd d dOdd start len) m (pullIn a) =
      run P_odd m (pullIn a) :=
    StairLoan.rebindMany_run _ _ P_odd (pullIn a) m hclean_a_in hclean_a_out
  -- Values of `V = Replay5.groupsPayload d origin start len (X, Y)` on outputs
  let V := Replay5.groupsPayload d origin start len (X, Y)
  have hv_odd : regValue fieldR (run P_odd m (pullIn a)).basis = P1Life.oddWord V.1 ∧
      regValue fieldY (run P_odd m (pullIn a)).basis = P1Life.oddWord V.2 := by
    have hvs := cutFrame_values P1Life.oddWord P1Life.oddWord _ origin V.1 V.2 (pullState (OB5.sig 511) (run P_odd m s_odd)) (by rw [hconj]; exact hrun_odd.2)
    rw [pullState_sig511_regValue_R, pullState_sig511_regValue_Y] at hvs
    have hEq (q : Wire) (hq : q ∈ ryWires) : (run P_odd m (pullIn a)).basis q = (run P_odd m s_odd).basis q := by
      by_cases hw : q ∈ wires P_odd
      · exact hinc_odd.2 q hw
      · rw [run_preserves_outside P_odd m (pullIn a) q hw, run_preserves_outside P_odd m s_odd q hw]
        simp only [s_odd, spliceRY, hq, if_true]
    exact ⟨(regValue_congr _ _ _ (fun q hq => hEq q ((mem_ryWires_iff q).mpr (Or.inl hq)))).trans hvs.1,
           (regValue_congr _ _ _ (fun q hq => hEq q ((mem_ryWires_iff q).mpr (Or.inr hq)))).trans hvs.2⟩
  have hv_std : regValue fieldR (run P_std m (pullIn b)).basis = centerWord V.1 ∧
      regValue fieldY (run P_std m (pullIn b)).basis = centerWord V.2 := by
    have hvs := cutFrame_std_values _ origin V.1 V.2 (pullState (OB5.sig 511) (run P_std m s_rec)) (by rw [hconj]; exact hrun_std.2)
    rw [pullState_sig511_regValue_R, pullState_sig511_regValue_Y] at hvs
    have hEq (q : Wire) (hq : q ∈ ryWires) : (run P_std m (pullIn b)).basis q = (run P_std m s_rec).basis q := by
      by_cases hw : q ∈ wires P_std
      · exact hinc_std.2 q hw
      · rw [run_preserves_outside P_std m (pullIn b) q hw, run_preserves_outside P_std m s_rec q hw]
        apply hpb_rec q (ryWires_off q hq)
        intro hB0 hfp
        rcases hB_mem with rfl | hBm
        · exact hB0 rfl
        · exact futurePayload_not_ryWires B hBm q hfp hq
    exact ⟨(regValue_congr _ _ _ (fun q hq => hEq q ((mem_ryWires_iff q).mpr (Or.inl hq)))).trans hvs.1,
           (regValue_congr _ _ _ (fun q hq => hEq q ((mem_ryWires_iff q).mpr (Or.inr hq)))).trans hvs.2⟩
  have hout_rel : OddRel P1Life.oddWord P1Life.oddWord (run P_odd m (pullIn a)) (run P_std m (pullIn b)) :=
    oddRel_of_agreeRY_values V.1 V.2 hout_ag hv_std.1 hv_std.2 hv_odd.1 hv_odd.2
  rw [show renameProgram ExteriorPorts.fieldEquiv _ = liftF _ from (ExteriorPorts.placedShape _).symm, StairField2V3Seg.liftF_run, StairField2V3Seg.liftF_run, hrebind]
  exact pullOut_oddRel hout_rel

theorem rebindMany_append (roles hosts : List Wire) (A B : Program) :
    StairLoan.rebindMany roles hosts (A ++ B) =
      StairLoan.rebindMany roles hosts A ++ StairLoan.rebindMany roles hosts B := by
  induction roles generalizing hosts with
  | nil => rfl
  | cons r rs ih =>
    cases hosts with
    | nil => rfl
    | cons h hs =>
      simp only [StairLoan.rebindMany, ih hs, Six505.rename_append]

theorem ogroup_eq_rebindMany (d : Bool) : ∀ n j,
    WindowFieldCosts.ogroup d j n =
      StairLoan.rebindMany StairSchedule.exclusiveRoles (hosts 87)
        (renameProgram (OB5.sig 511) (PacketSequence.program d (WindowFieldCosts.oddPk d) j n))
  | 0, j => by
    have hnil (rs hs : List Wire) : StairLoan.rebindMany rs hs [] = [] := by
      induction rs generalizing hs with
      | nil => rfl
      | cons _ rs ih => cases hs <;> simp [StairLoan.rebindMany, ih, renameProgram]
    simp [WindowFieldCosts.ogroup, PacketSequence.program, renameProgram, hnil]
  | n + 1, j => by
    have ih := ogroup_eq_rebindMany d n (j + 1)
    cases d <;> simp only [WindowFieldCosts.ogroup, WindowFieldCosts.opk, PacketSequence.program,
      Bool.false_eq_true, if_true, if_false, Six505.rename_append, rebindMany_append] at ih ⊢ <;>
      rw [ih]

/-- `oddPk d` wires are contained in `Rolling1588.packet d` for `1 ≤ k ≤ 84`. -/
theorem oddPk_wires_sub (d : Bool) (k : Nat) (_h1 : 1 ≤ k) (_h2 : k ≤ 84) :
    wires (WindowFieldCosts.oddPk d k) ⊆ wires (Rolling1588.packet d k) :=
  WindowFieldCosts.oddPk_sub d k

theorem oddPk_seq_wires_sub (d : Bool) : ∀ n j, 1 ≤ j → j + n ≤ 85 →
    wires (PacketSequence.program d (WindowFieldCosts.oddPk d) j n) ⊆
      wires (Rolling1588.groups d j n)
  | 0, j, _, _ => by simp [PacketSequence.program, Rolling1588.groups, wires]
  | n + 1, j, h1, h2 => by
    have hp := oddPk_wires_sub d j h1 (by omega)
    have hr := oddPk_seq_wires_sub d n (j + 1) (by omega) (by omega)
    cases d <;> simp only [Rolling1588.groups, PacketSequence.program, Bool.false_eq_true,
      if_true, if_false, wires_append] <;> exact Finset.union_subset_union (by assumption) (by assumption)

/-- Lockstep across the 84-packet odd group (`WindowFieldCosts.ogroup d 1 84`) vs stock
`liftF (renameProgram (OB5.sig 511) (StairGroups.groups d 0 1 84))`. -/
theorem odd_ogroup84_step (d : Bool) (x : Nat) (a b record : State) (m : List Bool)
    (hrel : OddRel P1Life.oddWord P1Life.oddWord a b)
    (hframe : FrameAt x (if d then 1 else 85) record)
    (hagree : AgreeOutside (Δv 87) b record)
    (hcleanIn : ∀ q ∈ (StairSchedule.exclusiveRoles ++ hostPlan.group d 0 1 84).map lowMap,
      b.basis q = false)
    (hcleanOut : ∀ q ∈ StairSchedule.exclusiveRoles.map lowMap,
      (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups d 0 1 84))) m b).basis q = false) :
    OddRel P1Life.oddWord P1Life.oddWord
      (run (renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup d 1 84)) m a)
      (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups d 0 1 84))) m b) := by
  let P_odd := renameProgram (OB5.sig 511) (PacketSequence.program d (WindowFieldCosts.oddPk d) 1 84)
  let P_std := renameProgram (OB5.sig 511) (StairGroups.groups d 0 1 84)
  let P_rec := renameProgram (OB5.sig 511) (Rolling1588.groups d 1 84)
  have hsub_odd : wires P_odd ⊆ wires P_rec := by
    rw [show P_odd = renameProgram (OB5.sig 511) _ from rfl,
        show P_rec = renameProgram (OB5.sig 511) _ from rfl,
        renameProgram_support, renameProgram_support]
    exact Finset.image_subset_image (oddPk_seq_wires_sub d 84 1 (by decide) (by decide))
  have hsub_std : wires P_std ⊆ wires P_rec := by
    rw [show P_std = renameProgram (OB5.sig 511) _ from rfl,
        show P_rec = renameProgram (OB5.sig 511) _ from rfl,
        renameProgram_support, renameProgram_support]
    exact Finset.image_subset_image (StairLoanGroupSupport.groups_sub d 0 (by decide) 1 84)
  have hrec_off : ∀ q ∈ wires P_rec, Off q := by
    cases d
    · exact StairField2V3ExitRec.groupsF_off 1 84 (by decide) (by decide)
    · exact groups_off 1 84 (by decide) (by decide)
  have havoid : ∀ q ∈ futurePayload 87, q ∉ wires P_rec :=
    StairField2V3Groups.groups_avoid_payload d 87 (by decide) 84 1 (by decide)
  obtain ⟨origin, X, Y, s_rec, ctx, en, tr, cut_rec, agree_rec⟩ := hframe
  have hpb_rec : ∀ q, Off q → q ∉ futurePayload 87 → (pullIn b).basis q = s_rec.basis q := by
    intro q hq hnp
    have hbr : (pullIn b).basis q = (pullIn record).basis q := by
      change b.basis (fieldPlace q) = record.basis (fieldPlace q)
      apply hagree.2
      intro hmem
      simp only [Δv, List.mem_toFinset, List.mem_map] at hmem
      obtain ⟨r, hr, heq⟩ := hmem
      have qr : r = q := by
        have := congrArg fieldPlaceInv heq
        rwa [inv_fieldPlace, inv_fieldPlace] at this
      exact hnp (qr ▸ hr)
    exact hbr.trans (agree_rec q hq)
  have hb_vals : regValue fieldR b.basis = centerWord X ∧ regValue fieldY b.basis = centerWord Y := by
    have hrec_vals := cutFrame_std_values _ origin X Y _ cut_rec
    rw [pullState_sig511_regValue_R, pullState_sig511_regValue_Y] at hrec_vals
    have hEq_ry : ∀ q ∈ ryWires, (pullIn b).basis q = s_rec.basis q := fun q hq =>
      hpb_rec q (ryWires_off q hq) (futurePayload_not_ryWires 87 (by decide) q · hq)
    constructor
    · rw [← pullIn_regValue_R]
      exact (regValue_congr _ _ _ (fun q hq => hEq_ry q ((mem_ryWires_iff q).mpr (Or.inl hq)))).trans hrec_vals.1
    · rw [← pullIn_regValue_Y]
      exact (regValue_congr _ _ _ (fun q hq => hEq_ry q ((mem_ryWires_iff q).mpr (Or.inr hq)))).trans hrec_vals.2
  have ha_vals : regValue fieldR a.basis = P1Life.oddWord X ∧ regValue fieldY a.basis = P1Life.oddWord Y :=
    ⟨hrel.2.1 X hb_vals.1, hrel.2.2 Y hb_vals.2⟩
  let s_odd : State := spliceRY (pullIn a) s_rec
  have hcut_odd : RouteA.Rolling1588.CutFrame P1Life.oddWord P1Life.oddWord
      (if d then 1 else 85) origin X Y (pullState (OB5.sig 511) s_odd) :=
    cutFrame_spliceRY P1Life.oddWord P1Life.oddWord _ origin X Y (pullIn a) s_rec cut_rec
      (by rw [pullIn_regValue_R]; exact ha_vals.1) (by rw [pullIn_regValue_Y]; exact ha_vals.2)
  have hrun_odd := WindowFieldView.ofield_cut_frame_odd d origin ctx en X Y
    (pullState (OB5.sig 511) s_odd) m hcut_odd
  have hrun_std := StairLoanReplay.groups_cut_frame StairOpenWiring.half760 d 0 1 84 (by decide)
    (by decide) (by decide) origin ctx en X Y (pullState (OB5.sig 511) s_rec) m cut_rec
  have hconj (P : Program) (u : State) :
      pullState (OB5.sig 511) (run (renameProgram (OB5.sig 511) P) m u) =
        run P m (pullState (OB5.sig 511) u) := by
    rw [run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide))]
  have hpa_sodd : ∀ q ∈ wires P_odd, (pullIn a).basis q = s_odd.basis q := by
    intro q hq
    by_cases hry : q ∈ ryWires
    · simp only [s_odd, spliceRY, hry, if_true]
    · simp only [s_odd, spliceRY, hry, if_false]
      exact ((pullIn_agreeRY hrel.1).2 q hry).trans
        (hpb_rec q (hrec_off q (hsub_odd hq)) (fun hfp => havoid q hfp (hsub_odd hq)))
  have hpb_srec : ∀ q ∈ wires P_std, (pullIn b).basis q = s_rec.basis q := fun q hq =>
    hpb_rec q (hrec_off q (hsub_std hq)) (fun hfp => havoid q hfp (hsub_std hq))
  have hinc_odd := Arithmetic.run_local_increment P_odd (pullIn a) s_odd m hpa_sodd
  have hinc_std := Arithmetic.run_local_increment P_std (pullIn b) s_rec m hpb_srec
  have hout_s_ag : AgreeRY (run P_odd m s_odd) (run P_std m s_rec) := by
    have hph : (pullState (OB5.sig 511) (run P_odd m s_odd)).phase =
        (pullState (OB5.sig 511) (run P_std m s_rec)).phase := by
      rw [hconj, hconj, hrun_odd.1, hrun_std.1]; rfl
    have h1 := cutFrame_agreeRY P1Life.oddWord P1Life.oddWord _ origin _ _ _ _ _ _ hph
      (by rw [hconj]; exact hrun_odd.2) (by rw [hconj]; exact hrun_std.2)
    have h2 := pullState_sig511_agreeRY h1
    rwa [StairReplay.pullState_involutive (OB5.sig 511) (OB5.sig_invol 511 (by decide)),
         StairReplay.pullState_involutive (OB5.sig 511) (OB5.sig_invol 511 (by decide))] at h2
  have hout_ag : AgreeRY (run P_odd m (pullIn a)) (run P_std m (pullIn b)) := by
    have hph : (run P_odd m (pullIn a)).phase = (run P_std m (pullIn b)).phase := by
      have hp1 : (run P_odd m s_odd).phase = s_odd.phase := by
        have := hrun_odd.1; rw [← hconj] at this; exact this
      have hp2 : (run P_std m s_rec).phase = s_rec.phase := by
        have := hrun_std.1; rw [← hconj] at this; exact this
      exact phase_eq_of_xor2 hinc_odd.1 hinc_std.1 hp1 hp2 hrel.1.1
    refine ⟨hph, fun q hq => ?_⟩
    by_cases h1 : q ∈ wires P_odd
    · by_cases h2 : q ∈ wires P_std
      · rw [hinc_odd.2 q h1, hinc_std.2 q h2]; exact hout_s_ag.2 q hq
      · rw [hinc_odd.2 q h1, run_preserves_outside P_std m (pullIn b) q h2]
        have h3 := hout_s_ag.2 q hq
        rw [run_preserves_outside P_std m s_rec q h2] at h3
        exact h3.trans (hpb_rec q (hrec_off q (hsub_odd h1)) (fun hfp => havoid q hfp (hsub_odd h1))).symm
    · rw [run_preserves_outside P_odd m (pullIn a) q h1]
      by_cases h2 : q ∈ wires P_std
      · rw [hinc_std.2 q h2]
        have h3 := hout_s_ag.2 q hq
        rw [run_preserves_outside P_odd m s_odd q h1] at h3
        have h4 : (pullIn a).basis q = s_odd.basis q := by
          simp only [s_odd, spliceRY, hq, if_false]
          exact ((pullIn_agreeRY hrel.1).2 q hq).trans
            (hpb_rec q (hrec_off q (hsub_std h2)) (fun hfp => havoid q hfp (hsub_std h2)))
        exact h4.trans h3
      · rw [run_preserves_outside P_std m (pullIn b) q h2]
        exact (pullIn_agreeRY hrel.1).2 q hq
  have hhost_eq : hostPlan.group d 0 1 84 = hosts 87 := hp_group d 0 1 84 (by decide)
  have hfresh : ∀ q ∈ hosts 87, q ∉ wires P_odd := by
    intro q hq hw
    have hfr := StairField13V3Fresh.hostPlan_group_fresh d 0 1 84 (by simp) q (hhost_eq.symm ▸ hq)
    have hst : StairSchedule.placedGroups StairConcrete.bestLoans d 0 1 84 = P_rec := by
      simp only [StairSchedule.placedGroups, StairConcrete.bestLoans, StairGroups.groups_zero, P_rec]
    rw [hst] at hfr
    exact hfr (hsub_odd hw)
  have hclean_a_in : ∀ q ∈ StairSchedule.exclusiveRoles ++ hosts 87, (pullIn a).basis q = false := by
    intro q hq
    have hnot : q ∉ ryWires := by
      rcases List.mem_append.mp hq with hr | hh
      · exact exclusiveRoles_not_ryWires q hr
      · exact hosts_not_ryWires 87 (by decide) q hh
    have h1 := (pullIn_agreeRY hrel.1).2 q hnot
    have h2 : (pullIn b).basis q = false :=
      hcleanIn (lowMap q) (List.mem_map.mpr ⟨q, by rw [hhost_eq]; exact hq, rfl⟩)
    exact h1.trans h2
  have hclean_a_out : ∀ q ∈ StairSchedule.exclusiveRoles ++ hosts 87,
      (run P_odd m (pullIn a)).basis q = false := by
    intro q hq
    rcases List.mem_append.mp hq with hr | hh
    · have hnot : q ∉ ryWires := exclusiveRoles_not_ryWires q hr
      have h1 := hout_ag.2 q hnot
      have h2 := hcleanOut (lowMap q) (List.mem_map.mpr ⟨q, hr, rfl⟩)
      have h3 : (pullIn (run (liftF P_std) m b)).basis q = false := h2
      rw [pullIn_liftF] at h3
      exact h1.trans h3
    · rw [run_preserves_outside P_odd m (pullIn a) q (hfresh q hh)]
      exact hclean_a_in q (List.mem_append_right _ hh)
  have hrebind : run (WindowFieldCosts.ogroup d 1 84) m (pullIn a) = run P_odd m (pullIn a) := by
    rw [ogroup_eq_rebindMany]
    exact StairLoan.rebindMany_run _ _ P_odd (pullIn a) m hclean_a_in hclean_a_out
  let V := Replay5.groupsPayload d origin 1 84 (X, Y)
  have hv_odd : regValue fieldR (run P_odd m (pullIn a)).basis = P1Life.oddWord V.1 ∧
      regValue fieldY (run P_odd m (pullIn a)).basis = P1Life.oddWord V.2 := by
    have hvs := cutFrame_values P1Life.oddWord P1Life.oddWord _ origin V.1 V.2 (pullState (OB5.sig 511) (run P_odd m s_odd)) (by rw [hconj]; exact hrun_odd.2)
    rw [pullState_sig511_regValue_R, pullState_sig511_regValue_Y] at hvs
    have hEq (q : Wire) (hq : q ∈ ryWires) : (run P_odd m (pullIn a)).basis q = (run P_odd m s_odd).basis q := by
      by_cases hw : q ∈ wires P_odd
      · exact hinc_odd.2 q hw
      · rw [run_preserves_outside P_odd m (pullIn a) q hw, run_preserves_outside P_odd m s_odd q hw]
        simp only [s_odd, spliceRY, hq, if_true]
    exact ⟨(regValue_congr _ _ _ (fun q hq => hEq q ((mem_ryWires_iff q).mpr (Or.inl hq)))).trans hvs.1,
           (regValue_congr _ _ _ (fun q hq => hEq q ((mem_ryWires_iff q).mpr (Or.inr hq)))).trans hvs.2⟩
  have hv_std : regValue fieldR (run P_std m (pullIn b)).basis = centerWord V.1 ∧
      regValue fieldY (run P_std m (pullIn b)).basis = centerWord V.2 := by
    have hvs := cutFrame_std_values _ origin V.1 V.2 (pullState (OB5.sig 511) (run P_std m s_rec)) (by rw [hconj]; exact hrun_std.2)
    rw [pullState_sig511_regValue_R, pullState_sig511_regValue_Y] at hvs
    have hEq (q : Wire) (hq : q ∈ ryWires) : (run P_std m (pullIn b)).basis q = (run P_std m s_rec).basis q := by
      by_cases hw : q ∈ wires P_std
      · exact hinc_std.2 q hw
      · rw [run_preserves_outside P_std m (pullIn b) q hw, run_preserves_outside P_std m s_rec q hw]
        exact hpb_rec q (ryWires_off q hq) (futurePayload_not_ryWires 87 (by decide) q · hq)
    exact ⟨(regValue_congr _ _ _ (fun q hq => hEq q ((mem_ryWires_iff q).mpr (Or.inl hq)))).trans hvs.1,
           (regValue_congr _ _ _ (fun q hq => hEq q ((mem_ryWires_iff q).mpr (Or.inr hq)))).trans hvs.2⟩
  have hout_rel := oddRel_of_agreeRY_values V.1 V.2 hout_ag hv_std.1 hv_std.2 hv_odd.1 hv_odd.2
  rw [show renameProgram ExteriorPorts.fieldEquiv _ = liftF _ from (ExteriorPorts.placedShape _).symm, StairField2V3Seg.liftF_run, StairField2V3Seg.liftF_run, hrebind]
  exact pullOut_oddRel hout_rel

/-- Extract `OCut c origin (pullIn a)` from `OddRel` + `FrameAt x c record` + `AgreeOutside (Δv 87)` + `Loan`. -/
theorem odd_cut_ocut (c : Nat) (hc1 : 1 ≤ c) (hc2 : c ≤ 85) (x : Nat)
    (a b record : State)
    (hrel : OddRel P1Life.oddWord P1Life.oddWord a b)
    (hframe : FrameAt x c record) (hagree : AgreeOutside (Δv 87) b record)
    (hloan : ∀ q ∈ StairSchedule.exclusiveRoles ++ hosts 87, b.basis (fieldPlace q) = false) :
    ∃ (origin : BasisState), FrontierReplay1591.Context origin ∧ origin (base 2400) = true ∧
      TraceOK x origin ∧ WindowFieldView.OCut c origin (pullIn a) := by
  obtain ⟨origin, X, Y, s_rec, ctx, en, tr, cut_rec, agree_rec⟩ := hframe
  have hpb_rec : ∀ q, Off q → q ∉ futurePayload 87 → (pullIn b).basis q = s_rec.basis q := by
    intro q hq hnp
    have hbr : (pullIn b).basis q = (pullIn record).basis q := by
      change b.basis (fieldPlace q) = record.basis (fieldPlace q)
      apply hagree.2
      intro hmem
      simp only [Δv, List.mem_toFinset, List.mem_map] at hmem
      obtain ⟨r, hr, heq⟩ := hmem
      have qr : r = q := by
        have := congrArg fieldPlaceInv heq
        rwa [inv_fieldPlace, inv_fieldPlace] at this
      exact hnp (qr ▸ hr)
    exact hbr.trans (agree_rec q hq)
  have hb_vals : regValue fieldR b.basis = centerWord X ∧ regValue fieldY b.basis = centerWord Y := by
    have hrec_vals := cutFrame_std_values _ origin X Y _ cut_rec
    rw [pullState_sig511_regValue_R, pullState_sig511_regValue_Y] at hrec_vals
    have hEq_ry : ∀ q ∈ ryWires, (pullIn b).basis q = s_rec.basis q := fun q hq =>
      hpb_rec q (ryWires_off q hq) (futurePayload_not_ryWires 87 (by decide) q · hq)
    constructor
    · rw [← pullIn_regValue_R]
      exact (regValue_congr _ _ _ (fun q hq => hEq_ry q ((mem_ryWires_iff q).mpr (Or.inl hq)))).trans hrec_vals.1
    · rw [← pullIn_regValue_Y]
      exact (regValue_congr _ _ _ (fun q hq => hEq_ry q ((mem_ryWires_iff q).mpr (Or.inr hq)))).trans hrec_vals.2
  let s_odd : State := spliceRY (pullIn a) s_rec
  have hcut_odd := cutFrame_spliceRY P1Life.oddWord P1Life.oddWord c origin X Y (pullIn a) s_rec cut_rec
    (by rw [pullIn_regValue_R]; exact hrel.2.1 X hb_vals.1)
    (by rw [pullIn_regValue_Y]; exact hrel.2.2 Y hb_vals.2)
  have hloan_a : ∀ q ∈ StairSchedule.exclusiveRoles ++ hosts 87, (pullIn a).basis q = false := by
    intro q hq
    have hnot : q ∉ ryWires := by
      rcases List.mem_append.mp hq with hr | hh
      · exact exclusiveRoles_not_ryWires q hr
      · exact hosts_not_ryWires 87 (by decide) q hh
    exact ((pullIn_agreeRY hrel.1).2 q hnot).trans (hloan q hq)
  refine ⟨origin, ctx, en, tr, from_record_odd c hc1 hc2 origin X Y (pullIn a) s_odd hcut_odd
    (hloan_a (base 720) (by decide +kernel)) (WindowFieldView.host_fixed (pullIn a) hloan_a) ?_⟩
  intro q hq hnp
  by_cases hry : q ∈ ryWires
  · simp only [s_odd, spliceRY, hry, if_true]
  · simp only [s_odd, spliceRY, hry, if_false]
    exact ((pullIn_agreeRY hrel.1).2 q hry).trans (hpb_rec q hq hnp)

/-! ### Boundary helpers: `Q6EndpointCell.Clean`, `convWork`, `copyN`, `firstPacketOdd`, `divEndTail`, `mulHeadCore` -/

theorem q6Clean_of_encoded5 {isA : Bool} (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (X Y : Fp) (s : State)
    (hin : Rolling1588.EncodedFieldFrame5 base (base 2409) isA origin X Y s) :
    Q6EndpointCell.Clean base s.basis := by
  obtain ⟨raw, _, hpair, henc⟩ := hin
  have hclean := Q6EndpointCell.clean_of_env base origin ctx.env ctx.parity
  have hnot_ry : (Q6EndpointCell.workIds.map base).all notRY = true := by decide +kernel
  have hnot_hist : (Q6EndpointCell.workIds.map base).all
      (fun q => !(decide (16 ≤ q ∧ q < 528)) && !(decide (1044 ≤ q ∧ q < 1556))) = true := by
    decide +kernel
  intro q hq
  have hnr : q ∉ ryWires := (notRY_iff q).mp (List.all_eq_true.mp hnot_ry q hq)
  have hnh : q ∉ wireBlock base 0 512 ++ wireBlock base 1028 512 := by
    have hb := List.all_eq_true.mp hnot_hist q hq
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hb
    intro hm
    rcases List.mem_append.mp hm with h1 | h2
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h1
      simp only [List.mem_range'_1] at hi
      exact hb.1 ⟨by change 16 ≤ i + 16; omega, by change i + 16 < 528; omega⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h2
      simp only [List.mem_range'_1] at hi
      exact hb.2 ⟨by change 1044 ≤ i + 16; omega, by change i + 16 < 1556; omega⟩
  have hne : q ∉ wires (Rolling1588.allEncode base isA 102) := fun hw =>
    hnh (List.mem_toFinset.mp (Rolling1588.allEncode_history_support base isA 102 (by decide) hw))
  rw [henc, run_preserves_outside _ [] raw q hne]
  exact (hpair.2.2 q (fun h => hnr ((mem_ryWires_iff q).mpr (Or.inl h)))
    (fun h => hnr ((mem_ryWires_iff q).mpr (Or.inr h)))).trans (hclean q hq)

theorem q6Clean_of_agreeRY {a b : State} (h : AgreeRY a b)
    (hb : Q6EndpointCell.Clean base b.basis) : Q6EndpointCell.Clean base a.basis := by
  have hnot_ry : (Q6EndpointCell.workIds.map base).all notRY = true := by decide +kernel
  intro q hq
  exact (h.2 q ((notRY_iff q).mp (List.all_eq_true.mp hnot_ry q hq))).trans (hb q hq)

theorem convWork_not_fieldR :
    ∀ q ∈ OddFullPass.HalfConvertOdd.convWork StairBoundaryLoan.converterLayout760, q ∉ fieldR := by
  have h : (OddFullPass.HalfConvertOdd.convWork StairBoundaryLoan.converterLayout760).all notFieldR = true := by
    decide +kernel
  intro q hq; exact (notFieldR_iff q).mp (List.all_eq_true.mp h q hq)

theorem yHosts44_sub_fieldY :
    ∀ q ∈ OddFullPass.HalfConvertOdd.yHosts44, q ∈ fieldY := by
  have h : OddFullPass.HalfConvertOdd.yHosts44.all (fun q => decide (q ∈ fieldY)) = true := by
    decide +kernel
  intro q hq; exact of_decide_eq_true (List.all_eq_true.mp h q hq)

theorem bcWork_extra_pulled :
    ([StairBoundaryLoan.converterLayout760.flag,
      StairBoundaryLoan.converterLayout760.cin,
      StairBoundaryLoan.converterLayout760.one] ++
      StairBoundaryLoan.converterLayout760.carry.drop 254).all
      (fun q => decide (StairBoundaryLoan.PulledClass (OB5.sig 511 q))) = true := by
  decide +kernel

theorem bcWork_clean_of_encodedField {isA : Bool} (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (X : Fp) (s : State)
    (hin : Rolling1588Frame.EncodedFieldFrame isA origin X 0 s) :
    ∀ q ∈ BalancedConvert.work StairBoundaryLoan.converterLayout760, s.basis q = false := by
  have hcar := StairBoundaryLoan.canon_ladder_clean origin ctx X s hin
  intro q hq
  simp only [BalancedConvert.work, BalancedConvert.scratch, List.mem_cons, List.mem_append] at hq
  have hpull (hm : q ∈ [StairBoundaryLoan.converterLayout760.flag,
      StairBoundaryLoan.converterLayout760.cin,
      StairBoundaryLoan.converterLayout760.one] ++
      StairBoundaryLoan.converterLayout760.carry.drop 254) : s.basis q = false := by
    have hpc := of_decide_eq_true (List.all_eq_true.mp bcWork_extra_pulled q hm)
    have h := StairBoundaryLoan.field_pulled_zero origin ctx X (pullState (OB5.sig 511) s) hin _ hpc
    change s.basis (OB5.sig 511 (OB5.sig 511 q)) = false at h; rwa [StairBoundaryLoan.sig511_invol] at h
  rcases hq with rfl | (rfl | rfl | _) | hc
  · exact hpull (by simp)
  · exact hpull (by simp)
  · exact hpull (by simp)
  · simp at *
  · rw [← List.take_append_drop 254 StairBoundaryLoan.converterLayout760.carry, List.mem_append] at hc
    rcases hc with h1 | h2
    · exact hcar q h1
    · exact hpull (List.mem_append_right _ h2)

theorem convWork_clean_of_encodedField {isA : Bool} (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin) (X : Fp) (s : State)
    (hin : Rolling1588Frame.EncodedFieldFrame isA origin X 0 s) :
    ∀ q ∈ OddFullPass.HalfConvertOdd.convWork StairBoundaryLoan.converterLayout760, s.basis q = false := by
  intro q hq
  apply bcWork_clean_of_encodedField origin ctx X s hin q
  simp only [OddFullPass.HalfConvertOdd.convWork, BalancedConvert.work, BalancedConvert.scratch,
    List.mem_cons, List.mem_append] at hq ⊢
  rcases hq with rfl | rfl | hc
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (Or.inl rfl))
  · exact Or.inr (Or.inr (List.mem_of_mem_take hc))

theorem allEncode_510_free (isA : Bool) :
    base 510 ∉ wires (Rolling1588.allEncode base isA 102) := by
  have hgen : ∀ n, 5 * n ≤ 510 → base 510 ∉ wires (Rolling1588.allEncode base isA n) := by
    intro n
    induction n with
    | zero => intro _; simp [Rolling1588.allEncode, wires]
    | succ n ih =>
      intro hn hw
      rw [Rolling1588.allEncode, wires_append, Finset.mem_union] at hw
      rcases hw with h1 | h2
      · exact ih (by omega) h1
      · rw [Rolling1588.encodeGroup_support_eq, NewHistory5.encode_support_eq] at h2
        obtain ⟨j, hj⟩ := History5.history_gate_mem base (5 * n) _ (Or.inl rfl) (base 510) h2
        have eq : 510 = History5.historyId (5 * n) j := by
          have := congrArg (· - 16) hj
          simpa [base] using this
        unfold History5.historyId at eq
        have jlt := j.isLt
        split_ifs at eq <;> omega
  exact hgen 102 (by decide)

theorem bcWork_clean_of_encodedCanonical {isA : Bool} (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin)
    (ha : regValue (skywalkSharedField base).a origin = 0) (X : Fp) (s : State)
    (hin : Rolling1588Frame.EncodedCanonicalFrame isA origin X 0 s) :
    ∀ q ∈ BalancedConvert.work StairBoundaryLoan.converterLayout760, s.basis q = false := by
  have hcar := StairBoundaryLoan.center_ladder_clean origin ctx ha X s hin
  intro q hq
  simp only [BalancedConvert.work, BalancedConvert.scratch, List.mem_cons, List.mem_append] at hq
  have hpull (hm : q ∈ [StairBoundaryLoan.converterLayout760.flag,
      StairBoundaryLoan.converterLayout760.cin,
      StairBoundaryLoan.converterLayout760.one] ++
      StairBoundaryLoan.converterLayout760.carry.drop 254) : s.basis q = false := by
    have hpc := of_decide_eq_true (List.all_eq_true.mp bcWork_extra_pulled q hm)
    have h := StairBoundaryLoan.canonical_pulled_zero origin ctx ha X (pullState (OB5.sig 511) s) hin _ hpc
    change s.basis (OB5.sig 511 (OB5.sig 511 q)) = false at h; rwa [StairBoundaryLoan.sig511_invol] at h
  rcases hq with rfl | (rfl | rfl | _) | hc
  · exact hpull (by simp)
  · exact hpull (by simp)
  · exact hpull (by simp)
  · simp at *
  · rw [← List.take_append_drop 254 StairBoundaryLoan.converterLayout760.carry, List.mem_append] at hc
    rcases hc with h1 | h2
    · exact hcar q h1
    · exact hpull (List.mem_append_right _ h2)

theorem convWork_clean_of_encodedCanonical {isA : Bool} (origin : BasisState)
    (ctx : FrontierReplay1591.Context origin)
    (ha : regValue (skywalkSharedField base).a origin = 0) (X : Fp) (s : State)
    (hin : Rolling1588Frame.EncodedCanonicalFrame isA origin X 0 s) :
    ∀ q ∈ OddFullPass.HalfConvertOdd.convWork StairBoundaryLoan.converterLayout760, s.basis q = false := by
  intro q hq
  apply bcWork_clean_of_encodedCanonical origin ctx ha X s hin q
  simp only [OddFullPass.HalfConvertOdd.convWork, BalancedConvert.work, BalancedConvert.scratch,
    List.mem_cons, List.mem_append] at hq ⊢
  rcases hq with rfl | rfl | hc
  · exact Or.inl rfl
  · exact Or.inr (Or.inl (Or.inl rfl))
  · exact Or.inr (Or.inr (List.mem_of_mem_take hc))

/-- `HalfFieldOB5.copyN` preserves phase and everything outside `fieldY`, and XORs `fieldR` into `fieldY`. -/
theorem copyN_step (hn : (skywalkSharedWires base).Nodup) (s : State) (m : List Bool) :
    (run HalfFieldOB5.copyN m s).phase = s.phase ∧
    (∀ q, q ∉ fieldY → (run HalfFieldOB5.copyN m s).basis q = s.basis q) ∧
    regValue fieldY (run HalfFieldOB5.copyN m s).basis =
      regValue fieldY s.basis ^^^ regValue fieldR s.basis := by
  have len : (balancedSharedPorts base (base 2409)).r.length =
      (balancedSharedPorts base (base 2409)).y.length := by
    rw [balancedSharedPorts_r, balancedSharedPorts_y]; simp [wireBlock_length]
  obtain ⟨hph, hkeep, hval⟩ := copyRegister_correct none
    (balancedSharedPorts base (base 2409)).r (balancedSharedPorts base (base 2409)).y len
    (balancedSharedLayout_pairND base (base 2409) hn) (by simp) s m
  refine ⟨hph, ?_, ?_⟩
  · intro q hq
    exact hkeep q (by rw [balancedSharedPorts_y]; exact hq)
  · simpa only [copyValue, balancedSharedPorts_r, balancedSharedPorts_y] using hval

/-- Lockstep for `firstPacketOdd` (both `divide = true` at cut 1 and `divide = false` at cut 23). -/
theorem firstPacketOdd_step (divide isA : Bool)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (en : origin (base 2400) = true) (x : Nat) (hx : x < p)
    (trace : skywalkTapeControls origin (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (x : Int) (p : Int)))
    (X Y : Fp) (hz : FirstZero.FirstHyp divide origin X Y)
    (a b s_rec : State) (m : List Bool)
    (hag : AgreeRY a b)
    (hrec : Rolling1588Frame.EncodedFieldFrame isA origin X Y s_rec)
    (hpb_fp : ∀ q, StairWireCheck.fpSup q = true → (pullState fieldMap b).basis q = s_rec.basis q)
    (hpb_ry : ∀ q ∈ ryWires, (pullState fieldMap b).basis q = s_rec.basis q)
    (hRa : regValue fieldR a.basis = P1Life.oddWord X)
    (hYa : regValue fieldY a.basis = JointOdd1588.firstYIn divide Y)
    (hcleanIn : ∀ q ∈ (StairSchedule.exclusiveRoles ++ hostPlan.firstPacket divide).map fieldMap,
      b.basis q = false)
    (hcleanOut : ∀ q ∈ StairSchedule.exclusiveRoles.map fieldMap,
      (run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket divide)) m b).basis q = false) :
    let V := Replay5.firstPayload divide origin (X, Y)
    let a' := run (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf divide)) m a
    let b' := run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket divide)) m b
    AgreeRY a' b' ∧
    regValue fieldR a'.basis = P1Life.oddWord V.1 ∧
    regValue fieldY a'.basis = JointOdd1588.firstYOut divide V.2 ∧
    regValue fieldR b'.basis = centerWord V.1 ∧
    regValue fieldY b'.basis = centerWord V.2 := by
  let P_odd := JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf divide
  let P_std := Rolling1588.placedFirstPacket divide
  have hfp_odd : ∀ q ∈ wires P_odd, StairWireCheck.fpSup q = true :=
    StairWireCheck.allSites_sound StairWireCheck.fpSup P_odd
      (JointOdd1588.placedFirstPacketOdd_passSup WindowCallerCosts.oddFirstHalf divide
        (WindowCallerCosts.oddFirstHalf_support divide))
  have hfp_std : ∀ q ∈ wires P_std, StairWireCheck.fpSup q = true :=
    StairWireCheck.allSites_sound StairWireCheck.fpSup P_std
      (by cases divide; exact StairFirstPacketKernel.passSup_false; exact StairFirstPacketKernel.passSup_true)
  let s_odd : State := spliceRY (pullState fieldMap a) s_rec
  have hframe_odd : JointOdd1588.EncodedFieldFrameOdd P1Life.oddWord (JointOdd1588.firstYIn divide) isA origin X Y s_odd :=
    encodedFieldFrame_spliceRY P1Life.oddWord (JointOdd1588.firstYIn divide) isA origin X Y
      (pullState fieldMap a) s_rec hrec
      (by rw [pullState_fieldMap_regValue_R]; exact hRa)
      (by rw [pullState_fieldMap_regValue_Y]; exact hYa)
  have hrun_odd := JointOdd1588.placedFirstPacketOdd_frame WindowCallerCosts.oddFirstHalf divide isA
    (OddFullPassBridge.oddFirstHalf_law divide) (WindowCallerCosts.oddFirstHalf_support divide)
    origin ctx en x hx trace X Y hz s_odd m hframe_odd
  have hrun_std := Rolling1588.placedFirstPacket_frame divide isA origin ctx en x hx trace X Y hz s_rec m hrec
  have hpa_sodd : ∀ q ∈ wires P_odd, (pullState fieldMap a).basis q = s_odd.basis q := by
    intro q hq
    by_cases hry : q ∈ ryWires
    · simp only [s_odd, spliceRY, hry, if_true]
    · simp only [s_odd, spliceRY, hry, if_false]
      exact ((pullState_fieldMap_agreeRY hag).2 q hry).trans (hpb_fp q (hfp_odd q hq))
  have hpb_srec : ∀ q ∈ wires P_std, (pullState fieldMap b).basis q = s_rec.basis q := fun q hq =>
    hpb_fp q (hfp_std q hq)
  have hinc_odd := Arithmetic.run_local_increment P_odd (pullState fieldMap a) s_odd m hpa_sodd
  have hinc_std := Arithmetic.run_local_increment P_std (pullState fieldMap b) s_rec m hpb_srec
  have hout_s_ag : AgreeRY (run P_odd m s_odd) (run P_std m s_rec) :=
    encodedFieldFrame_agreeRY P1Life.oddWord (JointOdd1588.firstYOut divide) isA origin _ _ _ _ _ _
      (by rw [hrun_odd.1, hrun_std.1]; rfl) hrun_odd.2 hrun_std.2
  have hout_ag : AgreeRY (run P_odd m (pullState fieldMap a)) (run P_std m (pullState fieldMap b)) := by
    have hph : (run P_odd m (pullState fieldMap a)).phase = (run P_std m (pullState fieldMap b)).phase :=
      phase_eq_of_xor2 hinc_odd.1 hinc_std.1 hrun_odd.1 hrun_std.1 hag.1
    refine ⟨hph, fun q hq => ?_⟩
    by_cases h1 : q ∈ wires P_odd
    · by_cases h2 : q ∈ wires P_std
      · rw [hinc_odd.2 q h1, hinc_std.2 q h2]; exact hout_s_ag.2 q hq
      · rw [hinc_odd.2 q h1, run_preserves_outside P_std m (pullState fieldMap b) q h2]
        have h3 := hout_s_ag.2 q hq
        rw [run_preserves_outside P_std m s_rec q h2] at h3
        exact h3.trans (hpb_fp q (hfp_odd q h1)).symm
    · rw [run_preserves_outside P_odd m (pullState fieldMap a) q h1]
      by_cases h2 : q ∈ wires P_std
      · rw [hinc_std.2 q h2]
        have h3 := hout_s_ag.2 q hq
        rw [run_preserves_outside P_odd m s_odd q h1] at h3
        have h4 : (pullState fieldMap a).basis q = s_odd.basis q := by
          simp only [s_odd, spliceRY, hq, if_false]
          exact ((pullState_fieldMap_agreeRY hag).2 q hq).trans (hpb_fp q (hfp_std q h2))
        exact h4.trans h3
      · rw [run_preserves_outside P_std m (pullState fieldMap b) q h2]
        exact (pullState_fieldMap_agreeRY hag).2 q hq
  -- Drop `rebindMany` on `pullState fieldMap a`
  have hroles_in : ∀ q ∈ StairSchedule.exclusiveRoles, (pullState fieldMap a).basis q = false := by
    intro q hq
    exact ((pullState_fieldMap_agreeRY hag).2 q (exclusiveRoles_not_ryWires q hq)).trans
      (hcleanIn (fieldMap q) (List.mem_map.mpr ⟨q, List.mem_append_left _ hq, rfl⟩))
  have hhosts_in : ∀ q ∈ hostPlan.firstPacket divide, (pullState fieldMap a).basis q = false := by
    intro q hq
    have hnot : q ∉ ryWires := hosts_not_ryWires 87 (by decide) q (by simpa [StairV3Primitives.hostPlan] using hq)
    exact ((pullState_fieldMap_agreeRY hag).2 q hnot).trans
      (hcleanIn (fieldMap q) (List.mem_map.mpr ⟨q, List.mem_append_right _ hq, rfl⟩))
  have hroles_out : ∀ q ∈ StairSchedule.exclusiveRoles,
      (run P_odd m (pullState fieldMap a)).basis q = false := by
    intro q hq
    have h1 := hout_ag.2 q (exclusiveRoles_not_ryWires q hq)
    have h2 := hcleanOut (fieldMap q) (List.mem_map.mpr ⟨q, hq, rfl⟩)
    rw [fieldRename_eq] at h2
    have h3 : (pullState fieldMap (run (renameProgram fieldMap P_std) m b)).basis q = false := h2
    rw [run_rename fieldMap fieldMap_injective] at h3
    exact h1.trans h3
  have hrebind := JointOdd1588.hostedFirstPacketOdd_run_eq WindowCallerCosts.oddFirstHalf divide
    (WindowCallerCosts.oddFirstHalf_support divide) m (pullState fieldMap a) hroles_in hhosts_in hroles_out
  -- Values of `V` on `run P_odd m (pullState fieldMap a)` and `run P_std m (pullState fieldMap b)`
  let V := Replay5.firstPayload divide origin (X, Y)
  have hvo := encodedFieldFrameOdd_values P1Life.oddWord (JointOdd1588.firstYOut divide) isA origin V.1 V.2 _ hrun_odd.2
  have hvs := encodedFieldFrame_values isA origin V.1 V.2 _ hrun_std.2
  have hEq_odd (q : Wire) (hq : q ∈ ryWires) :
      (run P_odd m (pullState fieldMap a)).basis q = (run P_odd m s_odd).basis q := by
    by_cases hw : q ∈ wires P_odd
    · exact hinc_odd.2 q hw
    · rw [run_preserves_outside P_odd m (pullState fieldMap a) q hw, run_preserves_outside P_odd m s_odd q hw]
      simp only [s_odd, spliceRY, hq, if_true]
  have hEq_std (q : Wire) (hq : q ∈ ryWires) :
      (run P_std m (pullState fieldMap b)).basis q = (run P_std m s_rec).basis q := by
    by_cases hw : q ∈ wires P_std
    · exact hinc_std.2 q hw
    · rw [run_preserves_outside P_std m (pullState fieldMap b) q hw, run_preserves_outside P_std m s_rec q hw]
      exact hpb_ry q hq
  -- Lift back through `fieldRename = renameProgram fieldMap` using `fieldMapEquiv`
  let fmInv : Wire → Wire := fun q => HostOB5.hostSwap (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host q)
  let fmEq : Equiv.Perm Wire := ⟨fieldMap, fmInv,
    fun q => by simp only [fieldMap, fmInv, Equiv.swap_apply_self, HostOB5.hostSwap_invol],
    fun q => by simp only [fieldMap, fmInv, HostOB5.hostSwap_invol, Equiv.swap_apply_self]⟩
  have hfmInv_fix : ∀ q ∈ ryWires, fmInv q = q := fun q hq => by
    have h1 := fieldMap_fix_ryWires q hq
    have h2 := congrArg fmInv h1
    exact (fmEq.left_inv q).symm.trans h2 |>.symm
  have hconj_fm (P : Program) (u : State) :
      run (StairSchedule.fieldRename P) m u = pullState fmInv (run P m (pullState fieldMap u)) := by
    rw [fieldRename_eq]
    have hr := run_rename fieldMap fieldMap_injective P m u
    apply State.extensionality
    · change (pullState fieldMap (run (renameProgram fieldMap P) m u)).phase =
        (run P m (pullState fieldMap u)).phase
      exact congrArg State.phase hr
    · funext q
      have h1 := congrFun (congrArg State.basis hr) (fmInv q)
      change (run (renameProgram fieldMap P) m u).basis (fieldMap (fmInv q)) = _ at h1
      have hfr : fieldMap (fmInv q) = q := by
        simp only [fieldMap, fmInv, HostOB5.hostSwap_invol, Equiv.swap_apply_self]
      rw [hfr] at h1
      exact h1
  have hpullInv_ag : ∀ {u v : State}, AgreeRY u v → AgreeRY (pullState fmInv u) (pullState fmInv v) := by
    intro u v huv
    refine ⟨huv.1, fun q hq => ?_⟩
    change u.basis (fmInv q) = v.basis (fmInv q)
    apply huv.2
    intro hm
    have h1 := fieldMap_fix_ryWires (fmInv q) hm
    have h2 : fieldMap (fmInv q) = q := by
      simp only [fieldMap, fmInv, HostOB5.hostSwap_invol, Equiv.swap_apply_self]
    rw [h2] at h1
    exact hq (h1 ▸ hm)
  have hpullInv_R (u : State) : regValue fieldR (pullState fmInv u).basis = regValue fieldR u.basis :=
    regValue_congr _ _ _ (fun q hq => by
      change u.basis (fmInv q) = u.basis q
      rw [hfmInv_fix q ((mem_ryWires_iff q).mpr (Or.inl hq))])
  have hpullInv_Y (u : State) : regValue fieldY (pullState fmInv u).basis = regValue fieldY u.basis :=
    regValue_congr _ _ _ (fun q hq => by
      change u.basis (fmInv q) = u.basis q
      rw [hfmInv_fix q ((mem_ryWires_iff q).mpr (Or.inr hq))])
  dsimp only
  rw [hconj_fm, hconj_fm, hrebind]
  refine ⟨hpullInv_ag hout_ag, ?_, ?_, ?_, ?_⟩
  · rw [hpullInv_R]
    exact (regValue_congr _ _ _ (fun q hq => hEq_odd q ((mem_ryWires_iff q).mpr (Or.inl hq)))).trans hvo.1
  · rw [hpullInv_Y]
    exact (regValue_congr _ _ _ (fun q hq => hEq_odd q ((mem_ryWires_iff q).mpr (Or.inr hq)))).trans hvo.2
  · rw [hpullInv_R]
    exact (regValue_congr _ _ _ (fun q hq => hEq_std q ((mem_ryWires_iff q).mpr (Or.inl hq)))).trans hvs.1
  · rw [hpullInv_Y]
    exact (regValue_congr _ _ _ (fun q hq => hEq_std q ((mem_ryWires_iff q).mpr (Or.inr hq)))).trans hvs.2

theorem skywalkSharedField_z_eq_fieldR : (skywalkSharedField base).z = fieldR ++ [base 2312] := by decide +kernel
theorem skywalkSharedField_a_eq_fieldY : (skywalkSharedField base).a = fieldY ++ [base 1026] := by decide +kernel

theorem pullState_phase (f : Wire → Wire) (s : State) :
    (pullState f s).phase = s.phase := rfl

theorem fixedLayout_r_eq : DecoderBiasReuse.fixedLayout.r = fieldR := by decide +kernel
theorem fixedLayout_y_eq : DecoderBiasReuse.fixedLayout.y = fieldY := by decide +kernel
theorem endpointL_r_eq : (Q6EndpointCell.ports base (base 2409)).r = fieldR := by decide +kernel
theorem endpointL_y_eq : (Q6EndpointCell.ports base (base 2409)).y = fieldY := by decide +kernel

theorem converterLayout760_word_eq_fieldR :
    StairBoundaryLoan.converterLayout760.word = fieldR := by
  decide +kernel

theorem converterLayout760_wires_nodup :
    StairBoundaryLoan.converterLayout760.wires.Nodup := by
  have heq : StairBoundaryLoan.converterLayout760.wires =
      HalfField.tgt.wires.map StairBoundaryLoan.converterRename := by
    simp only [BalancedConvert.Layout.wires, StairBoundaryLoan.converterLayout760,
      BalancedConvert.Layout.word, List.map_append, List.map_cons, List.map_nil]
  rw [heq]
  exact List.Nodup.map StairBoundaryLoan.converterRename_injective_k4a
    (PeakNodup.nodup_of_mask _ (by decide +kernel))

/-- Pieces 4–6 of Multiplication (`center760OddLoan ++ copyN ++ endPacket760OddLoan44` vs
`center ++ copyN ++ placedEndPacket bestLoans false 68`) starting from identical `b` (`pullIn b`
agrees on `Off` with `s_rec` which carries `EncodedCanonicalFrame false origin Y 0`). -/
theorem mulHeadCore_step (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (ha : regValue (skywalkSharedField base).a origin = 0)
    (en : origin (base 2400) = true) (Y : Fp)
    (b s_rec : State) (m : List Bool)
    (hrec : Rolling1588Frame.EncodedCanonicalFrame false origin Y 0 s_rec)
    (hpb_rec : ∀ q, Off q → (pullIn b).basis q = s_rec.basis q) :
    OddRel P1Life.oddWord P1Life.oddWord
      (run (liftF (OddFullPass.HalfConvertOdd.center760OddLoan ++ HalfFieldOB5.copyN ++
          renameProgram (OB5.sig 511) OddFullPass.InverseTailCOdd.endPacket760OddLoan44)) m b)
      (run (liftF (StairConcrete.bestLoans.center ++ HalfFieldOB5.copyN ++
          StairSchedule.placedEndPacket StairConcrete.bestLoans false 68)) m b) := by
  let P_odd := OddFullPass.HalfConvertOdd.center760OddLoan ++ HalfFieldOB5.copyN ++
    renameProgram (OB5.sig 511) OddFullPass.InverseTailCOdd.endPacket760OddLoan44
  let P_std := StairConcrete.bestLoans.center ++ HalfFieldOB5.copyN ++
    StairSchedule.placedEndPacket StairConcrete.bestLoans false 68
  have hstd_off : ∀ q ∈ wires P_std, Off q := by
    have hsub_hc : wires P_std ⊆ wires headCore := by
      have h1 := StairLoanConverterSupport.center760Loan_sub
      have h2 : wires (StairSchedule.placedEndPacket StairConcrete.bestLoans false 68) ⊆
          wires (renameProgram (OB5.sig 511) (R2SqEp760.endPacket760 false)) := by
        have he : StairConcrete.bestLoans.endPacket false 68 = StairEndpointLoan44.endPacket760Loan44 false := by
          simp only [StairConcrete.bestLoans, StairConcrete.endPacket, Bool.false_eq_true, if_false, if_true]
        rw [StairSchedule.placedEndPacket, he, renameProgram_support, renameProgram_support]
        exact Finset.image_subset_image StairEndpointLoan44.endPacket760Loan44_support
      simp only [P_std, headCore, wires_append]
      exact Finset.union_subset_union (Finset.union_subset_union h1 (Finset.Subset.refl _)) h2
    exact fun q hq => headCore_off q (hsub_hc hq)
  have hodd_sub_std : wires P_odd ⊆ wires P_std := by
    have h1 := OddFullPass.HalfConvertOdd.center760OddLoan_wires_sub
    have h2 : wires (renameProgram (OB5.sig 511) OddFullPass.InverseTailCOdd.endPacket760OddLoan44) ⊆
        wires (StairSchedule.placedEndPacket StairConcrete.bestLoans false 68) := by
      have he : StairConcrete.bestLoans.endPacket false 68 = StairEndpointLoan44.endPacket760Loan44 false := by
        simp only [StairConcrete.bestLoans, StairConcrete.endPacket, Bool.false_eq_true, if_false, if_true]
      rw [StairSchedule.placedEndPacket, he, renameProgram_support, renameProgram_support]
      exact Finset.image_subset_image OddFullPass.InverseTailCOdd.endPacket760OddLoan44_wires_sub
    intro q hq
    simp only [P_odd, P_std, wires_append, Finset.mem_union] at hq ⊢
    rcases hq with (ha | hb) | hc
    · rcases Finset.mem_union.mp (h1 ha) with hca | hcb
      · exact Or.inl (Or.inl hca)
      · exact Or.inl (Or.inr hcb)
    · exact Or.inl (Or.inr hb)
    · exact Or.inr (h2 hc)
  have hodd_off : ∀ q ∈ wires P_odd, Off q := fun q hq => hstd_off q (hodd_sub_std hq)
  -- Run `P_odd` vs `P_std` on `s_rec` first, then transfer to `pullIn b` via `run_local_increment`!
  let m12o := m.take (measurementCount (OddFullPass.HalfConvertOdd.center760OddLoan ++ HalfFieldOB5.copyN))
  let m1o := m12o.take (measurementCount OddFullPass.HalfConvertOdd.center760OddLoan)
  let m2o := m12o.drop (measurementCount OddFullPass.HalfConvertOdd.center760OddLoan)
  let m3o := m.drop (measurementCount (OddFullPass.HalfConvertOdd.center760OddLoan ++ HalfFieldOB5.copyN))
  let m12s := m.take (measurementCount (StairConcrete.bestLoans.center ++ HalfFieldOB5.copyN))
  let m1s := m12s.take (measurementCount StairConcrete.bestLoans.center)
  let m2s := m12s.drop (measurementCount StairConcrete.bestLoans.center)
  let m3s := m.drop (measurementCount (StairConcrete.bestLoans.center ++ HalfFieldOB5.copyN))
  -- Step 1: center760OddLoan vs center760Loan on `s_rec`
  have hs_vals : regValue fieldR s_rec.basis = Y.val ∧ regValue fieldY s_rec.basis = 0 := by
    obtain ⟨raw, _, hpair, henc⟩ := hrec
    have hpR : regValue fieldR raw.basis = Y.val := by
      have h1 := hpair.1
      rw [skywalkSharedField_z_eq_fieldR, Arithmetic.regValue_append] at h1
      have hlen : fieldR.length = 256 := by simp [fieldR, wireBlock_length]
      have hlt : Y.val < 2 ^ 256 := lt_trans Y.val_lt (by decide)
      rw [hlen] at h1
      have hbit0 : regValue [base 2312] raw.basis = 0 := by
        by_contra hne
        have hge : 2 ^ 256 ≤ 2 ^ 256 * regValue [base 2312] raw.basis :=
          Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
        omega
      rw [hbit0, Nat.mul_zero, Nat.add_zero] at h1
      exact h1
    have hpY : regValue fieldY raw.basis = 0 := by
      have h1 := hpair.2.1
      rw [skywalkSharedField_a_eq_fieldY, Arithmetic.regValue_append, ZMod.val_zero] at h1
      omega
    constructor
    · rw [← pullState_sig511_regValue_R, henc]
      exact (regValue_congr _ _ _ (fun q hq => run_preserves_outside _ [] raw q
        (fun hw => allEncode_notRY false q hw ((mem_ryWires_iff q).mpr (Or.inl hq))))).trans hpR
    · rw [← pullState_sig511_regValue_Y, henc]
      exact (regValue_congr _ _ _ (fun q hq => run_preserves_outside _ [] raw q
        (fun hw => allEncode_notRY false q hw ((mem_ryWires_iff q).mpr (Or.inr hq))))).trans hpY
  have hcw_s := convWork_clean_of_encodedCanonical origin ctx ha Y s_rec hrec
  have hy43_s : ∀ q ∈ OddFullPass.HalfConvertOdd.yHosts44, s_rec.basis q = false := fun q hq =>
    (regValue_zero fieldY s_rec.basis).mp hs_vals.2 q (yHosts44_sub_fieldY q hq)
  let a1 := run OddFullPass.HalfConvertOdd.center760OddLoan m1o s_rec
  let b1 := run StairConcrete.bestLoans.center m1s s_rec
  have ha1_eq := OddFullPass.HalfConvertOdd.center760OddLoan_run_eq_centerOdd Y s_rec m1o (by rw [converterLayout760_word_eq_fieldR]; exact hs_vals.1) hcw_s hy43_s
  have ha1_corr := OddFullPass.HalfConvertOdd.centerOdd_correct StairBoundaryLoan.converterLayout760
    StairBoundaryLoan.converterLayout760_facts.widths
    converterLayout760_wires_nodup Y s_rec m1o (by rw [converterLayout760_word_eq_fieldR]; exact hs_vals.1) hcw_s
  rw [converterLayout760_word_eq_fieldR] at ha1_corr
  have hb1_eq : b1 = run R2SqEp760.center760 m1s s_rec :=
    StairBoundaryLoan.center760Loan_run_eq origin ctx ha Y s_rec m1s m1s hrec
  have hb1_frame : Rolling1588Frame.EncodedFieldFrame false origin (Y / 2) 0 b1 := by
    rw [hb1_eq]; exact (R2SqEp760.center760_frame origin ctx ha Y s_rec m1s hrec).2
  have hb1_corr : b1.phase = s_rec.phase ∧ regValue fieldR b1.basis = centerWord (Y / 2) ∧
      ∀ q, q ∉ fieldR → b1.basis q = s_rec.basis q := by
    rw [hb1_eq, StairBoundaryLoan.center760_eq]
    have hc := HalfConvert.center_correct StairBoundaryLoan.converterLayout760
      StairBoundaryLoan.converterLayout760_facts.widths
      converterLayout760_wires_nodup Y s_rec m1s (by rw [converterLayout760_word_eq_fieldR]; exact hs_vals.1)
        (bcWork_clean_of_encodedCanonical origin ctx ha Y s_rec hrec)
    rw [converterLayout760_word_eq_fieldR] at hc
    exact ⟨hc.1, hc.2.1, hc.2.2.2⟩
  have ha1p : a1.phase = s_rec.phase := by change (run _ m1o s_rec).phase = _; rw [ha1_eq]; exact ha1_corr.1
  have ha1out : ∀ q, q ∉ fieldR → a1.basis q = s_rec.basis q := fun q hq => by
    change (run _ m1o s_rec).basis q = _; rw [ha1_eq]; exact ha1_corr.2.2.2 q hq
  have ha1_agR : AgreeOutsideR a1 b1 :=
    ⟨ha1p.trans hb1_corr.1.symm, fun q hq => (ha1out q hq).trans (hb1_corr.2.2 q hq).symm⟩
  -- Step 2: HalfFieldOB5.copyN
  let a2 := run HalfFieldOB5.copyN m2o a1
  let b2 := run HalfFieldOB5.copyN m2s b1
  have hc_a := copyN_step ctx.hn a1 m2o
  have hc_b := copyN_step ctx.hn b1 m2s
  have hb2_frame : Rolling1588Frame.EncodedFieldFrame false origin (Y / 2) (Y / 2) b2 :=
    (Rolling1588HalfFieldOB5.copy_fill ctx.hn origin (Y / 2) b1 m2s hb1_frame).2
  have ha1_R : regValue fieldR a1.basis = P1Life.oddWord (Y / 2) := by
    change regValue fieldR (run _ m1o s_rec).basis = _; rw [ha1_eq]; exact ha1_corr.2.1
  have ha1_Y0 : regValue fieldY a1.basis = 0 :=
    (regValue_congr _ _ _ (fun q hq =>
      ha1out q (fun hr => fieldR_disjoint_fieldY q hr hq))).trans hs_vals.2
  have ha2_R : regValue fieldR a2.basis = P1Life.oddWord (Y / 2) :=
    (regValue_congr _ _ _ (fun q hq => hc_a.2.1 q (fieldR_disjoint_fieldY q hq))).trans ha1_R
  have ha2_Y : regValue fieldY a2.basis = P1Life.oddWord (Y / 2) := by
    rw [hc_a.2.2, ha1_Y0, ha1_R, Nat.zero_xor]
  have ha2_ag : AgreeRY a2 b2 :=
    ⟨hc_a.1.trans (ha1_agR.1.trans hc_b.1.symm), fun q hq => by
      have hny : q ∉ fieldY := fun h => hq ((mem_ryWires_iff q).mpr (Or.inr h))
      have hnr : q ∉ fieldR := fun h => hq ((mem_ryWires_iff q).mpr (Or.inl h))
      rw [hc_a.2.1 q hny, hc_b.2.1 q hny]
      exact ha1_agR.2 q hnr⟩
  -- Step 3: endPacket760OddLoan44 vs placedEndPacket bestLoans false 68
  let a3 := run (renameProgram (OB5.sig 511) OddFullPass.InverseTailCOdd.endPacket760OddLoan44) m3o a2
  let b3 := run (StairSchedule.placedEndPacket StairConcrete.bestLoans false 68) m3s b2
  have hsig_a2 := pullState_sig511_agreeRY ha2_ag
  have hzero_b2 := Rolling1588.encoded_zero_region base (base 2409) false ctx.hn (ctx.hp _ (by simp))
    origin ctx.env ctx.legal (Y / 2) (Y / 2) _ hb2_frame
  have hzero_a2 : ∀ q, Placement5.zeroRegion q → (pullState (OB5.sig 511) a2).basis (base q) = false :=
    fun q hq => (hsig_a2.2 (base q) (base_not_ryWires_of_zeroRegion q hq)).trans (hzero_b2 q hq)
  have hflag_b2 : (pullState (OB5.sig 511) b2).basis (base 2409) = false := by
    obtain ⟨raw, _, hpair, henc⟩ := hb2_frame
    have hne : base 2409 ∉ wires (Rolling1588.allEncode base false 102) := fun hw =>
      absurd (List.mem_toFinset.mp (Rolling1588.allEncode_history_support base false 102 (by decide) hw))
        (by decide +kernel)
    rw [henc, run_preserves_outside _ [] raw _ hne]
    exact (hpair.2.2 (base 2409) (by decide +kernel) (by decide +kernel)).trans ctx.hg0
  have ha3_spec := OddFullPass.InverseTailCOdd.endPacket760OddLoan44_frame (Y / 2)
    (pullState (OB5.sig 511) a2) m3o
    (q6Clean_of_agreeRY hsig_a2 (q6Clean_of_encoded5 origin ctx (Y / 2) (Y / 2) _ hb2_frame))
    ((hsig_a2.2 (base 2409) (by decide +kernel)).trans hflag_b2)
    (by rw [endpointL_r_eq, pullState_sig511_regValue_R]; exact ha2_R)
    (by rw [endpointL_y_eq, pullState_sig511_regValue_Y]; exact ha2_Y)
    (Placement5.shifted_zero_boundary Placement5.pi0 Placement5.pi0_outside _ hzero_a2)
    ((hsig_a2.2 (base 760) (by decide +kernel)).trans (R2SqEp760.encoded5_760 origin ctx _ _ _ hb2_frame))
    ((hsig_a2.2 (base 717) (by decide +kernel)).trans (R2SqEp760.encoded5_717 origin ctx _ _ _ hb2_frame))
  rw [endpointL_r_eq] at ha3_spec
  have hb3_eq : run (StairConcrete.bestLoans.endPacket false 68) m3s (pullState (OB5.sig 511) b2) =
      run (R2SqEp760.endPacket760 false) m3s (pullState (OB5.sig 511) b2) := by
    have he : StairConcrete.bestLoans.endPacket false 68 = StairEndpointLoan44.endPacket760Loan44 false := by
      simp only [StairConcrete.bestLoans, StairConcrete.endPacket, Bool.false_eq_true, if_false, if_true]
    rw [he]
    exact StairEndpointLoan44.endPacket760Loan44_run_eq false origin ctx en (Y / 2) (Y / 2) rfl _ m3s m3s hb2_frame
  have hb3_spec := R2SqEp760.endPacket760_frame false false origin ctx en (Y / 2) (Y / 2)
    (fun h => absurd h (by decide)) (fun _ => rfl) (pullState (OB5.sig 511) b2) m3s hb2_frame
  have hb3_frame : Rolling1588Frame.EncodedFieldFrame false origin
      (Replay5.endPayload false origin (Y / 2, Y / 2)).1
      (Replay5.endPayload false origin (Y / 2, Y / 2)).2 b3 := by
    have hconj := run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide))
      (StairConcrete.bestLoans.endPacket false 68) m3s b2
    change Rolling1588.EncodedFieldFrame5 base (base 2409) false origin _ _ (pullState (OB5.sig 511) b3)
    rw [show pullState (OB5.sig 511) b3 = run (StairConcrete.bestLoans.endPacket false 68) m3s (pullState (OB5.sig 511) b2) from hconj, hb3_eq]
    exact hb3_spec.2
  have h510_eq : (pullState (OB5.sig 511) a2).basis (base 510) = origin (base 510) := by
    refine (hsig_a2.2 (base 510) (by decide +kernel)).trans ?_
    obtain ⟨raw, _, hpair, henc⟩ := hb2_frame
    rw [henc, run_preserves_outside _ [] raw _ (allEncode_510_free false)]
    exact hpair.2.2 (base 510) (by decide +kernel) (by decide +kernel)
  have hV1_eq : (Replay5.endPayload false origin (Y / 2, Y / 2)).1 =
      (if (pullState (OB5.sig 511) a2).basis (base 510) then 1 else 3) * (Y / 2) := by
    rw [h510_eq]; simp only [Replay5.endPayload, mixedTranscriptBit, en, if_true]
    cases origin (base 510) <;> simp <;> ring
  have hV2_eq : (Replay5.endPayload false origin (Y / 2, Y / 2)).2 = Y / 2 := rfl
  have ha3_ag : AgreeRY a3 b3 := by
    have hconj_a := run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide))
      OddFullPass.InverseTailCOdd.endPacket760OddLoan44 m3o a2
    have hconj_b := run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide))
      (StairConcrete.bestLoans.endPacket false 68) m3s b2
    have ha3p : a3.phase = a2.phase :=
      (pullState_phase _ a3).symm.trans ((congrArg State.phase hconj_a).trans
        (ha3_spec.1.trans (pullState_phase _ a2)))
    have hb3p : b3.phase = b2.phase :=
      (pullState_phase _ b3).symm.trans ((congrArg State.phase hconj_b).trans
        (((congrArg State.phase hb3_eq).trans hb3_spec.1).trans (pullState_phase _ b2)))
    have hph : a3.phase = b3.phase := ha3p.trans (ha2_ag.1.trans hb3p.symm)
    have hb3_out := encodedFieldFrame_agreeRY centerWord centerWord false origin _ _ _ _ b3 b2 hb3p hb3_frame hb2_frame
    have hp : AgreeRY (pullState (OB5.sig 511) a3) (pullState (OB5.sig 511) b3) :=
      ⟨(pullState_phase _ a3).trans (hph.trans (pullState_phase _ b3).symm), fun q hq => by
        rw [hconj_a, ha3_spec.2.2 q (fun hr => hq ((mem_ryWires_iff q).mpr (Or.inl hr)))]
        exact (hsig_a2.2 q hq).trans ((pullState_sig511_agreeRY hb3_out).2 q hq).symm⟩
    have hu := pullState_sig511_agreeRY hp
    rwa [StairReplay.pullState_involutive (OB5.sig 511) (OB5.sig_invol 511 (by decide)),
         StairReplay.pullState_involutive (OB5.sig 511) (OB5.sig_invol 511 (by decide))] at hu
  have ha3_vals : regValue fieldR a3.basis = P1Life.oddWord (Replay5.endPayload false origin (Y / 2, Y / 2)).1 ∧
      regValue fieldY a3.basis = P1Life.oddWord (Replay5.endPayload false origin (Y / 2, Y / 2)).2 := by
    have hconj_a := run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide))
      OddFullPass.InverseTailCOdd.endPacket760OddLoan44 m3o a2
    constructor
    · rw [← pullState_sig511_regValue_R, hconj_a, hV1_eq]; exact ha3_spec.2.1
    · rw [← pullState_sig511_regValue_Y, hconj_a, hV2_eq]
      exact (regValue_congr _ _ _ (fun q hq => ha3_spec.2.2 q (fun hr => fieldR_disjoint_fieldY q hr hq))).trans
        (by rw [pullState_sig511_regValue_Y]; exact ha2_Y)
  have hb3_vals := encodedFieldFrame_values false origin _ _ b3 hb3_frame
  -- Now transfer `P_odd` and `P_std` from `s_rec` to `pullIn b` via `run_local_increment`!
  have hs_rel : OddRel P1Life.oddWord P1Life.oddWord (run P_odd m s_rec) (run P_std m s_rec) := by
    have h1 : run P_odd m s_rec = a3 := by simp only [P_odd, run_append, a3, a2, a1, m1o, m2o, m3o, m12o]
    have h2 : run P_std m s_rec = b3 := by simp only [P_std, run_append, b3, b2, b1, m1s, m2s, m3s, m12s]
    rw [h1, h2]
    exact oddRel_of_agreeRY_values _ _ ha3_ag hb3_vals.1 hb3_vals.2 ha3_vals.1 ha3_vals.2
  have hinc_odd := Arithmetic.run_local_increment P_odd (pullIn b) s_rec m (fun q hq => hpb_rec q (hodd_off q hq))
  have hinc_std := Arithmetic.run_local_increment P_std (pullIn b) s_rec m (fun q hq => hpb_rec q (hstd_off q hq))
  have hout_ag : AgreeRY (run P_odd m (pullIn b)) (run P_std m (pullIn b)) := by
    have hph : (run P_odd m (pullIn b)).phase = (run P_std m (pullIn b)).phase :=
      phase_eq_of_xor hinc_odd.1 (hs_rel.1.1 ▸ hinc_std.1) rfl
    refine ⟨hph, fun q hq => ?_⟩
    by_cases h1 : q ∈ wires P_odd
    · rw [hinc_odd.2 q h1, hinc_std.2 q (hodd_sub_std h1)]; exact hs_rel.1.2 q hq
    · rw [run_preserves_outside P_odd m (pullIn b) q h1]
      by_cases h2 : q ∈ wires P_std
      · rw [hinc_std.2 q h2]
        have h3 := hs_rel.1.2 q hq
        rw [run_preserves_outside P_odd m s_rec q h1] at h3
        exact (hpb_rec q (hstd_off q h2)).trans h3
      · rw [run_preserves_outside P_std m (pullIn b) q h2]
  have hout_vals_odd : regValue fieldR (run P_odd m (pullIn b)).basis = regValue fieldR (run P_odd m s_rec).basis ∧
      regValue fieldY (run P_odd m (pullIn b)).basis = regValue fieldY (run P_odd m s_rec).basis := by
    have hEq (q : Wire) (hq : q ∈ ryWires) : (run P_odd m (pullIn b)).basis q = (run P_odd m s_rec).basis q := by
      by_cases hw : q ∈ wires P_odd
      · exact hinc_odd.2 q hw
      · rw [run_preserves_outside P_odd m (pullIn b) q hw, run_preserves_outside P_odd m s_rec q hw]
        exact hpb_rec q (ryWires_off q hq)
    exact ⟨regValue_congr _ _ _ (fun q hq => hEq q ((mem_ryWires_iff q).mpr (Or.inl hq))),
           regValue_congr _ _ _ (fun q hq => hEq q ((mem_ryWires_iff q).mpr (Or.inr hq)))⟩
  have hout_vals_std : regValue fieldR (run P_std m (pullIn b)).basis = regValue fieldR (run P_std m s_rec).basis ∧
      regValue fieldY (run P_std m (pullIn b)).basis = regValue fieldY (run P_std m s_rec).basis := by
    have hEq (q : Wire) (hq : q ∈ ryWires) : (run P_std m (pullIn b)).basis q = (run P_std m s_rec).basis q := by
      by_cases hw : q ∈ wires P_std
      · exact hinc_std.2 q hw
      · rw [run_preserves_outside P_std m (pullIn b) q hw, run_preserves_outside P_std m s_rec q hw]
        exact hpb_rec q (ryWires_off q hq)
    exact ⟨regValue_congr _ _ _ (fun q hq => hEq q ((mem_ryWires_iff q).mpr (Or.inl hq))),
           regValue_congr _ _ _ (fun q hq => hEq q ((mem_ryWires_iff q).mpr (Or.inr hq)))⟩
  have hout_rel : OddRel P1Life.oddWord P1Life.oddWord (run P_odd m (pullIn b)) (run P_std m (pullIn b)) := by
    refine ⟨hout_ag, ?_, ?_⟩
    · intro X hX; rw [hout_vals_odd.1]; exact hs_rel.2.1 X (by rwa [← hout_vals_std.1])
    · intro Y' hY'; rw [hout_vals_odd.2]; exact hs_rel.2.2 Y' (by rwa [← hout_vals_std.2])
  rw [StairField2V3Seg.liftF_run, StairField2V3Seg.liftF_run]
  exact pullOut_oddRel hout_rel


end ECDSAAdd.Entrant.OddStockLockstep

end

end
-- ==== end OddLockstepSteps ====

-- ==== begin OddLockstepDiv ====
section

set_option autoImplicit false

section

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

theorem pullState_sig511_injective {a b : State}
    (h : pullState (OB5.sig 511) a = pullState (OB5.sig 511) b) : a = b := by
  have h2 := congrArg (pullState (OB5.sig 511)) h
  rwa [StairReplay.pullState_involutive (OB5.sig 511) (OB5.sig_invol 511 (by decide)),
       StairReplay.pullState_involutive (OB5.sig 511) (OB5.sig_invol 511 (by decide))] at h2

theorem local_eq_of_sub (P Q : Program) (hsub : wires P ⊆ wires Q) (a b : State) (m : List Bool)
    (hag : ∀ q ∈ wires Q, a.basis q = b.basis q) (heq : run P m b = run Q m b) :
    run P m a = run Q m a := by
  have hp := Arithmetic.run_local_increment P a b m (fun q hq => hag q (hsub hq))
  have hq := Arithmetic.run_local_increment Q a b m hag
  apply State.extensionality
  · have hpeq : (run P m b).phase = (run Q m b).phase := congrArg State.phase heq
    have h1 : ((run P m a).phase ^^ a.phase) = ((run P m b).phase ^^ b.phase) := hp.1
    have h2 : ((run Q m a).phase ^^ a.phase) = ((run P m b).phase ^^ b.phase) := by rw [hpeq]; exact hq.1
    revert h1 h2
    cases (run P m a).phase <;> cases (run Q m a).phase <;> cases a.phase <;>
      cases (run P m b).phase <;> cases b.phase <;> decide
  · funext w
    by_cases h1 : w ∈ wires P
    · rw [hp.2 w h1, hq.2 w (hsub h1), heq]
    · rw [run_preserves_outside P m a w h1]
      by_cases h2 : w ∈ wires Q
      · rw [hq.2 w h2, ← heq, run_preserves_outside P m b w h1]; exact hag w h2
      · rw [run_preserves_outside Q m a w h2]

theorem pullState_fieldMap_basis (s : State) (q : Wire) :
    (pullState fieldMap s).basis q =
      (pullState HostOB5.hostSwap
        (pullState (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host) s)).basis q := rfl

theorem sig511_511 : OB5.sig 511 (base 511) = base 511 := by decide +kernel
theorem regValue_run_disjoint_R (P : Program) (h : ∀ q ∈ wires P, q ∉ fieldR)
    (m : List Bool) (s : State) : regValue fieldR (run P m s).basis = regValue fieldR s.basis :=
  regValue_congr fieldR (run P m s).basis s.basis
    (fun q hq => run_preserves_outside P m s q (fun hw => h q hw hq))

theorem R0_eq :
    R0 = renameProgram Rolling1588Lifetime.phaseHost (Rolling1588TickGap.firstPhase true) ++
      (StairSchedule.paritySetup ++ StairSchedule.hostedX) :=
  List.append_inj_left' R0_shape rfl

def fmInv (q : Wire) : Wire :=
  HostOB5.hostSwap (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host q)

theorem fmInv_fieldMap (q : Wire) : fmInv (fieldMap q) = q := by
  simp only [fmInv, fieldMap, Equiv.swap_apply_self, HostOB5.hostSwap_invol]



theorem hostPlan_group_notRY (d : Bool) (def_ start len : Nat) (hd : def_ ≠ 44) :
    ∀ q ∈ hostPlan.group d def_ start len, q ∉ ryWires := by
  rw [hp_group d def_ start len hd]
  intro q hq
  unfold StairV3Primitives.groupHosts at hq
  split_ifs at hq
  · exact hosts_not_ryWires 87 (by decide) q hq
  · exact poolHosts_not_ryWires q hq
  · rcases List.mem_append.mp hq with h1 | h2
    · have hb : StairV3Primitives.budgetOfDeficit def_ ∈ budgets := by
        unfold StairV3Primitives.budgetOfDeficit; split_ifs <;> decide
      exact hosts_not_ryWires _ hb q h1
    · exact poolHosts_not_ryWires q h2

theorem hostPlan1542_group_sub (d : Bool) (def_ start len : Nat)
    (hdef : def_ ∈ [13, 22, 30, 36, 41, 43]) :
    ∀ q ∈ OddFullPass.P1LifeLoan.hostPlan1542.group d (def_ + 1) start len,
      q ∈ hostPlan.group d def_ start len := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdef
  rcases hdef with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    dsimp only [OddFullPass.P1LifeLoan.hostPlan1542] at hq
    split_ifs at hq with h44
    · simp at hq
    · rw [hp_group d _ start len (by decide)]
      unfold StairV3Primitives.groupHosts StairV3Primitives.budgetOfDeficit
      unfold OddFullPass.P1LifeLoan.budgetOfDeficit1542 at hq
      split_ifs at hq ⊢ <;> first | exact List.mem_append_left _ hq | omega

theorem hostPlan1542_group_notRY (d : Bool) (def_ start len : Nat)
    (hdef : def_ ∈ [13, 22, 30, 36, 41, 43]) :
    ∀ q ∈ OddFullPass.P1LifeLoan.hostPlan1542.group d (def_ + 1) start len, q ∉ ryWires :=
  fun q hq => hostPlan_group_notRY d def_ start len (by simp at hdef; omega) q
    (hostPlan1542_group_sub d def_ start len hdef q hq)

theorem hostPlan1542_group_fresh_odd (d : Bool) (def_ start len : Nat) (hd : def_ ≤ 43)
    (h1 : 1 ≤ start) (hb : start + len ≤ 102)
    (hdef : def_ ∈ [13, 22, 30, 36, 41, 43])
    (hsched : def_ = 43 ∨ (def_, start, len) ∈ [(13, 85, 5), (22, 90, 3), (30, 93, 3),
      (36, 96, 2), (41, 98, 2)]) :
    ∀ q ∈ OddFullPass.P1LifeLoan.hostPlan1542.group d (def_ + 1) start len,
      q ∉ wires (renameProgram (OB5.sig 511) (OddFullPass.P1LifeLoan.groups d (def_ + 1) start len)) := by
  have hsub : wires (renameProgram (OB5.sig 511) (OddFullPass.P1LifeLoan.groups d (def_ + 1) start len)) ⊆
      wires (renameProgram (OB5.sig 511) (Rolling1588.groups d start len)) := by
    rw [renameProgram_support, renameProgram_support]
    exact Finset.image_subset_image
      ((StairLoanGroupSupport.sequence_sub _ _ _
        (fun k => OddFullPass.P1LifeLoan.packet_wires_sub d (def_ + 1) k (by omega)) _ _).trans
       (StairLoanGroupSupport.groups_sub d (def_ + 1) (by omega) start len))
  intro q hq hw
  rcases hsched with rfl | hs
  · dsimp only [OddFullPass.P1LifeLoan.hostPlan1542] at hq; simp at hq
  · have hfp : q ∈ futurePayload (OddFullPass.P1LifeLoan.budgetOfDeficit1542 (def_ + 1)) := by
      change q ∈ (if def_ + 1 = 44 then [] else hosts (OddFullPass.P1LifeLoan.budgetOfDeficit1542 (def_ + 1))) at hq
      split_ifs at hq with h44
      · simp at hq
      · have hfp_all : ([14, 23, 31, 37, 42] : List Nat).all (fun d' =>
            (hosts (OddFullPass.P1LifeLoan.budgetOfDeficit1542 d')).all (fun w =>
              (futurePayload (OddFullPass.P1LifeLoan.budgetOfDeficit1542 d')).contains w)) = true := by
          decide +kernel
        have hd_mem : def_ + 1 ∈ ([14, 23, 31, 37, 42] : List Nat) := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
          rcases hs with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> simp
        have h1 := List.all_eq_true.mp (List.all_eq_true.mp hfp_all (def_ + 1) hd_mem) q hq
        exact List.contains_iff_mem.mp h1
    have hlim : start + len ≤ startFor (OddFullPass.P1LifeLoan.budgetOfDeficit1542 (def_ + 1)) / 5 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    exact StairField2V3Groups.groups_avoid_payload d _ (OddFullPass.P1LifeLoan.budgetOfDeficit1542_mem _) len start hlim q hfp (hsub hw)

theorem lowMap_eq_fieldPlace (w : Wire) : lowMap w = fieldPlace w := rfl

theorem grpL_eq (def_ start len : Nat) :
    grpL StairConcrete.bestLoans def_ start len =
      liftF (renameProgram (OB5.sig 511) (StairGroups.groups true def_ start len)) := rfl

theorem grp_eq (start len : Nat) :
    grp start len = liftF (renameProgram (OB5.sig 511) (Rolling1588.groups true start len)) := rfl

theorem cutLoan_helper {P : Program} {pre : State → Prop} {d : Bool}
    (clean : CutClean pre P ((StairSchedule.exclusiveRoles.drop 0 ++ hp.group d 0 1 84).map lowMap))
    (s : State) (h : pre s) (m : List Bool) :
    ∀ q ∈ StairSchedule.exclusiveRoles ++ hosts 87, (run P m s).basis (fieldPlace q) = false := by
  intro q hq
  exact clean s h m _ (by rw [hp_group d 0 1 84 (by decide)]; exact List.mem_map.mpr ⟨q, hq, rfl⟩)

theorem cleanCut_after {pre : State → Prop} {P1 P2 P12 : Program} {sites : List Wire}
    (h : CutClean pre P12 sites) (hcat : P12 = P1 ++ P2) (s : State) (hs : pre s) (m1 m2 : List Bool) :
    ∀ q ∈ sites, (run P2 m2 (run P1 m1 s)).basis q = false := by
  intro q hq
  have h2 := h s hs (WindowFieldJourney.joinTapes P1 m1 m2) q hq
  rwa [hcat, WindowFieldJourney.joined] at h2

theorem fullEntryCut3Clean (parts : StairField13V3Fresh.EntryClean) :
    CutClean EntryPre (cut eps 3) ((StairSchedule.exclusiveRoles.drop 0 ++ hp.group true 0 1 84).map lowMap) :=
  parts.groupsBefore (3, 0, 1, 84) (List.Mem.head _)


theorem v_used7_and_safe_chk :
    ((List.range 1024).filter (fun x => !x.testBit 5 && !x.testBit 9)).all (fun x =>
      !decide (Prefix1590Codec.codeOf (MeasuredCodec5.bitsOf x) ∈ Prefix1590Codec.canonicalCodes) ||
      (MeasuredCodec5.safe FourScratchPrefix.V x &&
        let y := MeasuredCodec5.bitRun FourScratchPrefix.V x
        let v := (([1, 2, 3, 4, 6, 7, 8] : List Nat).zipIdx).foldl
          (fun acc p => if y.testBit p.1 then acc + 2 ^ p.2 else acc) 0
        TagPack1542.used7.contains v)) = true := by
  have hc : ∀ (l : List Nat) (a : Nat), l.contains a = decide (a ∈ l) := by
    intro l a
    cases h : decide (a ∈ l)
    · exact Bool.eq_false_iff.mpr (fun hc => (decide_eq_false_iff_not.mp h) (List.contains_iff_mem.mp hc))
    · exact List.contains_iff_mem.mpr (of_decide_eq_true h)
  have hm : ((List.range 1024).filter (fun x => !x.testBit 5 && !x.testBit 9)).all (fun x =>
      !(StairLoan.maskOf Prefix1590Codec.canonicalCodes).testBit
          (Prefix1590Codec.codeOf (MeasuredCodec5.bitsOf x)) ||
      (MeasuredCodec5.safe FourScratchPrefix.V x &&
        let y := MeasuredCodec5.bitRun FourScratchPrefix.V x
        let v := (([1, 2, 3, 4, 6, 7, 8] : List Nat).zipIdx).foldl
          (fun acc p => if y.testBit p.1 then acc + 2 ^ p.2 else acc) 0
        (StairLoan.maskOf TagPack1542.used7).testBit v)) = true := by
    decide +kernel
  simpa only [StairLoan.testBit_maskOf, hc] using hm

theorem v_in_used7 :
    ∀ x : Fin 1024, x.val.testBit 5 = false → x.val.testBit 9 = false →
      Prefix1590Codec.codeOf (MeasuredCodec5.bitsOf x.val) ∈ Prefix1590Codec.canonicalCodes →
      let y := MeasuredCodec5.bitRun FourScratchPrefix.V x.val
      let v := (([1, 2, 3, 4, 6, 7, 8] : List Nat).zipIdx).foldl
        (fun acc p => if y.testBit p.1 then acc + 2 ^ p.2 else acc) 0
      TagPack1542.used7.contains v = true := by
  intro x h5 h9 hcan
  have hx_mem : x.val ∈ (List.range 1024).filter (fun n => !n.testBit 5 && !n.testBit 9) := by
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr x.isLt, by simp [h5, h9]⟩
  have h := List.all_eq_true.mp v_used7_and_safe_chk x.val hx_mem
  simp only [hcan, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.2

theorem v_safe_canon :
    ∀ x : Fin 1024, x.val.testBit 5 = false → x.val.testBit 9 = false →
      Prefix1590Codec.codeOf (MeasuredCodec5.bitsOf x.val) ∈ Prefix1590Codec.canonicalCodes →
      MeasuredCodec5.safe FourScratchPrefix.V x.val = true := by
  intro x h5 h9 hcan
  have hx_mem : x.val ∈ (List.range 1024).filter (fun n => !n.testBit 5 && !n.testBit 9) := by
    rw [List.mem_filter]
    exact ⟨List.mem_range.mpr x.isLt, by simp [h5, h9]⟩
  have h := List.all_eq_true.mp v_used7_and_safe_chk x.val hx_mem
  simp only [hcan, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h.1

theorem hlab_p0_1542 : ∀ i : Fin 7, Prefix1590.payload0 ⟨i.val + 1, by omega⟩ =
    FourScratchWindow.label (([1, 2, 3, 4, 6, 7, 8] : List Nat)[i.val]'(by simp)) := by
  decide +kernel

theorem odd_cut_tagReady (x : Nat) (hx0 : 0 < x) (hx : x < ECDSAAdd.p)
    (a b record : State)
    (hrel : OddRel P1Life.oddWord P1Life.oddWord a b)
    (hagree : AgreeOutside (Δv 87) b record)
    (hcv : CvX x 87 b.basis record.basis)
    (hwin : StairField2V3Win.WinT x record) :
    StairPacket.WindowFieldView.TagReady (pullIn a) := by
  constructor
  · -- Part 1: `regValue WindowFieldCosts.rest87A (pullIn a).basis < 87`
    have hsub_fp : WindowFieldCosts.rest87A.all (fun q => (futurePayload 87).contains q) = true := by decide +kernel
    have hnot_ry : WindowFieldCosts.rest87A.all (fun q => !(ryWires.contains q)) = true := by decide +kernel
    have hnot_rl : WindowFieldCosts.rest87A.all (fun q => !(restLetters 87).contains q) = true := by decide +kernel
    have hreg_eq : StairCodec.reg (physicalLayout 87).A (StairCodec.bitWidth 87) = WindowFieldCosts.rest87A := by decide +kernel
    have hnodup : WindowFieldCosts.rest87A.Nodup := by decide +kernel
    obtain ⟨_, _, hbits⟩ := hcv
    let z := StairBridgeDomain.realNatState x ECDSAAdd.p (startFor 87)
    let σ := StairBridgeDomain.realSign x ECDSAAdd.p (startFor 87)
    let w := z.u - σ.toNat
    have hdom := StairBridgeDomain.real_codecDomain x ECDSAAdd.p (startFor 87)
      (by decide) hx0 (by decide) (by decide) hx (StairField2V3Unpack.coprime_of_lt x hx0 hx) (by decide)
    have hvpos : 0 < z.v := hdom.2.1
    have hbv : 1 ≤ StairCodec.natBitLength z.v := by
      have hne : z.v ≠ 0 := by omega
      simp [StairCodec.natBitLength, hne]
    have hsum : StairCodec.natBitLength z.u + StairCodec.natBitLength z.v ≤ 87 := by
      simpa [show 512 - startFor 87 = 87 from rfl] using hdom.2.2.2.2.1
    have hwu : w ≤ z.u := Nat.sub_le _ _
    have hbl_lt : StairCodec.natBitLength w < 87 := by
      have hm := StairField2V3Unpack.natBitLength_mono w z.u hwu
      omega
    have hag : ∀ q ∈ WindowFieldCosts.rest87A,
        (pullIn a).basis q = StairCodec.registerBasis WindowFieldCosts.rest87A (StairCodec.natBitLength w) q := by
      intro q hq
      have hnr : q ∉ ryWires := by
        have h1 := List.all_eq_true.mp hnot_ry q hq; simpa using h1
      have hfp : q ∈ futurePayload 87 := List.contains_iff_mem.mp (List.all_eq_true.mp hsub_fp q hq)
      have hnrl : q ∉ restLetters 87 := by
        have h1 := List.all_eq_true.mp hnot_rl q hq; simpa using h1
      have h1 := (pullIn_agreeRY hrel.1).2 q hnr
      have h2 : (pullIn b).basis q = StairField2V3Seg.cmpBits 87 x q := (hbits q hfp).2
      rw [h1, h2]
      simp only [StairField2V3Seg.cmpBits, hreg_eq]
      have hfalse : StairCodec.registerBasis (restLetters 87)
          (StairCodec.compactF 87 w z.v + σ.toNat * 2 ^ (87 - 2)) q = false :=
        StairField2V3Codec.registerBasis_not_mem (restLetters 87) _ q hnrl
      rw [hfalse, Bool.false_or]
    rw [regValue_congr WindowFieldCosts.rest87A (pullIn a).basis _ hag]
    have hreg_val : regValue WindowFieldCosts.rest87A
        (StairCodec.registerBasis WindowFieldCosts.rest87A (StairCodec.natBitLength w)) = StairCodec.natBitLength w := by
      have h7 : WindowFieldCosts.rest87A.length = 7 := by decide
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < 7
      · have hb := Arithmetic.regValue_bit WindowFieldCosts.rest87A i 0
          (StairCodec.registerBasis WindowFieldCosts.rest87A (StairCodec.natBitLength w)) (by omega)
        rw [List.getD_eq_getElem _ _ (by omega),
            StairField2V3Codec.registerBasis_get WindowFieldCosts.rest87A hnodup (StairCodec.natBitLength w) i (by omega)] at hb
        rw [Nat.testBit_eq_decide_div_mod_eq, ← hb]
        cases htb : (StairCodec.natBitLength w).testBit i <;> simp [Nat.testBit_eq_decide_div_mod_eq, htb]
      · have hlt7 : regValue WindowFieldCosts.rest87A
            (StairCodec.registerBasis WindowFieldCosts.rest87A (StairCodec.natBitLength w)) < 2 ^ 7 := by
          rw [← h7]; exact Arithmetic.regValue_lt _ _
        have hlt : regValue WindowFieldCosts.rest87A
            (StairCodec.registerBasis WindowFieldCosts.rest87A (StairCodec.natBitLength w)) < 2 ^ i :=
          lt_of_lt_of_le hlt7 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ i))
        have hlt2 : StairCodec.natBitLength w < 2 ^ i :=
          lt_of_lt_of_le (by omega : StairCodec.natBitLength w < 2 ^ 7)
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ i))
        rw [Nat.testBit_lt_two_pow hlt, Nat.testBit_lt_two_pow hlt2]
    rw [hreg_val]
    exact hbl_lt
  · -- Part 2: `regValue WindowFieldCosts.p0Sites (pullIn a).basis ∈ TagPack1542.used7`
    obtain ⟨s1, _, _, _, _, _, cl, cn, _, _, _, _, pay⟩ := hwin
    have hnot_ry : WindowFieldCosts.p0Sites.all (fun q => !(ryWires.contains q)) = true := by decide +kernel
    have hnot_fp : WindowFieldCosts.p0Sites.all (fun q => !((futurePayload 87).contains q)) = true := by decide +kernel
    have hag_rec : ∀ q ∈ WindowFieldCosts.p0Sites, (pullIn a).basis q = (pullIn record).basis q := by
      intro q hq
      have hnr : q ∉ ryWires := by have h1 := List.all_eq_true.mp hnot_ry q hq; simpa using h1
      have hnf : q ∉ futurePayload 87 := by have h1 := List.all_eq_true.mp hnot_fp q hq; simpa using h1
      have h1 := (pullIn_agreeRY hrel.1).2 q hnr
      have h2 : (pullIn b).basis q = (pullIn record).basis q := by
        change b.basis (fieldPlace q) = record.basis (fieldPlace q)
        apply hagree.2
        intro hm
        simp only [Δv, List.mem_toFinset, List.mem_map] at hm
        obtain ⟨r, hr, heq⟩ := hm
        have qr : r = q := by have := congrArg fieldPlaceInv heq; rwa [inv_fieldPlace, inv_fieldPlace] at this
        exact hnf (qr ▸ hr)
      exact h1.trans h2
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
    have hval_eq : regValue WindowFieldCosts.p0Sites (pullIn a).basis =
        (([1, 2, 3, 4, 6, 7, 8] : List Nat).zipIdx).foldl
          (fun acc p => if (MeasuredCodec5.bitRun FourScratchPrefix.V x10).testBit p.1 then acc + 2 ^ p.2 else acc) 0 := by
      have hbit_i : ∀ i : Fin 7,
          (pullIn a).basis (Prefix1590.payload0 ⟨i.val + 1, by omega⟩) =
          (MeasuredCodec5.bitRun FourScratchPrefix.V x10).testBit (([1, 2, 3, 4, 6, 7, 8] : List Nat)[i.val]'(by simp)) := by
        intro i
        have hm : Prefix1590.payload0 ⟨i.val + 1, by omega⟩ ∈ WindowFieldCosts.p0Sites := by
          simp only [WindowFieldCosts.p0Sites, List.mem_map, List.mem_finRange, true_and]
          exact ⟨i, rfl⟩
        rw [hag_rec _ hm, pay ⟨i.val + 1, by omega⟩ (Nat.succ_ne_zero _), hlab_p0_1542 i]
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

theorem entryCut3_pin_loan_full {s : State} (F : EntryFrame s) (m : List Bool) :
    (∃ record, FrameAt F.x 1 record ∧ AgreeOutside (Δv 87) (run (cut eps 3) m s) record ∧
      CvX F.x 87 (run (cut eps 3) m s).basis record.basis ∧
      StairField2V3Win.WinT F.x record) ∧
    (∀ q ∈ StairSchedule.exclusiveRoles ++ hosts 87, (run (cut eps 3) m s).basis (fieldPlace q) = false) := by
  constructor
  · obtain ⟨Q, step⟩ := ern3 F.x (StairOpenWiring.entryPlans F.x)
    obtain ⟨n, hrel, root, tape, ⟨F0, fx⟩, hreach⟩ := step s s ⟨⟨F, rfl⟩, rfl⟩ m
    have pinned := g_first root F0 tape
    rw [fx] at pinned
    rw [ecut3]
    exact ⟨_, hreach.symm ▸ pinned.1, hrel.1, hrel.2, hreach.symm ▸ pinned.2.2⟩
  · exact cutLoan_helper (d := true)
      (fullEntryCut3Clean (entryClean_of_planR StairOpenWiring.entryPlans StairOpenWiring.half760)) s ⟨F⟩ m

theorem entryCut3_pin_loan {s : State} (F : EntryFrame s) (m : List Bool) :
    (∃ record, FrameAt F.x 1 record ∧ AgreeOutside (Δv 87) (run (cut eps 3) m s) record) ∧
    (∀ q ∈ StairSchedule.exclusiveRoles ++ hosts 87, (run (cut eps 3) m s).basis (fieldPlace q) = false) := by
  obtain ⟨⟨rec, hf, ha, _, _⟩, hl⟩ := entryCut3_pin_loan_full F m
  exact ⟨⟨rec, hf, ha⟩, hl⟩

/-! ## Section 4: Division stock lockstep (`stockOddDivPrefix3`, `stockOddDivHead`) -/

def stockOddDivBeforeGroup : Program :=
  StairSchedule.fieldRename
    (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf true ++
      FourScratchWindow.clearProgram)

def stockOddDivPrefix3 : Program :=
  renameProgram Rolling1588Lifetime.phaseHost (StairSchedule.firstPhase cp) ++
    stockOddDivBeforeGroup

def stockOddDivRawTail : Program :=
  StairSchedule.forwardSegment cp 87 62 425 450 ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 85 5 ++
  StairSchedule.forwardSegment cp 62 47 450 465 ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 23 90 3 ++
  StairSchedule.forwardSegment cp 47 32 465 480 ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 31 93 3 ++
  StairSchedule.forwardSegment cp 32 22 480 490 ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 37 96 2 ++
  StairSchedule.forwardSegment cp 22 12 490 500 ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 42 98 2 ++
  StairSchedule.forwardLast cp

def stockOddDivPre : Program :=
  renameProgram ExteriorPorts.fieldEquiv stockOddDivRawTail ++
    StairSchedule.fieldRename FourScratchWindow.unprefix

def stockOddDivBetween : Program :=
  StairSchedule.hostedX ++ StairSchedule.fieldRename (OddFullPass.P1LifeLoan.entryLowSuffixOdd OddFullPass.P1LifeLoan.hostPlan1542) ++
    StairSchedule.hostedX

def stockOddDivPost : Program :=
  renameProgram Rolling1588Lifetime.phaseHost Stair44Outer.reverseEnd

def stockOddDivHead : Program :=
  ((Stair44Kernel.divLead ++ stockOddDivBeforeGroup) ++
    renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup true 1 84)) ++
  ((((stockOddDivPre ++ StairSchedule.paritySetup) ++ stockOddDivBetween) ++
    StairSchedule.paritySetup) ++ stockOddDivPost)

/-- Construct the matching standard-encoded division input state `tStd` from an odd-word input `tOdd`. -/
def stdOfOdd (tOdd : State) (Y : Fp) : State :=
  ⟨tOdd.phase, fun q =>
    if h : q ∈ fieldR then
      (centerWord (Y / 2)).testBit (q - 2072)
    else tOdd.basis q⟩

def stdOfOdd_spec (hn : (skywalkSharedWires base).Nodup)
    (hlo : History5.HistoryAbove base)
    (ho : ∀ q ∈ [base 2400, base 2409, base 2410], q ∉ skywalkSharedWires base)
    (hf : MixedTranscriptReplayLayout base (base 2400) (base 2409) (base 2410) (mixedTranscriptTape base))
    (x : Nat) (Y : Fp) (hx0 : 0 < x) (hx : x < p) (s tOdd : State)
    (hin : SkywalkArithmeticInput base x Y.val s.basis)
    (hg0 : s.basis (base 2409) = false) (hs0 : s.basis (base 2410) = false)
    (hph : tOdd.phase = s.phase)
    (hsame : ∀ q, q ∉ fieldR → tOdd.basis q = s.basis q)
    (hval : regValue fieldR tOdd.basis = P1Life.oddWord (Y / 2)) :
    PProd (EntryFrame (stdOfOdd tOdd Y)) (AgreeOutsideR tOdd (stdOfOdd tOdd Y)) := by
  let tStd := stdOfOdd tOdd Y
  have hval_std : regValue fieldR tStd.basis = centerWord (Y / 2) := by
    have hlt : centerWord (Y / 2) < 2 ^ 256 := (BalancedField.centerWord_valid (Y / 2)).1
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 256
    · have hlen : fieldR.length = 256 := by simp [fieldR, wireBlock_length]
      have hbit := Arithmetic.regValue_bit fieldR i 0 tStd.basis (by omega)
      have hget : fieldR.getD i 0 = base (2056 + i) := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        simp [fieldR, wireBlock]
      rw [hget] at hbit
      have hmem : base (2056 + i) ∈ fieldR :=
        List.mem_map.mpr ⟨2056 + i, by simp only [List.mem_range'_1]; omega, rfl⟩
      have hsub : base (2056 + i) - 2072 = i := by change (2056 + i) + 16 - 2072 = i; omega
      have htb : tStd.basis (base (2056 + i)) = (centerWord (Y / 2)).testBit i := by
        simp only [tStd, stdOfOdd, dif_pos hmem, hsub]
      rw [htb] at hbit
      rw [Nat.testBit_eq_decide_div_mod_eq, ← hbit]
      cases (centerWord (Y / 2)).testBit i <;> decide
    · have hlen : fieldR.length = 256 := by simp [fieldR, wireBlock_length]
      have hlt1 : regValue fieldR tStd.basis < 2 ^ 256 := hlen ▸ Arithmetic.regValue_lt fieldR tStd.basis
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]
  have hag : AgreeOutsideR tOdd tStd := ⟨rfl, fun q hq => by simp only [tStd, stdOfOdd, dif_neg hq]⟩
  refine ⟨⟨hn, hlo, ho, hf, x, Y, hx0, hx, s, hin, hg0, hs0, hph,
    fun q hq => (hag.2 q hq).symm.trans (hsame q hq), hval_std⟩, hag⟩

/-! ### Section 4b: Division cut-3 and full-head lockstep -/

theorem openS_notFieldR : ∀ q ∈ wires (Stair44Kernel.openS true 409), q ∉ fieldR := by
  have hsub_fwd (n k : Nat) :
      wires (Rolling1588.Integer.forward true 1 n) ⊆
        wires (Rolling1588.Integer.forward true 1 (n + k)) := by
    induction k with
    | zero => exact Finset.Subset.refl _
    | succ k ih =>
      rw [show n + (k + 1) = (n + k) + 1 by omega, Rolling1588.Integer.forward_snoc, wires_append]
      exact ih.trans Finset.subset_union_left
  have h424_508 : wires (Rolling1588TickGap.forward true 1 424) ⊆ wires (Rolling1588.forward true 1 508) := by
    have h1 := Rolling1588TickGap.forward_support true 1 424 (by decide)
    rw [← Rolling1588.Integer.forward_eq_packets] at h1
    have h2 := h1.trans (hsub_fwd 424 84)
    rwa [Rolling1588.Integer.forward_eq_packets] at h2
  have hsub_stack : wires (Rolling1588.forward true 1 508) ⊆ wires (Rolling1588.stackForward true) := by
    simp only [Rolling1588.stackForward, wires_append]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  intro q hq
  have hp : q ∈ skywalkPoolWires base := by
    apply List.mem_toFinset.mp
    apply ParityXExitInverse23Kernel.first_pool true
    simp only [Rolling1588.firstPhase, wires_append, Finset.mem_union]
    simp only [Stair44Kernel.openS, wires_append, Finset.mem_union] at hq
    rcases hq with h1 | h2
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (hsub_stack (h424_508 h2)))
  exact FrontierEntry1591Kernel.pool_away_numerator q hp

theorem firstPack_notFieldR : ∀ q ∈ wires checkpointPrimitives.firstPack, q ∉ fieldR := by
  have h1 : StairWireCheck.allSites notFieldR (renameProgram StairV3Primitives.xRelabel (StairV3Primitives.orient 425)) = true := by decide +kernel
  have h2 : StairWireCheck.allSites notFieldR (renameProgram (OB5.sig 425) (Rolling1588.Integer.packFirst base true 425)) = true := by decide +kernel
  have h3 : StairWireCheck.allSites notFieldR StairPhysicalLayout.phaseBMove = true := by decide +kernel
  have h4 : (StairPhysicalPrimitives.rowSitesL 87).all (fun q => notFieldR (phaseRelabel q)) = true := by decide +kernel
  intro q hq
  simp only [checkpointPrimitives, StairV3Primitives.primitives, StairV3Primitives.firstPack,
    wires_append, Finset.mem_union] at hq
  rcases hq with ((ha | hb) | hc) | hd
  · exact (notFieldR_iff q).mp (StairWireCheck.allSites_sound notFieldR _ h1 q ha)
  · exact (notFieldR_iff q).mp (StairWireCheck.allSites_sound notFieldR _ h2 q hb)
  · exact (notFieldR_iff q).mp (StairWireCheck.allSites_sound notFieldR _ h3 q hc)
  · rw [renameProgram_support] at hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
    exact (notFieldR_iff _).mp (List.all_eq_true.mp h4 w (StairPhysicalPrimitives.pack_rows 87 (by decide) w hw))

theorem firstPhase_cp_notFieldR :
    ∀ q ∈ wires (renameProgram Rolling1588Lifetime.phaseHost (StairSchedule.firstPhase cp)), q ∉ fieldR := by
  intro q hq
  rw [renameProgram_support] at hq
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
  rw [WindowStockHead.shapeD, wires_append, Finset.mem_union] at hw
  have hnw : w ∉ fieldR := hw.elim (openS_notFieldR w) (firstPack_notFieldR w)
  intro hmem
  have hfix := phaseHost_fix_fieldR (Rolling1588Lifetime.phaseHost w) hmem
  exact hnw (Rolling1588Lifetime.phaseHost.injective hfix ▸ hmem)

theorem divLead_eq_firstPhase_odd {tOdd tStd : State} (F : EntryFrame tStd)
    (hag : AgreeOutsideR tOdd tStd) (m : List Bool) :
    run Stair44Kernel.divLead m tOdd =
      run (renameProgram Rolling1588Lifetime.phaseHost (StairSchedule.firstPhase cp)) m tOdd := by
  have hin_std := StairField13V3Clean.entryInput F
  have hin_odd : SkywalkArithmeticInput base F.x (regValue fieldR tOdd.basis) tOdd.basis :=
    FrontierEntry1591Kernel.paired_input F.x (centerWord (F.Y / 2)) tStd tOdd hin_std hag.2
  have hpull_odd : pullState Rolling1588Lifetime.phaseHost tOdd = tOdd := by
    have hpull_std := StairField13V3Clean.pull_phaseHost_entry F
    apply State.extensionality
    · rfl
    · funext q
      by_cases hr : q ∈ fieldR
      · change tOdd.basis (Rolling1588Lifetime.phaseHost q) = tOdd.basis q
        rw [phaseHost_fix_fieldR q hr]
      · have hnr : Rolling1588Lifetime.phaseHost q ∉ fieldR := by
          intro hmem
          have hf := phaseHost_fix_fieldR (Rolling1588Lifetime.phaseHost q) hmem
          exact hr (Rolling1588Lifetime.phaseHost.injective hf ▸ hmem)
        change tOdd.basis (Rolling1588Lifetime.phaseHost q) = tOdd.basis q
        rw [hag.2 _ hnr, hag.2 _ hr]
        exact congrFun (congrArg State.basis hpull_std) q
  apply MappedCompressed.pullState_perm_injective Rolling1588Lifetime.phaseHost
  rw [run_rename _ Rolling1588Lifetime.phaseHost.injective,
      run_rename _ Rolling1588Lifetime.phaseHost.injective,
      hpull_odd, WindowStockHead.shapeD]
  exact Stair44Kernel.with_tail true 409 F.x _ (by decide) F.x_pos F.x_lt F.sharedNodup tOdd hin_odd _ m

theorem fpSup_not_E : ∀ q, StairWireCheck.fpSup q = true → q ∉ E := by
  have h : E.all (fun q => !StairWireCheck.fpSup q) = true := by decide +kernel
  intro q hq hmem
  have := List.all_eq_true.mp h q hmem
  simp [hq] at this

theorem ryWires_not_E : ∀ q ∈ ryWires, q ∉ E := by
  have h : E.all notRY = true := by decide +kernel
  intro q hq hmem
  exact (notRY_iff q).mp (List.all_eq_true.mp h q hmem) hq

theorem fpSup_not_delta87 : ∀ q, StairWireCheck.fpSup q = true → fieldMap q ∉ Δv 87 := by
  have h : (futurePayload 87).all (fun r => !StairWireCheck.fpSup (fmInv (fieldPlace r))) = true := by
    decide +kernel
  intro q hq hmem
  simp only [Δv, List.mem_toFinset, List.mem_map] at hmem
  obtain ⟨r, hr, heq⟩ := hmem
  have hfm : fmInv (fieldPlace r) = q := by rw [heq, fmInv_fieldMap]
  have h1 := List.all_eq_true.mp h r hr
  rw [hfm, hq] at h1; exact Bool.noConfusion h1

theorem ryWires_not_delta87 : ∀ q ∈ ryWires, fieldMap q ∉ Δv 87 := by
  have h : (futurePayload 87).all (fun r => notRY (fmInv (fieldPlace r))) = true := by
    decide +kernel
  intro q hq hmem
  simp only [Δv, List.mem_toFinset, List.mem_map] at hmem
  obtain ⟨r, hr, heq⟩ := hmem
  have hfm : fmInv (fieldPlace r) = q := by rw [heq, fmInv_fieldMap]
  exact (notRY_iff q).mp (hfm ▸ List.all_eq_true.mp h r hr) hq

theorem entryClean_v3_inst : StairField13V3Fresh.EntryClean :=
  entryClean_of_planR StairOpenWiring.entryPlans StairOpenWiring.half760

theorem exitClean_v3_inst (k : Nat) : StairField13V3Fresh.ExitClean k :=
  exitClean_of_planR StairOpenWiring.exitPlans StairOpenWiring.half760 k

theorem firstBefore_eps :
    CutClean EntryPre (cut eps 1) ((StairSchedule.exclusiveRoles ++ hostPlan.firstPacket true).map fieldMap) :=
  entryClean_v3_inst.firstBefore

theorem firstRolesAfter_eps :
    CutClean EntryPre (cut eps 2) (StairSchedule.exclusiveRoles.map fieldMap) :=
  entryClean_v3_inst.firstRolesAfter

theorem groupsBefore_eps (j def_ start len : Nat)
    (h : (j, def_, start, len) ∈ [(3, 0, 1, 84), (5, 13, 85, 5), (7, 22, 90, 3), (9, 30, 93, 3),
        (11, 36, 96, 2), (13, 41, 98, 2), (17, 43, 100, 2)]) :
    CutClean EntryPre (cut eps j)
      ((StairSchedule.exclusiveRoles.drop def_ ++ hostPlan.group true def_ start len).map lowMap) :=
  entryClean_v3_inst.groupsBefore (j, def_, start, len) h

theorem groupsRolesAfter_eps (j def_ start len : Nat)
    (h : (j, def_, start, len) ∈ [(3, 0, 1, 84), (5, 13, 85, 5), (7, 22, 90, 3), (9, 30, 93, 3),
        (11, 36, 96, 2), (13, 41, 98, 2), (17, 43, 100, 2)]) :
    CutClean EntryPre (cut eps (j + 1))
      ((StairSchedule.exclusiveRoles.drop def_).map lowMap) :=
  entryClean_v3_inst.groupsRolesAfter (j, def_, start, len) h

theorem div_piece1_rel {tOdd tStd : State} (F : EntryFrame tStd)
    (hag0 : AgreeOutsideR tOdd tStd) (hR0 : regValue fieldR tOdd.basis = P1Life.oddWord (F.Y / 2))
    (m0 m1 : List Bool) :
    OddRel P1Life.oddWord P1Life.oddWord
      (run (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf true)) m1
        (run (renameProgram Rolling1588Lifetime.phaseHost (StairSchedule.firstPhase cp)) m0 tOdd))
      (run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket true)) m1
        (run (cut eps 1) m0 tStd)) := by
  have he1 : cut eps 1 = renameProgram Rolling1588Lifetime.phaseHost (StairSchedule.firstPhase cp) := by
    rw [cut_succ eps 0 (eL 0 (by decide)), cut_zero, e0_L, List.nil_append]
  have hag1_raw : AgreeOutsideR
      (run (renameProgram Rolling1588Lifetime.phaseHost (StairSchedule.firstPhase cp)) m0 tOdd)
      (run (cut eps 1) m0 tStd) := by
    rw [he1]
    exact agreeOutsideR_disjoint (renameProgram Rolling1588Lifetime.phaseHost (StairSchedule.firstPhase cp))
      firstPhase_cp_notFieldR hag0 m0
  have hR1_raw : regValue fieldR
      (run (renameProgram Rolling1588Lifetime.phaseHost (StairSchedule.firstPhase cp)) m0 tOdd).basis =
      P1Life.oddWord (F.Y / 2) :=
    (regValue_run_disjoint_R _ firstPhase_cp_notFieldR m0 tOdd).trans hR0
  have hb1_R_raw : regValue fieldR (run (cut eps 1) m0 tStd).basis = centerWord (F.Y / 2) := by
    rw [he1]
    exact (regValue_run_disjoint_R _ firstPhase_cp_notFieldR m0 tStd).trans F.numerator
  have hcleanIn_raw : ∀ q ∈ (StairSchedule.exclusiveRoles ++ hostPlan.firstPacket true).map fieldMap,
      (run (cut eps 1) m0 tStd).basis q = false :=
    firstBefore_eps tStd ⟨F⟩ m0
  have hcleanOut_raw : ∀ q ∈ StairSchedule.exclusiveRoles.map fieldMap,
      (run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket true)) m1 (run (cut eps 1) m0 tStd)).basis q = false :=
    cleanCut_after firstRolesAfter_eps
      (by rw [cut_succ eps 1 (eL 1 (by decide)), e1_L]) tStd ⟨F⟩ m0 m1
  -- Abstract `a1` and `b1` as opaque `State` variables so the kernel never unfolds `run`!
  obtain ⟨a1, ha1⟩ : ∃ s, run (renameProgram Rolling1588Lifetime.phaseHost (StairSchedule.firstPhase cp)) m0 tOdd = s := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ s, run (cut eps 1) m0 tStd = s := ⟨_, rfl⟩
  rw [ha1] at hag1_raw hR1_raw ⊢
  rw [hb1] at hag1_raw hb1_R_raw hcleanIn_raw hcleanOut_raw ⊢
  -- Relate `b1` to `run R0 mpR root` via `ern1`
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
    rw [← hr0, R0_eq, run_append, first_phase_hosted true Froot.sharedNodup Froot.historyAbove Froot.x _ Froot.x_pos Froot.x_lt root mp actual_r, hv]
  have code := Rolling1588Frame.field_special_at orig_r.basis (Froot.Y / 2) 0 v 511 (by simp) frameA_r
  have in511 : v.basis (base 511) = true :=
    (by rw [sig511_511] at code; exact code : v.basis (base 511) = orig_r.basis (base 511)).trans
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
  have hYeq : Froot.Y / 2 = F.Y / 2 := by
    have hb1_R_fv : regValue fieldR b1.basis = centerWord (Froot.Y / 2) := by
      rw [← pullState_fieldMap_regValue_R]
      exact (regValue_congr _ _ _ (fun q hq => hpb_ry q ((mem_ryWires_iff q).mpr (Or.inl hq)))).trans hv_vals.1
    exact centerWord_injective (hb1_R_fv.symm.trans hb1_R_raw)
  have ha1_Y0 : regValue fieldY a1.basis = 0 := by
    have hb1_Y0 : regValue fieldY b1.basis = 0 := by
      rw [← pullState_fieldMap_regValue_Y]
      have hvy := hv_vals.2
      rw [HalfField.centerWord_zero] at hvy
      exact (regValue_congr _ _ _ (fun q hq => hpb_ry q ((mem_ryWires_iff q).mpr (Or.inr hq)))).trans hvy
    exact (regValue_congr _ _ _ (fun q hq => hag1_raw.2 q (fun hr => fieldR_disjoint_fieldY q hr hq))).trans hb1_Y0
  have hfp := firstPacketOdd_step true true origin' ctx' en' Froot.x Froot.x_lt trace' (Froot.Y / 2) 0
    ⟨fun h => absurd h (by decide), fun _ => rfl⟩ a1 b1 (force v) m1
    (agreeRY_of_agreeOutsideR hag1_raw) input' hpb_fp hpb_ry (by rw [hYeq]; exact hR1_raw)
    (by simp [JointOdd1588.firstYIn, HalfField.centerWord_zero, ha1_Y0]) hcleanIn_raw hcleanOut_raw
  exact oddRel_of_agreeRY_values _ _ hfp.1 hfp.2.2.2.1 hfp.2.2.2.2 hfp.2.1 hfp.2.2.1

/-- Cut-3 deliverable for Division: relates `stockOddDivPrefix3` (pieces 0–2) against
`ExteriorEntryCut.stockPrefix` (cut 3 of `entryPieces`) with `OddRel`, `OCut 1`, and `Loan`. -/
theorem stockOddDiv_cut3 {tOdd tStd : State} (F : EntryFrame tStd)
    (hag0 : AgreeOutsideR tOdd tStd) (hR0 : regValue fieldR tOdd.basis = P1Life.oddWord (F.Y / 2))
    (m : List Bool) :
    let a3 := run stockOddDivPrefix3 m tOdd
    (∃ n, OddRel P1Life.oddWord P1Life.oddWord a3 (run (cut eps 3) n tStd)) ∧
    (∃ origin, FrontierReplay1591.Context origin ∧ origin (base 2400) = true ∧
      TraceOK F.x origin ∧ WindowFieldView.OCut 1 origin (pullIn a3) ∧
      StairPacket.WindowFieldView.TagReady (pullIn a3)) := by
  intro a3
  let m0 := m.take (measurementCount (renameProgram Rolling1588Lifetime.phaseHost (StairSchedule.firstPhase cp)))
  let mRest := m.drop (measurementCount (renameProgram Rolling1588Lifetime.phaseHost (StairSchedule.firstPhase cp)))
  let m1 := mRest.take (measurementCount (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf true)))
  let m2 := mRest.drop (measurementCount (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf true)))
  have ha3_eq : a3 = run (StairSchedule.fieldRename FourScratchWindow.clearProgram) m2
      (run (StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf true)) m1
        (run (renameProgram Rolling1588Lifetime.phaseHost (StairSchedule.firstPhase cp)) m0 tOdd)) := by
    simp only [a3, stockOddDivPrefix3, stockOddDivBeforeGroup, fieldRename_append, run_append, m0, mRest, m1, m2]
  let n2 := WindowFieldJourney.joinTapes (cut eps 1) m0 m1
  let n3 := WindowFieldJourney.joinTapes (cut eps 2) n2 m2
  have hb3_eq : run (cut eps 3) n3 tStd =
      run (StairSchedule.fieldRename FourScratchWindow.clearProgram) m2
        (run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket true)) m1
          (run (cut eps 1) m0 tStd)) := by
    have hc2 : cut eps 2 = cut eps 1 ++ StairSchedule.fieldRename (Rolling1588.placedFirstPacket true) := by
      rw [cut_succ eps 1 (eL 1 (by decide)), e1_L]
    have hc3 : cut eps 3 = cut eps 2 ++ StairSchedule.fieldRename FourScratchWindow.clearProgram := by
      rw [cut_succ eps 2 (eL 2 (by decide)), e2_L]
    rw [hc3, WindowFieldJourney.joined, hc2, WindowFieldJourney.joined]
  have hrel2 := div_piece1_rel F hag0 hR0 m0 m1
  have hrel3 : OddRel P1Life.oddWord P1Life.oddWord a3 (run (cut eps 3) n3 tStd) := by
    rw [ha3_eq, hb3_eq]
    exact oddRel_disjoint _ (disjoint_ryWires_fieldRename clearProgram_notRY) hrel2 m2
  obtain ⟨⟨record, hframe, hagree, hcv, hwin⟩, hloan⟩ := entryCut3_pin_loan_full F n3
  obtain ⟨origin, ctx, en, tr, ocut⟩ :=
    odd_cut_ocut 1 (by decide) (by decide) F.x a3 (run (cut eps 3) n3 tStd) record hrel3 hframe hagree hloan
  exact ⟨⟨n3, hrel3⟩, origin, ctx, en, tr, ocut,
    odd_cut_tagReady F.x F.x_pos F.x_lt a3 (run (cut eps 3) n3 tStd) record hrel3 hagree hcv hwin⟩

theorem groupsPayload_add_true (origin : BasisState) (j a b : Nat) (V : Fp × Fp) :
    Replay5.groupsPayload true origin (j + a) b (Replay5.groupsPayload true origin j a V) =
      Replay5.groupsPayload true origin j (a + b) V := by
  induction a generalizing j V with
  | zero => simp [Replay5.groupsPayload, PacketSequence.payload]
  | succ a ih =>
    simp only [Replay5.groupsPayload, PacketSequence.payload, if_true] at ih ⊢
    have := ih (j + 1) (CompressedFieldSupport.directionalPayload false
      (mixedTranscriptControls origin (base 2400) (Replay5.letters j)) V)
    rw [show j + (a + 1) = j + 1 + a by omega, show (a + 1) + b = (a + b) + 1 by omega]
    simpa only [PacketSequence.payload, if_true] using this

def CutPay (origin : BasisState) (V0 : Fp × Fp) (c : Nat) (t : State) : Prop :=
  ∃ s : State,
    Rolling1588.CutFrame c origin (Replay5.groupsPayload true origin 1 (c - 1) V0).1
      (Replay5.groupsPayload true origin 1 (c - 1) V0).2 (pullState (OB5.sig 511) s) ∧
    ∀ q, Off q → (pullIn t).basis q = s.basis q

theorem cutPay_step (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (en : origin (base 2400) = true) (V0 : Fp × Fp) (j n j' : Nat)
    (hj : 1 ≤ j) (hb : j + n ≤ 102) (hj' : j + n = j') (t : State) (h : CutPay origin V0 j t) (m : List Bool) :
    CutPay origin V0 j' (run (grp j n) m t) := by
  subst hj'
  obtain ⟨s, hcut, hag⟩ := h
  have tri := Rolling1588.groups_cut_frame true j n hj hb origin ctx en _ _
    (pullState (OB5.sig 511) s) m hcut
  have hpay : Replay5.groupsPayload true origin j n (Replay5.groupsPayload true origin 1 (j - 1) V0) =
      Replay5.groupsPayload true origin 1 (j + n - 1) V0 := by
    have h1 : 1 + (j - 1) = j := by omega
    have h2 : (j - 1) + n = j + n - 1 := by omega
    rw [← h2, ← groupsPayload_add_true origin 1 (j - 1) n V0, h1]
  refine ⟨run (renameProgram (OB5.sig 511) (Rolling1588.groups true j n)) m s, ?_, ?_⟩
  · rw [StairField2V3Packet.sig_conj,
        StairReplay.pullState_involutive (OB5.sig 511) (OB5.sig_invol 511 (by decide)), ← hpay]
    exact tri.2
  · intro q hq
    unfold grp; rw [pullIn_liftF]
    exact run_agree_offP _ (groups_off j n hj hb) _ _ m hag q hq

/-- Explicit frame at division cut 18 (`run (R6 ++ grp 100 2) m tStd`) with exact `endPayload.1 = Y`! -/
theorem div_cut18_frame_inner {tStd : State} (F : EntryFrame tStd) (mp mS mF mTail : List Bool) :
    ∃ (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
      (en : origin (base 2400) = true) (X Y : Fp) (s102 : State),
      (Replay5.endPayload true origin (X, Y)).1 = Y ∧
      Rolling1588Frame.EncodedFieldFrame false origin X Y s102 ∧
      (∀ q, Off q → (pullIn (run ((((((grp 1 84 ++ grp 85 5) ++ grp 90 3) ++ grp 93 3) ++ grp 96 2) ++ grp 98 2) ++ grp 100 2) mTail
        (run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket true ++ FourScratchWindow.clearProgram)) mF
          (run (StairSchedule.paritySetup ++ StairSchedule.hostedX) mS
            (run (Rolling1588.firstPhase true) mp tStd))))).basis q = s102.basis q) := by
  have actual := FrontierEntry1591Kernel.paired_input F.x F.Y.val F.source tStd F.input F.outsideNumerator
  obtain ⟨orig, facts, legal, frames⟩ := Rolling1588Lifetime.entry_first_prepared
    F.sharedNodup F.historyAbove F.selectorsAway F.x F.Y F.x_pos F.x_lt F.source tStd mp
    F.input F.phase F.outsideNumerator F.numerator
  have ctx := Rolling1588Lifetime.prepared_context F.sharedNodup F.selectorsAway
    F.transcript F.x F.Y F.source orig facts legal F.selectorG_zero F.selectorS_zero
  have bits := Rolling1588Lifetime.first_clean true F.sharedNodup F.historyAbove F.x _ F.x_pos F.x_lt tStd mp actual
  have work := Rolling1588Lifetime.first_work_zero true F.sharedNodup F.x _ tStd mp actual
  have parity := Rolling1588Lifetime.first_parity true F.sharedNodup F.historyAbove F.x _ F.x_pos F.x_lt tStd mp actual
  have frameA := frames true
  rw [lf_eq] at frameA bits work parity
  obtain ⟨v, hv⟩ : ∃ v : State, run (Rolling1588.firstPhase true) mp tStd = v := ⟨_, rfl⟩
  rw [hv] at frameA bits work parity ⊢
  have code := Rolling1588Frame.field_special_at orig.basis (F.Y / 2) 0 v 511 (by simp) frameA
  have in511 : v.basis (base 511) = true :=
    (by rw [sig511_511] at code; exact code : v.basis (base 511) = orig.basis (base 511)).trans
      (trace_last F.x F.x_pos F.x_lt orig.basis facts.trace)
  have in1542 : v.basis (base 1542) = false := bits _ (by simp [FrontierEntry1591Native.workSites])
  have flags := field_flags orig.basis ctx (F.Y / 2) 0 v frameA
  let origin' := writeBit orig.basis (base 2400) true
  have ctx' := FrontierEntry1591.context_control_set orig.basis ctx true
  have trace' : skywalkTapeControls origin' (skywalkSharedTape base) =
      SkywalkTrace.trace 512 (SkywalkRails.encode false false (F.x : Int) (p : Int)) := by
    rw [FrontierEntry1591.trace_control_set]; exact facts.trace
  have input' := Rolling1588.frame_control_set orig.basis (F.Y / 2) 0 v true frameA
  have en' : origin' (base 2400) = true := by simp [origin', writeBit]
  have first := Rolling1588.placedFirstPacket_frame true true origin' ctx' en' F.x F.x_lt
    trace' (F.Y / 2) 0 ⟨fun h => absurd h (by decide), fun _ => rfl⟩ (force v)
    (mF.take (measurementCount (Rolling1588.placedFirstPacket true))) input'
  have agreeY := run_agree_off _ firstPacket_avoidE _ (force v)
    (mF.take (measurementCount (Rolling1588.placedFirstPacket true)))
    (hosted_agree_force v flags.1 in511 flags.2 in1542 work parity mS)
  obtain ⟨s1, hs1⟩ : ∃ s1 : State,
      run (Rolling1588.placedFirstPacket true) (mF.take (measurementCount (Rolling1588.placedFirstPacket true))) (force v) = s1 := ⟨_, rfl⟩
  rw [hs1] at first agreeY
  have codes := Rolling1588.field_prefix_codes origin' ctx' _ _ s1 first.2 F.x F.x_pos F.x_lt trace'
  have clean := FourScratchWindow.field_clean origin' ctx' _ _ s1 first.2 codes.1 codes.2.1
  have z768 := Rolling1588.field_768_zero origin' ctx' _ _ s1 first.2
  have hag_s1 : ∀ q, Off q → (pullIn (run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket true ++
      FourScratchWindow.clearProgram)) mF (run (StairSchedule.paritySetup ++ StairSchedule.hostedX) mS v))).basis q = s1.basis q := by
    intro q hq
    rw [field_pullIn, run_append (Rolling1588.placedFirstPacket true)]
    exact window_agree _ s1 _ agreeY clean codes.2.2 z768 q hq.1 hq.2
  obtain ⟨V0, hV0⟩ : ∃ V0 : Fp × Fp, Replay5.firstPayload true origin' (F.Y / 2, 0) = V0 := ⟨_, rfl⟩
  have hfirst_v0 : Rolling1588Frame.EncodedFieldFrame true origin' V0.1 V0.2 s1 := by
    rw [← hV0]; exact first.2
  have hcp1 : CutPay origin' V0 1 (run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket true ++
      FourScratchWindow.clearProgram)) mF (run (StairSchedule.paritySetup ++ StairSchedule.hostedX) mS v)) :=
    ⟨s1, (Rolling1588.cutFrame_one origin' V0.1 V0.2 (pullState (OB5.sig 511) s1)).mpr hfirst_v0, hag_s1⟩
  have hcp_chain (u1 : State) (m1 m2 m3 m4 m5 m6 m7 : List Bool) (h1 : CutPay origin' V0 1 u1) :
      CutPay origin' V0 102
        (run (grp 100 2) m7 (run (grp 98 2) m6 (run (grp 96 2) m5 (run (grp 93 3) m4
          (run (grp 90 3) m3 (run (grp 85 5) m2 (run (grp 1 84) m1 u1))))))) := by
    have h2 := cutPay_step origin' ctx' en' V0 1 84 85 (by decide) (by decide) rfl u1 h1 m1
    have h3 := cutPay_step origin' ctx' en' V0 85 5 90 (by decide) (by decide) rfl _ h2 m2
    have h4 := cutPay_step origin' ctx' en' V0 90 3 93 (by decide) (by decide) rfl _ h3 m3
    have h5 := cutPay_step origin' ctx' en' V0 93 3 96 (by decide) (by decide) rfl _ h4 m4
    have h6 := cutPay_step origin' ctx' en' V0 96 2 98 (by decide) (by decide) rfl _ h5 m5
    have h7 := cutPay_step origin' ctx' en' V0 98 2 100 (by decide) (by decide) rfl _ h6 m6
    exact cutPay_step origin' ctx' en' V0 100 2 102 (by decide) (by decide) rfl _ h7 m7
  rw [run_append, run_append, run_append, run_append, run_append, run_append]
  obtain ⟨s8, hc8, ha8⟩ := hcp_chain _ _ _ _ _ _ _ _ hcp1
  have hpay := Replay5.forward_payload origin' F.x (F.Y / 2) F.x_pos F.x_lt trace'
  rw [hV0] at hpay
  obtain ⟨V, hV⟩ : ∃ V : Fp × Fp, Replay5.groupsPayload true origin' 1 101 V0 = V := ⟨_, rfl⟩
  rw [show (102 - 1 : Nat) = 101 from rfl, hV] at hc8
  rw [hV] at hpay
  have hend : (Replay5.endPayload true origin' V).1 = V.2 := by
    have h1 := congrArg Prod.fst hpay
    have h2 := congrArg Prod.snd hpay
    have hsnd : (Replay5.endPayload true origin' V).2 = V.2 := by simp [Replay5.endPayload]
    exact h1.trans (h2.symm.trans hsnd)
  exact ⟨origin', ctx', en', V.1, V.2, s8, hend,
    (Rolling1588.cutFrame_end origin' V.1 V.2 (pullState (OB5.sig 511) s8)).mp hc8, ha8⟩

theorem div_cut18_frame {tStd : State} (F : EntryFrame tStd) (m : List Bool) :
    ∃ (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
      (en : origin (base 2400) = true) (X Y : Fp) (s102 : State),
      (Replay5.endPayload true origin (X, Y)).1 = Y ∧
      Rolling1588Frame.EncodedFieldFrame false origin X Y s102 ∧
      (∀ q, Off q → (pullIn (run (R6 ++ grp 100 2) m tStd)).basis q = s102.basis q) := by
  have hshape : R6 ++ grp 100 2 =
      ((renameProgram Rolling1588Lifetime.phaseHost (Rolling1588TickGap.firstPhase true) ++
        (StairSchedule.paritySetup ++ StairSchedule.hostedX)) ++
        StairSchedule.fieldRename (Rolling1588.placedFirstPacket true ++ FourScratchWindow.clearProgram)) ++
      ((((((grp 1 84 ++ grp 85 5) ++ grp 90 3) ++ grp 93 3) ++ grp 96 2) ++ grp 98 2) ++ grp 100 2) := by
    simp only [R6, R5, R4, R3, R2, R1, R0_shape, List.append_assoc]
  rw [hshape,
      run_append ((renameProgram Rolling1588Lifetime.phaseHost (Rolling1588TickGap.firstPhase true) ++
        (StairSchedule.paritySetup ++ StairSchedule.hostedX)) ++
        StairSchedule.fieldRename (Rolling1588.placedFirstPacket true ++ FourScratchWindow.clearProgram)),
      run_append (renameProgram Rolling1588Lifetime.phaseHost (Rolling1588TickGap.firstPhase true) ++
        (StairSchedule.paritySetup ++ StairSchedule.hostedX)),
      run_append (renameProgram Rolling1588Lifetime.phaseHost (Rolling1588TickGap.firstPhase true)),
      first_phase_hosted true F.sharedNodup F.historyAbove F.x _ F.x_pos F.x_lt tStd _
        (FrontierEntry1591Kernel.paired_input F.x F.Y.val F.source tStd F.input F.outsideNumerator)]
  exact div_cut18_frame_inner F _ _ _ _

/-! ## Packet-cut rows on the odd division head -/

/-- The unlifted run of `P` on `pullIn s` reads a wire `q` where the lifted run reads `fieldPlace q`. -/
theorem run_pullIn_basis (P : Program) (m : List Bool) (s : State) (q : Wire) :
    (run P m (pullIn s)).basis q = (run (liftF P) m s).basis (fieldPlace q) := by
  rw [liftF_run]
  show _ = (run P m (pullIn s)).basis (fieldPlaceInv (fieldPlace q))
  rw [inv_fieldPlace]

/-- States that agree outside `ryWires` still agree, after a program whose lift avoids `ryWires`, on every wire
that lifts outside `ryWires`. -/
theorem pullIn_agree {a b : State} (h : AgreeRY a b) (P : Program)
    (hP : ∀ q ∈ wires (liftF P), q ∉ ryWires) (m : List Bool) (q : Wire) (hq : fieldPlace q ∉ ryWires) :
    (run P m (pullIn a)).basis q = (run P m (pullIn b)).basis q := by
  rw [run_pullIn_basis, run_pullIn_basis]
  exact (agreeRY_disjoint (liftF P) hP h m).2 _ hq

theorem oddRowCut1 {tStd : State} (F : EntryFrame tStd) (u : List Bool) (a : State)
    (hag : AgreeRY a (run (cut eps 4) u tStd)) (m : List Bool) :
    ∃ m', run (liftF (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4)) m a =
      run (liftF (StairSchedule.forwardSegment cp 87 62 425 450 ++
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 85 (4 + 1))) m' a := by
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
  obtain ⟨m', h⟩ := PackCutEntryChain.rowCutOdd1 F.x (StairOpenWiring.entryPlans F.x)
    (StairLoanField7RR.entryReachTransportR_best StairOpenWiring.half760 F.x)
    StairLoanField7Transport.entryGroupSub_best
    (StairField13V3.entrySlotsClean_of _ _ _ (StairField13V3.entrySlots_of_v3 (StairField13V3.entrySlotsV3_of_parts
      (StairField13V3Fresh.entryParts_of_clean
        (StairField13V3Clean.entryClean_of_planR StairOpenWiring.entryPlans StairOpenWiring.half760))))) tStd ⟨F, rfl⟩ u a
    (fun t1 jj => by rw [hH]; exact pullIn_agree hag _ hP t1 _ (hq jj)) m
  exact ⟨m', by rw [liftF_run, liftF_run, h]⟩

theorem oddRowCut2 {tStd : State} (F : EntryFrame tStd) (u : List Bool) (a : State)
    (hag : AgreeRY a (run (cut eps 6) u tStd)) (m : List Bool) :
    ∃ m', run (liftF (PackCutOdd.cutRowOdd 62 47 450 465 23 90 2)) m a =
      run (liftF (StairSchedule.forwardSegment cp 62 47 450 465 ++
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 23 90 (2 + 1))) m' a := by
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
  obtain ⟨m', h⟩ := PackCutEntryChain.rowCutOdd2 F.x (StairOpenWiring.entryPlans F.x)
    (StairLoanField7RR.entryReachTransportR_best StairOpenWiring.half760 F.x)
    StairLoanField7Transport.entryGroupSub_best
    (StairField13V3.entrySlotsClean_of _ _ _ (StairField13V3.entrySlots_of_v3 (StairField13V3.entrySlotsV3_of_parts
      (StairField13V3Fresh.entryParts_of_clean
        (StairField13V3Clean.entryClean_of_planR StairOpenWiring.entryPlans StairOpenWiring.half760))))) tStd ⟨F, rfl⟩ u a
    (fun t1 jj => by rw [hH]; exact pullIn_agree hag _ hP t1 _ (hq jj)) m
  exact ⟨m', by rw [liftF_run, liftF_run, h]⟩

theorem oddRowCut3 {tStd : State} (F : EntryFrame tStd) (u : List Bool) (a : State)
    (hag : AgreeRY a (run (cut eps 8) u tStd)) (m : List Bool) :
    ∃ m', run (liftF (PackCutOdd.cutRowOdd 47 32 465 480 31 93 2)) m a =
      run (liftF (StairSchedule.forwardSegment cp 47 32 465 480 ++
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 31 93 (2 + 1))) m' a := by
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
  obtain ⟨m', h⟩ := PackCutEntryChain.rowCutOdd3 F.x (StairOpenWiring.entryPlans F.x)
    (StairLoanField7RR.entryReachTransportR_best StairOpenWiring.half760 F.x)
    StairLoanField7Transport.entryGroupSub_best
    (StairField13V3.entrySlotsClean_of _ _ _ (StairField13V3.entrySlots_of_v3 (StairField13V3.entrySlotsV3_of_parts
      (StairField13V3Fresh.entryParts_of_clean
        (StairField13V3Clean.entryClean_of_planR StairOpenWiring.entryPlans StairOpenWiring.half760))))) tStd ⟨F, rfl⟩ u a
    (fun t1 jj => by rw [hH]; exact pullIn_agree hag _ hP t1 _ (hq jj)) m
  exact ⟨m', by rw [liftF_run, liftF_run, h]⟩

theorem oddRowCut4 {tStd : State} (F : EntryFrame tStd) (u : List Bool) (a : State)
    (hag : AgreeRY a (run (cut eps 10) u tStd)) (m : List Bool) :
    ∃ m', run (liftF (PackCutOdd.cutRowOdd 32 22 480 490 37 96 1)) m a =
      run (liftF (StairSchedule.forwardSegment cp 32 22 480 490 ++
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 37 96 (1 + 1))) m' a := by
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
  obtain ⟨m', h⟩ := PackCutEntryChain.rowCutOdd4 F.x (StairOpenWiring.entryPlans F.x)
    (StairLoanField7RR.entryReachTransportR_best StairOpenWiring.half760 F.x)
    StairLoanField7Transport.entryGroupSub_best
    (StairField13V3.entrySlotsClean_of _ _ _ (StairField13V3.entrySlots_of_v3 (StairField13V3.entrySlotsV3_of_parts
      (StairField13V3Fresh.entryParts_of_clean
        (StairField13V3Clean.entryClean_of_planR StairOpenWiring.entryPlans StairOpenWiring.half760))))) tStd ⟨F, rfl⟩ u a
    (fun t1 jj => by rw [hH]; exact pullIn_agree hag _ hP t1 _ (hq jj)) m
  exact ⟨m', by rw [liftF_run, liftF_run, h]⟩

theorem oddRowCut5 {tStd : State} (F : EntryFrame tStd) (u : List Bool) (a : State)
    (hag : AgreeRY a (run (cut eps 12) u tStd)) (m : List Bool) :
    ∃ m', run (liftF (PackCutOdd.cutRowOdd 22 12 490 500 42 98 1)) m a =
      run (liftF (StairSchedule.forwardSegment cp 22 12 490 500 ++
        OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 42 98 (1 + 1))) m' a := by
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
  obtain ⟨m', h⟩ := PackCutEntryChain.rowCutOdd5 F.x (StairOpenWiring.entryPlans F.x)
    (StairLoanField7RR.entryReachTransportR_best StairOpenWiring.half760 F.x)
    StairLoanField7Transport.entryGroupSub_best
    (StairField13V3.entrySlotsClean_of _ _ _ (StairField13V3.entrySlots_of_v3 (StairField13V3.entrySlotsV3_of_parts
      (StairField13V3Fresh.entryParts_of_clean
        (StairField13V3Clean.entryClean_of_planR StairOpenWiring.entryPlans StairOpenWiring.half760))))) tStd ⟨F, rfl⟩ u a
    (fun t1 jj => by rw [hH]; exact pullIn_agree hag _ hP t1 _ (hq jj)) m
  exact ⟨m', by rw [liftF_run, liftF_run, h]⟩


/-- The odd division field's rows with the five packet-cut rows. -/
def stockOddDivRawTailCut : Program :=
  PackCutOdd.cutRowOdd 87 62 425 450 14 85 4 ++ (PackCutOdd.cutRowOdd 62 47 450 465 23 90 2 ++ (PackCutOdd.cutRowOdd 47 32 465 480 31 93 2 ++ (PackCutOdd.cutRowOdd 32 22 480 490 37 96 1 ++ (PackCutOdd.cutRowOdd 22 12 490 500 42 98 1 ++ StairSchedule.forwardLast cp))))

def stockOddDivPreCut : Program :=
  renameProgram ExteriorPorts.fieldEquiv stockOddDivRawTailCut ++
    StairSchedule.fieldRename FourScratchWindow.unprefix

def stockOddDivHeadCut : Program :=
  ((Stair44Kernel.divLead ++ stockOddDivBeforeGroup) ++
    renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup true 1 84)) ++
  ((((stockOddDivPreCut ++ StairSchedule.paritySetup) ++ stockOddDivBetween) ++
    StairSchedule.paritySetup) ++ stockOddDivPost)

end ECDSAAdd.Entrant.OddStockLockstep

end

end

/-! ## PACK-CUT odd exit: the last packet's letters before its closing `ep`, and the row cut (late) -/

section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace ECDSAAdd.Entrant.PackCutOddExit
open ECDSAAdd Arithmetic MappedCompressed Secp256k1 BalancedField


/-- The odd exit packet head takes the packet's A-code frame to the stage-2 code frame followed by `twist`. -/
theorem oddHeadF_frame (d j : Nat) (hd : d ≤ 44) (hj : j < 102)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400) = true) (X Y : Fp) :
    Rolling1588.StateTriple
      (RouteA.Rolling1588.CodeFrame P1Life.oddWord P1Life.oddWord
        (Rolling1588.codeEncodeAt false (History5.historyMap base (5 * j))) origin X Y)
      (oddHeadF d j)
      (fun state => ∃ X' Y' : Fp, RouteA.Rolling1588.CodeFrame P1Life.oddWord P1Life.oddWord
        (Rolling1588.stageCodeAt false 2 (History5.historyMap base (5 * j)) ++
          Rolling1588.onPacket j ParityCodec5New.twist) origin X' Y' state) := by
  have hlaw := OddFullPassBridge.half760OddLoan_law d false hd
  have hsup := OddFullPassBridge.half760OddLoan_support d false hd
  let Frame (k : Nat) (V : Fp × Fp) :=
    RouteA.Rolling1588.CodeFrame P1Life.oddWord P1Life.oddWord
      (Rolling1588.stageCodeAt false k (History5.historyMap base (5 * j))) origin V.1 V.2
  have opening (V : Fp × Fp) : Rolling1588.StateTriple
      (RouteA.Rolling1588.CodeFrame P1Life.oddWord P1Life.oddWord
        (Rolling1588.codeEncodeAt false (History5.historyMap base (5 * j))) origin V.1 V.2)
      (Rolling1588.onPacket j Rolling1588.stageOpen) (Frame 0 V) :=
    fun s r h => RouteA.Rolling1588.regular_open_frame P1Life.oddWord P1Life.oddWord false j hj origin ctx
      V.1 V.2 s r h
  have step (k logical physical : Nat) (hk : k < 3)
      (used : (logical, physical) ∈ Rolling1588.activeSlots false k) (V : Fp × Fp) :
      ∃ W : Fp × Fp, Rolling1588.StateTriple (Frame k V) (RouteA.Rolling1588.cellWith false (OddFullPass.P1LifeLoan.half760OddLoan d false) j physical 2)
        (Frame k W) :=
    ⟨_, fun s r h => RouteA.Rolling1588.regular_cellWith_frame (OddFullPass.P1LifeLoan.half760OddLoan d false) false P1Life.oddWord P1Life.oddWord hlaw hsup
        j k logical physical hj hk used origin ctx enabled V.1 V.2 s r h⟩
  have transfer (k : Nat) (hk : k < 2) (V : Fp × Fp) :
      Rolling1588.StateTriple (Frame k V) (Rolling1588.onPacket j (Rolling1588.stageTransition false k))
        (Frame (k + 1) V) :=
    fun s r h => RouteA.Rolling1588.regular_transition_frame P1Life.oddWord P1Life.oddWord false j k hj hk
      origin ctx V.1 V.2 s r h
  obtain ⟨V1, s1⟩ := step 0 4 4 (by decide) (by decide) (X, Y)
  obtain ⟨V2, s2⟩ := step 1 3 3 (by decide) (by decide) V1
  obtain ⟨V3, s3⟩ := step 1 2 4 (by decide) (by decide) V2
  obtain ⟨V4, s4⟩ := step 2 1 4 (by decide) (by decide) V3
  obtain ⟨V5, s5⟩ := step 2 0 3 (by decide) (by decide) V4
  have result := (opening (X, Y)).seq (s1.seq ((transfer 0 (by decide) V1).seq (s2.seq (s3.seq
    ((transfer 1 (by decide) V3).seq (s4.seq (s5.seq (twist_frame j _ origin V5.1 V5.2))))))))
  have hprog : Rolling1588.onPacket j Rolling1588.stageOpen ++ (RouteA.Rolling1588.cellWith false (OddFullPass.P1LifeLoan.half760OddLoan d false) j 4 2 ++
      (Rolling1588.onPacket j (Rolling1588.stageTransition false 0) ++ (RouteA.Rolling1588.cellWith false (OddFullPass.P1LifeLoan.half760OddLoan d false) j 3 2 ++
      (RouteA.Rolling1588.cellWith false (OddFullPass.P1LifeLoan.half760OddLoan d false) j 4 2 ++ (Rolling1588.onPacket j (Rolling1588.stageTransition false 1) ++
      (RouteA.Rolling1588.cellWith false (OddFullPass.P1LifeLoan.half760OddLoan d false) j 4 2 ++ (RouteA.Rolling1588.cellWith false (OddFullPass.P1LifeLoan.half760OddLoan d false) j 3 2 ++
        Rolling1588.onPacket j ParityCodec5New.twist))))))) = oddHeadF d j := by
    simp only [oddHeadF, Rolling1588.stageOpen, Rolling1588.stageTransition, Rolling1588.onPacket,
      PackCutShape.rename_app, List.append_assoc, if_true, if_false, Bool.false_eq_true, show ¬(1 : Nat) = 0 from by decide]
  intro state records input
  have r := result state records input
  rw [hprog] at r
  exact ⟨r.1, V5.1, V5.2, r.2⟩

attribute [local irreducible] run measurementCount wires renameProgram

theorem head_sub (d j : Nat) (hd : d ≤ 44) :
    wires (oddHeadF d j) ⊆ wires (Rolling1588.basePacket false j) := by
  have hfull : wires (OddFullPass.P1LifeLoan.basePacket false d j) ⊆ wires (Rolling1588.basePacket false j) := by
    have hp := OddFullPass.P1LifeLoan.packet_wires_sub false d j hd
    have hps := StairLoanGroupSupport.packet_sub false d j (by omega)
    have hcomb := hp.trans hps
    rw [OddFullPass.P1LifeLoan.packet, StairGroups.packet_zero, Rolling1588.packet,
        renameProgram_support, renameProgram_support] at hcomb
    intro q hq
    obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp (hcomb (Finset.mem_image.mpr ⟨q, hq, rfl⟩))
    exact (Equiv.injective _ eq) ▸ hv
  rw [basePacket_false_tail, wires_append] at hfull
  exact Finset.subset_union_left.trans hfull

theorem mem_single (w : Wire) : w ∈ wires [Instr.X w] := by
  simp [wires, Instr.wires]

theorem single_sub (w : Wire) (S : Finset Wire) (h : w ∈ S) : wires [Instr.X w] ⊆ S := by
  intro q hq
  have : q = w := by simpa [wires, Instr.wires] using hq
  subst this
  exact h

open MeasuredCodec5 PackCutExit PackCutExitCut in
set_option maxRecDepth 20000 in
/-- On an odd record cut frame at `j + 1`, after the odd head of packet `j` (all but its closing `ep`),
the packet's ten letters are the shortened encode of a legal word. -/
theorem oddHeadF_cut_bits (d j : Nat) (hd : d ≤ 44) (hj1 : 1 ≤ j) (hj : j < 102)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400) = true) (X Y : Fp)
    (hF : ∀ i : Fin 10, History5.historyMap base (5 * j) i ∈
      NewHistory5.groupReadSites base (base 2400) (base 2409) (base 2410) (5 * j))
    (state : State) (records : List Bool)
    (input : RouteA.Rolling1588.CutFrame P1Life.oddWord P1Life.oddWord (j + 1) origin X Y state) :
    ∃ x, x < 1024 ∧ legalNat x = true ∧ ∀ i : Fin 10,
      (run (oddHeadF d j) records state).basis (History5.historyMap base (5 * j) i) =
        (bitRun E138x x).testBit i := by
  have nonzero : j ≠ 0 := by omega
  obtain ⟨raw, rawPhase, rawFrame, encoded⟩ := input
  let current := run (Rolling1588.encodeGroup base (decide (j + 1 ≤ j)) j) [] raw
  have currentPhase := Rolling1588.encodeGroup_zero_phase base (decide (j + 1 ≤ j)) base_pool_nodup j
    (by omega) raw
  have cf : RouteA.Rolling1588.CodeFrame P1Life.oddWord P1Life.oddWord
      (Rolling1588.encodeGroup base (decide (j + 1 ≤ j)) j) origin X Y current :=
    ⟨raw, currentPhase.symm, rawFrame, rfl⟩
  have normalized : RouteA.Rolling1588.CodeFrame P1Life.oddWord P1Life.oddWord
      (Rolling1588.codeEncodeAt false (History5.historyMap base (5 * j))) origin X Y current := by
    simpa [Rolling1588.encodeGroup, nonzero, show ¬j + 1 ≤ j from by omega] using cf
  have res := oddHeadF_frame d j hd hj origin ctx enabled X Y current records normalized
  obtain ⟨X', Y', raw', _, pf', enc'⟩ := res.2
  have legal' : MeasuredCodec5.legalAt (History5.historyMap base (5 * j)) raw'.basis :=
    RouteA.Rolling1588.route_raw_current_legal P1Life.oddWord P1Life.oddWord j hj origin ctx X' Y' raw' pf'
  have hsup := (head_sub d j hd).trans (Rolling1588.basePacket_read_support false j hj)
  have disj := Rolling1588.otherEncodeCut_body_disjoint (j + 1) j hj origin ctx _ hsup
  have factor := Rolling1588.allEncodeCut_factor base (j + 1) base_pool_nodup 102 j (by decide) hj raw
  have actual : run (oddHeadF d j) records state =
      run (Rolling1588.otherEncodeCut base (j + 1) j 102) [] (run (oddHeadF d j) records current) := by
    rw [encoded, factor]
    exact (Arithmetic.run_disjoint_commute (Rolling1588.otherEncodeCut base (j + 1) j 102)
      (oddHeadF d j) disj [] records current).symm
  have hFo : ∀ i : Fin 10, History5.historyMap base (5 * j) i ∉
      wires (Rolling1588.otherEncodeCut base (j + 1) j 102) := by
    intro i hi
    have body := Rolling1588.otherEncodeCut_body_disjoint (j + 1) j hj origin ctx
      [Instr.X (History5.historyMap base (5 * j) i)] (single_sub _ _ (Finset.mem_union_left _ (hF i)))
    exact Finset.disjoint_left.mp body hi (mem_single _)
  have inj := History5.historyMap_injective base base_pool_nodup (5 * j) (by omega)
  obtain ⟨x, hx, lx, hb⟩ := placed_E138x_bits (History5.historyMap base (5 * j)) inj raw' legal'
  refine ⟨x, hx, lx, fun i => ?_⟩
  rw [actual, run_preserves_outside _ [] _ _ (hFo i), enc', stage_twist_eq]
  exact hb i

theorem shifted_oddHead_bits (d j : Nat) (hj : j < 102) (s : State) (m : List Bool)
    (hz : ∀ q, Placement5.zeroRegion q → s.basis (base q) = false)
    (hfixF : ∀ i : Fin 10, Placement5.pi j (History5.historyId (5 * j) i) = History5.historyId (5 * j) i)
    (i : Fin 10) :
    (run (renameProgram (shifted (Placement5.pi j)) (oddHeadF d j)) m s).basis
        (History5.historyMap base (5 * j) i) =
      (run (oddHeadF d j) m s).basis (History5.historyMap base (5 * j) i) := by
  have h := run_rename (shifted (Placement5.pi j)) (shifted (Placement5.pi j)).injective
    (oddHeadF d j) m s
  rw [Placement5.shifted_zero_boundary (Placement5.pi j) (fun q hq => Placement5.pi_outside j q hj hq) s hz] at h
  have e := congrArg (fun st : State => st.basis (History5.historyMap base (5 * j) i)) h
  simp only [pullState] at e
  have hfix : shifted (Placement5.pi j) (History5.historyMap base (5 * j) i) =
      History5.historyMap base (5 * j) i := by
    show shifted (Placement5.pi j) (base (History5.historyId (5 * j) i)) = base (History5.historyId (5 * j) i)
    rw [shifted_base, hfixF i]
  rw [hfix] at e
  exact e

open MeasuredCodec5 PackCutExit in
set_option maxRecDepth 20000 in
/-- The odd exit group of packets `first .. first + c` without its last closing `ep`, on the odd record cut
frame at `first + c + 1`: the last packet's letters are the shortened encode of a legal word. -/
theorem oddGroup_head_bits (d first c : Nat) (hd : d ≤ 44)
    (h1 : 1 ≤ first) (hb : first + c + 1 ≤ 102)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400) = true) (X Y : Fp)
    (hF : ∀ i : Fin 10, History5.historyMap base (5 * first) i ∈
      NewHistory5.groupReadSites base (base 2400) (base 2409) (base 2410) (5 * first))
    (hfixF : ∀ i : Fin 10, Placement5.pi first (History5.historyId (5 * first) i) = History5.historyId (5 * first) i)
    (s : State) (m : List Bool)
    (input : RouteA.Rolling1588.CutFrame P1Life.oddWord P1Life.oddWord (first + c + 1) origin X Y s) :
    ∃ x, x < 1024 ∧ legalNat x = true ∧ ∀ i : Fin 10,
      (run (OddFullPass.P1LifeLoan.groups false d (first + 1) c ++
          renameProgram (shifted (Placement5.pi first)) (oddHeadF d first)) m s).basis
        (History5.historyMap base (5 * first) i) = (bitRun E138x x).testBit i := by
  have gf := OddFullPassBridge.groups_oddLoan_cut_frame d false hd (first + 1) c (by omega) (by omega)
    origin ctx enabled X Y
  have inp : RouteA.Rolling1588.CutFrame P1Life.oddWord P1Life.oddWord
      (if false = true then first + 1 else first + 1 + c) origin X Y s := by
    simpa [show first + 1 + c = first + c + 1 by omega] using input
  have r := gf s (m.take (measurementCount (OddFullPass.P1LifeLoan.groups false d (first + 1) c))) inp
  set s2 := run (OddFullPass.P1LifeLoan.groups false d (first + 1) c)
    (m.take (measurementCount (OddFullPass.P1LifeLoan.groups false d (first + 1) c))) s with hs2
  have f2 : RouteA.Rolling1588.CutFrame P1Life.oddWord P1Life.oddWord (first + 1) origin
      (Replay5.groupsPayload false origin (first + 1) c (X, Y)).1
      (Replay5.groupsPayload false origin (first + 1) c (X, Y)).2 s2 := by
    have r2 := r.2
    simp only [Bool.false_eq_true, if_false] at r2
    exact r2
  have hz := RouteA.Rolling1588.cutFrame_zero_region P1Life.oddWord P1Life.oddWord (first + 1) origin ctx _ _ s2 f2
  obtain ⟨x, hx, lx, hbits⟩ := oddHeadF_cut_bits d first hd h1 (by omega) origin ctx enabled
    (Replay5.groupsPayload false origin (first + 1) c (X, Y)).1
    (Replay5.groupsPayload false origin (first + 1) c (X, Y)).2 hF s2
    (m.drop (measurementCount (OddFullPass.P1LifeLoan.groups false d (first + 1) c))) f2
  refine ⟨x, hx, lx, fun i => ?_⟩
  rw [run_append, ← hs2, shifted_oddHead_bits d first (by omega) s2 _ hz hfixF i]
  exact hbits i


end ECDSAAdd.Entrant.PackCutOddExit

namespace ECDSAAdd.Entrant.PackCutOddExit
open ECDSAAdd Arithmetic RecordedQuantum Challenge MappedCompressed Secp256k1 BalancedField
open StairConcreteAssembly StairHostsSchedule StairField2V3Seg StairField2V3Replay
open StairField2V3Delta StairField2V3Couple StairField2V3Entry StairField2V3RecScratch StairField2V3ExitRec
open StairField2V3LastRecX StairField2V3EntryPlanR StairField2V3ExitPlanR
open StairField13V3 StairField13V3Clean StairOuterPlacement StairPhysicalLayout
open StairLoanExitReachX StairPacket OddStockLockstep

attribute [local irreducible] run measurementCount wires renameProgram

open MeasuredCodec5 PackCutExit in
set_option maxRecDepth 30000 in
/-- Odd exit row bits: on the odd lockstep relation at the group's start (the hypotheses of
`odd_hostedGroup_step`), after the hosted odd group without its last closing `ep`, the last packet's ten
letters (at `Fs`) are the shortened encode of a legal word. -/
theorem oddRow_bits (def_ first c B x : Nat)
    (hdef : def_ ≤ 44) (h1 : 1 ≤ first) (hb : first + c + 1 ≤ 102)
    (hB_mem : B = 0 ∨ B ∈ budgets)
    (havoid_payload : B ≠ 0 → ∀ q ∈ futurePayload B,
      q ∉ wires (renameProgram (OB5.sig 511) (Rolling1588.groups false first (c + 1))))
    (a b record : State) (m : List Bool)
    (hrel : OddRel P1Life.oddWord P1Life.oddWord a b)
    (hframe : FrameAt x (first + (c + 1)) record)
    (hagree : if B = 0 then b = record else AgreeOutside (Δv B) b record)
    (hcleanIn : ∀ q ∈ (StairSchedule.exclusiveRoles.drop def_ ++ OddFullPass.P1LifeLoan.hostPlan1542.group false def_ first (c + 1)).map lowMap,
      b.basis q = false)
    (hhosts_notRY : ∀ q ∈ OddFullPass.P1LifeLoan.hostPlan1542.group false def_ first (c + 1), q ∉ ryWires)
    (Fs : Fin 10 → Wire)
    (hsig : ∀ i, OB5.sig 511 (History5.historyMap base (5 * first) i) = Fs i)
    (hRH : ∀ i, Fs i ∉ StairSchedule.exclusiveRoles.drop def_ ++ OddFullPass.P1LifeLoan.hostPlan1542.group false def_ first (c + 1))
    (hOff : ∀ i, Off (Fs i)) (hfp : ∀ i, B ≠ 0 → Fs i ∉ futurePayload B) (hnRY : ∀ i, Fs i ∉ ryWires)
    (hF : ∀ i : Fin 10, History5.historyMap base (5 * first) i ∈
      NewHistory5.groupReadSites base (base 2400) (base 2409) (base 2410) (5 * first))
    (hfixF : ∀ i : Fin 10, Placement5.pi first (History5.historyId (5 * first) i) = History5.historyId (5 * first) i) :
    ∃ x', x' < 1024 ∧ legalNat x' = true ∧ ∀ i : Fin 10,
      (run (StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop def_) (OddFullPass.P1LifeLoan.hostPlan1542.group false def_ first (c + 1))
          (renameProgram (OB5.sig 511) (OddFullPass.P1LifeLoan.groups false def_ (first + 1) c ++
            renameProgram (shifted (Placement5.pi first)) (oddHeadF def_ first))))
        m (pullIn a)).basis (Fs i) = (bitRun E138x x').testBit i := by
  let G : Program := OddFullPass.P1LifeLoan.groups false def_ (first + 1) c ++
    renameProgram (shifted (Placement5.pi first)) (oddHeadF def_ first)
  let PG := renameProgram (OB5.sig 511) G
  let P_odd := renameProgram (OB5.sig 511) (OddFullPass.P1LifeLoan.groups false def_ first (c + 1))
  let P_rec := renameProgram (OB5.sig 511) (Rolling1588.groups false first (c + 1))
  have hG_sub : wires PG ⊆ wires P_odd := by
    show wires (renameProgram (OB5.sig 511) G) ⊆ wires (renameProgram (OB5.sig 511) _)
    rw [oddPlaced_false_tail, wires_append]
    exact Finset.subset_union_left
  have hsub_odd : wires P_odd ⊆ wires P_rec := by
    have h1 : wires (OddFullPass.P1LifeLoan.groups false def_ first (c + 1)) ⊆
        wires (StairGroups.groups false def_ first (c + 1)) :=
      StairLoanGroupSupport.sequence_sub _ _ _
        (fun k => OddFullPass.P1LifeLoan.packet_wires_sub false def_ k hdef) _ _
    have h2 := StairLoanGroupSupport.groups_sub false def_ (by omega) first (c + 1)
    show wires (renameProgram (OB5.sig 511) _) ⊆ wires (renameProgram (OB5.sig 511) _)
    rw [renameProgram_support, renameProgram_support]
    exact Finset.image_subset_image (h1.trans h2)
  have hrec_off : ∀ q ∈ wires P_rec, Off q := StairField2V3ExitRec.groupsF_off first (c + 1) h1 (by omega)
  obtain ⟨origin, X, Y, s_rec, ctx, en, tr, cut_rec, agree_rec⟩ := hframe
  have hpb_rec : ∀ q, Off q → (B ≠ 0 → q ∉ futurePayload B) → (pullIn b).basis q = s_rec.basis q := by
    intro q hq hnp
    have hbr : (pullIn b).basis q = (pullIn record).basis q := by
      by_cases hB0 : B = 0
      · simp only [hB0, if_true] at hagree; rw [hagree]
      · simp only [hB0, if_false] at hagree
        change b.basis (fieldPlace q) = record.basis (fieldPlace q)
        apply hagree.2
        intro hmem
        simp only [Δv, List.mem_toFinset, List.mem_map] at hmem
        obtain ⟨r, hr, heq⟩ := hmem
        have qr : r = q := by
          have := congrArg fieldPlaceInv heq
          rwa [inv_fieldPlace, inv_fieldPlace] at this
        exact hnp hB0 (qr ▸ hr)
    exact hbr.trans (agree_rec q hq)
  have hb_vals : regValue fieldR b.basis = centerWord X ∧ regValue fieldY b.basis = centerWord Y := by
    have hrec_vals := cutFrame_std_values _ origin X Y _ cut_rec
    rw [pullState_sig511_regValue_R, pullState_sig511_regValue_Y] at hrec_vals
    have hEq_ry : ∀ q ∈ ryWires, (pullIn b).basis q = s_rec.basis q := by
      intro q hq
      apply hpb_rec q (ryWires_off q hq)
      intro hB0 hfp'
      rcases hB_mem with rfl | hBm
      · exact hB0 rfl
      · exact futurePayload_not_ryWires B hBm q hfp' hq
    constructor
    · rw [← pullIn_regValue_R]
      exact (regValue_congr _ _ _ (fun q hq => hEq_ry q ((mem_ryWires_iff q).mpr (Or.inl hq)))).trans hrec_vals.1
    · rw [← pullIn_regValue_Y]
      exact (regValue_congr _ _ _ (fun q hq => hEq_ry q ((mem_ryWires_iff q).mpr (Or.inr hq)))).trans hrec_vals.2
  have ha_vals : regValue fieldR a.basis = P1Life.oddWord X ∧ regValue fieldY a.basis = P1Life.oddWord Y :=
    ⟨hrel.2.1 X hb_vals.1, hrel.2.2 Y hb_vals.2⟩
  let s_odd : State := spliceRY (pullIn a) s_rec
  have hcut_odd : RouteA.Rolling1588.CutFrame P1Life.oddWord P1Life.oddWord
      (first + (c + 1)) origin X Y (pullState (OB5.sig 511) s_odd) :=
    cutFrame_spliceRY P1Life.oddWord P1Life.oddWord _ origin X Y (pullIn a) s_rec cut_rec
      (by rw [pullIn_regValue_R]; exact ha_vals.1) (by rw [pullIn_regValue_Y]; exact ha_vals.2)
  have hpa_sodd : ∀ q ∈ wires PG, (pullIn a).basis q = s_odd.basis q := by
    intro q hq
    by_cases hry : q ∈ ryWires
    · simp only [s_odd, spliceRY, hry, if_true]
    · simp only [s_odd, spliceRY, hry, if_false]
      have hq' := hsub_odd (hG_sub hq)
      have h1' := (pullIn_agreeRY hrel.1).2 q hry
      have h2' := hpb_rec q (hrec_off q hq') (fun hB0 hfp' => havoid_payload hB0 q hfp' hq')
      exact h1'.trans h2'
  have hinc := Arithmetic.run_local_increment PG (pullIn a) s_odd m hpa_sodd
  -- the hosted roles / hosts are zero on `pullIn a`
  have hclean_a_in : ∀ q ∈ StairSchedule.exclusiveRoles.drop def_ ++ OddFullPass.P1LifeLoan.hostPlan1542.group false def_ first (c + 1),
      (pullIn a).basis q = false := by
    intro q hq
    have hnot : q ∉ ryWires := by
      rcases List.mem_append.mp hq with hr | hh
      · exact exclusiveRoles_not_ryWires q (List.mem_of_mem_drop hr)
      · exact hhosts_notRY q hh
    have h1' := (pullIn_agreeRY hrel.1).2 q hnot
    have h2' : (pullIn b).basis q = false := hcleanIn (lowMap q) (List.mem_map.mpr ⟨q, hq, rfl⟩)
    exact h1'.trans h2'
  -- the record-frame bits on the spliced state
  obtain ⟨x', hx', lx', hbits⟩ := oddGroup_head_bits def_ first c hdef h1 hb origin ctx en X Y hF hfixF
    (pullState (OB5.sig 511) s_odd) m hcut_odd
  refine ⟨x', hx', lx', fun i => ?_⟩
  rw [PackCutExitTransport.hosted_bits _ _ _ m (pullIn a) hclean_a_in (Fs i) (hRH i)]
  have step1 : (run PG m (pullIn a)).basis (Fs i) = (run PG m s_odd).basis (Fs i) := by
    by_cases hw : Fs i ∈ wires PG
    · exact hinc.2 _ hw
    · rw [run_preserves_outside _ m _ _ hw, run_preserves_outside _ m _ _ hw]
      simp only [s_odd, spliceRY, hnRY i, if_false]
      exact ((pullIn_agreeRY hrel.1).2 _ (hnRY i)).trans (hpb_rec _ (hOff i) (hfp i))
  show (run PG m (pullIn a)).basis (Fs i) = _
  rw [step1]
  have e := ECDSAAdd.run_rename (OB5.sig 511) (OB5.sig_injective 511 (le_refl _)) G m s_odd
  have e2 := congrArg (fun st : State => st.basis (History5.historyMap base (5 * first) i)) e
  simp only [pullState] at e2
  rw [← hsig i, e2]
  exact hbits i


end ECDSAAdd.Entrant.PackCutOddExit

namespace ECDSAAdd.Entrant.PackCutOddExit
open ECDSAAdd Arithmetic MappedCompressed
open StairConcreteAssembly StairPhysicalLayout StairField2V3RecScratch OddStockLockstep

attribute [local irreducible] run measurementCount wires renameProgram

open MeasuredCodec5 PackCutExit in
set_option maxRecDepth 30000 in
/-- PACK-CUT odd exit row: the odd hosted group's last closing `ep` and the next segment's due-read `dp` cancel. -/
theorem oddExit_row_full (def_ first c B x : Nat)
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
    ∃ m', run (AhOdd def_ first c ++ M ++ Bx) m (StairField2V3Seg.pullIn a) =
      run (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false def_ first (c + 1) ++ SEG) m'
        (StairField2V3Seg.pullIn a) := by
  obtain ⟨m', h⟩ := PackCutExitBits.exit_row_cut_bits (AhOdd def_ first c) M _ Bx Fs hFinj rfl hM
    (StairField2V3Seg.pullIn a) m
    (fun tA => oddRow_bits def_ first c B x hdef h1 hb hB_mem havoid_payload a b record tA hrel hframe hagree
      hcleanIn hhosts_notRY Fs hsig hRH hOff hfp hnRY hF hfixF)
  refine ⟨m', ?_⟩
  rw [h, oddHostedGroup_false_tail, hep, hseg]
  simp only [AhOdd, List.append_assoc]


end ECDSAAdd.Entrant.PackCutOddExit

namespace ECDSAAdd.Entrant.PackCutOddExit
open ECDSAAdd Arithmetic MappedCompressed
open StairConcreteAssembly StairPhysicalLayout StairField2V3RecScratch OddStockLockstep StairPacket

attribute [local irreducible] run measurementCount wires renameProgram

open MeasuredCodec5 PackCutExit in
set_option maxRecDepth 30000 in
/-- The odd exit row cut in physical (field-placed) coordinates, as the odd lockstep chain runs it. -/
theorem oddCutRow_runeq (def_ first c B x : Nat)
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
    ∃ m', run (StairField2V3Entry.liftF (AhOdd def_ first c ++ M ++ Bx)) m a =
      run (renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false def_ first (c + 1)) ++
        StairField2V3Entry.liftF SEG) m' a := by
  obtain ⟨m', h⟩ := oddExit_row_full def_ first c B x hdef h1 hb hB_mem havoid_payload a b record hrel hframe
    hagree hcleanIn hhosts_notRY Fs hFinj hsig hRH hOff hfp hnRY hF hfixF SEG M Bx hseg hM hep m
  refine ⟨m', ?_⟩
  rw [show renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false def_ first (c + 1)) =
      StairField2V3Entry.liftF (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false def_ first (c + 1)) from
      (ExteriorPorts.placedShape _).symm,
    ← StairField13V3Clean.liftF_append, StairField2V3Seg.liftF_run, StairField2V3Seg.liftF_run, h]


end ECDSAAdd.Entrant.PackCutOddExit
end

-- ==== end OddLockstepDiv ====

-- ==== begin OddLockstepMul ====
section

set_option autoImplicit false

section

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

attribute [local irreducible] run measurementCount wires renameProgram cut

theorem local_eq_of_sub₂ (P Q : Program) (hsub : wires P ⊆ wires Q)
    (a b : State) (m1 m2 : List Bool)
    (hag : ∀ q ∈ wires Q, a.basis q = b.basis q)
    (heq : run P m1 b = run Q m2 b) :
    run P m1 a = run Q m2 a := by
  have hp := Arithmetic.run_local_increment P a b m1 (fun q hq => hag q (hsub hq))
  have hq := Arithmetic.run_local_increment Q a b m2 hag
  apply State.extensionality
  · have hpeq : (run P m1 b).phase = (run Q m2 b).phase := congrArg State.phase heq
    have h1 : ((run P m1 a).phase ^^ a.phase) = ((run P m1 b).phase ^^ b.phase) := hp.1
    have h2 : ((run Q m2 a).phase ^^ a.phase) = ((run P m1 b).phase ^^ b.phase) := by rw [hpeq]; exact hq.1
    revert h1 h2
    cases (run P m1 a).phase <;> cases (run Q m2 a).phase <;> cases a.phase <;>
      cases (run P m1 b).phase <;> cases b.phase <;> decide
  · funext w
    by_cases h1 : w ∈ wires P
    · rw [hp.2 w h1, hq.2 w (hsub h1), heq]
    · rw [run_preserves_outside P m1 a w h1]
      by_cases h2 : w ∈ wires Q
      · rw [hq.2 w h2, ← heq, run_preserves_outside P m1 b w h1]; exact hag w h2
      · rw [run_preserves_outside Q m2 a w h2]

theorem sig511_511_mul : OB5.sig 511 (base 511) = base 511 := by decide +kernel

theorem regValue_run_disjoint_R_mul (P : Program) (h : ∀ q ∈ wires P, q ∉ fieldR)
    (m : List Bool) (s : State) : regValue fieldR (run P m s).basis = regValue fieldR s.basis :=
  regValue_congr fieldR (run P m s).basis s.basis
    (fun q hq => run_preserves_outside P m s q (fun hw => h q hw hq))

theorem cutLoan_exit_helper {P : Program} {pre : State → Prop}
    (clean : CutClean pre P ((StairSchedule.exclusiveRoles.drop 0 ++ hp.group false 0 1 84).map lowMap))
    (s : State) (h : pre s) (m : List Bool) :
    ∀ q ∈ StairSchedule.exclusiveRoles ++ hosts 87, (run P m s).basis (fieldPlace q) = false := by
  intro q hq
  exact clean s h m _ (by rw [hp_group false 0 1 84 (by decide)]; exact List.mem_map.mpr ⟨q, hq, rfl⟩)

theorem exitFirstBefore_xps (k : Nat) :
    CutClean (ExitPre k) (cut (xps k) 23) ((StairSchedule.exclusiveRoles ++ hostPlan.firstPacket false).map fieldMap) :=
  (exitClean_v3_inst k).firstBefore

theorem exitFirstRolesAfter_xps (k : Nat) :
    CutClean (ExitPre k) (cut (xps k) 24) (StairSchedule.exclusiveRoles.map fieldMap) :=
  (exitClean_v3_inst k).firstRolesAfter

theorem exitGroupsBefore_xps (k j def_ start len : Nat)
    (h : (j, def_, start, len) ∈ [(7, 43, 100, 2), (11, 41, 98, 2), (13, 36, 96, 2), (15, 30, 93, 3),
        (17, 22, 90, 3), (19, 13, 85, 5), (21, 0, 1, 84)]) :
    CutClean (ExitPre k) (cut (xps k) j)
      ((StairSchedule.exclusiveRoles.drop def_ ++ hostPlan.group false def_ start len).map lowMap) :=
  (exitClean_v3_inst k).groupsBefore (j, def_, start, len) h

theorem exitGroupsRolesAfter_xps (k j def_ start len : Nat)
    (h : (j, def_, start, len) ∈ [(7, 43, 100, 2), (11, 41, 98, 2), (13, 36, 96, 2), (15, 30, 93, 3),
        (17, 22, 90, 3), (19, 13, 85, 5), (21, 0, 1, 84)]) :
    CutClean (ExitPre k) (cut (xps k) (j + 1))
      ((StairSchedule.exclusiveRoles.drop def_).map lowMap) :=
  (exitClean_v3_inst k).groupsRolesAfter (j, def_, start, len) h

theorem fullExitCut21Clean (k : Nat) (parts : StairField13V3Fresh.ExitClean k) :
    CutClean (ExitPre k) (cut (xps k) 21) ((StairSchedule.exclusiveRoles.drop 0 ++ hp.group false 0 1 84).map lowMap) :=
  parts.groupsBefore (21, 0, 1, 84) (by simp)

theorem reach_YE_win (k x : Nat) (t : State) (h : ReachE k x YE t) :
    StairField2V3Win.WinT x t := by
  obtain ⟨s0, m, hs0, rfl⟩ := h
  unfold YE YD YC YB YA
  rw [run_append _ (StairField2V3ExitPlan.grpF 85 5), run_append _ (StairField2V3ExitPlan.grpF 90 3),
      run_append _ (StairField2V3ExitPlan.grpF 93 3), run_append _ (StairField2V3ExitPlan.grpF 96 2),
      run_append _ (StairField2V3ExitPlan.grpF 98 2)]
  apply StairField2V3Win.winT_lift x _ (StairField2V3ExitRec.groupsF_off 85 5 (by decide) (by decide))
  apply StairField2V3Win.winT_lift x _ (StairField2V3ExitRec.groupsF_off 90 3 (by decide) (by decide))
  apply StairField2V3Win.winT_lift x _ (StairField2V3ExitRec.groupsF_off 93 3 (by decide) (by decide))
  apply StairField2V3Win.winT_lift x _ (StairField2V3ExitRec.groupsF_off 96 2 (by decide) (by decide))
  apply StairField2V3Win.winT_lift x _ (StairField2V3ExitRec.groupsF_off 98 2 (by decide) (by decide))
  exact (StairField2V3ExitRec.inv_head_w k x s0 hs0 _).2

theorem exitCut21_pin_loan_full (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    (∃ record, FrameAt F.x 85 record ∧ AgreeOutside (Δv 87) (run (cut (xps k) 21) m s) record ∧
      CvX F.x 87 (run (cut (xps k) 21) m s).basis record.basis ∧
      StairField2V3Win.WinT F.x record) ∧
    (∀ q ∈ StairSchedule.exclusiveRoles ++ hosts 87, (run (cut (xps k) 21) m s).basis (fieldPlace q) = false) := by
  constructor
  · rw [xcut21, run_append]
    obtain ⟨Q, link⟩ := rch21 k F.x (StairOpenWiring.exitPlans k F.x) StairOpenWiring.half760
    obtain ⟨old, rel, reachable⟩ := link _ _ ⟨⟨s, F, rfl, _, rfl⟩, rfl⟩ _
    have hre := reachX_E StairOpenWiring.half760 k F.x _ reachable
    exact ⟨_, WindowFieldView.exitFrame 85 F.x _ (StairField2V3ExitRec.reach_YE k F.x _ hre),
      rel.1, rel.2, reach_YE_win k F.x _ hre⟩
  · exact cutLoan_exit_helper (fullExitCut21Clean k (exitClean_v3_inst k)) s ⟨F⟩ m

theorem exitCut21_pin_loan (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    (∃ record, FrameAt F.x 85 record ∧ AgreeOutside (Δv 87) (run (cut (xps k) 21) m s) record) ∧
    (∀ q ∈ StairSchedule.exclusiveRoles ++ hosts 87, (run (cut (xps k) 21) m s).basis (fieldPlace q) = false) := by
  obtain ⟨⟨rec, hf, ha, _, _⟩, hl⟩ := exitCut21_pin_loan_full k F m
  exact ⟨⟨rec, hf, ha⟩, hl⟩

theorem outMap_symm_fix_fieldR : ∀ q ∈ fieldR, Stair44Kernel.outMap.symm q = q := fun q hq => by
  have h := outMap_fix_fieldR q hq
  have h2 := congrArg Stair44Kernel.outMap.symm h
  rw [Equiv.symm_apply_apply] at h2
  exact h2.symm

theorem regValue_pull_put_eq_R (f : Wire → Wire) (hfix : ∀ q ∈ fieldR, f q = q)
    (rk : State) (p : Wire) (hp : p ∉ fieldR) (b : Bool) :
    regValue fieldR (pullState f (ParityEven.put rk p b)).basis = regValue fieldR rk.basis := by
  apply regValue_congr fieldR _ rk.basis
  intro q hq
  change (ParityEven.put rk p b).basis (f q) = rk.basis q
  rw [hfix q hq]
  have hne : q ≠ p := fun e => hp (e ▸ hq)
  simp only [ParityEven.put, writeBit, Function.update_of_ne hne]

/-! ## Section 5: Multiplication stock lockstep (`stockOddMulPrefix21`, `stockOddMulHead`) -/

def stockOddMulBeforeParity : Program :=
  StairSchedule.hostedX ++ StairSchedule.fieldRename (OddFullPass.P1LifeLoan.exitLowPrefixOdd OddFullPass.P1LifeLoan.hostPlan1542)

def stockOddMulBeforeGroup : Program :=
  StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram ++
  StairSchedule.fieldRename (renameProgram Prefix1590.borrow
    (StairSchedule.reverseLast cp ++
    PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1 ++
    PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1 ++
    PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2 ++
    PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2 ++
    PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4))

def stockOddMulLeading : Program :=
  StairSchedule.paritySetup ++ stockOddMulBeforeParity ++ StairSchedule.paritySetup ++ stockOddMulBeforeGroup

def stockOddMulPrefix21 : Program :=
  StairField2V3Replay.exitReferenceOpening ++ stockOddMulLeading

def stockOddMulAfterGroup : Program :=
  StairSchedule.fieldRename (FourScratchWindow.unprefix ++
    JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf false)

def stockOddMulHead : Program :=
  (((Stair44Kernel.mulLead ++ stockOddMulLeading) ++
    renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup false 1 84)) ++
    stockOddMulAfterGroup) ++
  renameProgram Rolling1588Lifetime.phaseHost checkpointPrimitives.firstUnpack

/-- Explicit cut-21 lockstep for Multiplication: `stockOddMulPrefix21` vs `cut (xps k) 21`
with `OddRel` and `OCut 85`! -/
theorem stockOddMul_cut21 (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    let a21 := run stockOddMulPrefix21 m s
    (∃ n, OddRel P1Life.oddWord P1Life.oddWord a21 (run (cut (xps k) 21) n s)) ∧
    (∃ origin, FrontierReplay1591.Context origin ∧ origin (base 2400) = true ∧
      TraceOK F.x origin ∧ WindowFieldView.OCut 85 origin (pullIn a21) ∧
      StairPacket.WindowFieldView.TagReady (pullIn a21)) := by
  intro a21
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
  have pin19 := pin_of_x (by decide) (xcut19 k) (rch19 k F.x (StairOpenWiring.exitPlans k F.x) StairOpenWiring.half760)
    (fun t ht => StairField2V3ExitRec.reach_YD k F.x t (reachX_D StairOpenWiring.half760 k F.x t ht))
  have s7 := step_grp 7 0 43 100 2 (by decide) (x7_L k) (Or.inl rfl) (fun h => absurd rfl h) (by decide) (by decide) (by decide) (by decide) (by simp) (Or.inl rfl) pin7
  have s8 := step_disj 8 (by decide) _ (x8_L k) (disjoint_ryWires_append (disjoint_ryWires_fieldRename unprefix_notRY) paritySetup_notRY)
  have s9 := step_disj 9 (by decide) _ (x9_L k) (disjoint_ryWires_append hostedX_notRY (disjoint_ryWires_fieldRename clearProgram_notRY))
  have s10 := step_disj 10 (by decide) _ (x10_L k) (disjoint_ryWires_liftF reverseLast_notRY)
  have s11 := step_grp 11 12 41 98 2 (by decide) (x11_L k) (Or.inr (by decide)) (fun _ => by decide) (by decide) (by decide) (by decide) (by decide) (by simp) (Or.inr (by simp)) pin11
  have s12 := step_disj 12 (by decide) _ (x12_L k) (disjoint_ryWires_liftF reverse490_notRY)
  have s13 := step_grp 13 22 36 96 2 (by decide) (x13_L k) (Or.inr (by decide)) (fun _ => by decide) (by decide) (by decide) (by decide) (by decide) (by simp) (Or.inr (by simp)) pin13
  have s14 := step_disj 14 (by decide) _ (x14_L k) (disjoint_ryWires_liftF reverse480_notRY)
  have s15 := step_grp 15 32 30 93 3 (by decide) (x15_L k) (Or.inr (by decide)) (fun _ => by decide) (by decide) (by decide) (by decide) (by decide) (by simp) (Or.inr (by simp)) pin15
  have s16 := step_disj 16 (by decide) _ (x16_L k) (disjoint_ryWires_liftF reverse465_notRY)
  have s17 := step_grp 17 47 22 90 3 (by decide) (x17_L k) (Or.inr (by decide)) (fun _ => by decide) (by decide) (by decide) (by decide) (by decide) (by simp) (Or.inr (by simp)) pin17
  have s18 := step_disj 18 (by decide) _ (x18_L k) (disjoint_ryWires_liftF reverse450_notRY)
  have s19 := step_grp 19 62 13 85 5 (by decide) (x19_L k) (Or.inr (by decide)) (fun _ => by decide) (by decide) (by decide) (by decide) (by decide) (by simp) (Or.inr (by simp)) pin19
  have s20 := step_disj 20 (by decide) _ (x20_L k) (disjoint_ryWires_liftF reverse425_notRY)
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
  have c19 : ∀ (a b : State) (m' : List Bool), MulCut 19 a b →
      ∃ b', MulCut 21 (run (liftF (PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4)) m' a) b' := by
    rintro a b m' ⟨⟨u, rfl⟩, hrel⟩
    obtain ⟨rec, hframe, hagree⟩ := pin19 u
    have hcl19 : ∀ q ∈ (StairSchedule.exclusiveRoles.drop 14 ++
          OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 (4 + 1)).map StairField13V3.lowMap,
        (run (cut (xps k) 19) u s).basis q = false := by
      intro q hq
      apply exitGroupsBefore_xps k 19 13 85 (4 + 1) (by simp) s ⟨F⟩ u q
      rw [List.mem_map] at hq ⊢
      obtain ⟨w, hw, rfl⟩ := hq
      refine ⟨w, ?_, rfl⟩
      rcases List.mem_append.mp hw with hr | hh
      · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 13 ≤ 14)).subset hr)
      · exact List.mem_append_right _ (hostPlan1542_group_sub false 13 85 (4 + 1) (by decide) w hh)
    have hrh19 : ∀ i, History5.historyMap (PackCutExitRows.segW 425) (5 * 85) i ∉
        StairSchedule.exclusiveRoles.drop 14 ++ OddFullPass.P1LifeLoan.hostPlan1542.group false 14 85 (4 + 1) := by
      intro i hm
      apply PackCutExitInst.rh0 i
      rcases List.mem_append.mp hm with hr | hh
      · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 13 ≤ 14)).subset hr)
      · exact List.mem_append_right _ (hostPlan1542_group_sub false 13 85 (4 + 1) (by decide) _ hh)
    obtain ⟨m2, heq⟩ := PackCutOddExit.oddCutRow_runeq 14 85 4 62 F.x (by decide) (by decide)
      (by decide) (Or.inr (by decide))
      (fun _ => StairField2V3Groups.groups_avoid_payload false 62 (by decide) (4 + 1) 85 (by decide))
      a (run (cut (xps k) 19) u s) rec hrel hframe hagree
      hcl19
      (hostPlan1542_group_notRY false 13 85 (4 + 1) (by decide))
      (History5.historyMap (PackCutExitRows.segW 425) (5 * 85)) PackCutExitRows.inj0 PackCutExitInst.sig0
      hrh19 PackCutExitInst.off0 (fun i _ => PackCutExitInst.fp0 i) (by decide +kernel)
      PackCutExitInst.rs0 PackCutExitInst.fix0
      _ _ _ PackCutExitRows.seg0 PackCutExitRows.mid0 PackCutOddExit.hep0_1542 m'
    have hseg' : StairField2V3Entry.liftF (StairSchedule.reverseSegment StairConcreteAssembly.checkpointPrimitives 87 62 425 450) =
        StairField2V3ExitPlan.rseg cp 87 62 425 450 := rfl
    have heq' : run (liftF (PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4)) m' a = _ := heq
    rw [heq', hseg', run_append]
    exact ⟨_, s20 _ _ _ (s19 _ _ _ ⟨⟨u, rfl⟩, hrel⟩)⟩
  have hshape21p : stockOddMulPrefix21 =
      ((((((((((StairField2V3Replay.exitReferenceOpening ++ StairSchedule.paritySetup ++
        StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram) ++
        liftF (OddFullPass.HalfConvertOdd.center760OddLoan ++ HalfFieldOB5.copyN ++
          renameProgram (OB5.sig 511) OddFullPass.InverseTailCOdd.endPacket760OddLoan44)) ++
        renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 44 100 2)) ++
        (StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.paritySetup)) ++
        (StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram)) ++
        liftF (StairSchedule.reverseLast cp)) ++
        liftF (PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1)) ++
        liftF (PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1)) ++
        liftF (PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2)) ++
        liftF (PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2)) ++
        liftF (PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4) := by
    have hfr_bor (P : Program) : StairSchedule.fieldRename (renameProgram Prefix1590.borrow P) = liftF P := rfl
    simp only [stockOddMulPrefix21, stockOddMulLeading, stockOddMulBeforeParity, stockOddMulBeforeGroup,
      OddFullPass.P1LifeLoan.exitLowPrefixOdd, OddFullPass.P1LifeLoan.exitHeadPrefixOdd,
      fieldRename_append, Six505.rename_append, hfr_bor, liftF_append, List.append_assoc]
    rw [← ExteriorPorts.placedShape (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 44 100 2)]
    simp only [hfr_bor]
  have hchain21p (s7_ : State) (m7 m8 m9 m10 m11 m13 m15 m17 m19 : List Bool)
      (h7 : ∃ b7, MulCut 7 s7_ b7) :
      ∃ b21, MulCut 21
        (run (liftF (PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4)) m19
        (run (liftF (PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2)) m17
        (run (liftF (PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2)) m15
        (run (liftF (PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1)) m13
        (run (liftF (PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1)) m11
        (run (liftF (StairSchedule.reverseLast cp)) m10
        (run (StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram) m9
        (run (StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.paritySetup) m8
        (run (renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 44 100 2)) m7 s7_))))))))) b21 := by
    obtain ⟨b7, d7⟩ := h7
    have d8 := s7 _ _ m7 d7
    have d9 := s8 _ _ m8 d8
    have d10 := s9 _ _ m9 d9
    have d11 := s10 _ _ m10 d10
    obtain ⟨b13, d13⟩ := c11 _ _ m11 d11
    obtain ⟨b15, d15⟩ := c13 _ _ m13 d13
    obtain ⟨b17, d17⟩ := c15 _ _ m15 d15
    obtain ⟨b19, d19⟩ := c17 _ _ m17 d17
    exact c19 _ _ m19 d19
  have hd21 : ∃ b21, MulCut 21 a21 b21 := by
    change ∃ b21, MulCut 21 (run stockOddMulPrefix21 m s) b21
    rw [hshape21p,
        run_append _ (liftF (PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4)),
        run_append _ (liftF (PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2)),
        run_append _ (liftF (PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2)),
        run_append _ (liftF (PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1)),
        run_append _ (liftF (PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1)),
        run_append _ (liftF (StairSchedule.reverseLast cp)),
        run_append _ (StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram),
        run_append _ (StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.paritySetup),
        run_append _ (renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 44 100 2))]
    exact hchain21p _ _ _ _ _ _ _ _ _ _ ⟨_, hcut7 _⟩
  obtain ⟨b21, ⟨u21, hb21⟩, hrel21⟩ := hd21
  rw [hb21] at hrel21
  obtain ⟨⟨rec, hframe, hagree, hcv, hwin⟩, hloan⟩ := exitCut21_pin_loan_full k F u21
  obtain ⟨origin, ctx, en, tr, ocut⟩ :=
    odd_cut_ocut 85 (by decide) (by decide) F.x a21 (run (cut (xps k) 21) u21 s) rec hrel21 hframe hagree hloan
  exact ⟨⟨u21, hrel21⟩, origin, ctx, en, tr, ocut,
    odd_cut_tagReady F.x F.x_pos F.x_lt a21 (run (cut (xps k) 21) u21 s) rec hrel21 hagree hcv hwin⟩


/-- Explicit frame at multiplication cut 23 (`run (exitReferenceOpening ++ (YE ++ grpF 1 84) ++ fieldRename unprefix)`)! -/
theorem mul_cut23_frame (k : Nat) {s : State} (F : ExitFrame k s) (mOpen mBody : List Bool) :
    ∃ (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
      (en : origin (base 2400) = true)
      (tr : skywalkTapeControls origin (skywalkSharedTape base) =
        SkywalkTrace.trace 512 (SkywalkRails.encode false false (F.x : Int) (p : Int)))
      (s23 : State),
      Rolling1588Frame.EncodedFieldFrame true origin (Rolling1588.exitHeadPayload origin F.Y).1
        (Rolling1588.exitHeadPayload origin F.Y).2 s23 ∧
      (∀ q, q ∉ E →
        (pullState fieldMap (run ((YE ++ StairField2V3ExitPlan.grpF 1 84) ++ StairSchedule.fieldRename FourScratchWindow.unprefix) mBody
          (run StairField2V3Replay.exitReferenceOpening mOpen s))).basis q = s23.basis q) := by
  have hopen : run StairField2V3Replay.exitReferenceOpening mOpen s =
      run (Rolling1588.firstPhase false) mOpen s :=
    first_phase_hosted false F.sharedNodup F.historyAbove F.x F.Y.val F.x_pos F.x_lt s mOpen F.input
  rw [hopen]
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
  rw [hv] at input bits work parity ⊢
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
  -- Show `(YE ++ grpF 1 84) ++ fieldRename unprefix = (paritySetup ++ hostedX) ++ fieldRename (clearProgram ++ renameProgram borrow exitHead ++ unprefix)`!
  have hgrp_split (j a b : Nat) :
      Rolling1588.groups false (j + a) b ++ Rolling1588.groups false j a = Rolling1588.groups false j (a + b) := by
    induction a generalizing j with
    | zero => simp [Rolling1588.groups, PacketSequence.program]
    | succ a ih =>
      have h1 : a + 1 + b = (a + b) + 1 := by omega
      rw [h1]
      simp only [Rolling1588.groups, PacketSequence.program, Bool.false_eq_true, if_false, ← List.append_assoc]
      have h2 := ih (j + 1)
      rw [show j + 1 + a = j + (a + 1) by omega] at h2
      simp only [Rolling1588.groups] at h2
      rw [h2]
  have h101 : Rolling1588.groups false 100 2 ++ Rolling1588.groups false 98 2 ++
      Rolling1588.groups false 96 2 ++ Rolling1588.groups false 93 3 ++
      Rolling1588.groups false 90 3 ++ Rolling1588.groups false 85 5 ++
      Rolling1588.groups false 1 84 = Rolling1588.groups false 1 101 := by
    rw [hgrp_split 98 2 2, hgrp_split 96 2 4, hgrp_split 93 3 6,
        hgrp_split 90 3 9, hgrp_split 85 5 12, hgrp_split 1 84 17]
  let W := FourScratchWindow.clearProgram ++ (renameProgram Prefix1590.borrow Rolling1588.exitHead ++ FourScratchWindow.unprefix)
  let mS := mBody.take (measurementCount (StairSchedule.paritySetup ++ StairSchedule.hostedX))
  let mW := mBody.drop (measurementCount (StairSchedule.paritySetup ++ StairSchedule.hostedX))
  have hbody : (YE ++ StairField2V3ExitPlan.grpF 1 84) ++ StairSchedule.fieldRename FourScratchWindow.unprefix =
      (StairSchedule.paritySetup ++ StairSchedule.hostedX) ++ StairSchedule.fieldRename W := by
    have hYE : YE ++ StairField2V3ExitPlan.grpF 1 84 = (StairSchedule.paritySetup ++ StairSchedule.hostedX) ++
        StairSchedule.fieldRename FourScratchWindow.clearProgram ++ liftF Rolling1588.exitHead := by
      rw [Rolling1588.exitHead, ← h101]
      simp only [YE, YD, YC, YB, YA, StairField2V3ExitPlan.headE, StairField2V3ExitPlan.grpF, liftF, headCore,
        fieldRename_append, Six505.rename_append, List.append_assoc]
    rw [hYE]
    simp only [W, liftF, fieldRename_append, List.append_assoc]
  have hmS : mBody.take (measurementCount (StairSchedule.paritySetup ++ StairSchedule.hostedX)) = mS := rfl
  have hmW : mBody.drop (measurementCount (StairSchedule.paritySetup ++ StairSchedule.hostedX)) = mW := rfl
  rw [hbody, run_append, hmS, hmW]
  have hW_avoidE : ∀ q ∈ E, q ∉ wires W := by
    have hcl_notE : StairWireCheck.allSites (fun q => !(decide (q ∈ E))) FourScratchWindow.clearProgram = true := by decide +kernel
    have hun_notE : StairWireCheck.allSites (fun q => !(decide (q ∈ E))) FourScratchWindow.unprefix = true := by decide +kernel
    have hbor_E : ∀ q ∈ E, Prefix1590.borrow q = q := by
      have h : E.all (fun q => decide (Prefix1590.borrow q = q)) = true := by decide +kernel
      intro q hq; exact of_decide_eq_true (List.all_eq_true.mp h q hq)
    intro q hE hq
    simp only [W, wires_append, Finset.mem_union] at hq
    rcases hq with h1 | h2 | h3
    · have := StairWireCheck.allSites_sound _ _ hcl_notE q h1; simp [hE] at this
    · rw [renameProgram_support] at h2
      obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp h2
      have hrq : r = q := Prefix1590.borrow.injective (heq.trans (hbor_E q hE).symm)
      exact (exitHead_avoid r hr).1 (hrq ▸ hE)
    · have := StairWireCheck.allSites_sound _ _ hun_notE q h3; simp [hE] at this
  have hrun_W : run W mW (force v) = run Rolling1588.exitHead (mW.drop 6) (force v) := by
    have hres := Rolling1588.exitHead_frame origin' ctx' ha' en' F.Y (force v) (mW.drop 6) input'
    have hbef := Rolling1588.canonical_prefix_codes origin' ctx' F.Y 0 (force v) input' F.x F.x_pos F.x_lt trace'
    have haft := Rolling1588.field_prefix_codes origin' ctx' _ _ _ hres.2 F.x F.x_pos F.x_lt trace'
    exact FourScratchWindow.window_run_eq Rolling1588.exitHead W rfl Rolling1588.exitHead_payload_free
      (force v) mW
      (FourScratchWindow.canonical_clean origin' ctx' ha' F.Y (force v) input' hbef.1 hbef.2.1)
      (FourScratchWindow.field_clean origin' ctx' _ _ _ hres.2 haft.1 haft.2.1)
      (Rolling1588.canonical_768_zero origin' ctx' F.Y 0 (force v) input')
      (Rolling1588.field_768_zero origin' ctx' _ _ _ hres.2) hbef.2.2
  have hframe23 := (Rolling1588.exitHead_frame origin' ctx' ha' en' F.Y (force v) (mW.drop 6) input').2
  obtain ⟨rS, hrS⟩ : ∃ st, run (StairSchedule.paritySetup ++ StairSchedule.hostedX) mS v = st := ⟨_, rfl⟩
  have hS_ag : ∀ q, q ∉ E → (pullState fieldMap rS).basis q = (force v).basis q := fun q hq => by
    rw [pullState_fieldMap_basis]
    have h := hosted_agree_force v flags.1 in511 flags.2 in1542 work parity mS q hq
    rwa [hrS] at h
  refine ⟨origin', ctx', en', trace', run Rolling1588.exitHead (mW.drop 6) (force v), hframe23, ?_⟩
  intro q hq
  rw [hrS, fieldRename_eq, run_rename fieldMap fieldMap_injective, ← hrun_W]
  exact run_agree_off W hW_avoidE (pullState fieldMap rS) (force v) mW hS_ag q hq

/-- Full multiplication head lockstep: `AgreeOutsideR` + `regValue fieldR = oddWord (Y * x / 2)`
between `stockOddMulHead` and `WindowMiddleContract.oldMulHead`! -/
theorem stockOddMulHead_agree_oldMulHead (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    ∃ n, AgreeOutsideR (run stockOddMulHead m s) (run WindowMiddleContract.oldMulHead n s) ∧
      regValue fieldR (run stockOddMulHead m s).basis = P1Life.oddWord (F.Y * (F.x : Fp) / 2) := by
  -- Step 1: replace `mulLead` by `exitReferenceOpening` on `stockOddMulHead`!
  have hlead_eq : run stockOddMulHead m s =
      run ((((stockOddMulPrefix21 ++ renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup false 1 84)) ++
        StairSchedule.fieldRename FourScratchWindow.unprefix) ++
        StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf false)) ++
        renameProgram Rolling1588Lifetime.phaseHost checkpointPrimitives.firstUnpack) m s := by
    have h1 : stockOddMulHead = (Stair44Kernel.mulLead ++
        (stockOddMulLeading ++ renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup false 1 84) ++
          StairSchedule.fieldRename FourScratchWindow.unprefix ++
          StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf false) ++
          renameProgram Rolling1588Lifetime.phaseHost checkpointPrimitives.firstUnpack)) := by
      simp only [stockOddMulHead, stockOddMulAfterGroup, fieldRename_append, List.append_assoc]
    have h2 : ((((stockOddMulPrefix21 ++ renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup false 1 84)) ++
        StairSchedule.fieldRename FourScratchWindow.unprefix) ++
        StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf false)) ++
        renameProgram Rolling1588Lifetime.phaseHost checkpointPrimitives.firstUnpack) =
        StairField2V3Replay.exitReferenceOpening ++
        (stockOddMulLeading ++ renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup false 1 84) ++
          StairSchedule.fieldRename FourScratchWindow.unprefix ++
          StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf false) ++
          renameProgram Rolling1588Lifetime.phaseHost checkpointPrimitives.firstUnpack) := by
      simp only [stockOddMulPrefix21, List.append_assoc]
    rw [h1, h2, run_append Stair44Kernel.mulLead, run_append StairField2V3Replay.exitReferenceOpening,
        WindowStockHead.leadM k F, WindowStockHead.countM]
  rw [hlead_eq]
  let P21 := stockOddMulPrefix21
  let POg := renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup false 1 84)
  let PUn := StairSchedule.fieldRename FourScratchWindow.unprefix
  let PFp := StairSchedule.fieldRename (JointOdd1588.hostedFirstPacketOdd WindowCallerCosts.oddFirstHalf false)
  let PFu := renameProgram Rolling1588Lifetime.phaseHost checkpointPrimitives.firstUnpack
  let m1234 := m.take (measurementCount (((P21 ++ POg) ++ PUn) ++ PFp))
  let m25 := m.drop (measurementCount (((P21 ++ POg) ++ PUn) ++ PFp))
  let m123 := m1234.take (measurementCount ((P21 ++ POg) ++ PUn))
  let mFp := m1234.drop (measurementCount ((P21 ++ POg) ++ PUn))
  let m12 := m123.take (measurementCount (P21 ++ POg))
  let mUn := m123.drop (measurementCount (P21 ++ POg))
  let m21 := m12.take (measurementCount P21)
  let mOg := m12.drop (measurementCount P21)
  have hsplit5 : run ((((P21 ++ POg) ++ PUn) ++ PFp) ++ PFu) m s =
      run PFu m25 (run PFp mFp (run PUn mUn (run POg mOg (run P21 m21 s)))) := by
    rw [run_append (((P21 ++ POg) ++ PUn) ++ PFp),
        run_append ((P21 ++ POg) ++ PUn),
        run_append (P21 ++ POg),
        run_append P21]
  rw [hsplit5]
  -- Cut 21: `stockOddMul_cut21` gives `u21` with `OddRel a21 (run (cut (xps k) 21) u21 s)`!
  obtain ⟨⟨u21, hrel21⟩, _⟩ := stockOddMul_cut21 k F m21
  let a21 := run P21 m21 s
  let a22 := run POg mOg a21
  let a23 := run PUn mUn a22
  let a24 := run PFp mFp a23
  -- Piece 21: `ogroup false 1 84` vs `grpFL bestLoans 0 1 84`!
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
    cleanCut_after (exitGroupsRolesAfter_xps k 21 0 1 84 (by simp))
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
  -- Piece 22: `fieldRename FourScratchWindow.unprefix` (disjoint from `ryWires`)!
  have hrel23 := oddRel_disjoint PUn (disjoint_ryWires_fieldRename unprefix_notRY) hrel22 mUn
  let u23 := WindowFieldJourney.joinTapes (cut (xps k) 22) u22 mUn
  have hb23 : run PUn mUn (run (cut (xps k) 22) u22 s) =
      run (cut (xps k) 23) u23 s := by
    rw [cut_succ (xps k) 22 (xL k 22 (by decide)), x22_L, WindowFieldJourney.joined]
  rw [hb23] at hrel23
  -- Piece 23: relate `b23 = run (cut (xps k) 23) u23 s` to `s23` (`EncodedFieldFrame true origin (exitHeadPayload origin F0.Y)`) via `rch21` + `mul_cut23_frame`!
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
      -- Step 21 (`grpFL bestLoans 0 1 84` vs `grpF 1 84` on `YE`):
      -- Note: `grpFL bestLoans 0 1 84` and `grpF 1 84` act identically on `YE` (cut 85) via `StairGroups.groups_run_eq`!
      -- Even simpler: `grpFL StairConcrete.bestLoans 0 1 84 = grpF 1 84`? YES!! `def_ = 0`, `StairGroups.groups_zero`!!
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
    obtain ⟨origin, ctx, en, tr, s23, hfr23, hag23⟩ := mul_cut23_frame k F0 mOpen mBody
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
    exitFirstBefore_xps k s ⟨F⟩ u23
  have hcleanOut23 : ∀ q ∈ StairSchedule.exclusiveRoles.map fieldMap,
      (run (StairSchedule.fieldRename (Rolling1588.placedFirstPacket false)) mFp (run (cut (xps k) 23) u23 s)).basis q = false :=
    cleanCut_after (exitFirstRolesAfter_xps k)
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
  have hag25 := agreeOutsideR_disjoint PFu firstUnpack_notFieldR ha24_agR m25
  -- Relate `run (renameProgram phaseHost firstUnpack) m25 (run (cut (xps k) 24) u24 s)` to `run oldMulHead u25_H s`!
  let u25_H := WindowFieldJourney.joinTapes (Stair44MultiplyCut.beforeClose hostPlan) u24 m25
  have hold25 : run WindowMiddleContract.oldMulHead u25_H s =
      run PFu m25 (run (cut (xps k) 24) u24 s) := by
    have hsh : WindowMiddleContract.oldMulHead = Stair44Kernel.beforeX := rfl
    rw [hsh, WindowStockHead.beforeM k F, Stair44Kernel.stockBeforeX, WindowFieldJourney.joined,
        ← Stair44MultiplyCut.selected k hostPlan]
    exact congrArg (run PFu m25)
      (by unfold cut; exact Stair44HostedCut.exit k 24 s ⟨F⟩ u24)
  -- Identify `Y0 / 2 * F.x = F.Y * F.x / 2` via `Stair44Kernel.mul_run` + `centerWord_injective`!
  have hY0_eq : Y0 / 2 * (F.x : Fp) = F.Y * (F.x : Fp) / 2 := by
    have hb24_R : regValue fieldR (run (cut (xps k) 24) u24 s).basis = centerWord (Y0 / 2 * (F.x : Fp)) := by
      rw [← hb24_eq]
      have h1 := hfp23.2.2.2.1
      rw [hV_eq] at h1
      exact h1
    have hb25_R : regValue fieldR (run WindowMiddleContract.oldMulHead u25_H s).basis = centerWord (Y0 / 2 * (F.x : Fp)) := by
      rw [hold25, regValue_run_disjoint_R_mul PFu firstUnpack_notFieldR m25]
      exact hb24_R
    let mFull := WindowFieldJourney.joinTapes WindowMiddleContract.oldMulHead u25_H []
    have hfull_R1 : regValue fieldR (run (Stair44Kernel.multiplication k) mFull s).basis = centerWord (Y0 / 2 * (F.x : Fp)) := by
      have hmt : Stair44WalkRun.backward true 409 ++ renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k) =
          Stair44Kernel.mulRawTail k := rfl
      rw [WindowMiddleContract.old_mul_head_split k, hmt, WindowFieldJourney.joined,
          regValue_run_disjoint_R_mul _ (mulRawTail_notFieldR k) []]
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
      exact (regValue_pull_put_eq_R _ outMap_symm_fix_fieldR _ _ hpk_notR _).trans hkx
    exact centerWord_injective (hfull_R1.symm.trans hfull_R2)
  refine ⟨u25_H, by rw [hold25]; exact hag25, ?_⟩
  have ha25_R : regValue fieldR (run PFu m25 a24).basis = P1Life.oddWord (Y0 / 2 * (F.x : Fp)) := by
    rw [regValue_run_disjoint_R_mul PFu firstUnpack_notFieldR m25 a24]
    have h1 := hfp23.2.1
    rw [hV_eq] at h1
    exact h1
  rw [← hY0_eq]; exact ha25_R


end ECDSAAdd.Entrant.OddStockLockstep

end

end
-- ==== end OddLockstepMul ====

-- ==== begin: multiplication lockstep ====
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

attribute [local irreducible] run measurementCount wires renameProgram cut

theorem mulConvWork_off : ∀ q ∈ OddFullPass.HalfConvertOdd.convWork StairBoundaryLoan.converterLayout760, Off q := by
  have h : (OddFullPass.HalfConvertOdd.convWork StairBoundaryLoan.converterLayout760).all
      (fun q => decide (q ∉ EP)) = true := by decide +kernel
  intro q hq
  exact off_of_not_EP q (of_decide_eq_true (List.all_eq_true.mp h q hq))

/-- Canonical-frame register values: `fieldR = Y.val`, `fieldY = 0`. -/
theorem mulCanonical_RY (origin : BasisState) (Y : Fp) (s_rec : State)
    (hrec : Rolling1588Frame.EncodedCanonicalFrame false origin Y 0 s_rec) :
    regValue fieldR s_rec.basis = Y.val ∧ regValue fieldY s_rec.basis = 0 := by
  obtain ⟨raw, _, hpair, henc⟩ := hrec
  have hpR : regValue fieldR raw.basis = Y.val := by
    have h1 := hpair.1
    rw [skywalkSharedField_z_eq_fieldR, Arithmetic.regValue_append] at h1
    have hlen : fieldR.length = 256 := by simp [fieldR, wireBlock_length]
    have hlt : Y.val < 2 ^ 256 := lt_trans Y.val_lt (by decide)
    rw [hlen] at h1
    have hbit0 : regValue [base 2312] raw.basis = 0 := by
      by_contra hne
      have hge : 2 ^ 256 ≤ 2 ^ 256 * regValue [base 2312] raw.basis :=
        Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hne)
      omega
    rw [hbit0, Nat.mul_zero, Nat.add_zero] at h1
    exact h1
  have hpY : regValue fieldY raw.basis = 0 := by
    have h1 := hpair.2.1
    rw [skywalkSharedField_a_eq_fieldY, Arithmetic.regValue_append, ZMod.val_zero] at h1
    omega
  have keep : ∀ q, q ∈ ryWires → (run (Rolling1588.allEncode base false 102) [] raw).basis q = raw.basis q :=
    fun q hq => run_preserves_outside _ [] raw q (fun hw => allEncode_notRY false q hw hq)
  constructor
  · rw [← pullState_sig511_regValue_R, henc]
    exact (regValue_congr fieldR _ _ (fun q hq => keep q ((mem_ryWires_iff q).mpr (Or.inl hq)))).trans hpR
  · rw [← pullState_sig511_regValue_Y, henc]
    exact (regValue_congr fieldY _ _ (fun q hq => keep q ((mem_ryWires_iff q).mpr (Or.inr hq)))).trans hpY

/-- The odd-word centering converter is absorbed: on a field state whose pulled view agrees on `Off`
with a canonical record, `liftF center760OddLoan` produces exactly any state that agrees outside
`fieldR` and holds `oddWord (Y / 2)` there. -/
theorem mulCenter_absorb (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (ha : regValue (skywalkSharedField base).a origin = 0) (Y : Fp) (b s_rec : State)
    (hrec : Rolling1588Frame.EncodedCanonicalFrame false origin Y 0 s_rec)
    (hpb : ∀ q, Off q → (pullIn b).basis q = s_rec.basis q)
    (b' : State) (hag : AgreeOutsideR b' b) (hval : regValue fieldR b'.basis = P1Life.oddWord (Y / 2))
    (mc : List Bool) :
    run (liftF OddFullPass.HalfConvertOdd.center760OddLoan) mc b = b' := by
  have hs := mulCanonical_RY origin Y s_rec hrec
  have hcw_s := convWork_clean_of_encodedCanonical origin ctx ha Y s_rec hrec
  let u := pullIn b
  have huR : regValue fieldR u.basis = Y.val :=
    (regValue_congr _ _ _ (fun q hq => hpb q (ryWires_off q ((mem_ryWires_iff q).mpr (Or.inl hq))))).trans hs.1
  have hcw : ∀ q ∈ OddFullPass.HalfConvertOdd.convWork StairBoundaryLoan.converterLayout760, u.basis q = false :=
    fun q hq => (hpb q (mulConvWork_off q hq)).trans (hcw_s q hq)
  have hy43 : ∀ q ∈ OddFullPass.HalfConvertOdd.yHosts44, u.basis q = false := fun q hq => by
    have hy := yHosts44_sub_fieldY q hq
    exact (hpb q (ryWires_off q ((mem_ryWires_iff q).mpr (Or.inr hy)))).trans
      ((regValue_zero fieldY s_rec.basis).mp hs.2 q hy)
  have heq := OddFullPass.HalfConvertOdd.center760OddLoan_run_eq_centerOdd Y u mc
    (by rw [converterLayout760_word_eq_fieldR]; exact huR) hcw hy43
  have hc := OddFullPass.HalfConvertOdd.centerOdd_correct StairBoundaryLoan.converterLayout760
    StairBoundaryLoan.converterLayout760_facts.widths converterLayout760_wires_nodup Y u mc
    (by rw [converterLayout760_word_eq_fieldR]; exact huR) hcw
  rw [converterLayout760_word_eq_fieldR] at hc
  rw [liftF_run, heq]
  apply State.extensionality
  · exact hc.1.trans hag.1.symm
  · funext q
    change (run _ mc u).basis (fieldPlaceInv q) = b'.basis q
    by_cases hq : q ∈ fieldR
    · rw [fieldPlaceInv_fix_ryWires q ((mem_ryWires_iff q).mpr (Or.inl hq))]
      have hv : regValue fieldR (run (OddFullPass.HalfConvertOdd.centerOdd StairBoundaryLoan.converterLayout760) mc u).basis =
          regValue fieldR b'.basis := hc.2.1.trans hval.symm
      exact (regValue_eq_iff _ _ _).mp hv q hq
    · have hq' : fieldPlaceInv q ∉ fieldR := by
        intro hmem
        have e := fieldPlace_fix_ryWires _ ((mem_ryWires_iff _).mpr (Or.inl hmem))
        rw [fieldPlace_inv] at e
        exact hq (e ▸ hmem)
      rw [hc.2.2.2 _ hq']
      change b.basis (fieldPlace (fieldPlaceInv q)) = b'.basis q
      rw [fieldPlace_inv]
      exact (hag.2 q hq).symm

theorem mulOpening_odd (k : Nat) {s : State} (F : ExitFrame k s) {t : State}
    (hag : AgreeOutsideR t s) (m : List Bool) :
    AgreeOutsideR (run StairField2V3Replay.exitReferenceOpening m t)
      (run StairField2V3Replay.exitReferenceOpening m s) ∧
    regValue fieldR (run StairField2V3Replay.exitReferenceOpening m t).basis = regValue fieldR t.basis := by
  have hin_t : SkywalkArithmeticInput base F.x (regValue fieldR t.basis) t.basis :=
    FrontierEntry1591Kernel.paired_input F.x F.Y.val s t F.input hag.2
  have ht := first_phase_hosted false F.sharedNodup F.historyAbove F.x _ F.x_pos F.x_lt t m hin_t
  have hs := first_phase_hosted false F.sharedNodup F.historyAbove F.x F.Y.val F.x_pos F.x_lt s m F.input
  have avoid : ∀ q ∈ wires (Rolling1588.firstPhase false), q ∉ fieldR := fun q hq =>
    FrontierEntry1591Kernel.pool_away_numerator q
      (List.mem_toFinset.mp (ParityXExitInverse23Kernel.first_pool false hq))
  rw [StairField2V3Replay.exitReferenceOpening, ht, hs]
  exact ⟨agreeOutsideR_disjoint _ avoid hag m, regValue_fieldR_disjoint _ avoid t m⟩

theorem mulP03tail_notFieldR : ∀ q ∈ wires (StairSchedule.paritySetup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename FourScratchWindow.clearProgram), q ∉ fieldR := by
  have h : StairWireCheck.allSites notFieldR (StairSchedule.paritySetup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename FourScratchWindow.clearProgram) = true := by decide +kernel
  exact fun q hq => (notFieldR_iff q).mp (StairWireCheck.allSites_sound notFieldR _ h q hq)


def stockOddMulBeforeParityNC : Program :=
  StairSchedule.hostedX ++ StairSchedule.fieldRename (WindowParityCaller.exitLowPrefixOddNC OddFullPass.P1LifeLoan.hostPlan1542)

def stockOddMulLeadingNC : Program :=
  StairSchedule.paritySetup ++ stockOddMulBeforeParityNC ++ StairSchedule.paritySetup ++ stockOddMulBeforeGroup

def stockOddMulPrefix21NC : Program :=
  StairField2V3Replay.exitReferenceOpening ++ stockOddMulLeadingNC

def stockOddMulHeadNC : Program :=
  (((Stair44Kernel.mulLead ++ stockOddMulLeadingNC) ++
    renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup false 1 84)) ++
    stockOddMulAfterGroup) ++
  renameProgram Rolling1588Lifetime.phaseHost checkpointPrimitives.firstUnpack

/-- Pieces 0-3 of the stock multiplication head, shared by the old and the new prefix. -/
def mulP03 : Program :=
  StairField2V3Replay.exitReferenceOpening ++ StairSchedule.paritySetup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename FourScratchWindow.clearProgram

/-- What follows the centering converter in the old cut-21 prefix. -/
def mulR21 : Program :=
  liftF (WindowParityCaller.exitHeadPrefixOddNC OddFullPass.P1LifeLoan.hostPlan1542) ++
    StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.paritySetup ++ stockOddMulBeforeGroup

theorem prefix21_split : stockOddMulPrefix21 =
    mulP03 ++ (liftF OddFullPass.HalfConvertOdd.center760OddLoan ++ mulR21) := by
  simp only [stockOddMulPrefix21, stockOddMulLeading, stockOddMulBeforeParity, mulP03, mulR21,
    OddFullPass.P1LifeLoan.exitLowPrefixOdd, OddFullPass.P1LifeLoan.exitHeadPrefixOdd, WindowParityCaller.exitHeadPrefixOddNC,
    liftF, fieldRename_append, Six505.rename_append, List.append_assoc]

theorem prefix21NC_split : stockOddMulPrefix21NC = mulP03 ++ mulR21 := by
  simp only [stockOddMulPrefix21NC, stockOddMulLeadingNC, stockOddMulBeforeParityNC, mulP03, mulR21,
    WindowParityCaller.exitLowPrefixOddNC, liftF, fieldRename_append, Six505.rename_append, List.append_assoc]

/-- The record facts at the input of the centering converter (pieces 0-3 run on `s`). -/
theorem cut4_record (k : Nat) {s : State} (F : ExitFrame k s) (m0 : List Bool) :
    ∃ origin, FrontierReplay1591.Context origin ∧ regValue (skywalkSharedField base).a origin = 0 ∧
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
  refine ⟨origin', ctx', ha', force v, input', ?_⟩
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

theorem mulP03_agree (k : Nat) {s : State} (F : ExitFrame k s) {t : State}
    (hag : AgreeOutsideR t s) (m0 : List Bool) :
    AgreeOutsideR (run mulP03 m0 t) (run mulP03 m0 s) ∧
      regValue fieldR (run mulP03 m0 t).basis = regValue fieldR t.basis := by
  have hsh : mulP03 = StairField2V3Replay.exitReferenceOpening ++
      (StairSchedule.paritySetup ++ StairSchedule.hostedX ++
        StairSchedule.fieldRename FourScratchWindow.clearProgram) := by
    simp only [mulP03, List.append_assoc]
  have op := mulOpening_odd k F hag (m0.take (measurementCount StairField2V3Replay.exitReferenceOpening))
  have e (u : State) : run mulP03 m0 u = run (StairSchedule.paritySetup ++ StairSchedule.hostedX ++
      StairSchedule.fieldRename FourScratchWindow.clearProgram)
      (m0.drop (measurementCount StairField2V3Replay.exitReferenceOpening))
      (run StairField2V3Replay.exitReferenceOpening
        (m0.take (measurementCount StairField2V3Replay.exitReferenceOpening)) u) := by
    rw [hsh, run_append]
  rw [e t, e s]
  exact ⟨agreeOutsideR_disjoint _ mulP03tail_notFieldR op.1 _,
    (regValue_fieldR_disjoint _ mulP03tail_notFieldR _ _).trans op.2⟩

/-- The new cut-21 prefix on the odd-word input `t` is the old prefix on the canonical input `s`. -/
theorem prefix21NC_eq (k : Nat) {s : State} (F : ExitFrame k s) {t : State}
    (hag : AgreeOutsideR t s) (hval : regValue fieldR t.basis = P1Life.oddWord (F.Y / 2)) (m : List Bool) :
    run stockOddMulPrefix21NC m t =
      run stockOddMulPrefix21 (WindowFieldJourney.joinTapes mulP03 (m.take (measurementCount mulP03))
        (WindowFieldJourney.joinTapes (liftF OddFullPass.HalfConvertOdd.center760OddLoan) []
          (m.drop (measurementCount mulP03)))) s := by
  rw [prefix21_split, prefix21NC_split, WindowFieldJourney.joined, WindowFieldJourney.joined, run_append]
  obtain ⟨origin, ctx, ha, s_rec, hrec, hpb⟩ := cut4_record k F (m.take (measurementCount mulP03))
  have ag := mulP03_agree k F hag (m.take (measurementCount mulP03))
  exact congrArg (run mulR21 (m.drop (measurementCount mulP03)))
    (mulCenter_absorb origin ctx ha F.Y _ s_rec hrec hpb _ ag.1 (ag.2.trans hval) []).symm

theorem mulPullPhaseHost_odd (k : Nat) {s : State} (F : ExitFrame k s) {t : State}
    (hag : AgreeOutsideR t s) : pullState Rolling1588Lifetime.phaseHost t = t := by
  have hpull_s := StairField13V3Clean.pull_phaseHost_exit F
  apply State.extensionality
  · rfl
  · funext q
    by_cases hr : q ∈ fieldR
    · change t.basis (Rolling1588Lifetime.phaseHost q) = t.basis q
      rw [phaseHost_fix_fieldR q hr]
    · have hnr : Rolling1588Lifetime.phaseHost q ∉ fieldR := by
        intro hmem
        have hf := phaseHost_fix_fieldR (Rolling1588Lifetime.phaseHost q) hmem
        exact hr (Rolling1588Lifetime.phaseHost.injective hf ▸ hmem)
      change t.basis (Rolling1588Lifetime.phaseHost q) = t.basis q
      rw [hag.2 _ hnr, hag.2 _ hr]
      exact congrFun (congrArg State.basis hpull_s) q

/-- `mulLead` replays as `exitReferenceOpening` also on the odd-word input (it never reads `fieldR`). -/
theorem leadM_odd (k : Nat) {s : State} (F : ExitFrame k s) {t : State} (hag : AgreeOutsideR t s)
    (m : List Bool) :
    run Stair44Kernel.mulLead m t = run StairField2V3Replay.exitReferenceOpening m t := by
  have hin_t : SkywalkArithmeticInput base F.x (regValue fieldR t.basis) t.basis :=
    FrontierEntry1591Kernel.paired_input F.x F.Y.val s t F.input hag.2
  have hpull := mulPullPhaseHost_odd k F hag
  apply MappedCompressed.pullState_perm_injective Rolling1588Lifetime.phaseHost
  rw [Stair44Kernel.mulLead, StairField2V3Replay.exitReferenceOpening,
    run_rename _ Rolling1588Lifetime.phaseHost.injective, run_rename _ Rolling1588Lifetime.phaseHost.injective,
    hpull, WindowStockHead.shapeM]
  exact Stair44Kernel.with_tail false 489 F.x _ (by decide) F.x_pos F.x_lt F.sharedNodup t hin_t _ m

theorem mulSwapHead (A B V : Program) (s : State) (m : List Bool)
    (cnt : measurementCount A = measurementCount B) (same : ∀ u, run A u s = run B u s) :
    run (A ++ V) m s = run (B ++ V) m s := by
  rw [run_append, run_append, cnt, same]

def mulHeadTail : Program :=
  renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup false 1 84) ++ stockOddMulAfterGroup ++
    renameProgram Rolling1588Lifetime.phaseHost checkpointPrimitives.firstUnpack

/-- The new stock multiplication head on the odd-word input `t` is the old one on `s`. -/
theorem mulHeadNC_eq (k : Nat) {s : State} (F : ExitFrame k s) {t : State}
    (hag : AgreeOutsideR t s) (hval : regValue fieldR t.basis = P1Life.oddWord (F.Y / 2)) (m : List Bool) :
    ∃ M, run stockOddMulHeadNC m t = run stockOddMulHead M s := by
  have hNC : stockOddMulHeadNC = Stair44Kernel.mulLead ++ (stockOddMulLeadingNC ++ mulHeadTail) := by
    simp only [stockOddMulHeadNC, mulHeadTail, List.append_assoc]
  have hOld : stockOddMulHead = Stair44Kernel.mulLead ++ (stockOddMulLeading ++ mulHeadTail) := by
    simp only [stockOddMulHead, mulHeadTail, List.append_assoc]
  have p21NC : StairField2V3Replay.exitReferenceOpening ++ (stockOddMulLeadingNC ++ mulHeadTail) =
      stockOddMulPrefix21NC ++ mulHeadTail := by
    simp only [stockOddMulPrefix21NC, List.append_assoc]
  have p21 : StairField2V3Replay.exitReferenceOpening ++ (stockOddMulLeading ++ mulHeadTail) =
      stockOddMulPrefix21 ++ mulHeadTail := by
    simp only [stockOddMulPrefix21, List.append_assoc]
  let c := measurementCount stockOddMulPrefix21NC
  let M := WindowFieldJourney.joinTapes stockOddMulPrefix21
    (WindowFieldJourney.joinTapes mulP03 ((m.take c).take (measurementCount mulP03))
      (WindowFieldJourney.joinTapes (liftF OddFullPass.HalfConvertOdd.center760OddLoan) []
        ((m.take c).drop (measurementCount mulP03)))) (m.drop c)
  refine ⟨M, ?_⟩
  rw [hNC, hOld, mulSwapHead _ _ _ t m WindowStockHead.countM (leadM_odd k F hag),
    mulSwapHead _ _ _ s M WindowStockHead.countM (WindowStockHead.leadM k F), p21NC, p21,
    WindowFieldJourney.joined, run_append, prefix21NC_eq k F hag hval]

theorem stockOddMulNC_cut21 (k : Nat) {s : State} (F : ExitFrame k s) {t : State}
    (hag : AgreeOutsideR t s) (hval : regValue fieldR t.basis = P1Life.oddWord (F.Y / 2)) (m : List Bool) :
    let a21 := run stockOddMulPrefix21NC m t
    (∃ n, OddRel P1Life.oddWord P1Life.oddWord a21 (run (cut (xps k) 21) n s)) ∧
    (∃ origin, FrontierReplay1591.Context origin ∧ origin (base 2400) = true ∧
      TraceOK F.x origin ∧ WindowFieldView.OCut 85 origin (pullIn a21) ∧
      StairPacket.WindowFieldView.TagReady (pullIn a21)) := by
  intro a21
  have e : a21 = _ := prefix21NC_eq k F hag hval m
  rw [e]
  exact stockOddMul_cut21 k F _

theorem stockOddMulHeadNC_agree_oldMulHead (k : Nat) {s : State} (F : ExitFrame k s) {t : State}
    (hag : AgreeOutsideR t s) (hval : regValue fieldR t.basis = P1Life.oddWord (F.Y / 2)) (m : List Bool) :
    ∃ n, AgreeOutsideR (run stockOddMulHeadNC m t) (run WindowMiddleContract.oldMulHead n s) ∧
      regValue fieldR (run stockOddMulHeadNC m t).basis = P1Life.oddWord (F.Y * (F.x : Fp) / 2) := by
  obtain ⟨M, hM⟩ := mulHeadNC_eq k F hag hval m
  rw [hM]
  exact stockOddMulHead_agree_oldMulHead k F M

end ECDSAAdd.Entrant.OddStockLockstep

end
-- ==== end: multiplication lockstep ====

-- ==== begin MainTail ====
section

section

section

namespace ECDSAAdd.Entrant.StairPacket.WindowKernelReplay
open Arithmetic MappedCompressed Secp256k1 Rolling1588Lifetime FlagEntry StairConcreteAssembly StockArchiveBanks
open WindowMiddleContract WindowStockHead
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
attribute [local irreducible] run measurementCount wires renameProgram

theorem tail (d:Bool) (n x:Nat) (nz:0 < x) (lt:x<p) (cut:421+n∈[425,505,506])
    (a ref:State) (P:Program) (m:List Bool)
    (pair:Paired d x (pullState phaseHost a) (pullState phaseHost ref) (StockRowVector.rows x p))
    (known:Endpoint d x (420+n) (pullState phaseHost ref)):
    ∃old,run (renameProgram phaseHost (WindowWalkCosts.backward d n++P)) m a=
      run (renameProgram phaseHost (Stair44WalkRun.backward d (405+n)++P)) old ref:=by
  obtain ⟨s,enc,stage,ag⟩:=known
  obtain ⟨old,eq⟩:=StockWalkEndpoints.closed d n x nz lt cut s _ _ m enc stage pair ag
  let A:=WindowWalkCosts.backward d n
  let B:=Stair44WalkRun.backward d (405+n)
  let suffix:=m.drop (measurementCount A)
  refine ⟨pfx (measurementCount B) old++suffix,?_⟩
  apply MappedCompressed.pullState_perm_injective phaseHost
  rw [run_rename _ phaseHost.injective,run_rename _ phaseHost.injective,Stair44PointSecond.joinRecords]
  rw [run_append,run_take]
  exact congrArg (run P suffix) eq

theorem compose {A B P Q:Program} {s:State} {m old:List Bool}
    (h:∃r,run P (m.drop (measurementCount A)) (run A m s)=run Q r (run B old s)):
    ∃r,run (A++P) m s=run (B++Q) r s:=by
  obtain ⟨post,close⟩:=h
  refine ⟨pfx (measurementCount B) old++post,?_⟩
  rw [Stair44PointSecond.joinRecords,run_append,run_take]
  exact close
theorem div_run (geometry:WindowMiddleContract.entry) {t:State} (F:EntryFrame t) (m:List Bool):
    ∃old,run WindowKernelPrograms.division m t=run Stair44Kernel.division old t:=by
  obtain ⟨head,v⟩:=geometry F m
  rw [div_head_split,old_div_head_split]
  exact compose (old:=head) (tail false 85 F.x F.x_pos F.x_lt (by decide) _ _ _ _ v (div_endpoint F head))

theorem mul_run (geometry:WindowMiddleContract.exit) (k:Nat) {t:State} (F:ExitFrame k t) (m:List Bool):
    ∃old,run (WindowKernelPrograms.multiplication k) m t=run (Stair44Kernel.multiplication k) old t:=by
  obtain ⟨head,v⟩:=geometry k F m
  rw [mul_head_split,old_mul_head_split]
  exact compose (old:=head) (tail true 4 F.x F.x_pos F.x_lt (by decide) _ _ _ _ v (mul_endpoint k F head))

theorem division_correct (geometry:WindowMiddleContract.entry):
    FrontierEntry1591Callers.EntryCorrect WindowKernelPrograms.division:=by
  intro hn hl ho hf x Y hx0 hx s t m input hg hs phase eq val
  let F:EntryFrame t:=⟨hn,hl,ho,hf,x,Y,hx0,hx,s,input,hg,hs,phase,eq,val⟩
  obtain ⟨old,same⟩:=div_run geometry F m
  dsimp only
  rw [same]
  exact Stair44Kernel.division_correct hn hl ho hf x Y hx0 hx s t old input hg hs phase eq val

theorem afterPull (f : Wire → Wire) (s t : State) (h : s=pullState f t) : s.phase=t.phase := by
  subst s
  rfl

theorem afterPut (s t : State) (q : Wire) (v : Bool) (h : s=ParityEven.put t q v) : s.phase=t.phase := by
  subst s
  rfl

theorem correctPhase {K : Program} {k : Nat} (law : ParityXExitInverse23Kernel.ExitNegCorrect K k)
    {s : State} (F : ExitFrame k s) (m : List Bool) : (run K m s).phase=s.phase :=
  (law F.sharedNodup F.historyAbove F.selectorsAway F.transcript F.x F.Y F.x_pos F.x_lt s m F.input
    F.selectorG_zero F.selectorS_zero).1

theorem old_phase (k:Nat) {s:State} (F:ExitFrame k s) (m:List Bool):
    (run (Stair44Kernel.multiplication k) m s).phase=s.phase:=by
  have a := afterPull _ _ _ (Stair44Kernel.mul_run k F m)
  have b := afterPut _ _ _ _ (StairCallerReplay.hostedExit_pw Stair44Kernel.hostReplay k F.k_lt F.sharedNodup F.historyAbove
    F.selectorsAway F.transcript F.x F.Y F.x_pos F.x_lt s m F.input F.selectorG_zero F.selectorS_zero)
  exact a.trans (b.trans (correctPhase (ParityXExitInverse23Kernel.kernelX_correct k F.k_lt) F m))

theorem multiplication_eq (geometry:WindowMiddleContract.exit) (k:Nat) {t:State} (F:ExitFrame k t) (m:List Bool):
    run (WindowKernelPrograms.multiplication k) m t=run (Stair44Kernel.multiplication k) m t:=by
  obtain ⟨other,eq⟩:=mul_run geometry k F m
  rw [eq]
  exact State.extensionality _ _ ((old_phase k F other).trans (old_phase k F m).symm)
    (Arithmetic.run_basis_records _ _ _ _ _ rfl)

theorem stdOfOdd_val (tOdd : State) (Y : Fp) :
    regValue OddStockLockstep.fieldR (OddStockLockstep.stdOfOdd tOdd Y).basis = BalancedField.centerWord (Y / 2) := by
  let tStd := OddStockLockstep.stdOfOdd tOdd Y
  have hlt : BalancedField.centerWord (Y / 2) < 2 ^ 256 := (BalancedField.centerWord_valid (Y / 2)).1
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 256
  · have hlen : OddStockLockstep.fieldR.length = 256 := by simp [OddStockLockstep.fieldR, wireBlock_length]
    have hbit := Arithmetic.regValue_bit OddStockLockstep.fieldR i 0 tStd.basis (by omega)
    have hget : OddStockLockstep.fieldR.getD i 0 = base (2056 + i) := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      simp [OddStockLockstep.fieldR, wireBlock]
    rw [hget] at hbit
    have hmem : base (2056 + i) ∈ OddStockLockstep.fieldR :=
      List.mem_map.mpr ⟨2056 + i, by simp only [List.mem_range'_1]; omega, rfl⟩
    have hsub : base (2056 + i) - 2072 = i := by change (2056 + i) + 16 - 2072 = i; omega
    have htb : tStd.basis (base (2056 + i)) = (BalancedField.centerWord (Y / 2)).testBit i := by
      simp only [tStd, OddStockLockstep.stdOfOdd, dif_pos hmem, hsub]
    rw [htb] at hbit
    rw [Nat.testBit_eq_decide_div_mod_eq, ← hbit]
    cases (BalancedField.centerWord (Y / 2)).testBit i <;> decide
  · have hlen : OddStockLockstep.fieldR.length = 256 := by simp [OddStockLockstep.fieldR, wireBlock_length]
    have hlt1 : regValue OddStockLockstep.fieldR tStd.basis < 2 ^ 256 := hlen ▸ Arithmetic.regValue_lt OddStockLockstep.fieldR tStd.basis
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem stdOfOdd_agree (tOdd : State) (Y : Fp) :
    OddStockLockstep.AgreeOutsideR tOdd (OddStockLockstep.stdOfOdd tOdd Y) :=
  ⟨rfl, fun q hq => by simp only [OddStockLockstep.stdOfOdd, dif_neg hq]⟩

theorem outMap_clean_exit {k : Nat} {s : State} (F : ExitFrame k s) :
    pullState Stair44Kernel.outMap.symm s = s := by
  let pairs : List (Wire × Wire) := [(base 1542, base 500), (base 1026, base 501), (base 1541, base 502),
    (base 723, base 503), (base 724, base 504)]
  let ok (q : Wire) := phaseHost q ∈ skywalkSharedWires base ∧ phaseHost q ∉ wireBlock base 770 256 ∧
    phaseHost q ∉ wireBlock base 2056 256
  have small : ∀ ab ∈ pairs, ok ab.1 ∧ ok ab.2 := by unfold ok; decide +kernel
  have z (q : Wire) (hq : ok q) : (pullState phaseHost s).basis q = false := F.input.2.2 _ hq.1 hq.2.1 hq.2.2
  have fixed : pullState Stair44Kernel.rawOut (pullState phaseHost s) = pullState phaseHost s :=
    (Stair44PointMap.clean_chain pairs id _ _ (fun ab hab => ⟨z _ (small ab hab).1, z _ (small ab hab).2⟩)).mpr rfl
  have inv := congrArg (pullState Stair44Kernel.rawOut.symm) fixed
  rw [Stair44PlacedHead.unpull] at inv
  apply MappedCompressed.pullState_perm_injective phaseHost
  apply State.extensionality
  · rfl
  · funext q
    have hconj : ((phaseHost.symm.trans Stair44Kernel.rawOut).trans phaseHost).symm (phaseHost q) =
        phaseHost (Stair44Kernel.rawOut.symm q) := by
      simp only [Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
    exact (congrArg s.basis hconj).trans (congrFun (congrArg State.basis inv.symm) q)

theorem regValue_pull_eq_R_tail (f : Wire → Wire) (hfix : ∀ q ∈ OddStockLockstep.fieldR, f q = q)
    (st : State) : regValue OddStockLockstep.fieldR (pullState f st).basis = regValue OddStockLockstep.fieldR st.basis :=
  regValue_congr OddStockLockstep.fieldR (pullState f st).basis st.basis
    (fun q hq => by change st.basis (f q) = st.basis q; rw [hfix q hq])

theorem regValue_run_disjoint_R_tail (P : Program) (h : ∀ q ∈ wires P, q ∉ OddStockLockstep.fieldR)
    (m : List Bool) (s : State) :
    regValue OddStockLockstep.fieldR (run P m s).basis = regValue OddStockLockstep.fieldR s.basis :=
  regValue_congr OddStockLockstep.fieldR (run P m s).basis s.basis
    (fun q hq => run_preserves_outside P m s q (fun hw => h q hw hq))

theorem pullState_basis_tail (f : Wire → Wire) (st : State) (q : Wire) :
    (pullState f st).basis q = st.basis (f q) := rfl

theorem pullState_phase_tail (f : Wire → Wire) (st : State) :
    (pullState f st).phase = st.phase := rfl

theorem unpull_symm (e : Equiv.Perm Wire) (s : State) :
    pullState e (pullState e.symm s) = s := by
  apply State.extensionality
  · rfl
  · funext q
    change s.basis (e.symm (e q)) = s.basis q
    rw [e.symm_apply_apply]

end ECDSAAdd.Entrant.StairPacket.WindowKernelReplay

end

-- ==== begin: multiplication kernel ====
section

namespace ECDSAAdd.Entrant.StairPacket.WindowKernelPrograms
open Arithmetic MappedCompressed Baselines Stair44Placement Stair44PointMap Stair44WalkMap Stair44Kernel
open Stair44Outer Rolling1588Lifetime Secp256k1 StairConcreteAssembly StairSemanticFinal
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000
def mulBeforeNC : Program :=
  (renameProgram phaseHost (openWalk false 84 ++ Stair44Outer.forwardEnd) ++
    WindowParityCaller.exitFieldHostedNC checkpointPrimitives) ++ renameProgram phaseHost checkpointPrimitives.firstUnpack
def multiplicationNC (k : Nat) : Program := mulBeforeNC ++ renameProgram phaseHost (mulAfter k)

theorem mul_splitNC (k : Nat) : FrontierEntry1591Callers.exit (multiplicationNC k) layout =
    Stair44Splits.tick ++ WindowParityCaller.multiplyNC k := by
  change kernelPlace (multiplicationNC k) = _
  simp only [multiplicationNC, mulBeforeNC, mulAfter, openWalk, WindowParityCaller.multiplyNC, kernelPlace,
    Six505.rename_append, List.append_assoc]
  change phasePlace Stair44Kernel.firstR ++ _ = Stair44Splits.tick ++ _
  rw [Stair44Splits.tick_eq]
  rw [show Stair44PointMap.switchX (phasePlace (ParityXExitInverse23Kernel.x1N k)) =
      phasePlace (renameProgram rawX (ParityXExitInverse23Kernel.x1N k)) from
    (Stair44Splits.placeMove rawX duringX (fun q => (maps q).2.1) _).symm]
  rfl
end ECDSAAdd.Entrant.StairPacket.WindowKernelPrograms

namespace ECDSAAdd.Entrant.StairPacket.WindowMiddleContract
open Arithmetic MappedCompressed Rolling1588Lifetime Secp256k1 StairConcreteAssembly
open WindowKernelPrograms StockArchiveBanks
def mulHeadNC := mulBeforeNC
theorem mul_head_splitNC (k : Nat) : WindowKernelPrograms.multiplicationNC k = mulHeadNC ++ renameProgram phaseHost
    (WindowWalkCosts.backward true 4 ++ renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k)) := rfl
end ECDSAAdd.Entrant.StairPacket.WindowMiddleContract

namespace ECDSAAdd.Entrant.StairPacket.WindowKernelReplay
open Arithmetic MappedCompressed Secp256k1 Rolling1588Lifetime FlagEntry StairConcreteAssembly StockArchiveBanks
open WindowMiddleContract WindowStockHead
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
attribute [local irreducible] run measurementCount wires renameProgram

def OddExitContractNC : Prop :=
  ∀ (k : Nat) {s t : State} (F : ExitFrame k s), OddStockLockstep.AgreeOutsideR t s →
    regValue OddStockLockstep.fieldR t.basis = P1Life.oddWord (F.Y / 2) → ∀ (m : List Bool),
    ∃ old, Paired true F.x (pullState phaseHost (run mulHeadNC m t))
      (pullState phaseHost (run OddStockLockstep.stockOddMulHeadNC old t)) (StockRowVector.rows F.x p)

theorem outMap_clean_odd {k : Nat} {s : State} (F : ExitFrame k s) {t : State}
    (hag : OddStockLockstep.AgreeOutsideR t s) : pullState Stair44Kernel.outMap.symm t = t := by
  have hs := outMap_clean_exit F
  apply State.extensionality
  · rfl
  · funext q
    change t.basis (Stair44Kernel.outMap.symm q) = t.basis q
    by_cases hr : q ∈ OddStockLockstep.fieldR
    · rw [OddStockLockstep.outMap_symm_fix_fieldR q hr]
    · have hnr : Stair44Kernel.outMap.symm q ∉ OddStockLockstep.fieldR := by
        intro hmem
        have hf := OddStockLockstep.outMap_fix_fieldR _ hmem
        rw [Equiv.apply_symm_apply] at hf
        rw [← hf] at hmem
        exact hr hmem
      rw [hag.2 _ hnr, hag.2 _ hr]
      exact congrFun (congrArg State.basis hs) q

/-- The multiplication kernel without `center760OddLoan` meets the odd-input exit contract. -/
theorem multiplication_oddNC (geometry : OddExitContractNC) :
    ∀ k, k < p → SqOddContract.ExitMatchesOddNC
      (renameProgram Stair44Kernel.outMap.symm (WindowKernelPrograms.multiplicationNC k)) k := by
  intro k hk hn hlo ho hf x Y hx0 hx s t m input hg0 hs0 hph hsame hval
  let F : ExitFrame k s := ⟨hk, hn, hlo, ho, hf, x, Y, hx0, hx, input, hg0, hs0⟩
  have hag : OddStockLockstep.AgreeOutsideR t s := ⟨hph, hsame⟩
  have hval' : regValue OddStockLockstep.fieldR t.basis = P1Life.oddWord (F.Y / 2) := hval
  obtain ⟨head, v⟩ := geometry k F hag hval' (m.take (measurementCount mulHeadNC))
  obtain ⟨nOld, hAgHead, hValHead⟩ := OddStockLockstep.stockOddMulHeadNC_agree_oldMulHead k F hag hval' head
  have hEndOdd : Endpoint true x 424 (pullState phaseHost (run OddStockLockstep.stockOddMulHeadNC head t)) := by
    obtain ⟨s0, enc, st, hpool⟩ := mul_endpoint k F nOld
    refine ⟨s0, enc, st, fun q hq => ?_⟩
    have hq_notR : phaseHost q ∉ OddStockLockstep.fieldR :=
      OddStockLockstep.fieldR_disjoint_pool (phaseHost q) (Stair44DivTerm.host_pool q (List.mem_toFinset.mp hq))
    rw [pullState_basis_tail]
    have hhp := hpool q hq
    rw [pullState_basis_tail] at hhp
    exact (hAgHead.2 (phaseHost q) hq_notR).trans hhp
  obtain ⟨post, htail⟩ := tail true 4 x hx0 hx (by decide)
    (run mulHeadNC (m.take (measurementCount mulHeadNC)) t)
    (run OddStockLockstep.stockOddMulHeadNC head t)
    (renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k))
    (m.drop (measurementCount mulHeadNC)) v hEndOdd
  have hmt : Stair44WalkRun.backward true 409 ++ renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k) =
      Stair44Kernel.mulRawTail k := rfl
  have hmul_eq : run (WindowKernelPrograms.multiplicationNC k) m t =
      run (renameProgram phaseHost (Stair44Kernel.mulRawTail k))
        post (run OddStockLockstep.stockOddMulHeadNC head t) := by
    rw [mul_head_splitNC k, run_append mulHeadNC, ← hmt]; exact htail
  let mFull := WindowFieldJourney.joinTapes oldMulHead nOld post
  have hold_eq : run (Stair44Kernel.multiplication k) mFull s =
      run (renameProgram phaseHost (Stair44Kernel.mulRawTail k))
        post (run oldMulHead nOld s) := by
    rw [old_mul_head_split k, hmt, WindowFieldJourney.joined]
  have hAgFull : OddStockLockstep.AgreeOutsideR
      (run (WindowKernelPrograms.multiplicationNC k) m t)
      (run (Stair44Kernel.multiplication k) mFull s) := by
    rw [hmul_eq, hold_eq]
    exact OddStockLockstep.agreeOutsideR_disjoint _ (OddStockLockstep.mulRawTail_notFieldR k) hAgHead post
  have hValFull : regValue OddStockLockstep.fieldR (run (WindowKernelPrograms.multiplicationNC k) m t).basis =
      P1Life.oddWord (Y * (x : Fp) / 2) := by
    rw [hmul_eq, regValue_run_disjoint_R_tail _ (OddStockLockstep.mulRawTail_notFieldR k) post]
    exact hValHead
  have hren := run_rename Stair44Kernel.outMap.symm Stair44Kernel.outMap.symm.injective
    (WindowKernelPrograms.multiplicationNC k) m t
  rw [outMap_clean_odd F hag] at hren
  have hout_eq : run (renameProgram Stair44Kernel.outMap.symm (WindowKernelPrograms.multiplicationNC k)) m t =
      pullState Stair44Kernel.outMap (run (WindowKernelPrograms.multiplicationNC k) m t) := by
    have h1 := congrArg (pullState Stair44Kernel.outMap) hren
    rwa [unpull_symm] at h1
  have hold_eq_m : run (Stair44Kernel.multiplication k) mFull s = run (Stair44Kernel.multiplication k) m s :=
    State.extensionality _ _ ((old_phase k F mFull).trans (old_phase k F m).symm)
      (Arithmetic.run_basis_records _ _ _ _ _ rfl)
  have href_eq : pullState Stair44Kernel.outMap (run (Stair44Kernel.multiplication k) mFull s) =
      ParityEven.put (run (ParityXExitInverse23Kernel.kernelX k) m s)
        ParityXExitInverse23Kernel.pkP (s.basis (base 2400) && decide (k < x)) := by
    rw [hold_eq_m, Stair44Kernel.mul_run k F m, unpull_symm]
    exact StairCallerReplay.hostedExit_pw Stair44Kernel.hostReplay k hk hn hlo ho hf x Y hx0 hx s m input hg0 hs0
  dsimp only
  rw [hout_eq, ← href_eq]
  refine ⟨by rw [pullState_phase_tail, pullState_phase_tail]; exact hAgFull.1, ?_, ?_⟩
  · exact (regValue_pull_eq_R_tail (⇑Stair44Kernel.outMap) OddStockLockstep.outMap_fix_fieldR _).trans hValFull
  · intro q hq
    have hnr : Stair44Kernel.outMap q ∉ OddStockLockstep.fieldR := by
      intro hmem
      have hfix := OddStockLockstep.outMap_symm_fix_fieldR (Stair44Kernel.outMap q) hmem
      rw [Equiv.symm_apply_apply] at hfix
      exact hq (hfix.symm ▸ hmem)
    rw [pullState_basis_tail, pullState_basis_tail]
    exact hAgFull.2 (Stair44Kernel.outMap q) hnr
end ECDSAAdd.Entrant.StairPacket.WindowKernelReplay

end
-- ==== end: multiplication kernel ====

section

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldParity
open Arithmetic MappedCompressed CodecBitSliceVerify WindowParityDirty
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false
def delta (d : Bool) (r : Nat) :=
  ((parity (ArchivePortAction.code d)).testBit r) ^^ ((parity (StairArchiveNativeCut.canonical d d)).testBit r)
def Active (j : Nat) := j=10 ∨ j=13 ∨ j=16 ∨ j=19 ∨ j=22 ∨ j=25 ∨ j=28 ∨ j=31 ∨ j=35 ∨ j=39 ∨ j=43 ∨ j=47 ∨ j=51 ∨ j=55 ∨ j=59 ∨ j=63 ∨ j=67 ∨ j=70 ∨ j=73 ∨ j=76 ∨ j=79 ∨ j=82
theorem mesh : wires region⊆Finset.range 31 :=
  ECDSAAdd.Entrant.WSlimMain.wires_subset_range_of_all (by decide +kernel)
theorem portDistinct : ∀ j∈([10,13,16,19,22,25,28,31,35,39,43,47,51,55,59,63,67,70,73,76,79,82]:List Nat), ((List.range 31).map (port j)).Nodup := by
  have h : ∀ j∈([10,13,16,19,22,25,28,31,35,39,43,47,51,55,59,63,67,70,73,76,79,82]:List Nat),
      StairLoan.nodupMask ((List.range 31).map (port j)) 0 = true := by decide +kernel
  exact fun j hj => StairLoan.nodup_of_mask _ (h j hj)
theorem inj {j : Nat} (hj : Active j) :
    ∀a∈Finset.range 31,∀b∈Finset.range 31, port j a=port j b → a=b := by
  intro a ha b hb eq
  have mem : j∈([10,13,16,19,22,25,28,31,35,39,43,47,51,55,59,63,67,70,73,76,79,82]:List Nat) := by rcases hj with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h]
  have la := Finset.mem_range.mp ha
  have lb := Finset.mem_range.mp hb
  apply (List.Nodup.getElem_inj_iff (portDistinct j mem) (i:=a) (j:=b)
    (hi:=by simpa using la) (hj:=by simpa using lb)).mp
  simpa only [List.getElem_map,List.getElem_range] using eq
theorem center (j : Nat) : port j 16=FrontierEntry1591Field.host := by rfl
theorem site_ne {j i : Nat} (hj : Active j) (hi : i<16) : site j i≠FrontierEntry1591Field.host := by
  intro bad
  have eq : port j i=port j 16 := by simpa only [port,if_pos hi,center] using bad
  have := inj hj i (Finset.mem_range.mpr (by omega)) 16 (by decide) eq
  omega
def Data (s : State) (j : Nat) (d : Bool) (r : Nat) :=
  ∀ i<16,s.basis (site j i)=(get (ArchivePortAction.code d) i).testBit r
attribute [local irreducible] run region port site
theorem bank_run (j : Nat) (hj : Active j) (d : Bool) (r : Nat) (hr : r<63145)
    (m : List Bool) (s : State) (h : Data s j d r) :
    run (bankCorrection j) m s = flip FrontierEntry1591Field.host (delta d r) s := by
  let loc := pullState (port j) s
  have dloc : ∀i<16,loc.basis i=(get (ArchivePortAction.code d) i).testBit r := by
    intro i hi; simpa only [loc,pullState,port,if_pos hi] using h i hi
  have hrun := run_rename_pool (port j) (Finset.range 31) (inj hj) region mesh m loc s rfl (fun _ _=>rfl)
  rw [region_run d r hr m loc dloc] at hrun
  apply State.extensionality
  · change (run (renameProgram (port j) region) m s).phase=s.phase
    exact hrun.1
  funext q
  by_cases mem : q∈(Finset.range 31).image (port j)
  · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp mem
    rw [show bankCorrection j=renameProgram (port j) region from rfl,hrun.2 k hk]
    by_cases e : k=16
    · subst k; rw [center,at_flip,at_flip]; simp only [loc,pullState,center,delta]
    · have neq : port j k≠FrontierEntry1591Field.host := fun bad=>e (inj hj _ hk 16 (by decide) (bad.trans (center j).symm))
      rw [at_other _ _ _ _ e,at_other _ _ _ _ neq]; rfl
  · have neq : q≠FrontierEntry1591Field.host := by
      intro bad; exact mem (Finset.mem_image.mpr ⟨16,by decide,(center j).trans bad.symm⟩)
    exact (run_rename_pool_outside _ _ _ mesh _ _ _ mem).trans (at_other _ _ _ _ neq).symm
theorem data_flip (s : State) (v : Bool) {j : Nat} (hj : Active j) {d r} (h : Data s j d r) :
    Data (flip FrontierEntry1591Field.host v s) j d r := by
  intro i hi; rw [at_other _ _ _ _ (site_ne hj hi)]; exact h i hi
attribute [local irreducible] bankCorrection
theorem correction_run (dirs : Nat→Bool) (rows : Nat→Nat) (m : List Bool) (s : State)
    (hr : ∀j, Active j → rows j<63145) (hd : ∀j, Active j→Data s j (dirs j) (rows j)) :
    run correction m s = flip FrontierEntry1591Field.host
      (((((((((((((((((((((delta (dirs 10) (rows 10) ^^ delta (dirs 13) (rows 13)) ^^ delta (dirs 16) (rows 16)) ^^ delta (dirs 19) (rows 19)) ^^ delta (dirs 22) (rows 22)) ^^ delta (dirs 25) (rows 25)) ^^ delta (dirs 28) (rows 28)) ^^ delta (dirs 31) (rows 31)) ^^ delta (dirs 35) (rows 35)) ^^ delta (dirs 39) (rows 39)) ^^ delta (dirs 43) (rows 43)) ^^ delta (dirs 47) (rows 47)) ^^ delta (dirs 51) (rows 51)) ^^ delta (dirs 55) (rows 55)) ^^ delta (dirs 59) (rows 59)) ^^ delta (dirs 63) (rows 63)) ^^ delta (dirs 67) (rows 67)) ^^ delta (dirs 70) (rows 70)) ^^ delta (dirs 73) (rows 73)) ^^ delta (dirs 76) (rows 76)) ^^ delta (dirs 79) (rows 79)) ^^ delta (dirs 82) (rows 82)) s := by
  have a0 : Active 10 := (Or.inl rfl)
  have a1 : Active 13 := (Or.inr (Or.inl rfl))
  have a2 : Active 16 := (Or.inr (Or.inr (Or.inl rfl)))
  have a3 : Active 19 := (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have a4 : Active 22 := (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have a5 : Active 25 := (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have a6 : Active 28 := (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have a7 : Active 31 := (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  have a8 : Active 35 := (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  have a9 : Active 39 := (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
  have a10 : Active 43 := (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
  have a11 : Active 47 := (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))
  have a12 : Active 51 := (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))
  have a13 : Active 55 := (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))
  have a14 : Active 59 := (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))
  have a15 : Active 63 := (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))
  have a16 : Active 67 := (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))
  have a17 : Active 70 := (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))
  have a18 : Active 73 := (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))
  have a19 : Active 76 := (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))))))))))))
  have a20 : Active 79 := (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))))))))))))
  have a21 : Active 82 := (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (rfl))))))))))))))))))))))
  simp only [correction,run_append,run_take]
  rw [    bank_run 10 a0 _ _ (hr _ a0) _ s (hd _ a0),
    bank_run 13 a1 _ _ (hr _ a1) _ _ (data_flip _ _ a1 (hd _ a1)),
    bank_run 16 a2 _ _ (hr _ a2) _ _ (data_flip _ _ a2 (data_flip _ _ a2 (hd _ a2))),
    bank_run 19 a3 _ _ (hr _ a3) _ _ (data_flip _ _ a3 (data_flip _ _ a3 (data_flip _ _ a3 (hd _ a3)))),
    bank_run 22 a4 _ _ (hr _ a4) _ _ (data_flip _ _ a4 (data_flip _ _ a4 (data_flip _ _ a4 (data_flip _ _ a4 (hd _ a4))))),
    bank_run 25 a5 _ _ (hr _ a5) _ _ (data_flip _ _ a5 (data_flip _ _ a5 (data_flip _ _ a5 (data_flip _ _ a5 (data_flip _ _ a5 (hd _ a5)))))),
    bank_run 28 a6 _ _ (hr _ a6) _ _ (data_flip _ _ a6 (data_flip _ _ a6 (data_flip _ _ a6 (data_flip _ _ a6 (data_flip _ _ a6 (data_flip _ _ a6 (hd _ a6))))))),
    bank_run 31 a7 _ _ (hr _ a7) _ _ (data_flip _ _ a7 (data_flip _ _ a7 (data_flip _ _ a7 (data_flip _ _ a7 (data_flip _ _ a7 (data_flip _ _ a7 (data_flip _ _ a7 (hd _ a7)))))))),
    bank_run 35 a8 _ _ (hr _ a8) _ _ (data_flip _ _ a8 (data_flip _ _ a8 (data_flip _ _ a8 (data_flip _ _ a8 (data_flip _ _ a8 (data_flip _ _ a8 (data_flip _ _ a8 (data_flip _ _ a8 (hd _ a8))))))))),
    bank_run 39 a9 _ _ (hr _ a9) _ _ (data_flip _ _ a9 (data_flip _ _ a9 (data_flip _ _ a9 (data_flip _ _ a9 (data_flip _ _ a9 (data_flip _ _ a9 (data_flip _ _ a9 (data_flip _ _ a9 (data_flip _ _ a9 (hd _ a9)))))))))),
    bank_run 43 a10 _ _ (hr _ a10) _ _ (data_flip _ _ a10 (data_flip _ _ a10 (data_flip _ _ a10 (data_flip _ _ a10 (data_flip _ _ a10 (data_flip _ _ a10 (data_flip _ _ a10 (data_flip _ _ a10 (data_flip _ _ a10 (data_flip _ _ a10 (hd _ a10))))))))))),
    bank_run 47 a11 _ _ (hr _ a11) _ _ (data_flip _ _ a11 (data_flip _ _ a11 (data_flip _ _ a11 (data_flip _ _ a11 (data_flip _ _ a11 (data_flip _ _ a11 (data_flip _ _ a11 (data_flip _ _ a11 (data_flip _ _ a11 (data_flip _ _ a11 (data_flip _ _ a11 (hd _ a11)))))))))))),
    bank_run 51 a12 _ _ (hr _ a12) _ _ (data_flip _ _ a12 (data_flip _ _ a12 (data_flip _ _ a12 (data_flip _ _ a12 (data_flip _ _ a12 (data_flip _ _ a12 (data_flip _ _ a12 (data_flip _ _ a12 (data_flip _ _ a12 (data_flip _ _ a12 (data_flip _ _ a12 (data_flip _ _ a12 (hd _ a12))))))))))))),
    bank_run 55 a13 _ _ (hr _ a13) _ _ (data_flip _ _ a13 (data_flip _ _ a13 (data_flip _ _ a13 (data_flip _ _ a13 (data_flip _ _ a13 (data_flip _ _ a13 (data_flip _ _ a13 (data_flip _ _ a13 (data_flip _ _ a13 (data_flip _ _ a13 (data_flip _ _ a13 (data_flip _ _ a13 (data_flip _ _ a13 (hd _ a13)))))))))))))),
    bank_run 59 a14 _ _ (hr _ a14) _ _ (data_flip _ _ a14 (data_flip _ _ a14 (data_flip _ _ a14 (data_flip _ _ a14 (data_flip _ _ a14 (data_flip _ _ a14 (data_flip _ _ a14 (data_flip _ _ a14 (data_flip _ _ a14 (data_flip _ _ a14 (data_flip _ _ a14 (data_flip _ _ a14 (data_flip _ _ a14 (data_flip _ _ a14 (hd _ a14))))))))))))))),
    bank_run 63 a15 _ _ (hr _ a15) _ _ (data_flip _ _ a15 (data_flip _ _ a15 (data_flip _ _ a15 (data_flip _ _ a15 (data_flip _ _ a15 (data_flip _ _ a15 (data_flip _ _ a15 (data_flip _ _ a15 (data_flip _ _ a15 (data_flip _ _ a15 (data_flip _ _ a15 (data_flip _ _ a15 (data_flip _ _ a15 (data_flip _ _ a15 (data_flip _ _ a15 (hd _ a15)))))))))))))))),
    bank_run 67 a16 _ _ (hr _ a16) _ _ (data_flip _ _ a16 (data_flip _ _ a16 (data_flip _ _ a16 (data_flip _ _ a16 (data_flip _ _ a16 (data_flip _ _ a16 (data_flip _ _ a16 (data_flip _ _ a16 (data_flip _ _ a16 (data_flip _ _ a16 (data_flip _ _ a16 (data_flip _ _ a16 (data_flip _ _ a16 (data_flip _ _ a16 (data_flip _ _ a16 (data_flip _ _ a16 (hd _ a16))))))))))))))))),
    bank_run 70 a17 _ _ (hr _ a17) _ _ (data_flip _ _ a17 (data_flip _ _ a17 (data_flip _ _ a17 (data_flip _ _ a17 (data_flip _ _ a17 (data_flip _ _ a17 (data_flip _ _ a17 (data_flip _ _ a17 (data_flip _ _ a17 (data_flip _ _ a17 (data_flip _ _ a17 (data_flip _ _ a17 (data_flip _ _ a17 (data_flip _ _ a17 (data_flip _ _ a17 (data_flip _ _ a17 (data_flip _ _ a17 (hd _ a17)))))))))))))))))),
    bank_run 73 a18 _ _ (hr _ a18) _ _ (data_flip _ _ a18 (data_flip _ _ a18 (data_flip _ _ a18 (data_flip _ _ a18 (data_flip _ _ a18 (data_flip _ _ a18 (data_flip _ _ a18 (data_flip _ _ a18 (data_flip _ _ a18 (data_flip _ _ a18 (data_flip _ _ a18 (data_flip _ _ a18 (data_flip _ _ a18 (data_flip _ _ a18 (data_flip _ _ a18 (data_flip _ _ a18 (data_flip _ _ a18 (data_flip _ _ a18 (hd _ a18))))))))))))))))))),
    bank_run 76 a19 _ _ (hr _ a19) _ _ (data_flip _ _ a19 (data_flip _ _ a19 (data_flip _ _ a19 (data_flip _ _ a19 (data_flip _ _ a19 (data_flip _ _ a19 (data_flip _ _ a19 (data_flip _ _ a19 (data_flip _ _ a19 (data_flip _ _ a19 (data_flip _ _ a19 (data_flip _ _ a19 (data_flip _ _ a19 (data_flip _ _ a19 (data_flip _ _ a19 (data_flip _ _ a19 (data_flip _ _ a19 (data_flip _ _ a19 (data_flip _ _ a19 (hd _ a19)))))))))))))))))))),
    bank_run 79 a20 _ _ (hr _ a20) _ _ (data_flip _ _ a20 (data_flip _ _ a20 (data_flip _ _ a20 (data_flip _ _ a20 (data_flip _ _ a20 (data_flip _ _ a20 (data_flip _ _ a20 (data_flip _ _ a20 (data_flip _ _ a20 (data_flip _ _ a20 (data_flip _ _ a20 (data_flip _ _ a20 (data_flip _ _ a20 (data_flip _ _ a20 (data_flip _ _ a20 (data_flip _ _ a20 (data_flip _ _ a20 (data_flip _ _ a20 (data_flip _ _ a20 (data_flip _ _ a20 (hd _ a20))))))))))))))))))))),
    bank_run 82 a21 _ _ (hr _ a21) _ _ (data_flip _ _ a21 (data_flip _ _ a21 (data_flip _ _ a21 (data_flip _ _ a21 (data_flip _ _ a21 (data_flip _ _ a21 (data_flip _ _ a21 (data_flip _ _ a21 (data_flip _ _ a21 (data_flip _ _ a21 (data_flip _ _ a21 (data_flip _ _ a21 (data_flip _ _ a21 (data_flip _ _ a21 (data_flip _ _ a21 (data_flip _ _ a21 (data_flip _ _ a21 (data_flip _ _ a21 (data_flip _ _ a21 (data_flip _ _ a21 (data_flip _ _ a21 (hd _ a21))))))))))))))))))))))]
  simp only [flip_twice,Bool.xor_assoc]
end ECDSAAdd.Entrant.StairPacket.WindowFieldParity

end

section

set_option maxRecDepth 30000
set_option linter.unusedVariables false
namespace ECDSAAdd.Entrant.Window45Dialog
open Arithmetic RecordedQuantum MeasuredCodec5 Baselines Secp256k1 ControlledPointLayout
  InputSentinel CompressedPointDialog CompressedAllocation CompressedFieldSupport
  EntryFuse EntryFuseFinite ExitFusionResearch FrontierEntry1591Callers BalancedField
  Challenge ParityCarry FlagEntry ParityFinalBothInverse23Out ParityEven ParityUniform
open FlagExit
open ParityXExitInverse23Kernel ParityStageBothInverse23 A161Generic ParityXEntry
open MappedCompressed Stair44PointMap
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
attribute [local irreducible] run wires

def logical (cx cy : Fp) := renameProgram outer.symm (StairPacket.WindowParityCaller.generic cx cy)
def block (cx cy : Fp) := renameProgram (FlagTop.rho layout) (logical cx cy)
def borrow (cx cy : Fp) := renameProgram (Equiv.swap layout.doubleSelect layout.control) (block cx cy)
def middle (C : Point) (cx cy : Fp) := AboveFieldPointDevelop.encode C ++ AboveFieldPointDevelop.eraseB ++
  borrow cx cy ++ AboveFieldPointDevelop.loadB ++ AboveFieldPointDevelop.decode C
def finite (C : Point) (cx cy : Fp) := FlagTop.stageNew layout C (pkW layout) ++
  middle C cx cy ++ ControlPointEncodingDevelop.borrowOut C
def wrapper (C : Point) (cx cy : Fp) := renameProgram (Wrapper5.U layout) (finite C cx cy)

def GenericReplay : Prop := ∀ (cx cy X Y : Fp) (G : Bool) (s : State) (e : Bool)
    (hv : PointDialogValues layout X Y G s.basis s.basis)
    (he : e = (if s.basis layout.core.generic then
      decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false))
    (hg : pkW layout ≠ layout.core.generic)
    (hx1 : X+(if G then -cx else 0)≠0)
    (hx2 : (X+(if G then -cx else 0))-
        (if G then ((Y+(if G then -cy else 0))/(X+(if G then -cx else 0)))*
          ((Y+(if G then -cy else 0))/(X+(if G then -cx else 0))) else 0)+
        (if G then (SquareCarryLoan719BF.K:Fp) else 0)+
        (if G then ReflectionE1.correction cx else 0)≠0)
    (m : List Bool),
    ∃ old, run (StairPacket.WindowParityCaller.generic cx cy) m (pullState outer.symm (put s (pkW layout) e)) =
      pullState outer.symm (run (genericN layout cx cy) old (put s (pkW layout) e))

theorem logicalReplay (H : GenericReplay) (cx cy X Y : Fp) (G : Bool) (s : State) (e : Bool)
    (hv : PointDialogValues layout X Y G s.basis s.basis)
    (he : e = (if s.basis layout.core.generic then
      decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false))
    (hg : pkW layout ≠ layout.core.generic)
    (hx1 : X+(if G then -cx else 0)≠0)
    (hx2 : (X+(if G then -cx else 0))-
        (if G then ((Y+(if G then -cy else 0))/(X+(if G then -cx else 0)))*
          ((Y+(if G then -cy else 0))/(X+(if G then -cx else 0))) else 0)+
        (if G then (SquareCarryLoan719BF.K:Fp) else 0)+
        (if G then ReflectionE1.correction cx else 0)≠0)
    (m : List Bool) :
    ∃ old, run (logical cx cy) m (put s (pkW layout) e) =
      run (genericN layout cx cy) old (put s (pkW layout) e) := by
  obtain ⟨old, eq⟩ := H cx cy X Y G s e hv he hg hx1 hx2 m
  refine ⟨old, MappedCompressed.pullState_perm_injective outer.symm ?_⟩
  rw [logical,run_rename _ outer.symm.injective,eq]
end ECDSAAdd.Entrant.Window45Dialog

namespace ECDSAAdd.Entrant.StairSemanticFinal.Window45
section Generic
open Arithmetic RecordedQuantum MeasuredCodec5 Baselines Secp256k1 ControlledPointLayout
  InputSentinel CompressedPointDialog CompressedAllocation CompressedFieldSupport
  EntryFuse EntryFuseFinite ExitFusionResearch FrontierEntry1591Callers BalancedField
  Challenge ParityCarry FlagEntry ParityFinalBothInverse23Out ParityEven ParityUniform
open FlagExit
open ParityXExitInverse23Kernel ParityStageBothInverse23 A161Generic ParityXEntry
set_option maxHeartbeats 8000000 in
/-- Hosted counterpart of `FlagExit.generic_padp_true` (same hypotheses). -/
theorem routed_generic_eq_trueD
    (H : Window45Dialog.GenericReplay)
    (X Y cx cy : Fp) (s : State) (e : Bool)
    (hv : PointDialogValues layout X Y true s.basis s.basis)
    (he : e = (if s.basis layout.core.generic then
      decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false))
    (hXc : X≠cx) (hd : cx-genericX X Y cx cy≠0) (hg : pkW layout ≠ layout.core.generic)
    (m : List Bool) :
    ∃ m', run (Window45Dialog.logical cx cy) m (put s (pkW layout) e) =
      run (genericN layout cx cy) m' (put s (pkW layout) e) := by
  let a:=genericSlope X Y cx cy
  let d:=cx-genericX X Y cx cy
  have hvv:=generic_inplace_values X Y cx cy hXc
  have ha : (Y-cy)/(X-cx)=a:=rfl
  have hd4 : (X-cx)-a*a+(SquareCarryLoan719BF.K:Nat)+ReflectionE1.correction cx=d := by
    have e:=hvv.2.1
    change (X-cx)-a*a+3*cx=d at e
    rw [←e]
    unfold ReflectionE1.correction
    ring
  apply Window45Dialog.logicalReplay H cx cy X Y true s e hv he hg
  · simpa only [if_true,←sub_eq_add_neg] using sub_ne_zero.mpr hXc
  · simp only [if_true,←sub_eq_add_neg,ha]
    rw [hd4]
    exact hd

set_option maxHeartbeats 8000000 in
/-- Hosted counterpart of `FlagExit.generic_padp_false` (same hypotheses). -/
theorem routed_generic_eq_falseD
    (H : Window45Dialog.GenericReplay)
    (X Y cx cy : Fp) (s : State) (e : Bool)
    (hv : PointDialogValues layout X Y false s.basis s.basis)
    (he : e = (if s.basis layout.core.generic then
      decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false))
    (hX0 : X≠0) (hg : pkW layout ≠ layout.core.generic) (m : List Bool) :
    ∃ m', run (Window45Dialog.logical cx cy) m (put s (pkW layout) e) =
      run (genericN layout cx cy) m' (put s (pkW layout) e) := by
  apply Window45Dialog.logicalReplay H cx cy X Y false s e hv he hg
  · simpa only [Bool.false_eq_true,if_false,add_zero] using hX0
  · simpa only [Bool.false_eq_true,if_false,add_zero,sub_zero] using hX0

end Generic
section Block
open Arithmetic RecordedQuantum MeasuredCodec5 Baselines Secp256k1 ControlledPointLayout
  InputSentinel CompressedPointDialog CompressedAllocation CompressedFieldSupport
  EntryFuse EntryFuseFinite ExitFusionResearch FrontierEntry1591Callers BalancedField
  Challenge ParityCarry FlagEntry ParityFinalBothInverse23Out FlagTop FlagExit OutFlag ParityEven
  ParityUniform FlagTop2
open ControlGenericPointDevelop

open Classical in
/-- Hosted counterpart of `ControlGenericPointDevelop.generic_pad_point`, as a
run equality with the record block on the same states. -/
theorem routed_block_eq_pointD
    (H : Window45Dialog.GenericReplay)
    {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) (b : Bool) (R : Point)
    (t1 : State) (m2 : regValue layout.point.x t1.basis = codeX R)
    (t1y : regValue layout.point.y t1.basis = pointY R)
    (m3 : t1.basis layout.point.finite = false)
    (m4 : t1.basis layout.genericSelect = dialogOrdinary b R (.some hc))
    (hE' : t1.basis layout.core.equalNegY = false) (hD : t1.basis layout.doubleSelect = false)
    (hclean : regValue layout.dialogPool t1.basis = 0) (m : List Bool) :
    ∃ m', run (renameProgram (rho layout) (Window45Dialog.logical cx cy)) m
        (put t1 (pkW layout) (dialogOrdinary b R (.some hc) &&
          decide ((triOf (.some hc)).A < codeX R))) =
      run (renameProgram (rho layout) (genericN layout cx cy)) m'
        (put t1 (pkW layout) (dialogOrdinary b R (.some hc) &&
          decide ((triOf (.some hc)).A < codeX R))) := by
  classical
  have hC : (.some hc : Point) ≠ 0 := WeierstrassCurve.Affine.Point.some_ne_zero hc
  have hgen : pkW layout ≠ layout.core.generic :=
    pk_flag _ (by simp [ControlledPointLayout.inPlaceFlags])
  have wrap : ∀ (X Y : Fp), X.val = codeX R → Y.val = pointY R →
      (PointDialogValues layout X Y (dialogOrdinary b R (.some hc))
          (pullState (rho layout) t1).basis (pullState (rho layout) t1).basis →
        ∃ m', run (Window45Dialog.logical cx cy) m
            (put (pullState (rho layout) t1) (pkW layout)
              (if dialogOrdinary b R (.some hc) then
                decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false)) =
          run (genericN layout cx cy) m'
            (put (pullState (rho layout) t1) (pkW layout)
              (if dialogOrdinary b R (.some hc) then
                decide (EntryFuseArithmetic.prime ≤ X.val + (-cx).val) else false))) →
      ∃ m', run (renameProgram (rho layout) (Window45Dialog.logical cx cy)) m
          (put t1 (pkW layout) (dialogOrdinary b R (.some hc) &&
            decide ((triOf (.some hc)).A < codeX R))) =
        run (renameProgram (rho layout) (genericN layout cx cy)) m'
          (put t1 (pkW layout) (dialogOrdinary b R (.some hc) &&
            decide ((triOf (.some hc)).A < codeX R))) := by
    intro X Y hXv hYv h
    have pvv := pulled_values t1 X Y (dialogOrdinary b R (.some hc)) (m2.trans hXv.symm)
      (t1y.trans hYv.symm) m3 m4 hE' hD hclean
    rw [flag_eq hc b R X hXv]
    obtain ⟨m', h'⟩ := h ⟨pvv.1, pvv.2.1, pvv.2.2.1, pvv.2.2.2, fun _ _ => rfl⟩
    exact ⟨m', rename_put_eqD (rho layout) rho_injective (pkW layout) rho_pk _ _ t1 _ m m' h'⟩
  by_cases hG : dialogOrdinary b R (.some hc) = true
  · obtain ⟨hb, h0, h1, h2, h3⟩ := (dialogOrdinary_true b R _ hC).mp hG
    cases R with
    | zero => exact absurd rfl h0
    | @some x y hr =>
      have den := dialog_denominators_ne_zero hr hc h1 h2 h3
      apply wrap x y rfl rfl
      intro hv
      rw [hG] at hv
      exact routed_generic_eq_trueD H x y cx cy _ _ hv
        (by rw [hv.generic, hG]) den.1 den.2 hgen m
  · have hG' : dialogOrdinary b R (.some hc) = false := by simpa using hG
    cases R with
    | zero =>
      apply wrap (FiniteFlagInterval.sentinel : Fp) 0 FiniteFlagInterval.sentinel_val rfl
      intro hv
      rw [hG'] at hv
      exact routed_generic_eq_falseD H _ 0 cx cy _ _ hv
        (by rw [hv.generic, hG']) FiniteFlagInterval.sentinel_ne_zero hgen m
    | @some x y hr =>
      apply wrap x y rfl rfl
      intro hv
      rw [hG'] at hv
      exact routed_generic_eq_falseD H x y cx cy _ _ hv
        (by rw [hv.generic, hG']) (curve_x_ne_zero hr) hgen m

set_option maxHeartbeats 8000000 in
open Classical in
/-- Hosted `generic_point_run`: the same complete output description. -/
theorem routed_hosted_generic_point_runD
    (H : Window45Dialog.GenericReplay)
    {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) (b : Bool) (R : Point)
    (s : State) (m : List Bool)
    (hx : regValue layout.point.x s.basis = codeX R)
    (hy : regValue layout.point.y s.basis = pointY R)
    (hf : s.basis layout.point.finite = false)
    (hg : s.basis layout.genericSelect = dialogOrdinary b R (.some hc))
    (he : s.basis layout.core.equalNegY = false) (hd : s.basis layout.doubleSelect = false)
    (hz : regValue layout.dialogPool s.basis = 0) :
    let u:=put s (pkW layout) (dialogOrdinary b R (.some hc) &&
      decide ((triOf (.some hc)).A < codeX R))
    let t:=run (renameProgram (rho layout) (Window45Dialog.logical cx cy)) m u
    t.phase=s.phase ∧
    regValue layout.point.x t.basis=codeX (if dialogOrdinary b R (.some hc) then R+.some hc else R) ∧
    regValue layout.point.y t.basis=pointY (if dialogOrdinary b R (.some hc) then R+.some hc else R) ∧
    t.basis (pkW layout)=vB hc b R ∧
    ∀q,q∉layout.point.x++layout.point.y→q≠pkW layout→t.basis q=s.basis q := by
  obtain ⟨m', eq⟩ := routed_block_eq_pointD H hc b R s hx hy hf hg he hd hz m
  dsimp only
  rw [eq]
  exact generic_point_run hc b R s m' hx hy hf hg he hd hz

set_option maxHeartbeats 8000000 in
/-- Hosted `GenericFalseDevelop.mapped_false`: on a non-generic dialog state the
hosted generic block is the identity. -/
theorem routed_hosted_mapped_falseD
    (H : Window45Dialog.GenericReplay)
    (X Y cx cy : Fp) (s : State) (m : List Bool)
    (hx : regValue layout.point.x s.basis=X.val) (hy : regValue layout.point.y s.basis=Y.val)
    (hf : s.basis layout.point.finite=false) (hg : s.basis layout.genericSelect=false)
    (he : s.basis layout.core.equalNegY=false) (hd : s.basis layout.doubleSelect=false)
    (hz : regValue layout.dialogPool s.basis=0) (hx0 : X≠0) :
    run (renameProgram (rho layout) (Window45Dialog.logical cx cy)) m s=s := by
  have pv:=pulled_values s X Y false hx hy hf hg he hd hz
  have hv:PointDialogValues layout X Y false (pullState (rho layout) s).basis
      (pullState (rho layout) s).basis:=⟨pv.1,pv.2.1,pv.2.2.1,pv.2.2.2,fun _ _=>rfl⟩
  have hgen : pkW layout ≠ layout.core.generic :=
    pk_flag _ (by simp [ControlledPointLayout.inPlaceFlags])
  have hpk : s.basis (pkW layout) = false :=
    (regValue_zero _ _).mp hz _ (pk_pool layout layout_widths)
  have hput : put s (pkW layout) false = s := by
    apply State.extensionality _ s
    · rfl
    funext q
    by_cases hp : q = pkW layout
    · subst q; simp [put, writeBit, hpk]
    · simp [put, writeBit,  hp]
  have hgv : (pullState (rho layout) s).basis layout.core.generic = false := hv.generic
  obtain ⟨m', eq⟩ := routed_generic_eq_falseD H X Y cx cy
    (pullState (rho layout) s) false hv (by rw [hgv]; rfl) hx0 hgen m
  have lifted := rename_put_eqD (rho layout) rho_injective (pkW layout) rho_pk _ _ s false m m' eq
  rw [hput] at lifted
  rw [lifted]
  exact GenericFalseDevelop.mapped_false X Y cx cy s m' hx hy hf hg he hd hz hx0

end Block
section Parked
open Arithmetic RecordedQuantum MeasuredCodec5 Baselines Secp256k1 ControlledPointLayout
  InputSentinel CompressedPointDialog CompressedAllocation CompressedFieldSupport
  EntryFuse EntryFuseFinite ExitFusionResearch FrontierEntry1591Callers BalancedField
  Challenge ParityCarry FlagEntry ParityFinalBothInverse23Out FlagTop FlagExit OutFlag ParityEven
  ParityUniform FlagTop2
open ControlGenericPointDevelop
attribute [local irreducible] layout

set_option maxHeartbeats 8000000 in
open Classical in
/-- Hosted `ControlGenericPointDevelop.generic_parked_run`. -/
theorem routed_hosted_parked_runD
    (H : Window45Dialog.GenericReplay)
    {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) (b : Bool) (R : Point)
    (s : State) (m : List Bool)
    (hx : regValue layout.point.x s.basis = codeX R)
    (hy : regValue layout.point.y s.basis = pointY R)
    (hf : s.basis layout.point.finite = false)
    (hg : s.basis layout.genericSelect = dialogOrdinary b R (.some hc))
    (he : s.basis layout.core.equalNegY = false) (hd : s.basis layout.doubleSelect = false)
    (hz : ∀q∈layout.dialogPool,q≠pkW layout→s.basis q=false)
    (hpk:s.basis (pkW layout)=(dialogOrdinary b R (.some hc) &&
      decide ((triOf (.some hc)).A < codeX R))) :
    let t:=run (Window45Dialog.block cx cy) m s
    t.phase=s.phase ∧
    regValue layout.point.x t.basis=codeX (if dialogOrdinary b R (.some hc) then R+.some hc else R) ∧
    regValue layout.point.y t.basis=pointY (if dialogOrdinary b R (.some hc) then R+.some hc else R) ∧
    t.basis (pkW layout)=vB hc b R ∧
    ∀q,q∉layout.point.x++layout.point.y→q≠pkW layout→t.basis q=s.basis q := by
  let a:=put s (pkW layout) false
  have ax:regValue layout.point.x a.basis=codeX R:=
    (put_reg _ _ _ _ (by decide +kernel)).trans hx
  have ay:regValue layout.point.y a.basis=pointY R:=
    (put_reg _ _ _ _ (by decide +kernel)).trans hy
  have af:a.basis layout.point.finite=false:=by
    simpa [a,put,writeBit,Function.update_apply,
      show layout.point.finite≠pkW layout by decide +kernel] using hf
  have ag:a.basis layout.genericSelect=dialogOrdinary b R (.some hc):=by
    simpa [a,put,writeBit,Function.update_apply,
      show layout.genericSelect≠pkW layout by decide +kernel] using hg
  have ae:a.basis layout.core.equalNegY=false:=by
    simpa [a,put,writeBit,Function.update_apply,
      show layout.core.equalNegY≠pkW layout by decide +kernel] using he
  have ad:a.basis layout.doubleSelect=false:=by
    simpa [a,put,writeBit,Function.update_apply,
      show layout.doubleSelect≠pkW layout by decide +kernel] using hd
  have az:regValue layout.dialogPool a.basis=0:=by
    apply (regValue_zero _ _).mpr
    intro q hq
    by_cases hp:q=pkW layout
    · simp [a,put,writeBit,hp]
    · simpa [a,put,writeBit,Function.update_apply,hp] using hz q hq hp
  have restore:put a (pkW layout) (dialogOrdinary b R (.some hc) &&
      decide ((triOf (.some hc)).A < codeX R))=s:=by
    apply State.extensionality _ s
    · rfl
    funext q
    by_cases hp:q=pkW layout
    · subst q;simp [a,put,writeBit,←hpk]
    · simp [a,put,writeBit,hp]
  have h:=routed_hosted_generic_point_runD H hc b R a m ax ay af ag ae ad az
  dsimp only at h
  rw [restore] at h
  refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩
  intro q hq hp
  exact (h.2.2.2.2 q hq hp).trans (by simp [a,put,writeBit,hp])

end Parked

end ECDSAAdd.Entrant.StairSemanticFinal.Window45

namespace ECDSAAdd.Entrant.AboveFieldTagDevelop.LT11Final.Window45
open Arithmetic Challenge Secp256k1 Baselines ControlledPointLayout InputSentinel FlagTop FlagExit
  FlagTop2 ParityEven ControlGenericPointDevelop ControlPointEncodingDevelop
open StairSemanticFinal StairSemanticFinal.Window45
attribute [local irreducible] layout run wires

set_option maxHeartbeats 8000000 in
open Classical in
/-- Hosted `AboveFieldTagDevelop.generic_format_run`. -/
theorem routed_hosted_format_runD
    (H : Window45Dialog.GenericReplay)
    {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) (b : Bool) (R : Point)
    (s : State) (m : List Bool)
    (hx : regValue layout.point.x s.basis = formatX (.some hc) b (dialogOrdinary b R (.some hc)) R)
    (hy : regValue layout.point.y s.basis = formatY (.some hc) b (dialogOrdinary b R (.some hc)) R)
    (hf : s.basis layout.point.finite = false)
    (hg : s.basis layout.genericSelect = dialogOrdinary b R (.some hc))
    (he : s.basis layout.core.equalNegY = false) (hd : s.basis layout.doubleSelect = false)
    (hz : ∀q∈layout.dialogPool,q≠FlagEntry.pkW layout→s.basis q=false)
    (hpk:s.basis (FlagEntry.pkW layout)=(dialogOrdinary b R (.some hc) &&
      decide ((triOf (.some hc)).A < ControlSentinelDevelop.ordinaryX R))) :
    let G:=dialogOrdinary b R (.some hc)
    let O:=if G then R+.some hc else R
    let t:=run (Window45Dialog.block cx cy) m s
    t.phase=s.phase ∧
    regValue layout.point.x t.basis=formatX (.some hc) b G O ∧
    regValue layout.point.y t.basis=formatY (.some hc) b G O ∧
    t.basis (FlagEntry.pkW layout)=vB hc b R ∧
    ∀q,q∉layout.point.x++layout.point.y→q≠FlagEntry.pkW layout→t.basis q=s.basis q := by
  cases hG:dialogOrdinary b R (.some hc)
  · have hpk0:s.basis (FlagEntry.pkW layout)=false:=by simpa only [hG,Bool.false_and] using hpk
    have hclean:regValue layout.dialogPool s.basis=0:=by
      apply (regValue_zero _ _).mpr
      intro q hq
      by_cases hp:q=FlagEntry.pkW layout
      · simpa only [hp] using hpk0
      · exact hz q hq hp
    let X: Fp:=formatX (.some hc) b false R
    let Y: Fp:=formatY (.some hc) b false R
    have hXv:X.val=formatX (.some hc) b false R:=
      ZMod.val_natCast_of_lt (format_bounds (.some hc) b false R).1
    have hYv:Y.val=formatY (.some hc) b false R:=
      ZMod.val_natCast_of_lt (format_bounds (.some hc) b false R).2
    have hid:=StairSemanticFinal.Window45.routed_hosted_mapped_falseD H X Y cx cy s m
      (by simpa only [hXv,hG] using hx) (by simpa only [hYv,hG] using hy) hf
      (hg.trans hG) he hd hclean (formatX_fp_ne_zero (.some hc) b false R)
    change run (Window45Dialog.block cx cy) m s=s at hid
    dsimp only
    rw [hid]
    simp only [Bool.false_eq_true,if_false]
    exact ⟨True.intro,by simpa only [hG] using hx,by simpa only [hG] using hy,
      by simpa only [vB,hG,Bool.false_and] using hpk0,fun _ _ _=>True.intro⟩
  · have hx':regValue layout.point.x s.basis=codeX R:=by
      rw [codeX_ordinary]
      simpa only [formatX,hG,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false] using hx
    have hy':regValue layout.point.y s.basis=pointY R:=by
      simpa only [formatY,hG,Bool.not_true,Bool.and_false,Bool.false_eq_true,if_false] using hy
    have hpk':s.basis (FlagEntry.pkW layout)=(dialogOrdinary b R (.some hc) &&
        decide ((triOf (.some hc)).A < codeX R)):=by
      simpa only [codeX_ordinary] using hpk
    have h:=routed_hosted_parked_runD H hc b R s m hx' hy' hf hg he hd hz hpk'
    dsimp only at h ⊢
    simpa [hG,formatX,formatY,codeX_ordinary] using h

end ECDSAAdd.Entrant.AboveFieldTagDevelop.LT11Final.Window45

namespace ECDSAAdd.Entrant.AboveFieldPointDevelop.LT11Final.Window45
open ControlPointEncodingDevelop
open Arithmetic Challenge Secp256k1 Baselines ControlledPointLayout InputSentinel FlagTop FlagExit
  FlagTop2 ParityEven ControlGenericPointDevelop
open StairSemanticFinal StairSemanticFinal.Window45 AboveFieldTagDevelop.LT11Final AboveFieldTagDevelop.LT11Final.Window45
attribute [local irreducible] layout run wires

set_option maxHeartbeats 8000000 in
open Classical in
/-- The hosted middle block replays the record middle block on every state
the record's `middle_sequence` starts from. -/
theorem routed_hostedMiddle_replayD
    (H : Window45Dialog.GenericReplay)
    {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) (b : Bool) (R : Point)
    (s : State)
    (hx : regValue layout.point.x s.basis = ControlSentinelDevelop.ordinaryX R)
    (hy : regValue layout.point.y s.basis = pointY R)
    (hb:s.basis layout.control=b)
    (hf : s.basis layout.point.finite = false)
    (hg : s.basis layout.genericSelect = dialogOrdinary b R (.some hc))
    (he : s.basis layout.core.equalNegY = false) (hd : s.basis layout.doubleSelect = false)
    (hz : ∀q∈layout.dialogPool,q≠FlagEntry.pkW layout→s.basis q=false)
    (hpk:s.basis (FlagEntry.pkW layout)=(dialogOrdinary b R (.some hc) &&
      decide ((triOf (.some hc)).A < ControlSentinelDevelop.ordinaryX R)))
    (m : List Bool) :
    ∃ m', run (Window45Dialog.middle (.some hc) cx cy) m s =
      run (middle (.some hc) cx cy) m' s := by
  let C:Point:=.some hc
  have eqH : Window45Dialog.middle C cx cy = (encode C ++ eraseB) ++
      (Window45Dialog.borrow cx cy ++ (loadB ++ decode C)) := by
    simp only [Window45Dialog.middle, List.append_assoc]
  have eqR : middle C cx cy = (encode C ++ eraseB) ++
      (borrowGeneric cx cy ++ (loadB ++ decode C)) := by
    simp only [middle, List.append_assoc]
  rw [eqH, eqR]
  apply StairCallerGeneric.mid_replay
  intro tape b'
  let G:=dialogOrdinary b R C
  have hG:G=ControlSentinelDevelop.generic C b R:=
    ControlSentinelDevelop.generic_agrees C R b (WeierstrassCurve.Affine.Point.some_ne_zero hc)
  have hcorner:(b && !G)=true→ControlSentinelDevelop.corner C R:=by
    rw [hG]
    cases b <;> by_cases hr:ControlSentinelDevelop.corner C R <;>
      simp [ControlSentinelDevelop.generic,hr]
  have hgb:G=true→b=true:=by
    rw [hG]
    cases b <;> simp [ControlSentinelDevelop.generic]
  let me := tape.take (measurementCount (encode C))
  let ma := tape.drop (measurementCount (encode C))
  have hsplit : run (encode C ++ eraseB) tape s = run eraseB ma (run (encode C) me s) := by
    rw [run_append]
  let a:=run (encode C) me s
  have hp:=encode_spec hc b G R s me hgb hcorner hx hy hb hg
    (fun i=>hz _ (work_pool i) (work_off_pk i))
  have ha:XYResult s a (formatX C b G R) (formatY C b G R):=hp.1
  have apool:∀q∈layout.dialogPool,q≠FlagEntry.pkW layout→a.basis q=false:=by
    intro q hq hpq
    exact (ha.rest q (pool_off_xy q hq)).trans (hz q hq hpq)
  have af:a.basis layout.point.finite=false:=(ha.rest _ finite_off_xy).trans hf
  have ag:a.basis layout.genericSelect=G:=(ha.rest _ generic_off_xy).trans hg
  have ab:a.basis layout.control=b:=(ha.rest _ control_off_xy).trans hb
  have ae:a.basis layout.core.equalNegY=false:=(ha.rest _ eneg_off_xy).trans he
  have ad:a.basis layout.doubleSelect=false:=(ha.rest _ double_off_xy).trans hd
  have apk:a.basis (FlagEntry.pkW layout)=(G && decide ((triOf C).A < ControlSentinelDevelop.ordinaryX R)):=
    (ha.rest _ (pool_off_xy _ (FlagEntry.pk_pool layout layout_widths))).trans hpk
  let u:=put a layout.control false
  have erase:run eraseB ma a=u:=by
    apply eraseB_run a ma (formatX C b G R) (formatY C b G R) ha.x ha.y af
      (fun q hq=>apool _ (marker_work_pool q hq) (marker_work_off_pk q hq))
    rw [ag,format_recover C b G R hgb]
    exact ab
  have ux:regValue layout.point.x u.basis=formatX C b G R:=
    (put_reg _ _ _ _ (by decide +kernel)).trans ha.x
  have uy:regValue layout.point.y u.basis=formatY C b G R:=
    (put_reg _ _ _ _ (by decide +kernel)).trans ha.y
  have uf:u.basis layout.point.finite=false:=(put_away a _ _ false finite_off_control).trans af
  have ug:u.basis layout.genericSelect=G:=(put_away a _ _ false generic_off_control).trans ag
  have ue:u.basis layout.core.equalNegY=false:=(put_away a _ _ false eneg_off_control).trans ae
  have ud:u.basis layout.doubleSelect=false:=(put_away a _ _ false double_off_control).trans ad
  have ub:u.basis layout.control=false:=put_at _ _ _
  have upool:∀q∈layout.dialogPool,q≠FlagEntry.pkW layout→u.basis q=false:=by
    intro q hq hpq
    exact (put_away a _ _ false (pool_off_control q hq)).trans (apool q hq hpq)
  have upk:u.basis (FlagEntry.pkW layout)=(G && decide ((triOf C).A < ControlSentinelDevelop.ordinaryX R)):=
    (put_away a _ _ false pk_off_control).trans apk
  rw [hsplit, erase]
  have gt:=generic_format_run hc b R u b' ux uy uf ug ue ud upool upk
  have ht:=routed_hosted_format_runD H hc b R u b' ux uy uf ug ue ud upool upk
  have gd:(run (genericBlock cx cy) b' u).basis layout.doubleSelect=false:=
    (gt.2.2.2.2 _ double_off_xy double_off_pk).trans ud
  have hd':(run (Window45Dialog.block cx cy) b' u).basis
      layout.doubleSelect=false:=
    (ht.2.2.2.2 _ double_off_xy double_off_pk).trans ud
  rw [borrowGeneric_run cx cy u b' ub ud gd]
  have hsw : run (Window45Dialog.borrow cx cy) b' u =
      run (Window45Dialog.block cx cy) b' u :=
    by
      let perm := Equiv.swap layout.doubleSelect layout.control
      have pre : pullState perm u=u := FieldFrameOB5.pull_swap_zero _ _ u ud ub
      have postC := (ht.2.2.2.2 _ control_off_xy (by decide +kernel)).trans ub
      have post := FieldFrameOB5.pull_swap_zero _ _ _ hd' postC
      apply MappedCompressed.pullState_perm_injective perm
      rw [Window45Dialog.borrow,run_rename _ perm.injective,pre]
      exact post.symm
  rw [hsw]
  apply State.extensionality
  · exact ht.1.trans gt.1.symm
  · funext q
    by_cases hqx : q ∈ layout.point.x
    · exact (regValue_eq_iff _ _ _).mp (ht.2.1.trans gt.2.1.symm) q hqx
    by_cases hqy : q ∈ layout.point.y
    · exact (regValue_eq_iff _ _ _).mp (ht.2.2.1.trans gt.2.2.1.symm) q hqy
    by_cases hqp : q = FlagEntry.pkW layout
    · subst hqp
      exact ht.2.2.2.1.trans gt.2.2.2.1.symm
    · have hq : q ∉ layout.point.x ++ layout.point.y := by simp [hqx, hqy]
      exact (ht.2.2.2.2 q hq hqp).trans (gt.2.2.2.2 q hq hqp).symm



theorem routed_finite (H : Window45Dialog.GenericReplay)
    {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) (b : Bool) (R : Point)
    (s : State) (fresh : List Bool) (hs : encodes b R s.basis) :
    ∃ old, run (Window45Dialog.wrapper (.some hc) cx cy) fresh s =
      run (AboveFieldPointDevelop.wrapperBorrow (.some hc) cx cy) old s := by
    let C : Point := .some hc
    let U : Equiv.Perm Wire := Wrapper5.U Baselines.layout
    have finiteReplay : ∀ t, Challenge.encodes b R t.basis → ∀ tape, ∃ old,
        run (Window45Dialog.finite C cx cy) tape t =
          run (AboveFieldPointDevelop.finiteBorrow C cx cy) old t := by
      intro t ht tape
      have hi := StairCallerMiddle.boundary_of_encodes b R t ht
      simpa only [Window45Dialog.finite, AboveFieldPointDevelop.finiteBorrow,
        List.append_assoc] using
        (append_replayD
          (FlagTop.stageNew Baselines.layout C (FlagEntry.pkW Baselines.layout))
          (Window45Dialog.middle C cx cy)
          (AboveFieldPointDevelop.middle C cx cy)
          (ControlPointEncodingDevelop.borrowOut C)
          (fun st => Staged C R b st)
          (fun st hv records ↦
            routed_hostedMiddle_replayD H hc b R st hv.x hv.y hv.control hv.finite hv.generic
              hv.eneg hv.double hv.clean hv.parked records)
          t tape (fun prefixTape ↦ stage_values hc b R t prefixTape hi))
    have pulled_eq : pullState U s = s := by
      change pullState
        (Equiv.swap (Baselines.layout.core.poolWire 684)
          (Baselines.layout.core.poolWire 717)) s = s
      exact FieldFrameOB5.pull_swap_zero _ _ s
        (hs.2.2 _ (by decide +kernel))
        (hs.2.2 _ (by decide +kernel))
    have pulled_encoded : Challenge.encodes b R (pullState U s).basis := by
      rw [pulled_eq]
      exact hs
    obtain ⟨old, outer⟩ := rename_replayD U
      (Window45Dialog.finite C cx cy)
      (AboveFieldPointDevelop.finiteBorrow C cx cy)
      (fun t ↦ Challenge.encodes b R t.basis) finiteReplay s pulled_encoded fresh
    refine ⟨old, ?_⟩
    simpa only [C, Window45Dialog.wrapper, AboveFieldPointDevelop.wrapperBorrow, U]
      using outer

end ECDSAAdd.Entrant.AboveFieldPointDevelop.LT11Final.Window45

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowPointWord
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 Rolling1588Lifetime BalancedField
  ControlledPointLayout CompressedPointDialog ParityEven ParityXExitInverse23Kernel StairSemanticFinal
  Stair44Kernel Stair44PointMap Baselines StairConcreteAssembly
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
attribute [local irreducible] run wires measurementCount

theorem conjugate (p a : Equiv.Perm Wire) (q : Wire) :
    ((p.symm.trans a).trans p).symm (p q)=p (a.symm q) := by
  simp only [Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.symm_apply_apply]

theorem conjugateInv (p a : Equiv.Perm Wire) (q : Wire) :
    ((p.symm.trans a).trans p).symm q=p (a.symm (p.symm q)) := by
  simp only [Equiv.symm_trans_apply,Equiv.symm_symm]

theorem clean {k : Nat} {s : State} (F : ExitFrame k s) : pullState outMap.symm s=s := by
  let pairs : List (Wire × Wire) := [(base 1542,base 500),(base 1026,base 501),(base 1541,base 502),
    (base 723,base 503),(base 724,base 504)]
  let ok (q : Wire) := phaseHost q∈skywalkSharedWires base ∧ phaseHost q∉wireBlock base 770 256 ∧
    phaseHost q∉wireBlock base 2056 256
  have small : ∀ab∈pairs,ok ab.1 ∧ ok ab.2 := by unfold ok; decide +kernel
  have z (q : Wire) (hq : ok q) : (pullState phaseHost s).basis q=false := F.input.2.2 _ hq.1 hq.2.1 hq.2.2
  have fixed : pullState rawOut (pullState phaseHost s)=pullState phaseHost s :=
    (clean_chain pairs id _ _ (fun ab hab => ⟨z _ (small ab hab).1,z _ (small ab hab).2⟩)).mpr rfl
  have inv := congrArg (pullState rawOut.symm) fixed
  rw [Stair44PlacedHead.unpull] at inv
  apply MappedCompressed.pullState_perm_injective phaseHost
  apply State.extensionality
  · rfl
  · funext q
    exact (congrArg s.basis (conjugate phaseHost rawOut q)).trans
      (congrFun (congrArg State.basis inv.symm) q)

theorem rawOutPreserves : PreservesCaller rawOut.symm := by
  unfold rawOut
  simp only [chain]
  repeat' apply preserves_symm_trans
  all_goals first | exact preserves_swap_symm _ _ (base_mem_caller _ (Or.inl (by decide))) (base_mem_caller _ (Or.inl (by decide))) | exact fun _ h => h

theorem keep : PreservesCaller outMap.symm :=
  preserves_symm_trans _ _ (preserves_symm_trans _ _ preserves_phaseHost rawOutPreserves) preserves_phaseHost_symm

theorem physInv (q : Wire) : wireFn2 layout (outMap.symm q)=outer.symm (wireFn2 layout q) := by
  rw [show outMap.symm q=phaseHost (rawOut.symm (phaseHost.symm q)) from conjugateInv _ _ _]
  apply outer.injective
  rw [Equiv.apply_symm_apply]
  have e := (Stair44Placement.maps (rawOut.symm (phaseHost.symm q))).2.2.symm
  rw [Equiv.apply_symm_apply] at e
  simpa only [Stair44Placement.phys,Equiv.apply_symm_apply] using e

theorem transport (f a b : Wire→Wire) (P : Program) (eq : ∀q,f (a q)=b (f q)) :
    renameProgram f (renameProgram a P)=renameProgram b (renameProgram f P) :=
  (renameProgram_comp f a P).trans ((congrArg (fun g : Wire→Wire => renameProgram g P) (funext eq)).trans
    (renameProgram_comp b f P).symm)

end ECDSAAdd.Entrant.StairPacket.WindowPointWord

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldParity
open Arithmetic MappedCompressed CodecBitSliceVerify WindowParityDirty FrontierEntry1591Field
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
theorem stock_flip (m : List Bool) (s : State) :
    run StairSchedule.paritySetup m s=flip host (stockParity s) s :=
  ParityHost5.setup_run controls host s m host_not_controls
theorem setup_pair (rows : Nat→Nat) (dirs : Nat→Bool) (a b : State) (m : List Bool)
    (valid : ∀ j,Active j → rows j<63145)
    (rest : ∀i,Elsewhere i→a.basis (addr i)=b.basis (addr i))
    (actual : ∀j,Active j→Data a j (dirs j) (rows j))
    (stock : ∀j,Active j→∀i<16,b.basis (site j i)=(get (StairArchiveNativeCut.canonical (dirs j) (dirs j)) i).testBit (rows j)) :
    run setup m a=flip host (stockParity b) a := by
  have eq := fold_pair rows dirs a b rest actual stock
  have data : ∀ j, Active j→Data (flip host (stockParity a) a) j (dirs j) (rows j) := by
    intro j hj i hi; rw [at_other _ _ _ _ (site_ne hj hi)]; exact actual j hj i hi
  have cor := correction_run dirs rows (m.drop (measurementCount StairSchedule.paritySetup)) (flip host (stockParity a) a) valid data
  rw [setup,run_append,run_take,stock_flip,cor,flip_twice]
  change _=_
  simp only [delta] at *
  rw [←eq,←Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
end ECDSAAdd.Entrant.StairPacket.WindowFieldParity

end

section

namespace ECDSAAdd.Entrant.Window45Dialog
open Arithmetic MappedCompressed Secp256k1 Baselines Challenge Stair44PointMap
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
attribute [local irreducible] run wires

theorem swapComm (f : Wire → Wire) (inj : Function.Injective f) (a b : Wire)
    (fa : f a=a) (fb : f b=b) (q : Wire) :
    f (Equiv.swap a b q) = Equiv.swap a b (f q) := by
  by_cases ha : q=a
  · subst q; simp [fa,fb]
  by_cases hb : q=b
  · subst q; simp [fa,fb]
  have na : f q ≠ a := fun eq => ha (inj (eq.trans fa.symm))
  have nb : f q ≠ b := fun eq => hb (inj (eq.trans fb.symm))
  simp [Equiv.swap_apply_def,ha,hb,na,nb]

theorem chainComm (f : Wire → Wire) (inj : Function.Injective f) (ps : List (Wire × Wire))
    (fixed : ∀ t ∈ ps, f t.1=t.1 ∧ f t.2=t.2) (q : Wire) : f (chain ps q) = chain ps (f q) := by
  induction ps generalizing q with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨a,b⟩ := t
    have h := fixed (a,b) List.mem_cons_self
    change f (chain ts (Equiv.swap a b q)) = chain ts (Equiv.swap a b (f q))
    rw [ih (fun z hz => fixed z (List.mem_cons_of_mem _ hz)),swapComm f inj a b h.1 h.2]

theorem placed (f : Wire → Wire) (inj : Function.Injective f)
    (fixed : ∀ t ∈ earlyPairs, f t.1=t.1 ∧ f t.2=t.2) (P : Program) :
    encode (renameProgram f P) = renameProgram f (encode P) := by
  simp only [encode,renameProgram_comp]
  congr 1
  funext q
  exact (chainComm f inj earlyPairs fixed q).symm

theorem borrowPlaced (cx cy : Fp) : encode (borrow cx cy)=StairPacket.WindowParityCaller.borrowGeneric cx cy := by
  unfold borrow block
  rw [placed _ (Equiv.swap _ _).injective (by decide +kernel),
    placed _ FlagTop.rho_injective (by decide +kernel)]
  have undo (P : Program) : encode (renameProgram outer.symm P)=P := by
    rw [encode,renameProgram_comp]
    have idMap : (outer : Wire → Wire) ∘ outer.symm = id := funext outer.apply_symm_apply
    rw [idMap]
    exact StairField2V3Win.renameProgram_id' P
  rw [logical,undo]
  rfl

theorem app (P Q : Program) : encode (P++Q)=encode P++encode Q := by
  simp only [encode,renameProgram,List.map_append]

theorem wrapperPlaced (C : Point) (cx cy : Fp) :
    encode (wrapper C cx cy)=renameProgram (Wrapper5.U layout) (StairPacket.WindowParityCaller.finite C cx cy) := by
  rw [wrapper,placed _ (Wrapper5.U _).injective (by decide +kernel)]
  congr 1
  simp only [finite,middle,StairPacket.WindowParityCaller.finite,app,borrowPlaced,List.append_assoc]

theorem outerClean {b : Bool} {R : Point} {s : State} (h : encodes b R s.basis) :
    pullState outer s=s := by
  have high : ∀ t ∈ earlyPairs, 514 ≤ t.1 ∧ 514 ≤ t.2 := by decide +kernel
  exact (clean_chain earlyPairs id s s (fun ab hab =>
    ⟨h.2.2 _ (high ab hab).1,h.2.2 _ (high ab hab).2⟩)).mpr rfl

theorem transport (P : BasisState → Prop) (phase : Bool) (a b : State)
    (eq : a=b) (hb : b.phase=phase ∧ P b.basis) : a.phase=phase ∧ P a.basis := eq ▸ hb

theorem correct (replay : GenericReplay) (C : Point) (b : Bool) (R : Point) :
    Triple (encodes b R) (StairPacket.WindowParityCaller.program C) (encodes b (if b then R+C else R)) := by
  intro s fresh hs
  cases C with
  | zero =>
    exact AboveFieldPointDevelop.program_correct_Q .zero b R s fresh hs
  | @some cx cy hc =>
    let C : Point := .some hc
    obtain ⟨old,eq⟩ := AboveFieldPointDevelop.LT11Final.Window45.routed_finite
      replay hc b R s fresh hs
    have spec := AboveFieldPointDevelop.program_correct_Q C b R s old hs
    let want := encodes b (if b then R+C else R)
    let reference := run (AboveFieldPointDevelop.wrapperBorrow C cx cy) old s
    change reference.phase=s.phase ∧ want reference.basis at spec
    have same := run_rename outer outer.injective (wrapper C cx cy) fresh s
    rw [outerClean hs,eq] at same
    change pullState outer (run (encode (wrapper C cx cy)) fresh s)=_ at same
    rw [wrapperPlaced] at same
    have strong := MappedCompressed.pullState_perm_injective outer
      (same.trans (outerClean spec.2).symm)
    let result := run (renameProgram (Wrapper5.U layout) (StairPacket.WindowParityCaller.finite C cx cy)) fresh s
    change result.phase=s.phase ∧ want result.basis
    exact transport want s.phase result reference strong spec

end ECDSAAdd.Entrant.Window45Dialog

namespace ECDSAAdd.Entrant.StairPacket.WindowPointCertificate
theorem programNC_eq (C : Secp256k1.Point) : WindowParityCaller.programNC C = WindowParityCaller.program C := by
  cases C <;> rfl

theorem certificate (replay : Window45Dialog.GenericReplay):
    Challenge.Certificate WindowParityRelease.entryNC WindowParityRelease.boundsNC:=
  WindowParityRelease.certificateOfSemanticsNC (fun C b R => by
    rw [programNC_eq]
    exact Window45Dialog.correct replay C b R)
end ECDSAAdd.Entrant.StairPacket.WindowPointCertificate

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowPointDivision
open Arithmetic MappedCompressed Secp256k1 BalancedField Baselines ControlledPointLayout
  CompressedPointDialog CompressedAllocation CompressedFieldSupport EntryFuse EntryFuseFinite FlagEntry FlagExit
  DirectSkywalk ParityUniform ParityEven ParityXEntry FrontierEntry1591Callers Stair44PlacedHead
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
attribute [local irreducible] run measurementCount fastConstAdd fusedY

open Stair44PointDivision
end ECDSAAdd.Entrant.StairPacket.WindowPointDivision

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowPointSecond
open Arithmetic MappedCompressed Secp256k1 BalancedField Baselines ControlledPointLayout
  CompressedPointDialog CompressedAllocation CompressedFieldSupport EntryFuse EntryFuseFinite FlagEntry FlagExit
  DirectSkywalk ParityUniform ParityEven ParityXExitInverse23Kernel ParityStageBothInverse23 A161Generic
  Stair44PointMap Stair44PlacedHead
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
attribute [local irreducible] run measurementCount fastConstAdd

open Stair44PointSecond
end ECDSAAdd.Entrant.StairPacket.WindowPointSecond

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowGeneric
open Arithmetic MappedCompressed Secp256k1 BalancedField Baselines ControlledPointLayout
  CompressedPointDialog CompressedAllocation CompressedFieldSupport EntryFuse EntryFuseFinite FlagEntry FlagExit
  DirectSkywalk ParityUniform ParityEven ParityXExitInverse23Kernel ParityStageBothInverse23 A161Generic
  Stair44PointMap Stair44PlacedHead
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
attribute [local irreducible] run measurementCount

end ECDSAAdd.Entrant.StairPacket.WindowGeneric

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldParity
open Arithmetic MappedCompressed CodecBitSliceVerify WindowParityDirty FrontierEntry1591Field
open StockArchiveBanks ExteriorPorts WindowFieldMask
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
theorem ids {j : Nat} (h : Active j) : j∈bankIds := by
  rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h,bankIds]
theorem alive (b : Bank) : Active (groupId b) := by
  revert b; unfold Active; decide +kernel
def offset (w : Wire) :=
  let q := OB5.sig 511 w-16
  let side := decide (1028 ≤ q)
  let v := if side then q-1028 else q
  let i := 2*(v%5)+side.toNat
  8*(v/5)+(if i<5 then i else i-1)
theorem offset_all : ∀i:Fin 816, offset (addr i)=i.val := by decide +kernel
theorem addr_inj {a b : Nat} (ha : a<816) (hb : b<816) (eq : addr a=addr b) : a=b :=
  (offset_all ⟨a,ha⟩).symm.trans ((congrArg offset eq).trans (offset_all ⟨b,hb⟩))
theorem not_inside (i : Nat) (hi : Elsewhere i) : addr i∉archives := by
  intro h
  obtain ⟨b,q,e⟩ := StockArchiveBanks.bank_rep _ h
  have eq : addr (8*groupId b+q.val)=addr i := (native_ports b q).trans e
  have hlt : ∀ (v : Bank) (u : Fin 16), 8*groupId v+u.val < 816 := by decide +kernel
  have hno : ∀ (v : Bank) (u : Fin 16), ¬ Elsewhere (8*groupId v+u.val) := by
    intro v u; revert v u; unfold Elsewhere; decide +kernel
  have hi_lt : i < 816 := by unfold Elsewhere at hi; omega
  have k := addr_inj (a:=8*groupId b+q.val) (b:=i) (hlt b q) hi_lt eq
  exact hno b q (k ▸ hi)
theorem host_outside : host∉archives := by
  intro h
  obtain ⟨b,i,e⟩ := StockArchiveBanks.bank_rep _ h
  exact site_ne (alive b) i.isLt ((native_ports b i).trans e)
theorem setup_through {d x a b rows} (pair : Paired d x a b rows) (m n : List Bool) :
    Paired d x (run setup m a) (run StairSchedule.paritySetup n b) rows := by
  let rr := fieldRows rows
  have rb (j : Nat) (hj : Active j) : rr j<63145 := by
    obtain ⟨v,rfl⟩ := idAt j (ids hj)
    rw [show rr (groupId v)=rows v from rowsAt rows v]
    exact (pair.labels _).1
  have cs (j : Nat) (hj : Active j) : Data a j d (rr j) := by
    obtain ⟨v,rfl⟩ := idAt j (ids hj)
    intro i hi
    let t : Fin 16 := ⟨i,hi⟩
    rw [show site (groupId v) i=siteAt v t from native_ports v t,show rr (groupId v)=rows v from rowsAt rows v]
    exact pair.custom v t
  have bs (j : Nat) (hj : Active j) : ∀i<16,b.basis (site j i)=(get (StairArchiveNativeCut.canonical d d) i).testBit (rr j) := by
    obtain ⟨v,rfl⟩ := idAt j (ids hj)
    intro i hi
    let t : Fin 16 := ⟨i,hi⟩
    rw [show site (groupId v) i=siteAt v t from native_ports v t,show rr (groupId v)=rows v from rowsAt rows v]
    exact pair.stock v t
  have eff := setup_pair rr (fun _=>d) a b m rb (fun i hi=>pair.equality.2 _ (not_inside i hi)) cs bs
  rw [eff,show run StairSchedule.paritySetup n b=flip host (stockParity b) b from
    ParityHost5.setup_run controls host b n host_not_controls]
  refine ⟨⟨pair.equality.1,?_⟩,pair.labels,?_,?_⟩
  · intro q h; by_cases e:q=host
    · subst q; simp only [at_flip,pair.equality.2 host host_outside]
    · rw [at_other _ _ _ _ e,at_other _ _ _ _ e]; exact pair.equality.2 q h
  · intro v i
    have ne : siteAt v i≠host := fun h=>site_ne (alive v) i.isLt ((native_ports v i).trans h)
    exact (at_other a (siteAt v i) host _ ne).trans (pair.custom v i)
  · intro v i
    have ne : siteAt v i≠host := fun h=>site_ne (alive v) i.isLt ((native_ports v i).trans h)
    exact (at_other b (siteAt v i) host _ ne).trans (pair.stock v i)
end ECDSAAdd.Entrant.StairPacket.WindowFieldParity

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowReleaseProof
open Arithmetic MappedCompressed Secp256k1 StairSemanticFinal StairConcreteAssembly Rolling1588Lifetime
set_option maxRecDepth 17000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false
attribute [local irreducible] wires renameProgram
theorem division (g:wires WindowParityCaller.entryFieldHostedCut⊆callerDomain):
    wires WindowKernelPrograms.division⊆callerDomain:=by
  have original:=Stair44CallerSupport.division
  have f:=phaseHost_caller _ (WindowIntegerSites.forward true 4 (by decide))
  have b:=phaseHost_caller _ (WindowIntegerSites.backward false 85 (by decide))
  simp only [WindowKernelPrograms.division,WindowKernelPrograms.divBefore,WindowKernelPrograms.divAfter,
    WindowKernelPrograms.openWalk,Stair44Kernel.division,Stair44Kernel.divLead,Stair44Kernel.openR,
    Stair44DivTerm.routedClose,Stair44Outer.reverseEnd,Stair44DivTerm.head,Stair44DivTerm.P1,
    Six505.rename_append,wires_append,Finset.union_subset_iff] at original ⊢
  tauto
theorem multiplication (k:Nat) (g:wires (WindowParityCaller.exitFieldHosted checkpointPrimitives)⊆callerDomain):
    wires (WindowKernelPrograms.multiplication k)⊆callerDomain:=by
  have original:=Stair44CallerSupport.multiplication k
  have f:=phaseHost_caller _ (WindowIntegerSites.forward false 84 (by decide))
  have b:=phaseHost_caller _ (WindowIntegerSites.backward true 4 (by decide))
  simp only [WindowKernelPrograms.multiplication,WindowKernelPrograms.mulBefore,WindowKernelPrograms.mulAfter,
    WindowKernelPrograms.openWalk,Stair44Kernel.multiplication,Stair44Kernel.beforeX,Stair44Kernel.mulLead,Stair44Kernel.openR,
    Stair44Kernel.mulRawTail,Stair44Kernel.finishM,Stair44Outer.forwardEnd,
    Six505.rename_append,wires_append,Finset.union_subset_iff] at original ⊢
  tauto

end ECDSAAdd.Entrant.StairPacket.WindowReleaseProof

end
end

-- ==== end PrizeTail05e06b1e9 ====

-- ==== begin PrizeTaila22007f05 ====
section

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly Stair44Outer StockArchiveBanks StairV3Primitives StairPhysicalPhase
def free (q:Wire):Bool:=!(205773114712187275122282265982765293605562563561189812287139891611589843445849597337103538494103336978362213714661966168451171851648096542974182730298938690363272409754698411001089266389078812285291449861766214794211333330842948986826888135717666812766266187006046759537055486313122308420383943763511987145123427459459516126487590571586904268547089117918011279036204763364901996160144223273307447875459693702879511493135943689368591511483737771298575471633784665705161978870541934630194604427888602806707054647786582470712223963572206094038073344:Nat).testBit q
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
theorem occupied:∀(b:Bank)(i:Fin 16),free (siteAt b i)=false:=by decide +kernel
def check (P:Program):Bool:=StairWireCheck.allSites free P
theorem checked {P:Program} (h:check P=true):∀q∈archives,q∉wires P:=by
  intro q hq used
  obtain ⟨b,j,rfl⟩:=StockArchiveBanks.bank_rep q hq
  have safe:=StairWireCheck.allSites_sound free P h _ used
  rw [occupied] at safe
  contradiction
end ECDSAAdd.Entrant.StairPacket.ExteriorPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowExitFrame
open Arithmetic MappedCompressed Secp256k1 StairField13V3 StairField13V3Clean
open StairConcreteAssembly StairField2V3Replay StairField2V3Delta StairField2V3Couple
open StairField2V3ExitPlanR StairField2V3LastRecX StairPhysicalLayout StairOuterPlacement
open StairLoanExitReachX
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
attribute [local irreducible] run wires renameProgram

def stockPrefix (k : Nat) : Program := (((exitPieces cp hostPlan k).take 21).map Piece.H).flatten

def Pinned (x : Nat) (ref : State) : Prop := ∃ record, FrameAt x 85 record ∧ AgreeOutside (Δv 87) ref record
def Loan (ref : State) : Prop := ∀q ∈ StairSchedule.exclusiveRoles ++ hosts 87, ref.basis (fieldPlace q) = false

theorem ofMiddle (k x : Nat) (u : State) (hu : ExitMiddleX k x u) (m : List Bool) :
    Pinned x (run XS21 m u) := by
  obtain ⟨Q, link⟩ := rch21 k x (StairOpenWiring.exitPlans k x) StairOpenWiring.half760
  obtain ⟨old,rel,reachable⟩ := link u u ⟨hu,rfl⟩ m
  exact ⟨_,WindowFieldView.exitFrame 85 x _
    (StairField2V3ExitRec.reach_YE k x _ (reachX_E StairOpenWiring.half760 k x _ reachable)),rel.1⟩

theorem logicalPinned (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    Pinned F.x (run (cut (xps k) 21) m s) := by
  rw [xcut21,run_append]
  exact ofMiddle k F.x _ ⟨s,F,rfl,_,rfl⟩ _

theorem loanSite (q : Wire) (hq : q∈StairSchedule.exclusiveRoles ++ hosts 87) :
    fieldPlace q ∈ ((StairSchedule.exclusiveRoles.drop 0 ++ hp.group false 0 1 84).map lowMap) := by
  rw [hp_group false 0 1 84 (by decide)]
  exact List.mem_map.mpr ⟨q,hq,rfl⟩

theorem fullCutClean (k : Nat) (parts : StairField13V3Fresh.ExitClean k) :
    CutClean (ExitPre k) (cut (xps k) 21) ((StairSchedule.exclusiveRoles.drop 0 ++ hp.group false 0 1 84).map lowMap) :=
  parts.groupsBefore (21,0,1,84) (by simp)

theorem cutLoan {P : Program} {pre : State → Prop}
    (clean : CutClean pre P ((StairSchedule.exclusiveRoles.drop 0 ++ hp.group false 0 1 84).map lowMap))
    (s : State) (h : pre s) (m : List Bool) : Loan (run P m s) := by
  intro q hq
  exact clean s h m _ (loanSite q hq)

theorem logicalLoan (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    Loan (run (cut (xps k) 21) m s) :=
  cutLoan (fullCutClean k (exitClean_of_planR StairOpenWiring.exitPlans StairOpenWiring.half760 k)) s ⟨F⟩ m

theorem at_cut (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    Pinned F.x (run (stockPrefix k) m s) ∧ Loan (run (stockPrefix k) m s) := by
  have eq := Stair44HostedCut.exit k 21 s ⟨F⟩ m
  change run (stockPrefix k) m s = run (cut (xps k) 21) m s at eq
  rw [eq]
  exact ⟨logicalPinned k F m,logicalLoan k F m⟩

end ECDSAAdd.Entrant.StairPacket.WindowExitFrame

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly Stair44Outer StockArchiveBanks
open StairV3Primitives StairPhysicalPhase StairPhysicalLayout
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
attribute [local irreducible] wires
def Clear (P:Program):Prop:=∀q∈archives,q∉wires P
theorem both {A B:Program} (a:Clear A) (b:Clear B):Clear (A++B):=by
  intro q h
  rw [wires_append,Finset.mem_union]
  exact fun hit=>hit.elim (a q h) (b q h)
theorem rows87 {P:Program} (sub:∀q∈wires P,q∈StairPhysicalPrimitives.rowSitesL 87):
    Clear (renameProgram phaseRelabel P):=by
  have rowFree:∀q∈StairPhysicalPrimitives.rowSitesL 87,free (phaseRelabel q)=true:=by decide +kernel
  intro q h used
  obtain ⟨b,i,rfl⟩:=StockArchiveBanks.bank_rep _ h
  rw [renameProgram_support] at used
  obtain ⟨w,hw,eq⟩:=Finset.mem_image.mp used
  have ok:=rowFree w (sub w hw)
  rw [eq,occupied] at ok
  contradiction
theorem orientOK:Clear (renameProgram xRelabel (StairV3Primitives.orient 425)):=checked (by decide +kernel)
theorem packetOK:Clear (renameProgram (OB5.sig 425) (Rolling1588.Integer.packFirst base true 425)):=checked (by decide +kernel)
theorem unpacketOK:Clear (renameProgram (OB5.sig 425) (Rolling1588.unpackAtTick true 425)):=checked (by decide +kernel)
theorem moveOK:Clear (phaseBMove):=checked (by decide +kernel)
theorem restoreOK:Clear (phaseBReturn):=checked (by decide +kernel)
theorem firstPack_free:Clear checkpointPrimitives.firstPack:=by
  exact both (both (both orientOK packetOK) moveOK) (rows87 (StairPhysicalPrimitives.pack_rows 87 (by decide)))
theorem firstUnpack_free:Clear checkpointPrimitives.firstUnpack:=by
  exact both (both (both (rows87 (StairPhysicalPrimitives.unpack_rows 87 (by decide))) restoreOK) unpacketOK) orientOK
end ECDSAAdd.Entrant.StairPacket.ExteriorPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowExitPieces
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly StairField13V3 StairField13V3Clean
open StairField2V3Replay StairHostsSchedule ExteriorPorts
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
attribute [local irreducible] run wires

def beforeParity := StairSchedule.hostedX ++ StairSchedule.fieldRename (exitLowPrefix hostPlan)
def beforeParityOdd := StairSchedule.hostedX ++ StairSchedule.fieldRename (OddFullPass.P1LifeLoan.exitLowPrefixOdd OddFullPass.P1LifeLoan.hostPlan1542)
def beforeGroup := StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram ++
  StairSchedule.fieldRename (renameProgram Prefix1590.borrow
    (StairSchedule.reverseLast cp ++ hostedGroup hostPlan false 41 98 2 ++
    StairSchedule.reverseSegment cp 22 12 490 500 ++ hostedGroup hostPlan false 36 96 2 ++
    StairSchedule.reverseSegment cp 32 22 480 490 ++ hostedGroup hostPlan false 30 93 3 ++
    StairSchedule.reverseSegment cp 47 32 465 480 ++ hostedGroup hostPlan false 22 90 3 ++
    StairSchedule.reverseSegment cp 62 47 450 465 ++ hostedGroup hostPlan false 13 85 5 ++
    StairSchedule.reverseSegment cp 87 62 425 450))
def beforeGroupOdd := StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram ++
  StairSchedule.fieldRename (renameProgram Prefix1590.borrow
    (StairSchedule.reverseLast cp ++
    PackCutOddExit.cutRowOddPk 22 12 490 500 42 98 1 ++
    PackCutOddExit.cutRowOddPk 32 22 480 490 37 96 1 ++
    PackCutOddExit.cutRowOddPk 47 32 465 480 31 93 2 ++
    PackCutOddExit.cutRowOddPk 62 47 450 465 23 90 2 ++
    PackCutOddExit.cutRowOddPk 87 62 425 450 14 85 4))
def afterGroup := StairSchedule.fieldRename (FourScratchWindow.unprefix ++
  StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket false) (Rolling1588.placedFirstPacket false))
def afterGroupOdd := StairSchedule.fieldRename (FourScratchWindow.unprefix ++
  StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket false)
    (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf false))
def leading (setup : Program) := setup ++ beforeParity ++ setup ++ beforeGroup
def leadingOdd (setup : Program) := setup ++ beforeParityOdd ++ setup ++ beforeGroupOdd
def field (setup group : Program) := leading setup ++ renameProgram fieldEquiv group ++ afterGroup
def fieldOdd (setup group : Program) := leadingOdd setup ++ renameProgram fieldEquiv group ++ afterGroupOdd

theorem ordinary : StairHostsSchedule.exitFieldHosted cp hostPlan =
    field StairSchedule.paritySetup (WindowFieldCosts.group false 1 84) := by
  simp only [field,leading,beforeParity,beforeGroup,afterGroup,StairHostsSchedule.exitFieldHosted,
    exitLowSuffix,exitHeadSuffix,WindowFieldCosts.group,←placedShape,fieldRename_append,rename_append,List.append_assoc]

theorem corrected : WindowParityCaller.exitFieldHosted cp =
    fieldOdd WindowFieldParity.setup (WindowFieldCosts.group84 false) := by
  simp only [fieldOdd,leadingOdd,beforeParityOdd,beforeGroupOdd,afterGroupOdd,WindowParityCaller.exitFieldHosted,
    WindowCallerCosts.exitLowSuffix,WindowCallerCosts.exitHeadSuffix,←placedShape,fieldRename_append,rename_append,List.append_assoc]

theorem prefix_shape (k : Nat) : WindowExitFrame.stockPrefix k =
    exitReferenceOpening ++ leading StairSchedule.paritySetup := by
  simp only [WindowExitFrame.stockPrefix,leading,beforeParity,beforeGroup,exitPieces,List.take_succ_cons,
    List.take_zero,groupSlot,lowCommon,common,List.map_cons,List.map_nil,List.flatten_cons,
    List.flatten_nil,List.append_nil,exitReferenceOpening,exitLowPrefix,exitHeadPrefix,
    hostedEndpoint,fieldRename_append,rename_append,List.append_assoc]

theorem cutAfter (k : Nat) {s : State} (F : ExitFrame k s) (m n : List Bool) :
    let ref := run (leading StairSchedule.paritySetup) n (run exitReferenceOpening m s)
    WindowExitFrame.Pinned F.x ref ∧ WindowExitFrame.Loan ref := by
  have h := WindowExitFrame.at_cut k F (WindowFieldJourney.joinTapes exitReferenceOpening m n)
  rwa [prefix_shape,WindowFieldJourney.joined] at h
end ECDSAAdd.Entrant.StairPacket.WindowExitPieces

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly StairHostsSchedule
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000
theorem clearSafe:Clear (FourScratchWindow.clearProgram):=checked (by decide +kernel)
end ECDSAAdd.Entrant.StairPacket.ExteriorPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly StairHostsSchedule
set_option maxHeartbeats 1800000
set_option maxRecDepth 35000
theorem unprefixSafe:Clear (FourScratchWindow.unprefix):=checked (by decide +kernel)
end ECDSAAdd.Entrant.StairPacket.ExteriorPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open Arithmetic MappedCompressed Secp256k1 BalancedField Baselines DirectSkywalk OB5 StairConcreteAssembly Stair44Outer
set_option maxRecDepth 80000
set_option maxHeartbeats 6000000
theorem wipeOK:Clear (skywalkArithmeticClear base):=checked (by decide +kernel)
theorem tickOK:Clear (renameProgram (sig 511) tickR):=checked (by decide +kernel)
theorem lastBackOK:Clear (renameProgram (sig 510) (Rolling1588.unpackAtTick false 510 ++ InverseFive23.candidate15)):=checked (by decide +kernel)
theorem mergedOK:Clear (Six505.merged6):=checked (by decide +kernel)
theorem packedOK:Clear (Six505.packP false):=checked (by decide +kernel)
theorem afterOK:Clear (ForwardSixPlacement.after false):=checked (by decide +kernel)
theorem reverseEnd_free:Clear reverseEnd:=both (both wipeOK tickOK) lastBackOK
theorem forwardEnd_free:Clear forwardEnd:=both (both (both mergedOK packedOK) afterOK) wipeOK
end ECDSAAdd.Entrant.StairPacket.ExteriorPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open Arithmetic MappedCompressed Secp256k1 StockArchiveBanks StairOuterPlacement
theorem mapped {P:Program} (f:Wire→Wire) (inj:Function.Injective f) (fix:Fixed f) (clear:Clear P):Clear (renameProgram f P):=by
  intro q hit used
  rw [renameProgram_support] at used
  obtain ⟨v,use,eq⟩:=Finset.mem_image.mp used
  obtain ⟨b,i,rfl⟩:=StockArchiveBanks.bank_rep q hit
  have same:=inj (eq.trans (fix b i).symm)
  exact clear _ ((StockArchiveBanks.mem b i)) (same ▸ use)
theorem fieldMapped {P:Program} (c:Clear P):Clear (renameProgram fieldEquiv P):=mapped _ fieldEquiv.injective fieldFix c
def noBorrow:Equiv.Perm Wire:=⟨fun q=>Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host (HostOB5.hostSwap q),
  fun q=>HostOB5.hostSwap (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host q),
  fun q=>by simp only [Equiv.swap_apply_self,HostOB5.hostSwap_invol],fun q=>by simp only [HostOB5.hostSwap_invol,Equiv.swap_apply_self]⟩
theorem noBorrowFixed:Fixed noBorrow:=by unfold Fixed;decide +kernel
theorem fieldRename_free {P:Program} (c:Clear P):Clear (StairSchedule.fieldRename P):=by
  unfold StairSchedule.fieldRename StairSchedule.parityRename
  rw [renameProgram_comp]
  exact mapped _ noBorrow.injective noBorrowFixed c
end ECDSAAdd.Entrant.StairPacket.ExteriorPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly StockArchiveBanks StairPhysicalLayout StairPhysicalPrimitives
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
theorem live_rows (B:Nat) (h:B∈budgets):∀q∈rowSitesL B,free q=true:=by
  have ok:budgets.all (fun b=>(rowSitesL b).all free)=true:=by decide +kernel
  exact List.all_eq_true.mp (List.all_eq_true.mp ok B h)
theorem of_rows {B:Nat} (h:B∈budgets) {P:Program} (sub:∀q∈wires P,q∈rowSitesL B):Clear P:=by
  intro q hit used
  obtain ⟨b,i,rfl⟩:=StockArchiveBanks.bank_rep q hit
  have pass:=live_rows B h _ (sub _ used)
  rw [occupied] at pass
  contradiction
theorem packFree (B:Nat) (h:B∈budgets):Clear (checkpointPrimitives.pack B):=of_rows h (pack_rows B h)
theorem unpackFree (B:Nat) (h:B∈budgets):Clear (checkpointPrimitives.unpack B):=of_rows h (unpack_rows B h)
theorem tfFree (B:Nat) (h:B∈budgets):Clear (checkpointPrimitives.tickForward (startFor B)):=of_rows h (tickForward_rows B h)
theorem trFree (B:Nat) (h:B∈budgets):Clear (checkpointPrimitives.tickReverse (startFor B)):=of_rows h (tickReverse_rows B h)
theorem mfFree (B:Nat) (h:B∈budgets):Clear (checkpointPrimitives.middleForward (startFor B+1) (endFor B-startFor B-1)):=of_rows h (middleForward_rows B h)
theorem mrFree (B:Nat) (h:B∈budgets):Clear (checkpointPrimitives.middleReverse (startFor B+1) (StairPhysicalPrimitivesFix505.reverseEnd B-startFor B-1)):=
  of_rows h (StairPhysicalPrimitivesFix505.middleReverseFix_rows B h)
end ECDSAAdd.Entrant.StairPacket.ExteriorPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open Arithmetic MappedCompressed Secp256k1 StockArchiveBanks StairArchiveInactive
open StairConcreteAssembly StairHostsSchedule StairPhysicalLayout StairLoanGroupSupport
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
attribute [local irreducible] wires renameProgram
def src (j:Nat) (b:Bank) (i:Fin 16):Wire:=(shifted (Placement5.pi j)).symm (OB5.sig 511 (siteAt b i))
def past (q:Wire):Bool:=(180939578497055528381340555886972105278508634386471692433344651056468842455492551968605753108720236510606156341375616254805889977801910117699643979599013346951331785567366854493054705746989936027101548883133753420750226259356410440051146502167827208772920478394656641415965145086803519272414845853530467261180647566909180489658681653141169362245534189956705224747886492356240073856782829434037665175587309741396045870269781290955637990096896:Nat).testBit q
/-- The bank sites sit off the placement's zero region, so no packet permutation moves them. -/
theorem src_fix (j : Nat) (hj : j < 102) (b : Bank) (i : Fin 16)
    (h16 : 16 ≤ OB5.sig 511 (siteAt b i))
    (hw : ¬ Placement5.workRegion (OB5.sig 511 (siteAt b i) - 16))
    (hh : ¬ Placement5.holeRegion (OB5.sig 511 (siteAt b i) - 16)) :
    src j b i = OB5.sig 511 (siteAt b i) := by
  unfold src
  generalize OB5.sig 511 (siteAt b i) = x at h16 hw hh ⊢
  apply (Equiv.symm_apply_eq (shifted (Placement5.pi j))).mpr
  have hx : x = base (x - 16) := by simp only [base, Wire] at *; omega
  rw [hx, shifted_base, Placement5.pi_outside j _ hj (fun h => h.elim hw hh)]
theorem fixedSources:∀j∈List.range' 85 17,∀(b:Bank)(i:Fin 16),src j b i=src 85 b i:=by
  have hc : ∀ (b:Bank) (i:Fin 16), 16 ≤ OB5.sig 511 (siteAt b i) ∧
      ¬ Placement5.workRegion (OB5.sig 511 (siteAt b i) - 16) ∧
      ¬ Placement5.holeRegion (OB5.sig 511 (siteAt b i) - 16) := by decide +kernel
  intro j hj b i
  have hj' := List.mem_range'_1.mp hj
  obtain ⟨h16, hw, hh⟩ := hc b i
  rw [src_fix j (by omega) b i h16 hw hh, src_fix 85 (by omega) b i h16 hw hh]
theorem tagged:∀(b:Bank)(i:Fin 16),past (src 85 b i)=true:=by decide +kernel
theorem globals:∀q∈[base 2400,base 2409,base 2410]++Q6EndpointCell.ids.map base,past q=false:=by decide +kernel
theorem recent:∀j∈List.range' 85 17,∀i:Fin 10,past (History5.historyMap base (5*j) i)=false:=by decide +kernel
theorem miss (j:Nat) (hj:j∈List.range' 85 17) (b:Bank) (i:Fin 16):src j b i∉cover j:=by
  intro hit
  have yes:=tagged b i
  rw [←fixedSources j hj b i] at yes
  rcases List.mem_append.mp hit with g|hist
  · rw [globals _ g] at yes;contradiction
  · obtain ⟨k,_,eq⟩:=List.mem_map.mp hist
    rw [←eq,recent j hj k] at yes;contradiction

theorem packetFree (d:Bool) (j:Nat) (lo:85≤j) (hi:j<102):Clear (renameProgram (OB5.sig 511) (Rolling1588.packet d j)):=by
  intro q hit use
  obtain ⟨b,i,rfl⟩:=StockArchiveBanks.bank_rep q hit
  rw [renameProgram_support] at use
  obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp use
  rw [Rolling1588.packet,renameProgram_support] at hv
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
  have geom:src j b i=w:=by simp only [src,←eq,OB5.sig_invol 511 (by decide),Equiv.symm_apply_apply]
  apply miss j (List.mem_range'_1.mpr (by omega)) b i
  rw [geom]
  exact cover_read j (Rolling1588.basePacket_readSites_support d j hi hw)

theorem regular (d:Bool) (j n:Nat) (lo:85≤j) (hi:j+n≤102):Clear (renameProgram (OB5.sig 511) (Rolling1588.groups d j n)):=by
  induction n generalizing j with
  | zero=>intro q _;simp [Rolling1588.groups,PacketSequence.program,renameProgram,wires]
  | succ n ih=>
    have a:=packetFree d j lo (by omega)
    have b:=ih (j+1) (by omega) (by omega)
    cases d <;> simp only [Rolling1588.groups,PacketSequence.program,if_true,if_false,Bool.false_eq_true,Six505.rename_append]
    · exact both b a
    · exact both a b

theorem groups (d:Bool) (k j n:Nat) (lo:85≤j) (hi:j+n≤102) (dk:k≤68)
    (safe:∀q∈hostPlan.group d k j n,free q=true):Clear (hostedGroup hostPlan d k j n):=by
  have roles:∀q∈StairSchedule.exclusiveRoles,free q=true:=by decide +kernel
  intro q hit used
  obtain ⟨b,i,rfl⟩:=StockArchiveBanks.bank_rep q hit
  obtain host|role|inner:=StairWireCheck.rebindMany_support _ _ _ _ used
  · have ok:=safe _ host;rw [occupied] at ok;contradiction
  · have ok:=roles _ (List.mem_of_mem_drop role);rw [occupied] at ok;contradiction
  · exact regular d j n lo hi _ ((StockArchiveBanks.mem b i)) (placedGroups_sub d k dk j n inner)

theorem groups1542_std (d:Bool) (k j n:Nat) (lo:85≤j) (hi:j+n≤102) (dk:k≤68)
    (safe:∀q∈OddFullPass.P1LifeLoan.hostPlan1542.group d k j n,free q=true):
    Clear (hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 d k j n):=by
  have roles:∀q∈StairSchedule.exclusiveRoles,free q=true:=by decide +kernel
  intro q hit used
  obtain ⟨b,i,rfl⟩:=StockArchiveBanks.bank_rep q hit
  obtain host|role|inner:=StairWireCheck.rebindMany_support _ _ _ _ used
  · have ok:=safe _ host;rw [occupied] at ok;contradiction
  · have ok:=roles _ (List.mem_of_mem_drop role);rw [occupied] at ok;contradiction
  · exact regular d j n lo hi _ ((StockArchiveBanks.mem b i)) (placedGroups_sub d k dk j n inner)

theorem groups1542 (d:Bool) (k j n:Nat) (lo:85≤j) (hi:j+n≤102) (dk:k≤44)
    (safe:∀q∈OddFullPass.P1LifeLoan.hostPlan1542.group d k j n,free q=true):
    Clear (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 d k j n):=
  fun q hit used => groups1542_std d k j n lo hi (by omega) safe q hit
    (OddFullPass.P1LifeLoan.hostedGroup_wires_sub OddFullPass.P1LifeLoan.hostPlan1542 d k j n dk used)
end ECDSAAdd.Entrant.StairPacket.ExteriorPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly
set_option maxRecDepth 50000
set_option maxHeartbeats 3500000
theorem segment425Ori:Clear (checkpointPrimitives.orient 450):=checked (by decide +kernel)
theorem segment425OriR:Clear (checkpointPrimitives.orientR 450):=checked (by decide +kernel)
theorem segment425P:Clear (renameProgram (OB5.sig 450) (Rolling1588.Integer.packFirst base true 450)):=checked (by decide +kernel)
theorem segment425U:Clear (renameProgram (OB5.sig 450) (Rolling1588.unpackAtTick true 450)):=checked (by decide +kernel)
theorem forward425:Clear (StairSchedule.forwardSegment checkpointPrimitives 87 62 425 450):=
  both (both (both (both (both (unpackFree 87 (by decide)) (tfFree 87 (by decide))) (mfFree 87 (by decide))) segment425Ori) segment425P) (packFree 62 (by decide))
theorem reverse425:Clear (StairSchedule.reverseSegment checkpointPrimitives 87 62 425 450):=
  both (both (both (both (both (unpackFree 62 (by decide)) segment425U) segment425OriR) (mrFree 87 (by decide))) (trFree 87 (by decide))) (packFree 87 (by decide))
end ECDSAAdd.Entrant.StairPacket.ExteriorPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly
set_option maxRecDepth 50000
set_option maxHeartbeats 3500000
theorem segment450Ori:Clear (checkpointPrimitives.orient 465):=checked (by decide +kernel)
theorem segment450OriR:Clear (checkpointPrimitives.orientR 465):=checked (by decide +kernel)
theorem segment450P:Clear (renameProgram (OB5.sig 465) (Rolling1588.Integer.packFirst base true 465)):=checked (by decide +kernel)
theorem segment450U:Clear (renameProgram (OB5.sig 465) (Rolling1588.unpackAtTick true 465)):=checked (by decide +kernel)
theorem forward450:Clear (StairSchedule.forwardSegment checkpointPrimitives 62 47 450 465):=
  both (both (both (both (both (unpackFree 62 (by decide)) (tfFree 62 (by decide))) (mfFree 62 (by decide))) segment450Ori) segment450P) (packFree 47 (by decide))
theorem reverse450:Clear (StairSchedule.reverseSegment checkpointPrimitives 62 47 450 465):=
  both (both (both (both (both (unpackFree 47 (by decide)) segment450U) segment450OriR) (mrFree 62 (by decide))) (trFree 62 (by decide))) (packFree 62 (by decide))
end ECDSAAdd.Entrant.StairPacket.ExteriorPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly
set_option maxRecDepth 50000
set_option maxHeartbeats 3500000
theorem segment465Ori:Clear (checkpointPrimitives.orient 480):=checked (by decide +kernel)
theorem segment465OriR:Clear (checkpointPrimitives.orientR 480):=checked (by decide +kernel)
theorem segment465P:Clear (renameProgram (OB5.sig 480) (Rolling1588.Integer.packFirst base true 480)):=checked (by decide +kernel)
theorem segment465U:Clear (renameProgram (OB5.sig 480) (Rolling1588.unpackAtTick true 480)):=checked (by decide +kernel)
theorem forward465:Clear (StairSchedule.forwardSegment checkpointPrimitives 47 32 465 480):=
  both (both (both (both (both (unpackFree 47 (by decide)) (tfFree 47 (by decide))) (mfFree 47 (by decide))) segment465Ori) segment465P) (packFree 32 (by decide))
theorem reverse465:Clear (StairSchedule.reverseSegment checkpointPrimitives 47 32 465 480):=
  both (both (both (both (both (unpackFree 32 (by decide)) segment465U) segment465OriR) (mrFree 47 (by decide))) (trFree 47 (by decide))) (packFree 47 (by decide))
end ECDSAAdd.Entrant.StairPacket.ExteriorPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly
set_option maxRecDepth 50000
set_option maxHeartbeats 3500000
theorem segment480Ori:Clear (checkpointPrimitives.orient 490):=checked (by decide +kernel)
theorem segment480OriR:Clear (checkpointPrimitives.orientR 490):=checked (by decide +kernel)
theorem segment480P:Clear (renameProgram (OB5.sig 490) (Rolling1588.Integer.packFirst base true 490)):=checked (by decide +kernel)
theorem segment480U:Clear (renameProgram (OB5.sig 490) (Rolling1588.unpackAtTick true 490)):=checked (by decide +kernel)
theorem forward480:Clear (StairSchedule.forwardSegment checkpointPrimitives 32 22 480 490):=
  both (both (both (both (both (unpackFree 32 (by decide)) (tfFree 32 (by decide))) (mfFree 32 (by decide))) segment480Ori) segment480P) (packFree 22 (by decide))
theorem reverse480:Clear (StairSchedule.reverseSegment checkpointPrimitives 32 22 480 490):=
  both (both (both (both (both (unpackFree 22 (by decide)) segment480U) segment480OriR) (mrFree 32 (by decide))) (trFree 32 (by decide))) (packFree 32 (by decide))
end ECDSAAdd.Entrant.StairPacket.ExteriorPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly
set_option maxRecDepth 50000
set_option maxHeartbeats 3500000
theorem segment490Ori:Clear (checkpointPrimitives.orient 500):=checked (by decide +kernel)
theorem segment490OriR:Clear (checkpointPrimitives.orientR 500):=checked (by decide +kernel)
theorem segment490P:Clear (renameProgram (OB5.sig 500) (Rolling1588.Integer.packFirst base true 500)):=checked (by decide +kernel)
theorem segment490U:Clear (renameProgram (OB5.sig 500) (Rolling1588.unpackAtTick true 500)):=checked (by decide +kernel)
theorem forward490:Clear (StairSchedule.forwardSegment checkpointPrimitives 22 12 490 500):=
  both (both (both (both (both (unpackFree 22 (by decide)) (tfFree 22 (by decide))) (mfFree 22 (by decide))) segment490Ori) segment490P) (packFree 12 (by decide))
theorem reverse490:Clear (StairSchedule.reverseSegment checkpointPrimitives 22 12 490 500):=
  both (both (both (both (both (unpackFree 12 (by decide)) segment490U) segment490OriR) (mrFree 22 (by decide))) (trFree 22 (by decide))) (packFree 22 (by decide))
end ECDSAAdd.Entrant.StairPacket.ExteriorPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open Arithmetic MappedCompressed Secp256k1 BalancedField Baselines DirectSkywalk OB5 StairConcreteAssembly Stair44Outer
open StairPhysicalLayout StairTerminalV3
set_option maxRecDepth 80000
set_option maxHeartbeats 4800000
attribute [local irreducible] wires renameProgram
theorem terminalFixed:Fixed terminalPerm:=by unfold Fixed;decide +kernel
theorem w:Clear (skywalkArithmeticClear base):=checked (by decide +kernel)
theorem f:Clear Six505.merged6:=checked (by decide +kernel)
theorem pk:Clear (Six505.packP true):=checked (by decide +kernel)
theorem a:Clear (ForwardSixPlacement.after true):=checked (by decide +kernel)
theorem t:Clear (renameProgram (sig 511) tickR):=checked (by decide +kernel)
theorem k:Clear (renameProgram (sig 510) (Rolling1588.unpackAtTick true 510 ++ InverseFive23.candidate15)):=checked (by decide +kernel)
theorem forwardTerm:Clear checkpointPrimitives.forwardTerminal:=
  mapped _ terminalPerm.injective terminalFixed (both (both (both f pk) a) w)
theorem reverseTerm:Clear checkpointPrimitives.reverseTerminal:=
  mapped _ terminalPerm.injective terminalFixed (both w (both t k))
theorem forwardLast:Clear (StairSchedule.forwardLast checkpointPrimitives):=
  both (both (both (unpackFree 12 (by decide)) (tfFree 12 (by decide))) (mfFree 12 (by decide))) forwardTerm
theorem reverseLast:Clear (StairSchedule.reverseLast checkpointPrimitives):=
  both (both (both reverseTerm (mrFree 12 (by decide))) (trFree 12 (by decide))) (packFree 12 (by decide))
end ECDSAAdd.Entrant.StairPacket.ExteriorPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowExitStages
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly Rolling1588Lifetime
open StockArchiveBanks WindowStartStates WindowMiddlePieces ExteriorPorts WindowExitPieces
open WindowFieldMask WindowFieldJourney
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
attribute [local irreducible] run measurementCount

def endF := renameProgram phaseHost Stair44Outer.forwardEnd
def unpack := renameProgram phaseHost checkpointPrimitives.firstUnpack
def beginW := opening false 84 ++ endF
def beginR := original false 84 ++ endF

theorem refBegin : beginR = Stair44Kernel.mulLead := by
  simp only [beginR,original,endF,Stair44Kernel.mulLead,Stair44Kernel.finishM,Stair44Outer.forwardEnd,Six505.rename_append,List.append_assoc]

theorem begin_pair (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    ∃n, Paired false F.x (run beginW m s) (run beginR n s) (StockRowVector.rows F.x p) := by
  let A := opening false 84
  let B := original false 84
  let t := m.drop (measurementCount A)
  refine ⟨joinTapes B m t,?_⟩
  rw [beginW,beginR,joined,run_append,run_take]
  apply pairUnpull phaseHost phaseFix
  rw [endF,run_rename _ phaseHost.injective,run_rename _ phaseHost.injective]
  exact (WindowStartStates.multiplication k F m).through _ forwardEnd_free _

theorem begin_record (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    run beginR m s = run StairField2V3Replay.exitReferenceOpening m s := by
  rw [refBegin]
  exact WindowStockHead.leadM k F m

def newP := (beginW ++ WindowParityCaller.exitFieldHosted checkpointPrimitives) ++ unpack
def oldP := (beginR ++ StairHostsSchedule.exitFieldHosted checkpointPrimitives hostPlan) ++ unpack

theorem newShape : WindowMiddleContract.mulHead = newP := by
  simp only [WindowMiddleContract.mulHead,WindowKernelPrograms.mulBefore,newP,beginW,opening,endF,unpack,
    Six505.rename_append,List.append_assoc]
theorem oldShape : WindowMiddleContract.oldMulHead = oldP := by
  rw [oldP,refBegin]
  rfl

end ECDSAAdd.Entrant.StairPacket.WindowExitStages

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowExteriorFixed
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly StairHostsSchedule ExteriorPorts
open StockArchiveBanks StairFirstPacketKernel
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] wires

theorem viaFree {P : Program} (touch : ∀q∈wires P,free q=true) : Clear P := by
  intro q h used
  obtain ⟨b,i,rfl⟩ := StockArchiveBanks.bank_rep q h
  exact Bool.noConfusion ((occupied b i).symm.trans (touch _ used))

end ECDSAAdd.Entrant.StairPacket.WindowExteriorFixed

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowExitReplay
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly Rolling1588Lifetime
open StockArchiveBanks WindowStartStates WindowMiddlePieces ExteriorPorts WindowExitPieces
open WindowFieldMask WindowFieldJourney WindowExitStages
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
attribute [local irreducible] run measurementCount wires

def leadingOK : Prop := ∀ (x : Nat) (rows : StockArchiveBanks.Bank → Nat) (a r : State) (m : List Bool),
  Paired false x a r rows → ∃n, Paired false x (run (leading WindowFieldParity.setup) m a)
    (run (leading StairSchedule.paritySetup) n r) rows

abbrev C0 := initialCode false
abbrev C1 := finalCode false (plan false) C0
def gW := renameProgram fieldEquiv (WindowFieldCosts.group84 false)
def gR := renameProgram fieldEquiv (WindowFieldCosts.group false 1 84)

def RStart (x : Nat) (rows : StockArchiveBanks.Bank → Nat) (s : State) (a r : State) : Prop :=
  Paired false x a r rows ∧ ∃m, r = run StairField2V3Replay.exitReferenceOpening m s
def RCut (x : Nat) (rows : StockArchiveBanks.Bank → Nat) (a r : State) : Prop :=
  Paired false x a r rows ∧ WindowExitFrame.Pinned x r ∧ WindowExitFrame.Loan r

theorem beginRel (k : Nat) {s : State} (F : ExitFrame k s) :
    Relates beginW beginR (fun a r=>a=s ∧ r=s) (RStart F.x (StockRowVector.rows F.x p) s) := by
  rintro a r ⟨rfl,eq⟩ m
  subst r
  obtain ⟨n,rel⟩ := begin_pair k F m
  exact ⟨n,rel,n,begin_record k F n⟩

theorem leadingRel (ok : leadingOK) (k : Nat) {s : State} (F : ExitFrame k s) (rows : StockArchiveBanks.Bank → Nat) :
    Relates (leading WindowFieldParity.setup) (leading StairSchedule.paritySetup)
      (RStart F.x rows s) (RCut F.x rows) := by
  rintro a r ⟨pair,u,rfl⟩ m
  obtain ⟨n,h⟩ := ok _ _ _ _ m pair
  exact ⟨n,h,cutAfter k F u n⟩

theorem template (A P G T U : Program) :
    (A ++ ((P ++ G) ++ T)) ++ U = (((A ++ P) ++ G) ++ (T ++ U)) := by
  simp only [List.append_assoc]

def gROdd := renameProgram fieldEquiv (WindowFieldCosts.ogroup false 1 84)

def RCutOdd (x : Nat) (rows : StockArchiveBanks.Bank → Nat) (a r : State) : Prop :=
  Paired false x a r rows ∧
  ∃ origin, FrontierReplay1591.Context origin ∧ origin (base 2400) = true ∧
    StairField2V3Seg.TraceOK x origin ∧ WindowFieldView.OCut 85 origin (StairField2V3Seg.pullIn r) ∧
    StairPacket.WindowFieldView.TagReady (StairField2V3Seg.pullIn r)

theorem windowOddRel (x : Nat) (rows : StockArchiveBanks.Bank → Nat) :
    Relates gW gROdd (RCutOdd x rows) (Fits (fieldRows rows) C1) := by
  rintro a r ⟨pair, origin, ctx, en, tr, ocut, htag⟩ m
  refine ⟨WindowFieldJourney.oreferenceTape1542 false m, ?_⟩
  have ids : ∀ j ∈ bankIds, fieldRows rows j < 63145 := by
    intro j hj; obtain ⟨b, rfl⟩ := idAt j hj; rw [rowsAt]; exact (pair.labels b).1
  have chronological : ∀ j ∈ bankIds, ArchiveStockRows.Chronology (5 * j - 5) x p (fieldRows rows j) := by
    intro j hj; obtain ⟨b, rfl⟩ := idAt j hj; rw [rowsAt]
    have times : ∀ k : StockArchiveBanks.Bank, 5 * groupId k - 5 = StockArchiveBanks.tick k := by decide +kernel
    rw [times]; exact (pair.labels b).2
  apply hosted
  have hpull := fitsPull fieldEquiv fieldEquiv.injective fieldFix (fits pair)
  have hfe : pullState fieldEquiv r = StairField2V3Seg.pullIn r := rfl
  rw [hfe] at hpull ⊢
  exact WindowFieldView.ocaller false x (fieldRows rows) ids chronological origin ctx en tr
    (pullState fieldEquiv a) r m hpull ocut htag

theorem pullState_basis_exit (f : Wire → Wire) (st : State) (q : Wire) :
    (pullState f st).basis q = st.basis (f q) := rfl

end ECDSAAdd.Entrant.StairPacket.WindowExitReplay

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowExteriorFixed
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly StairHostsSchedule ExteriorPorts
open StockArchiveBanks StairFirstPacketKernel
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] wires

theorem convert {P Q : Program}
    (env : wires P ⊆ wires Q ∪ StairBoundaryLoan.converterHosts.toFinset)
    (rec : wires Q ⊆ StairBoundaryLoan.converterLayout760.wires.toFinset) : Clear P := by
  have ok : (StairBoundaryLoan.converterLayout760.wires ++ StairBoundaryLoan.converterHosts).all free=true := by decide +kernel
  apply viaFree
  intro q hq
  apply List.all_eq_true.mp ok
  rcases Finset.mem_union.mp (env hq) with l|r
  · exact List.mem_append_left _ (List.mem_toFinset.mp (rec l))
  · exact List.mem_append_right _ (List.mem_toFinset.mp r)

theorem canon : Clear StairConcrete.bestLoans.canon :=
  convert StairBoundaryLoan.canon760Loan_envelope (by
    rw [StairBoundaryLoan.canon760_eq]
    exact (HalfConvert.support _ StairBoundaryLoan.converterLayout760_facts.widths).2)
theorem center : Clear StairConcrete.bestLoans.center :=
  convert StairBoundaryLoan.center760Loan_envelope (by
    rw [StairBoundaryLoan.center760_eq]
    exact (HalfConvert.support _ StairBoundaryLoan.converterLayout760_facts.widths).1)

theorem copy : Clear HalfFieldOB5.copyN := checked (by decide +kernel)

end ECDSAAdd.Entrant.StairPacket.WindowExteriorFixed

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowExteriorFixed
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly StairHostsSchedule ExteriorPorts
open StockArchiveBanks StairFirstPacketKernel
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] wires

theorem mulEndpoint : Clear (hostedEndpoint hostPlan false 68) := by
  have ok : StairSiteEasy.multEndL.all (fun q=>free (OB5.sig 511 q))=true := by decide +kernel
  apply viaFree
  intro q h
  have e : StairConcrete.bestLoans.endPacket false 68=StairEndpointLoan44.endPacket760Loan44 false := by
    simp only [StairConcrete.bestLoans,StairConcrete.endPacket,Bool.false_eq_true,if_false,if_true]
  rw [hostedEndpoint,StairSchedule.placedEndPacket,e,renameProgram_support] at h
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h
  exact List.all_eq_true.mp ok q (StairSiteEasy.endPacket760_false_mem q (StairEndpointLoan44.endPacket760Loan44_support hq))

def outward (q : Wire) := OB5.sig 511 (Equiv.swap (base 760) (base 717) (shifted Placement5.pi0 q))
def inner (q : Wire) := Equiv.swap (base 719) (base 510) q

theorem divEndpoint : Clear (renameProgram (OB5.sig 511) StairConcrete.bestLoans.divEndpoint) := by
  have ok : DecoderBiasReuse.fixedLayout.wires.all (fun q=>free (outward (inner q)))=true := by decide +kernel
  apply viaFree
  intro q h
  rw [renameProgram_support,StairConcrete.bestLoans_divEndpoint] at h
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
  unfold CompareDecoder.BoundaryLoan.endPacket760DivLoan at hy
  rw [renameProgram_support] at hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hy
  rw [renameProgram_support] at ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  rcases Finset.mem_union.mp (ControlLoan1589.loanWindow_support _ _ _ _ hb) with h|h
  · rw [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> decide +kernel
  · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
    rw [wires_append,Finset.mem_union] at hz
    rcases hz with hz|hz
    · exact List.all_eq_true.mp ok z (List.mem_toFinset.mp (CompareDecoder.support (CompareDecoder.BoundaryLoan.Inclusion.cellDecoderLoan_sub hz)))
    · have hc := (InverseEndpointWires.pad_facts 507 (base 512)).2.2.2.1 hz
      rw [Finset.mem_singleton] at hc
      rw [hc]
      decide +kernel

end ECDSAAdd.Entrant.StairPacket.WindowExteriorFixed

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowExteriorFixed
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly StairHostsSchedule ExteriorPorts
open StockArchiveBanks StairFirstPacketKernel StairWireCheck
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] wires

theorem firstNo : ∀(b : Bank)(i : Fin 16), fpSup (siteAt b i)=false := by decide +kernel
theorem noRole : ∀(b : Bank)(i : Fin 16), siteAt b i∉StairSchedule.exclusiveRoles := by
  have h : ∀(b : Bank)(i : Fin 16),
      (StairLoan.maskOf StairSchedule.exclusiveRoles).testBit (siteAt b i) = false := by decide +kernel
  exact fun b i => StairLoan.not_mem_of_maskOf (h b i)
theorem noHost : ∀(b : Bank)(i : Fin 16), siteAt b i∉StairPhysicalLayout.hosts 87 := by
  have h : ∀(b : Bank)(i : Fin 16),
      (StairLoan.maskOf (StairPhysicalLayout.hosts 87)).testBit (siteAt b i) = false := by decide +kernel
  exact fun b i => StairLoan.not_mem_of_maskOf (h b i)
end ECDSAAdd.Entrant.StairPacket.WindowExteriorFixed

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowExitClear
open Arithmetic MappedCompressed Secp256k1 Rolling1588Lifetime StairConcreteAssembly
open StockArchiveBanks WindowExitPieces WindowExitStages ExteriorPorts StairField13V3
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
attribute [local irreducible] wires run measurementCount

theorem renameClear (fn : Wire → Wire) (inj : Function.Injective fn) (fixed : Fixed fn) {P : Program}
    (clear : Clear P) : Clear (renameProgram fn P) := by
  intro q hq used
  rw [renameProgram_support] at used
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp used
  by_cases orig : r∈StockArchiveBanks.archives
  · exact clear r orig hr
  · exact archive_pre inj fixed r orig hq

theorem fieldClear {P : Program} (clear : Clear P) : Clear (StairSchedule.fieldRename P) := by
  rw [fieldRename_eq]
  exact renameClear fieldMap fieldMap_injective (by unfold Fixed; decide +kernel) clear

theorem after (f : Clear FourScratchWindow.unprefix)
    (g : Clear (StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket false)
        (Rolling1588.placedFirstPacket false))) : Clear (afterGroup ++ unpack) :=
  both (fieldClear (both f g)) (renameClear phaseHost phaseHost.injective phaseFix firstUnpack_free)

theorem pass {d x rows P} (clear : Clear P) :
    Relates P P (fun a r=>Paired d x a r rows) (fun a r=>Paired d x a r rows) := by
  intro a r pair m
  exact ⟨m,pair.through P clear m⟩

theorem parity {d x rows} : Relates WindowFieldParity.setup StairSchedule.paritySetup
    (fun a r=>Paired d x a r rows) (fun a r=>Paired d x a r rows) := by
  intro a r pair m
  exact ⟨m,WindowFieldParity.setup_through pair m m⟩

theorem leading (pre : Clear beforeParity) (next : Clear beforeGroup) : WindowExitReplay.leadingOK := by
  intro x rows a r m pair
  exact compose (compose (compose parity (pass pre)) parity) (pass next) a r pair m

end ECDSAAdd.Entrant.StairPacket.WindowExitClear

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowExteriorFixed
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly StairHostsSchedule ExteriorPorts
open StockArchiveBanks StairFirstPacketKernel StairWireCheck
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] wires

theorem table (d : Bool) : allSites fpSup (Rolling1588.placedFirstPacket d)=true := by
  cases d
  · exact passSup_false
  · exact passSup_true

theorem exclude (q : Wire) (h : q∈StockArchiveBanks.archives) :
    q∉StairPhysicalLayout.hosts 87 ∧ q∉StairSchedule.exclusiveRoles ∧ fpSup q=false := by
  obtain ⟨b,i,rfl⟩ := StockArchiveBanks.bank_rep q h
  exact ⟨noHost b i,noRole b i,firstNo b i⟩

theorem rebind {P : Program} (hs : List Wire) (eq : hs=StairPhysicalLayout.hosts 87)
    (ok : allSites fpSup P=true) : Clear (StairLoan.rebindMany StairSchedule.exclusiveRoles hs P) := by
  intro q h used
  have neg := exclude q h
  rcases rebindMany_support StairSchedule.exclusiveRoles hs P q used with host | role | orig
  · exact neg.1 (eq ▸ host)
  · exact neg.2.1 role
  · exact Bool.noConfusion (neg.2.2.symm.trans (allSites_sound fpSup P ok q orig))

theorem first (d : Bool) : Clear (StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket d)
    (Rolling1588.placedFirstPacket d)) :=
  rebind (hostPlan.firstPacket d) rfl (table d)

theorem firstOdd (d : Bool) : Clear (StairLoan.rebindMany StairSchedule.exclusiveRoles (hostPlan.firstPacket d)
    (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf d)) :=
  rebind (hostPlan.firstPacket d) rfl
    (JointOdd1588.placedFirstPacketOdd_passSup WindowCallerCosts.oddFirstHalf d
      (WindowCallerCosts.oddFirstHalf_support d))

end ECDSAAdd.Entrant.StairPacket.WindowExteriorFixed

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowExteriorFixed
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly StairHostsSchedule ExteriorPorts
open StockArchiveBanks StairFirstPacketKernel
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
attribute [local irreducible] wires

theorem tail (other : Clear (hostedGroup hostPlan true 43 100 2)) : Clear (entryTailSuffix hostPlan) :=
  both (both (both other divEndpoint) copy) canon
theorem head (other : Clear (hostedGroup hostPlan false 43 100 2)) : Clear (exitHeadPrefix hostPlan) :=
  both (both (both center copy) mulEndpoint) other
end ECDSAAdd.Entrant.StairPacket.WindowExteriorFixed

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowExitOuter
open Arithmetic MappedCompressed StairConcreteAssembly StairHostsSchedule ExteriorPorts WindowExitPieces
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
attribute [local irreducible] wires

theorem hostedX : Clear StairSchedule.hostedX := checked (by decide +kernel)

theorem ordinaryGroup (d : Bool) (k j n : Nat) (start : 85≤j) (bound : j+n≤102) (budget : k≤68)
    (tab : (hostPlan.group d k j n).all free=true) : Clear (hostedGroup hostPlan d k j n) :=
  groups d k j n start bound budget (List.all_eq_true.mp tab)

theorem other (d : Bool) : Clear (hostedGroup hostPlan d 43 100 2) :=
  ordinaryGroup d 43 100 2 (by decide) (by decide) (by decide) (by cases d <;> decide +kernel)

theorem pre : Clear beforeParity := by
  apply both hostedX
  apply fieldRename_free
  apply both _ unprefixSafe
  apply both clearSafe
  -- The outer field placement is applied once more by the caller.
  exact WindowExitClear.renameClear Prefix1590.borrow Prefix1590.borrow.injective
    (by unfold Fixed; decide +kernel) (WindowExteriorFixed.head (other false))

theorem endPart : Clear (afterGroup ++ WindowExitStages.unpack) :=
  WindowExitClear.after unprefixSafe (WindowExteriorFixed.first false)
theorem endPartOdd : Clear (afterGroupOdd ++ WindowExitStages.unpack) :=
  both (WindowExitClear.fieldClear (both unprefixSafe (WindowExteriorFixed.firstOdd false)))
    (WindowExitClear.renameClear Rolling1588Lifetime.phaseHost Rolling1588Lifetime.phaseHost.injective
      phaseFix firstUnpack_free)
end ECDSAAdd.Entrant.StairPacket.WindowExitOuter

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowExitReady
open Arithmetic MappedCompressed StairConcreteAssembly StairHostsSchedule ExteriorPorts WindowExitPieces WindowExitOuter
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
attribute [local irreducible] wires

theorem before : Clear beforeGroup := by
  apply both (both hostedX (fieldRename_free clearSafe))
  rw [placedShape]
  apply fieldMapped
  apply both _ reverse425
  apply both _ (ordinaryGroup false 13 85 5 (by decide) (by decide) (by decide) (by decide +kernel))
  apply both _ reverse450
  apply both _ (ordinaryGroup false 22 90 3 (by decide) (by decide) (by decide) (by decide +kernel))
  apply both _ reverse465
  apply both _ (ordinaryGroup false 30 93 3 (by decide) (by decide) (by decide) (by decide +kernel))
  apply both _ reverse480
  apply both _ (ordinaryGroup false 36 96 2 (by decide) (by decide) (by decide) (by decide +kernel))
  apply both _ reverse490
  apply both _ (ordinaryGroup false 41 98 2 (by decide) (by decide) (by decide) (by decide +kernel))
  exact reverseLast

theorem beforeOdd : Clear beforeGroupOdd := by
  have hclear1542 (dep f c : Nat) (lo : 85 ≤ f) (hi : f + c ≤ 102) (hd : dep ≤ 44)
      (tab : (OddFullPass.P1LifeLoan.hostPlan1542.group false dep f c).all ExteriorPorts.free = true) :
      Clear (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false dep f c) :=
    ExteriorPorts.groups1542 false dep f c lo hi hd (List.all_eq_true.mp tab)
  have hrows : Clear (StairSchedule.reverseLast checkpointPrimitives ++
      OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 42 98 2 ++ StairSchedule.reverseSegment checkpointPrimitives 22 12 490 500 ++
      OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 37 96 2 ++ StairSchedule.reverseSegment checkpointPrimitives 32 22 480 490 ++
      OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 31 93 3 ++ StairSchedule.reverseSegment checkpointPrimitives 47 32 465 480 ++
      OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 23 90 3 ++ StairSchedule.reverseSegment checkpointPrimitives 62 47 450 465 ++
      OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 14 85 5 ++ StairSchedule.reverseSegment checkpointPrimitives 87 62 425 450) := by
    apply both _ reverse425
    apply both _ (hclear1542 14 85 5 (by decide) (by decide) (by decide) (by decide +kernel))
    apply both _ reverse450
    apply both _ (hclear1542 23 90 3 (by decide) (by decide) (by decide) (by decide +kernel))
    apply both _ reverse465
    apply both _ (hclear1542 31 93 3 (by decide) (by decide) (by decide) (by decide +kernel))
    apply both _ reverse480
    apply both _ (hclear1542 37 96 2 (by decide) (by decide) (by decide) (by decide +kernel))
    apply both _ reverse490
    apply both _ (hclear1542 42 98 2 (by decide) (by decide) (by decide) (by decide +kernel))
    exact reverseLast
  apply both (both hostedX (fieldRename_free clearSafe))
  rw [placedShape]
  apply fieldMapped
  exact fun q hq hw => hrows q hq (PackCutOddExit.cutRows_sub hw)
end ECDSAAdd.Entrant.StairPacket.WindowExitReady

end

-- ==== begin: multiplication exit geometry ====
section

namespace ECDSAAdd.Entrant.StairPacket.WindowStartStates
open Arithmetic MappedCompressed Secp256k1 WideReference Stair44Kernel Rolling1588Lifetime StairConcreteAssembly
open WindowKernelPrograms StockArchiveBanks
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
attribute [local irreducible] run measurementCount FrontierEntry1591Native.forward
theorem multiplicationNC (k : Nat) {s t : State} (F : ExitFrame k s) (hag : OddStockLockstep.AgreeOutsideR t s)
    (m : List Bool) :
    Paired false F.x (pullState phaseHost (run (opening false 84) m t))
      (pullState phaseHost (run (original false 84) m t)) (StockRowVector.rows F.x p) := by
  have hin_t : SkywalkArithmeticInput base F.x (regValue (wireBlock base 2056 256) t.basis) t.basis :=
    FrontierEntry1591Kernel.paired_input F.x F.Y.val s t F.input hag.2
  rw [opening, original, run_rename _ phaseHost.injective, run_rename _ phaseHost.injective,
    OddStockLockstep.mulPullPhaseHost_odd k F hag]
  exact open_raw false 84 F.x _ F.x_pos F.x_lt (by decide) F.sharedNodup t hin_t m
end ECDSAAdd.Entrant.StairPacket.WindowStartStates

namespace ECDSAAdd.Entrant.StairPacket.WindowExitPieces
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly StairField13V3 StairField13V3Clean
open StairField2V3Replay StairHostsSchedule ExteriorPorts
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
attribute [local irreducible] run wires
def beforeParityOddNC := StairSchedule.hostedX ++
  StairSchedule.fieldRename (WindowParityCaller.exitLowPrefixOddNC OddFullPass.P1LifeLoan.hostPlan1542)
def leadingOddNC (setup : Program) := setup ++ beforeParityOddNC ++ setup ++ beforeGroupOdd
def fieldOddNC (setup group : Program) := leadingOddNC setup ++ renameProgram fieldEquiv group ++ afterGroupOdd
theorem correctedNC : WindowParityCaller.exitFieldHostedNC cp =
    fieldOddNC WindowFieldParity.setup (WindowFieldCosts.group84 false) := by
  simp only [fieldOddNC,leadingOddNC,beforeParityOddNC,beforeGroupOdd,afterGroupOdd,WindowParityCaller.exitFieldHostedNC,
    WindowCallerCosts.exitLowSuffix,WindowCallerCosts.exitHeadSuffix,←placedShape,fieldRename_append,rename_append,List.append_assoc]
end ECDSAAdd.Entrant.StairPacket.WindowExitPieces

namespace ECDSAAdd.Entrant.StairPacket.WindowExitStages
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly Rolling1588Lifetime
open StockArchiveBanks WindowStartStates WindowMiddlePieces ExteriorPorts WindowExitPieces
open WindowFieldMask WindowFieldJourney
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
attribute [local irreducible] run measurementCount
theorem begin_pairNC (k : Nat) {s t : State} (F : ExitFrame k s) (hag : OddStockLockstep.AgreeOutsideR t s)
    (m : List Bool) :
    ∃n, Paired false F.x (run beginW m t) (run beginR n t) (StockRowVector.rows F.x p) := by
  let A := opening false 84
  let B := original false 84
  let u := m.drop (measurementCount A)
  refine ⟨joinTapes B m u,?_⟩
  rw [beginW,beginR,joined,run_append,run_take]
  apply pairUnpull phaseHost phaseFix
  rw [endF,run_rename _ phaseHost.injective,run_rename _ phaseHost.injective]
  exact (WindowStartStates.multiplicationNC k F hag m).through _ forwardEnd_free _

theorem begin_recordNC (k : Nat) {s t : State} (F : ExitFrame k s) (hag : OddStockLockstep.AgreeOutsideR t s)
    (m : List Bool) :
    run beginR m t = run StairField2V3Replay.exitReferenceOpening m t := by
  rw [refBegin]
  exact OddStockLockstep.leadM_odd k F hag m

def newPNC := (beginW ++ WindowParityCaller.exitFieldHostedNC checkpointPrimitives) ++ unpack

theorem newShapeNC : WindowMiddleContract.mulHeadNC = newPNC := by
  simp only [WindowMiddleContract.mulHeadNC,WindowKernelPrograms.mulBeforeNC,newPNC,beginW,opening,endF,unpack,
    Six505.rename_append,List.append_assoc]
end ECDSAAdd.Entrant.StairPacket.WindowExitStages

namespace ECDSAAdd.Entrant.StairPacket.WindowExitReplay
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly Rolling1588Lifetime
open StockArchiveBanks WindowStartStates WindowMiddlePieces ExteriorPorts WindowExitPieces
open WindowFieldMask WindowFieldJourney WindowExitStages
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
attribute [local irreducible] run measurementCount wires

theorem beginRelNC (k : Nat) {s t : State} (F : ExitFrame k s) (hag : OddStockLockstep.AgreeOutsideR t s) :
    Relates beginW beginR (fun a r=>a=t ∧ r=t) (RStart F.x (StockRowVector.rows F.x p) t) := by
  rintro a r ⟨rfl,eq⟩ m
  subst r
  obtain ⟨n,rel⟩ := begin_pairNC k F hag m
  exact ⟨n,rel,n,begin_recordNC k F hag n⟩

def leadingOddOKNC : Prop := ∀ (x : Nat) (rows : StockArchiveBanks.Bank → Nat) (a r : State) (m : List Bool),
  Paired false x a r rows → ∃ n, Paired false x (run (leadingOddNC WindowFieldParity.setup) m a)
    (run (leadingOddNC StairSchedule.paritySetup) n r) rows

theorem leadingOddRelNC (ok : leadingOddOKNC) (k : Nat) {s t : State} (F : ExitFrame k s)
    (hag : OddStockLockstep.AgreeOutsideR t s)
    (hval : regValue OddStockLockstep.fieldR t.basis = P1Life.oddWord (F.Y / 2))
    (rows : StockArchiveBanks.Bank → Nat) :
    Relates (leadingOddNC WindowFieldParity.setup) (leadingOddNC StairSchedule.paritySetup)
      (RStart F.x rows t) (RCutOdd F.x rows) := by
  rintro a r ⟨pair, u, rfl⟩ m
  obtain ⟨n, h⟩ := ok _ _ _ _ m pair
  have hsh : StairField2V3Replay.exitReferenceOpening ++ leadingOddNC StairSchedule.paritySetup =
      OddStockLockstep.stockOddMulPrefix21NC := by
    simp only [OddStockLockstep.stockOddMulPrefix21NC, OddStockLockstep.stockOddMulLeadingNC,
      OddStockLockstep.stockOddMulBeforeParityNC, OddStockLockstep.stockOddMulBeforeGroup,
      leadingOddNC, beforeParityOddNC, beforeGroupOdd, List.append_assoc]
  have hcut := (OddStockLockstep.stockOddMulNC_cut21 k F hag hval
    (WindowFieldJourney.joinTapes StairField2V3Replay.exitReferenceOpening u n)).2
  rw [← hsh, WindowFieldJourney.joined] at hcut
  exact ⟨n, h, hcut⟩

theorem newPathOddNC : WindowMiddleContract.mulHeadNC =
    (((beginW ++ leadingOddNC WindowFieldParity.setup) ++ gW) ++ (afterGroupOdd ++ unpack)) := by
  rw [newShapeNC, newPNC, correctedNC]
  exact template _ _ _ _ _

theorem stockOddPathNC : OddStockLockstep.stockOddMulHeadNC =
    (((beginR ++ leadingOddNC StairSchedule.paritySetup) ++ gROdd) ++ (afterGroupOdd ++ unpack)) := by
  simp only [OddStockLockstep.stockOddMulHeadNC, OddStockLockstep.stockOddMulLeadingNC,
    OddStockLockstep.stockOddMulBeforeParityNC, OddStockLockstep.stockOddMulBeforeGroup,
    OddStockLockstep.stockOddMulAfterGroup, refBegin, leadingOddNC, beforeParityOddNC,
    beforeGroupOdd, gROdd, afterGroupOdd, unpack, JointOdd1588.hostedFirstPacketOdd,
    StairConcreteAssembly.hostPlan, List.append_assoc]

theorem exitOddNC (leadingLaw : leadingOddOKNC) (endClear : Clear (afterGroupOdd ++ unpack)) :
    WindowKernelReplay.OddExitContractNC := by
  intro k s t F hag hval m
  have keep := pass (rows := fieldRows (StockRowVector.rows F.x p)) (cs := C1)
    (P := afterGroupOdd ++ unpack) (fun q h => endClear q ((whole_iff q).mp h))
  have total := compose (compose (compose (beginRelNC k F hag) (leadingOddRelNC leadingLaw k F hag hval _))
    (windowOddRel _ _)) keep
  obtain ⟨n, out⟩ := total t t ⟨rfl, rfl⟩ m
  rw [← newPathOddNC, ← stockOddPathNC] at out
  have paired := fitsPull phaseHost phaseHost.injective phaseFix out
  obtain ⟨nOld, hAg, _⟩ := OddStockLockstep.stockOddMulHeadNC_agree_oldMulHead k F hag hval n
  have nativeOld := WindowEndBytes.mul_native k F nOld
  have nativeOdd : ∀ b, nativeAt true b (StockRowVector.rows F.x p b)
      (pullState phaseHost (run OddStockLockstep.stockOddMulHeadNC n t)) := by
    intro b i
    have hnotR : phaseHost (siteAt b i) ∉ OddStockLockstep.fieldR :=
      OddStockLockstep.fieldR_disjoint_pool _
        (Stair44DivTerm.host_pool _ (List.mem_toFinset.mp (StockInverseReplay.archives_pool _ (StockArchiveBanks.mem b i))))
    have hb := nativeOld.bytes b i
    rw [pullState_basis_exit] at hb ⊢
    exact (hAg.2 (phaseHost (siteAt b i)) hnotR).trans hb
  exact ⟨n, pairFinished paired nativeOld.ids nativeOdd⟩
end ECDSAAdd.Entrant.StairPacket.WindowExitReplay

namespace ECDSAAdd.Entrant.StairPacket.WindowExitClear
open Arithmetic MappedCompressed Secp256k1 Rolling1588Lifetime StairConcreteAssembly
open StockArchiveBanks WindowExitPieces WindowExitStages ExteriorPorts StairField13V3
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000
attribute [local irreducible] wires run measurementCount
theorem leadingOddNC (pre : Clear beforeParityOddNC) (next : Clear beforeGroupOdd) :
    WindowExitReplay.leadingOddOKNC := by
  intro x rows a r m pair
  exact compose (compose (compose parity (pass pre)) parity) (pass next) a r pair m
end ECDSAAdd.Entrant.StairPacket.WindowExitClear

namespace ECDSAAdd.Entrant.StairPacket.WindowExitOuter
open Arithmetic MappedCompressed StairConcreteAssembly StairHostsSchedule ExteriorPorts WindowExitPieces
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
attribute [local irreducible] wires
theorem preOddNC : Clear beforeParityOddNC := by
  apply both hostedX
  apply fieldRename_free
  apply both _ unprefixSafe
  apply both clearSafe
  apply WindowExitClear.renameClear Prefix1590.borrow Prefix1590.borrow.injective
    (by unfold Fixed; decide +kernel)
  have h44 : Clear (StairHostsSchedule.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false 44 100 2) :=
    ExteriorPorts.groups1542_std false 44 100 2 (by decide) (by decide) (by decide)
      (fun _ h => by simp [OddFullPass.P1LifeLoan.hostPlan1542] at h)
  have hsub : wires (WindowParityCaller.exitHeadPrefixOddNC OddFullPass.P1LifeLoan.hostPlan1542) ⊆
      wires (OddFullPass.P1LifeLoan.exitHeadPrefixOdd OddFullPass.P1LifeLoan.hostPlan1542) := by
    have e : OddFullPass.P1LifeLoan.exitHeadPrefixOdd OddFullPass.P1LifeLoan.hostPlan1542 =
        OddFullPass.HalfConvertOdd.center760OddLoan ++
          WindowParityCaller.exitHeadPrefixOddNC OddFullPass.P1LifeLoan.hostPlan1542 := by
      simp only [OddFullPass.P1LifeLoan.exitHeadPrefixOdd, WindowParityCaller.exitHeadPrefixOddNC, List.append_assoc]
    rw [e, wires_append]
    exact Finset.subset_union_right
  intro q hq hw
  have hu := OddFullPass.P1LifeLoan.exitHeadPrefixOdd_wires_sub OddFullPass.P1LifeLoan.hostPlan1542 (hsub hw)
  simp only [Finset.mem_union] at hu
  rcases hu with ((h1 | h2) | h3) | h4
  · exact WindowExteriorFixed.center q hq h1
  · exact WindowExteriorFixed.copy q hq h2
  · exact WindowExteriorFixed.mulEndpoint q hq h3
  · exact h44 q hq h4
end ECDSAAdd.Entrant.StairPacket.WindowExitOuter

namespace ECDSAAdd.Entrant.StairPacket.WindowExitReady
open Arithmetic MappedCompressed StairConcreteAssembly StairHostsSchedule ExteriorPorts WindowExitPieces WindowExitOuter
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
attribute [local irreducible] wires
theorem exitOddNC : WindowKernelReplay.OddExitContractNC :=
  WindowExitReplay.exitOddNC (WindowExitClear.leadingOddNC preOddNC beforeOdd) endPartOdd
end ECDSAAdd.Entrant.StairPacket.WindowExitReady

end
-- ==== end: multiplication exit geometry ====
end
-- ==== end PrizeTaila22007f05 ====

-- ==== begin Main ====
section

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorEntryCut
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly StairField13V3 StairField13V3Clean
open StairField2V3Replay StairField2V3Couple StairField2V3Entry StairField2V3Seg StairField2V3LastRecX StairField2V3Delta
open StairField2V3EntryPlanR StairOpenWiring StairOuterPlacement StairPhysicalLayout
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
attribute [local irreducible] run measurementCount

theorem pin (x:Nat) (r record:State) (h:RowRelEn x 87 (R0++firstPkt) r record):
    FrameAt x 1 record ∧ AgreeOutside (Δv 87) r record:=by
  obtain ⟨rel,root,tape,⟨F,fx⟩,reach⟩:=h
  have pinned:=g_first root F tape
  rw [fx] at pinned
  exact ⟨reach.symm ▸ pinned.1,rel.1⟩

def stockPrefix:Program:=(((entryPieces cp hostPlan).take 3).map Piece.H).flatten
def Pinned (x:Nat) (ref:State):Prop:=∃record,FrameAt x 1 record ∧ AgreeOutside (Δv 87) ref record
def Loan (ref : State) : Prop := ∀q ∈ StairSchedule.exclusiveRoles ++ hosts 87, ref.basis (fieldPlace q) = false

theorem loanSite (q : Wire) (hq : q∈StairSchedule.exclusiveRoles ++ hosts 87) :
    fieldPlace q ∈ ((StairSchedule.exclusiveRoles.drop 0 ++ hp.group true 0 1 84).map lowMap) := by
  rw [hp_group true 0 1 84 (by decide)]
  exact List.mem_map.mpr ⟨q,hq,rfl⟩

theorem fullCutClean (parts:StairField13V3Fresh.EntryClean):
    CutClean EntryPre (cut eps 3) ((StairSchedule.exclusiveRoles.drop 0 ++ hp.group true 0 1 84).map lowMap):=
  parts.groupsBefore (3,0,1,84) (by simp)
theorem cutLoan {P : Program} {pre : State → Prop}
    (clean : CutClean pre P ((StairSchedule.exclusiveRoles.drop 0 ++ hp.group true 0 1 84).map lowMap))
    (s : State) (h : pre s) (m : List Bool) : Loan (run P m s) := by
  intro q hq
  exact clean s h m _ (loanSite q hq)


theorem at_cut {s:State} (F:EntryFrame s) (m:List Bool):Pinned F.x (run stockPrefix m s) ∧ Loan (run stockPrefix m s):=by
  have eq:=Stair44HostedCut.entry 3 s ⟨F⟩ m
  change run stockPrefix m s=run (cut eps 3) m s at eq
  rw [eq]
  refine ⟨?_,cutLoan (fullCutClean (entryClean_of_planR entryPlans half760)) s ⟨F⟩ m⟩
  obtain ⟨Q,step⟩:=ern3 F.x (entryPlans F.x)
  obtain ⟨n,h⟩:=step s s ⟨⟨F,rfl⟩,rfl⟩ m
  rw [ecut3]
  exact ⟨_,pin _ _ _ h⟩
end ECDSAAdd.Entrant.StairPacket.ExteriorEntryCut

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowReturningBytes
open Arithmetic MappedCompressed Secp256k1 FrontierEntry1591Field StockArchiveBanks ExteriorPorts
open WindowParityDirty WindowFieldParity
set_option maxRecDepth 6000
attribute [local irreducible] run measurementCount wires
def Keeps (P : Program) : Prop := ∀(s : State) (m : List Bool) (b : Bank) (i : Fin 16),
  (run P m s).basis (siteAt b i) = s.basis (siteAt b i)

theorem untouched {P : Program} (clear : Clear P) : Keeps P :=
  fun s m b i=>run_preserves_outside P m s _ (clear _ (StockArchiveBanks.mem b i))

theorem both {P Q : Program} (hp : Keeps P) (hq : Keeps Q) : Keeps (P ++ Q) := by
  intro s m b i
  rw [run_append]
  exact (hq _ _ _ _).trans (hp _ _ _ _)

theorem parity : Keeps StairSchedule.paritySetup := by
  intro s m b i
  have outside : ∀(v : Bank)(j : Fin 16), siteAt v j≠host := by decide +kernel
  have eq : run StairSchedule.paritySetup m s = flip host (stockParity s) s :=
    ParityHost5.setup_run controls host s m host_not_controls
  rw [eq]
  exact at_other _ _ _ _ (outside b i)

theorem nativeBack {d : Bool} {rows : Bank → Nat} {r m P} (hp : Keeps P)
    (old : ∀b,nativeAt d b (rows b) (run P m r)) : ∀b,nativeAt d b (rows b) r :=
  fun b i=>(hp r m b i).symm.trans (old b i)

theorem nativeUnpull {d : Bool} {rows : Bank → Nat} {r} (old : ∀b,nativeAt d b (rows b) (pullState Rolling1588Lifetime.phaseHost r)) :
    ∀b,nativeAt d b (rows b) r := by
  intro b i
  have v := old b i
  change r.basis (Rolling1588Lifetime.phaseHost (siteAt b i))=_ at v
  rwa [host_ports] at v
end ECDSAAdd.Entrant.StairPacket.WindowReturningBytes

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorEntryCut
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly StairField2V3Seg
open WindowFieldMask WindowFieldJourney WindowFieldCosts ExteriorPorts StockArchiveBanks
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
attribute [local irreducible] run measurementCount
theorem history {x rows} (labels:∀b,rows b<63145 ∧ ArchiveStockRows.Chronology (tick b) x p (rows b)):
    (∀j∈bankIds,fieldRows rows j<63145) ∧
    (∀j∈bankIds,ArchiveStockRows.Chronology (5*j-5) x p (fieldRows rows j)):=by
  have times:∀b:Bank,5*groupId b-5=tick b:=by decide +kernel
  constructor <;> intro j hj <;> obtain ⟨b,rfl⟩:=idAt _ hj <;> rw [rowsAt]
  · exact (labels b).1
  · rw [times];exact (labels b).2
end ECDSAAdd.Entrant.StairPacket.ExteriorEntryCut

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowReturningTail
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly StockArchiveBanks
open WindowReturningBytes WindowFieldMask WindowFieldJourney ExteriorPorts
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000
attribute [local irreducible] run measurementCount wires

def program (pre between post setup : Program) := (((pre ++ setup) ++ between) ++ setup) ++ post
theorem keepTail {pre between post : Program} (hp : Clear pre) (hb : Clear between) (ht : Clear post) :
    Keeps (program pre between post StairSchedule.paritySetup) :=
  WindowReturningBytes.both (WindowReturningBytes.both (WindowReturningBytes.both
    (WindowReturningBytes.both (untouched hp) WindowReturningBytes.parity) (untouched hb)) WindowReturningBytes.parity) (untouched ht)

theorem stable {d x rows P} (c : Clear P) :
    Relates P P (fun a r=>Paired d x a r rows) (fun a r=>Paired d x a r rows) := by
  intro a r pair m
  exact ⟨m,pair.through P c m⟩

theorem switchParity {d x rows} : Relates WindowFieldParity.setup StairSchedule.paritySetup
    (fun a r=>Paired d x a r rows) (fun a r=>Paired d x a r rows) := by
  intro a r pair m
  exact ⟨m,WindowFieldParity.setup_through pair m m⟩

theorem carry {pre between post : Program} (hp : Clear pre) (hb : Clear between) (ht : Clear post)
    {d x rows} : Relates (program pre between post WindowFieldParity.setup) (program pre between post StairSchedule.paritySetup)
      (fun a r=>Paired d x a r rows) (fun a r=>Paired d x a r rows) :=
  compose (compose (compose (compose (stable hp) switchParity) (stable hb)) switchParity) (stable ht)

theorem runTail {pre between post oldPrefix : Program} {s : State} (F : EntryFrame s)
    (shape : WindowMiddleContract.oldDivHead=oldPrefix ++ program pre between post StairSchedule.paritySetup)
    (hp : Clear pre) (hb : Clear between) (ht : Clear post) (a : State) (old m : List Bool)
    (ff : Fits (fieldRows (StockRowVector.rows F.x p)) (finalCode true (plan true) (initialCode true)) a (run oldPrefix old s)) :
    ∃n, Paired false F.x (run (program pre between post WindowFieldParity.setup) m a)
      (run (program pre between post StairSchedule.paritySetup) n (run oldPrefix old s)) (StockRowVector.rows F.x p) := by
  let tape := joinTapes oldPrefix old []
  have native := WindowEndBytes.div_native F tape
  have known := nativeUnpull native.bytes
  unfold tape at known
  rw [shape,joined] at known
  have here := nativeBack (keepTail hp hb ht) known
  have source : Paired false F.x a (run oldPrefix old s) (StockRowVector.rows F.x p) := pairFinished ff native.ids here
  exact carry hp hb ht _ _ source m

theorem entryOfPrefix {pre between post newPrefix oldPrefix : Program}
    (newShape : WindowMiddleContract.divHead=newPrefix ++ program pre between post WindowFieldParity.setup)
    (oldShape : WindowMiddleContract.oldDivHead=oldPrefix ++ program pre between post StairSchedule.paritySetup)
    (hp : Clear pre) (hb : Clear between) (ht : Clear post)
    (starts : ∀ {s : State} (F : EntryFrame s) (m : List Bool), ∃old,
      Fits (fieldRows (StockRowVector.rows F.x p)) (finalCode true (plan true) (initialCode true))
        (run newPrefix m s) (run oldPrefix old s)) : WindowMiddleContract.entry := by
  intro s F m
  obtain ⟨old,ff⟩ := starts F m
  obtain ⟨n,pair⟩ := runTail F oldShape hp hb ht _ old (m.drop (measurementCount newPrefix)) ff
  refine ⟨joinTapes oldPrefix old n,?_⟩
  rw [newShape,oldShape,joined,run_append,run_take]
  exact pairPull Rolling1588Lifetime.phaseHost Rolling1588Lifetime.phaseHost.injective phaseFix pair
end ECDSAAdd.Entrant.StairPacket.WindowReturningTail

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorDivPieces
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly StairField13V3 StairField13V3Clean
open StairField2V3Replay StairHostsSchedule ExteriorPorts Rolling1588Lifetime
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
attribute [local irreducible] run measurementCount wires

def beforeGroup := StairSchedule.fieldRename (StairLoan.rebindMany StairSchedule.exclusiveRoles
  (hostPlan.firstPacket true) (Rolling1588.placedFirstPacket true) ++ FourScratchWindow.clearProgram)
def beforeGroupOdd := StairSchedule.fieldRename (StairLoan.rebindMany StairSchedule.exclusiveRoles
  (hostPlan.firstPacket true) (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf true) ++
  FourScratchWindow.clearProgram)
def rawTail := StairSchedule.forwardSegment cp 87 62 425 450 ++ hostedGroup hostPlan true 13 85 5 ++
    StairSchedule.forwardSegment cp 62 47 450 465 ++ hostedGroup hostPlan true 22 90 3 ++
    StairSchedule.forwardSegment cp 47 32 465 480 ++ hostedGroup hostPlan true 30 93 3 ++
    StairSchedule.forwardSegment cp 32 22 480 490 ++ hostedGroup hostPlan true 36 96 2 ++
    StairSchedule.forwardSegment cp 22 12 490 500 ++ hostedGroup hostPlan true 41 98 2 ++ StairSchedule.forwardLast cp
def rawTailOdd := StairSchedule.forwardSegment cp 87 62 425 450 ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 85 5 ++
    StairSchedule.forwardSegment cp 62 47 450 465 ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 23 90 3 ++
    StairSchedule.forwardSegment cp 47 32 465 480 ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 31 93 3 ++
    StairSchedule.forwardSegment cp 32 22 480 490 ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 37 96 2 ++
    StairSchedule.forwardSegment cp 22 12 490 500 ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 42 98 2 ++ StairSchedule.forwardLast cp
def pre := renameProgram fieldEquiv rawTail ++ StairSchedule.fieldRename FourScratchWindow.unprefix
def preOdd := renameProgram fieldEquiv rawTailOdd ++ StairSchedule.fieldRename FourScratchWindow.unprefix
def between := StairSchedule.hostedX ++ StairSchedule.fieldRename (entryLowSuffix hostPlan) ++ StairSchedule.hostedX
def betweenOdd := StairSchedule.hostedX ++ StairSchedule.fieldRename (OddFullPass.P1LifeLoan.entryLowSuffixOdd OddFullPass.P1LifeLoan.hostPlan1542) ++ StairSchedule.hostedX
def post := renameProgram phaseHost Stair44Outer.reverseEnd
def field (S G : Program) := (((beforeGroup ++ renameProgram fieldEquiv G) ++ pre) ++ S) ++ between ++ S
def fieldOdd (S G : Program) := (((beforeGroupOdd ++ renameProgram fieldEquiv G) ++ preOdd) ++ S) ++ betweenOdd ++ S

theorem ordinary : StairHostsSchedule.entryFieldHosted cp hostPlan =
    field StairSchedule.paritySetup (WindowFieldCosts.group true 1 84) := by
  simp only [field,beforeGroup,pre,between,rawTail,StairHostsSchedule.entryFieldHosted,
    entryLowPrefix,entryTailPrefix,WindowFieldCosts.group,←placedShape,fieldRename_append,rename_append,List.append_assoc]

theorem corrected : WindowParityCaller.entryFieldHosted cp =
    fieldOdd WindowFieldParity.setup (WindowFieldCosts.group84 true) := by
  simp only [fieldOdd,beforeGroupOdd,preOdd,betweenOdd,rawTailOdd,WindowParityCaller.entryFieldHosted,
    WindowCallerCosts.entryLowPrefix,WindowCallerCosts.entryTailPrefix,←placedShape,fieldRename_append,rename_append,List.append_assoc]

/-- The odd field rows with the five packet-cut rows. -/
def rawTailOddCut := PackCutOdd.cutRowOdd 87 62 425 450 14 85 4 ++ (PackCutOdd.cutRowOdd 62 47 450 465 23 90 2 ++ (PackCutOdd.cutRowOdd 47 32 465 480 31 93 2 ++ (PackCutOdd.cutRowOdd 32 22 480 490 37 96 1 ++ (PackCutOdd.cutRowOdd 22 12 490 500 42 98 1 ++ StairSchedule.forwardLast cp))))
def preOddCut := renameProgram fieldEquiv rawTailOddCut ++ StairSchedule.fieldRename FourScratchWindow.unprefix
def fieldOddCut (S G : Program) := (((beforeGroupOdd ++ renameProgram fieldEquiv G) ++ preOddCut) ++ S) ++ betweenOdd ++ S

theorem correctedCut : WindowParityCaller.entryFieldHostedCut =
    fieldOddCut WindowFieldParity.setup (WindowFieldCosts.group84 true) := by
  simp only [fieldOddCut,beforeGroupOdd,preOddCut,betweenOdd,rawTailOddCut,WindowParityCaller.entryFieldHostedCut,
    WindowCallerCosts.entryLowPrefixCut,WindowCallerCosts.entryTailPrefixCut,←placedShape,fieldRename_append,
    rename_append,List.append_assoc]

def stockBegin := renameProgram phaseHost (StairSchedule.firstPhase checkpointPrimitives)
theorem cutShape : ExteriorEntryCut.stockPrefix = stockBegin ++ beforeGroup := by
  simp only [ExteriorEntryCut.stockPrefix,stockBegin,beforeGroup,entryPieces,List.take_succ_cons,
    List.take_zero,common,firstSlot,List.map_cons,List.map_nil,List.flatten_cons,
    List.flatten_nil,List.append_nil,fieldRename_append,List.append_assoc]
end ECDSAAdd.Entrant.StairPacket.ExteriorDivPieces

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorDivPieces
open Arithmetic MappedCompressed StairConcreteAssembly StairHostsSchedule ExteriorPorts Rolling1588Lifetime
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
attribute [local irreducible] wires
theorem beforeFree : Clear beforeGroup := fieldRename_free (both (WindowExteriorFixed.first true) clearSafe)
theorem beforeOddFree : Clear beforeGroupOdd := fieldRename_free (both (WindowExteriorFixed.firstOdd true) clearSafe)
theorem preFree : Clear pre := by
  apply both _ (fieldRename_free unprefixSafe)
  apply fieldMapped
  apply both _ forwardLast
  apply both _ (WindowExitOuter.ordinaryGroup true 41 98 2 (by decide) (by decide) (by decide) (by decide +kernel))
  apply both _ forward490
  apply both _ (WindowExitOuter.ordinaryGroup true 36 96 2 (by decide) (by decide) (by decide) (by decide +kernel))
  apply both _ forward480
  apply both _ (WindowExitOuter.ordinaryGroup true 30 93 3 (by decide) (by decide) (by decide) (by decide +kernel))
  apply both _ forward465
  apply both _ (WindowExitOuter.ordinaryGroup true 22 90 3 (by decide) (by decide) (by decide) (by decide +kernel))
  apply both _ forward450
  exact both forward425 (WindowExitOuter.ordinaryGroup true 13 85 5 (by decide) (by decide) (by decide) (by decide +kernel))
theorem betweenFree : Clear between := by
  apply both _ WindowExitOuter.hostedX
  apply both WindowExitOuter.hostedX
  apply fieldRename_free
  apply both _ unprefixSafe
  apply both clearSafe
  exact WindowExitClear.renameClear Prefix1590.borrow Prefix1590.borrow.injective
    (by unfold Fixed; decide +kernel) (WindowExteriorFixed.tail (WindowExitOuter.other true))
theorem clear_hostedGroup1542 (d : Bool) (dep f c : Nat) (lo : 85 ≤ f) (hi : f + c ≤ 102) (hd : dep ≤ 44)
    (tab : (OddFullPass.P1LifeLoan.hostPlan1542.group d dep f c).all ExteriorPorts.free = true) :
    Clear (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 d dep f c) :=
  ExteriorPorts.groups1542 d dep f c lo hi hd (List.all_eq_true.mp tab)

theorem preOddFree : Clear preOdd := by
  apply both _ (fieldRename_free unprefixSafe)
  apply fieldMapped
  apply both _ forwardLast
  apply both _ (clear_hostedGroup1542 true 42 98 2 (by decide) (by decide) (by decide) (by decide +kernel))
  apply both _ forward490
  apply both _ (clear_hostedGroup1542 true 37 96 2 (by decide) (by decide) (by decide) (by decide +kernel))
  apply both _ forward480
  apply both _ (clear_hostedGroup1542 true 31 93 3 (by decide) (by decide) (by decide) (by decide +kernel))
  apply both _ forward465
  apply both _ (clear_hostedGroup1542 true 23 90 3 (by decide) (by decide) (by decide) (by decide +kernel))
  apply both _ forward450
  exact both forward425 (clear_hostedGroup1542 true 14 85 5 (by decide) (by decide) (by decide) (by decide +kernel))

theorem preOddCut_sub : preOddCut.Sublist preOdd := by
  have e : rawTailOdd =
      (StairSchedule.forwardSegment StairField13V3Clean.cp 87 62 425 450 ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 85 (4 + 1)) ++
      ((StairSchedule.forwardSegment StairField13V3Clean.cp 62 47 450 465 ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 23 90 (2 + 1)) ++
      ((StairSchedule.forwardSegment StairField13V3Clean.cp 47 32 465 480 ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 31 93 (2 + 1)) ++
      ((StairSchedule.forwardSegment StairField13V3Clean.cp 32 22 480 490 ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 37 96 (1 + 1)) ++
      ((StairSchedule.forwardSegment StairField13V3Clean.cp 22 12 490 500 ++ OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 42 98 (1 + 1)) ++
        StairSchedule.forwardLast StairField13V3Clean.cp)))) := by
    simp only [rawTailOdd, List.append_assoc]
  unfold preOddCut preOdd
  rw [e]
  exact (PackCutSub.rename_sub _ ((PackCutOdd.row_subOdd 87 62 425 450 14 85 4 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp1_1542).append
      ((PackCutOdd.row_subOdd 62 47 450 465 23 90 2 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp2_1542).append
      ((PackCutOdd.row_subOdd 47 32 465 480 31 93 2 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp3_1542).append
      ((PackCutOdd.row_subOdd 32 22 480 490 37 96 1 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp4_1542).append
      ((PackCutOdd.row_subOdd 22 12 490 500 42 98 1 (by decide) (by decide) (by decide) (by decide) (by decide) PackCutOdd.hdp5_1542).append
      (List.Sublist.refl _))))))).append (List.Sublist.refl _)

theorem preOddCutFree : Clear preOddCut :=
  fun q hq hw => preOddFree q hq (PackCutSub.wires_sub preOddCut_sub q hw)

theorem betweenOddFree : Clear betweenOdd := by
  apply both _ WindowExitOuter.hostedX
  apply both WindowExitOuter.hostedX
  apply fieldRename_free
  apply both _ unprefixSafe
  apply both clearSafe
  apply WindowExitClear.renameClear Prefix1590.borrow Prefix1590.borrow.injective
    (by unfold Fixed; decide +kernel)
  have h44 : Clear (hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 44 100 2) :=
    ExteriorPorts.groups1542_std true 44 100 2 (by decide) (by decide) (by decide) (fun _ h => by simp [OddFullPass.P1LifeLoan.hostPlan1542] at h)
  intro q hq hw
  have hu := OddFullPass.P1LifeLoan.entryTailSuffixOdd_wires_sub OddFullPass.P1LifeLoan.hostPlan1542 hw
  simp only [Finset.mem_union] at hu
  rcases hu with ((h1 | h2) | h3) | h4
  · exact h44 q hq h1
  · exact WindowExteriorFixed.divEndpoint q hq h2
  · exact WindowExteriorFixed.copy q hq h3
  · exact WindowExteriorFixed.canon q hq h4
theorem postFree : Clear post := mapped _ phaseHost.injective phaseFix reverseEnd_free
end ECDSAAdd.Entrant.StairPacket.ExteriorDivPieces

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorDivReady
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly Rolling1588Lifetime
open StockArchiveBanks WindowStartStates ExteriorPorts ExteriorDivPieces WindowFieldMask WindowFieldJourney
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
attribute [local irreducible] run measurementCount wires

def pack := renameProgram phaseHost checkpointPrimitives.firstPack
def beginW := opening true 4 ++ pack
def beginR := original true 4 ++ pack
def prefixW := (beginW ++ beforeGroup) ++ renameProgram fieldEquiv (WindowFieldCosts.group84 true)
def prefixR := (beginR ++ beforeGroup) ++ renameProgram fieldEquiv (WindowFieldCosts.group true 1 84)

theorem refBegin : beginR = Stair44Kernel.divLead := by
  simp only [beginR,original,pack,Stair44Kernel.divLead,Six505.rename_append]

theorem begin_pair {s : State} (F : EntryFrame s) (m : List Bool) :
    ∃n, Paired true F.x (run beginW m s) (run beginR n s) (StockRowVector.rows F.x p) := by
  let A := opening true 4
  let B := original true 4
  let t := m.drop (measurementCount A)
  refine ⟨joinTapes B m t,?_⟩
  rw [beginW,beginR,joined,run_append,run_take]
  apply pairUnpull phaseHost phaseFix
  rw [pack,run_rename _ phaseHost.injective,run_rename _ phaseHost.injective]
  exact (WindowStartStates.division F m).through _ firstPack_free _

theorem cut {s : State} (F : EntryFrame s) (m : List Bool) :
    ∃old rec, Paired true F.x (run (beginW ++ beforeGroup) m s) (run (beginR ++ beforeGroup) old s)
        (StockRowVector.rows F.x p) ∧ run (beginR ++ beforeGroup) old s = run ExteriorEntryCut.stockPrefix rec s := by
  obtain ⟨n,pair⟩ := begin_pair F m
  let t := m.drop (measurementCount beginW)
  refine ⟨joinTapes beginR n t,joinTapes stockBegin n t,?_,?_⟩
  · rw [joined,run_append,run_take]
    exact pair.through _ beforeFree _
  · rw [cutShape,joined,joined,refBegin,WindowStockHead.leadD F]
    rfl

def prefixWOdd := (beginW ++ beforeGroupOdd) ++ renameProgram fieldEquiv (WindowFieldCosts.group84 true)
def prefixROdd := (beginR ++ beforeGroupOdd) ++ renameProgram fieldEquiv (WindowFieldCosts.ogroup true 1 84)

theorem stockOddShapeCut : OddStockLockstep.stockOddDivHeadCut =
    prefixROdd ++ WindowReturningTail.program preOddCut betweenOdd post StairSchedule.paritySetup := by
  simp only [OddStockLockstep.stockOddDivHeadCut, OddStockLockstep.stockOddDivBeforeGroup,
    OddStockLockstep.stockOddDivPreCut, OddStockLockstep.stockOddDivRawTailCut,
    OddStockLockstep.stockOddDivBetween, OddStockLockstep.stockOddDivPost,
    prefixROdd, refBegin, beforeGroupOdd, preOddCut, rawTailOddCut, betweenOdd, post,
    JointOdd1588.hostedFirstPacketOdd, StairConcreteAssembly.hostPlan, WindowReturningTail.program, List.append_assoc]

theorem newShapeOddCut : WindowMiddleContract.divHead =
    prefixWOdd ++ WindowReturningTail.program preOddCut betweenOdd post WindowFieldParity.setup := by
  simp only [WindowMiddleContract.divHead, WindowKernelPrograms.divBefore, correctedCut, fieldOddCut,
    prefixWOdd, beginW, opening, pack, post, WindowReturningTail.program, Six505.rename_append, List.append_assoc]

theorem stockOddShape : OddStockLockstep.stockOddDivHead =
    prefixROdd ++ WindowReturningTail.program preOdd betweenOdd post StairSchedule.paritySetup := by
  simp only [OddStockLockstep.stockOddDivHead, OddStockLockstep.stockOddDivBeforeGroup,
    OddStockLockstep.stockOddDivPre, OddStockLockstep.stockOddDivRawTail,
    OddStockLockstep.stockOddDivBetween, OddStockLockstep.stockOddDivPost,
    prefixROdd, refBegin, beforeGroupOdd, preOdd, rawTailOdd, betweenOdd, post,
    JointOdd1588.hostedFirstPacketOdd, StairConcreteAssembly.hostPlan, WindowReturningTail.program, List.append_assoc]

theorem begin_pair_odd {tOdd tStd : State} (FStd : EntryFrame tStd)
    (hag : OddStockLockstep.AgreeOutsideR tOdd tStd) (m : List Bool) :
    ∃ n, Paired true FStd.x (run beginW m tOdd) (run beginR n tOdd) (StockRowVector.rows FStd.x p) := by
  let A := opening true 4
  let B := original true 4
  let t := m.drop (measurementCount A)
  have hnum : skywalkArithmeticNumerator base = OddStockLockstep.fieldR := rfl
  have hinOdd : SkywalkArithmeticInput base FStd.x (regValue OddStockLockstep.fieldR tOdd.basis) tOdd.basis :=
    FrontierEntry1591Kernel.paired_input FStd.x (BalancedField.centerWord (FStd.Y / 2)) tStd tOdd
      (StairField13V3Clean.entryInput FStd) (fun q hq => hag.2 q (hnum ▸ hq))
  have hpullOdd : pullState phaseHost tOdd = tOdd := by
    have hpullStd := StairField13V3Clean.pull_phaseHost_entry FStd
    apply State.extensionality
    · rfl
    · funext q
      by_cases hr : q ∈ OddStockLockstep.fieldR
      · change tOdd.basis (phaseHost q) = tOdd.basis q
        rw [OddStockLockstep.phaseHost_fix_fieldR q hr]
      · have hnr : phaseHost q ∉ OddStockLockstep.fieldR := by
          intro hmem
          have hf := OddStockLockstep.phaseHost_fix_fieldR (phaseHost q) hmem
          exact hr (phaseHost.injective hf ▸ hmem)
        change tOdd.basis (phaseHost q) = tOdd.basis q
        rw [hag.2 _ hnr, hag.2 _ hr]
        exact congrFun (congrArg State.basis hpullStd) q
  have hopen : Paired true FStd.x (pullState phaseHost (run A m tOdd))
      (pullState phaseHost (run B m tOdd)) (StockRowVector.rows FStd.x p) := by
    dsimp only [A, B]
    rw [opening, original, run_rename _ phaseHost.injective, run_rename _ phaseHost.injective, hpullOdd]
    exact WindowStartStates.open_raw true 4 FStd.x _ FStd.x_pos FStd.x_lt (by decide) FStd.sharedNodup tOdd hinOdd _
  refine ⟨joinTapes B m t, ?_⟩
  rw [beginW, beginR, joined, run_append, run_take]
  apply pairUnpull phaseHost phaseFix
  rw [pack, run_rename _ phaseHost.injective, run_rename _ phaseHost.injective]
  exact hopen.through _ firstPack_free _

theorem pull_fieldEquiv_eq_pullIn (st : State) :
    pullState ExteriorPorts.fieldEquiv st = StairField2V3Seg.pullIn st := rfl

theorem starts_odd {tOdd tStd : State} (FStd : EntryFrame tStd)
    (hag : OddStockLockstep.AgreeOutsideR tOdd tStd)
    (hval : regValue OddStockLockstep.fieldR tOdd.basis = P1Life.oddWord (FStd.Y / 2))
    (m : List Bool) :
    ∃ old, Fits (fieldRows (StockRowVector.rows FStd.x p)) (finalCode true (plan true) (initialCode true))
      (run prefixWOdd m tOdd) (run prefixROdd old tOdd) := by
  obtain ⟨n0, pair0⟩ := begin_pair_odd FStd hag m
  let tBef := m.drop (measurementCount beginW)
  let n1 := joinTapes beginR n0 tBef
  have pair1 : Paired true FStd.x (run (beginW ++ beforeGroupOdd) m tOdd)
      (run (beginR ++ beforeGroupOdd) n1 tOdd) (StockRowVector.rows FStd.x p) := by
    rw [run_append, run_take, joined]
    exact pair0.through _ beforeOddFree _
  have heq3 : run (beginR ++ beforeGroupOdd) n1 tOdd = run OddStockLockstep.stockOddDivPrefix3 n1 tOdd := by
    have hcp : StairField13V3Clean.cp = checkpointPrimitives := rfl
    have h409 : (405 : Nat) + 4 = 409 := rfl
    have hmc : measurementCount beginR = measurementCount (renameProgram Rolling1588Lifetime.phaseHost (StairSchedule.firstPhase StairField13V3Clean.cp)) := by
      rw [beginR, original, h409, pack, hcp, WindowStockHead.shapeD, measurementCount_append,
          (renameProgram_counts _ _).2, (renameProgram_counts _ _).2, (renameProgram_counts _ _).2,
          measurementCount_append, Stair44Kernel.open_count]
    have hbg : beforeGroupOdd = OddStockLockstep.stockOddDivBeforeGroup := by
      simp only [beforeGroupOdd, OddStockLockstep.stockOddDivBeforeGroup,
        JointOdd1588.hostedFirstPacketOdd, StairConcreteAssembly.hostPlan]
    have hlead := OddStockLockstep.divLead_eq_firstPhase_odd FStd hag (n1.take (measurementCount beginR))
    rw [← refBegin] at hlead
    rw [OddStockLockstep.stockOddDivPrefix3, run_append beginR,
        run_append (renameProgram Rolling1588Lifetime.phaseHost (StairSchedule.firstPhase StairField13V3Clean.cp)),
        ← hmc, hbg, hlead]
  obtain ⟨_, origin, ctx, en, tr, ocut, htag⟩ := OddStockLockstep.stockOddDiv_cut3 FStd hag hval n1
  rw [← heq3] at ocut htag
  let tGrp := m.drop (measurementCount (beginW ++ beforeGroupOdd))
  let tape := oreferenceTape1542 true tGrp
  refine ⟨joinTapes (beginR ++ beforeGroupOdd) n1 tape, ?_⟩
  rw [prefixWOdd, prefixROdd, run_append, run_take, joined]
  obtain ⟨bound, trace⟩ := ExteriorEntryCut.history pair1.labels
  apply hosted
  obtain ⟨a1, ha1⟩ : ∃ st, run (beginW ++ beforeGroupOdd) m tOdd = st := ⟨_, rfl⟩
  obtain ⟨r1, hr1⟩ : ∃ st, run (beginR ++ beforeGroupOdd) n1 tOdd = st := ⟨_, rfl⟩
  rw [ha1, hr1] at pair1 ⊢
  rw [hr1] at ocut htag
  have hpull := fitsPull fieldEquiv fieldEquiv.injective fieldFix (fits pair1)
  rw [pull_fieldEquiv_eq_pullIn] at hpull ⊢
  exact WindowFieldView.ocaller true FStd.x (fieldRows (StockRowVector.rows FStd.x p)) bound trace
    origin ctx en tr (StairField2V3Seg.pullIn a1) r1 tGrp hpull ocut htag

end ECDSAAdd.Entrant.StairPacket.ExteriorDivReady

end

-- ==== begin: division ====

section

namespace ECDSAAdd.Entrant.StairPacket.WindowKernelPrograms
open Arithmetic MappedCompressed Baselines Stair44Placement Stair44PointMap Stair44WalkMap Stair44Kernel
open Stair44Outer Rolling1588Lifetime Secp256k1 StairConcreteAssembly StairSemanticFinal
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- The division kernel without `canon760OddLoan`. -/
def divBeforeNC : Program :=
  renameProgram phaseHost (openWalk true 4 ++ checkpointPrimitives.firstPack) ++
    WindowParityCaller.entryFieldHostedCutNC
def divisionNC : Program := divBeforeNC ++ renameProgram phaseHost divAfter

theorem div_splitNC :
    FrontierEntry1591Callers.entry divisionNC layout = Stair44Splits.tick ++ WindowParityCaller.divideNC := by
  change kernelPlace (divBeforeNC ++ renameProgram phaseHost divAfter) = _
  simp only [divBeforeNC, divAfter, openWalk, WindowParityCaller.divideNC, kernelPlace, Six505.rename_append,
    List.append_assoc]
  change phasePlace Stair44Kernel.firstR ++ _ = Stair44Splits.tick ++ _
  rw [Stair44Splits.tick_eq]
  rfl

end ECDSAAdd.Entrant.StairPacket.WindowKernelPrograms

namespace ECDSAAdd.Entrant.StairPacket.WindowMiddleContract
open Arithmetic MappedCompressed Rolling1588Lifetime Secp256k1 StairConcreteAssembly
open WindowKernelPrograms StockArchiveBanks

def divHeadNC := divBeforeNC ++ renameProgram phaseHost Stair44Outer.reverseEnd

theorem div_head_splitNC : WindowKernelPrograms.divisionNC = divHeadNC ++ renameProgram phaseHost
    (WindowWalkCosts.backward false 85 ++ renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base)) := by
  simp only [WindowKernelPrograms.divisionNC, divAfter, divHeadNC, Six505.rename_append, List.append_assoc]

end ECDSAAdd.Entrant.StairPacket.WindowMiddleContract

end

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

theorem pullOut_agreeOutsideR_NC {a b : State} (h : AgreeOutsideR a b) :
    AgreeOutsideR (pullOut a) (pullOut b) := by
  refine ⟨h.1, fun q hq => ?_⟩
  change a.basis (fieldPlaceInv q) = b.basis (fieldPlaceInv q)
  apply h.2
  intro hmem
  have eq := fieldPlace_fix_ryWires _ ((mem_ryWires_iff _).mpr (Or.inl hmem))
  rw [fieldPlace_inv] at eq
  exact hq (eq ▸ hmem)

theorem pullOut_regValue_R_NC (s : State) : regValue fieldR (pullOut s).basis = regValue fieldR s.basis :=
  regValue_congr _ _ _ (fun q hq => by
    change s.basis (fieldPlaceInv q) = s.basis q
    rw [fieldPlaceInv_fix_ryWires q ((mem_ryWires_iff q).mpr (Or.inl hq))])

/-- Pieces 18–19 of the NC division (`endPacket760DivOddLoan ++ copyN`, no `canon760OddLoan`) against
pieces 18–20 of the stock division (`divEndpoint ++ copyN ++ canon`): the two runs agree outside `fieldR`;
the odd run holds `oddWord Y` there and the stock run `(2 * Y).val`. -/
theorem divEndTailNC (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (en : origin (base 2400) = true) (X Y : Fp)
    (hend : (Replay5.endPayload true origin (X, Y)).1 = Y)
    (a b s_rec : State) (m : List Bool)
    (hrel : OddRel P1Life.oddWord P1Life.oddWord a b)
    (hframe : Rolling1588Frame.EncodedFieldFrame false origin X Y s_rec)
    (hpb_rec : ∀ q, Off q → (pullIn b).basis q = s_rec.basis q) :
    AgreeOutsideR
        (run (liftF (renameProgram (OB5.sig 511) OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan ++
          HalfFieldOB5.copyN)) m a)
        (run (liftF (renameProgram (OB5.sig 511) StairConcrete.bestLoans.divEndpoint ++
          HalfFieldOB5.copyN ++ StairConcrete.bestLoans.canon)) m b) ∧
      regValue fieldR (run (liftF (renameProgram (OB5.sig 511) OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan ++
          HalfFieldOB5.copyN)) m a).basis = P1Life.oddWord Y ∧
      regValue fieldR (run (liftF (renameProgram (OB5.sig 511) StairConcrete.bestLoans.divEndpoint ++
          HalfFieldOB5.copyN ++ StairConcrete.bestLoans.canon)) m b).basis = (2 * Y).val := by
  let P1o := renameProgram (OB5.sig 511) OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan
  let P1s := renameProgram (OB5.sig 511) StairConcrete.bestLoans.divEndpoint
  let P_odd := P1o ++ HalfFieldOB5.copyN
  let P_std := (P1s ++ HalfFieldOB5.copyN) ++ StairConcrete.bestLoans.canon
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
    have hok : DecoderBiasReuse.fixedLayout.wires.all (fun w =>
        !(decide (OB5.sig 511 (Equiv.swap (base 760) (base 717)
          (Equiv.swap (base 719) (base 510) w)) ∈ EP))) = true := by decide +kernel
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
        simp [hm'] at h1
      · have hc := (InverseEndpointWires.pad_facts 507 (base 512)).2.2.2.1 hz
        rw [Finset.mem_singleton] at hc; rw [hc] at hm'; exact absurd hm' (by decide +kernel)
  have hcopy_off : ∀ q ∈ wires HalfFieldOB5.copyN, Off q := by
    have hok : StairWireCheck.allSites (fun q => !(decide (q ∈ EP))) HalfFieldOB5.copyN = true := by
      decide +kernel
    intro q hq
    exact off_of_not_EP q (by simpa using StairWireCheck.allSites_sound _ _ hok q hq)
  have hcanon_off : ∀ q ∈ wires StairConcrete.bestLoans.canon, Off q := by
    have hok1 : EP.all (fun e => !(decide (StairBoundaryLoan.converterPerm_k4a.symm e ∈ HalfField.tgt.wires))) = true := by
      decide +kernel
    have hok2 : StairBoundaryLoan.converterHosts.all (fun q => !(decide (q ∈ EP))) = true := by
      decide +kernel
    have hlt_eq : StairBoundaryLoan.converterLayout760.wires =
        HalfField.tgt.wires.map StairBoundaryLoan.converterRename := by
      simp only [BalancedConvert.Layout.wires, StairBoundaryLoan.converterLayout760,
        BalancedConvert.Layout.word, List.map_append, List.map_cons, List.map_nil]
    intro q hq
    apply off_of_not_EP
    intro hmem
    rcases Finset.mem_union.mp (StairBoundaryLoan.canon760Loan_envelope hq) with h1 | h2
    · rw [StairBoundaryLoan.canon760_eq] at h1
      have hm := List.mem_toFinset.mp ((HalfConvert.support _ StairBoundaryLoan.converterLayout760_facts.widths).2 h1)
      rw [hlt_eq] at hm
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hm
      have hbad := List.all_eq_true.mp hok1 _ hmem
      rw [StairBoundaryLoan.converterRename_apply_k4a, Equiv.symm_apply_apply] at hbad
      simp [hw] at hbad
    · have hbad := List.all_eq_true.mp hok2 q (List.mem_toFinset.mp h2)
      simp [hmem] at hbad
  have hstd_off : ∀ q ∈ wires P_std, Off q := by
    intro q hq
    simp only [P_std, wires_append, Finset.mem_union] at hq
    rcases hq with (h | h) | h
    · exact hdiv_off q h
    · exact hcopy_off q h
    · exact hcanon_off q h
  have hodd_sub_std : wires P_odd ⊆ wires P_std := by
    have h1 : wires P1o ⊆ wires P1s := by
      simp only [P1o, P1s, renameProgram_support, StairConcrete.bestLoans_divEndpoint]
      exact Finset.image_subset_image OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan_wires_sub
    intro q hq
    simp only [P_odd, P_std, wires_append, Finset.mem_union] at hq ⊢
    rcases hq with ha | hb
    · exact Or.inl (Or.inl (h1 ha))
    · exact Or.inl (Or.inr hb)
  have hry_sub_std : ∀ q ∈ ryWires, q ∈ wires P_std := by
    have hcopy_mem : ∀ (a b : List Wire), a.length = b.length →
        ∀ q ∈ a ++ b, q ∈ wires (copyRegister none a b) := by
      intro a
      induction a with
      | nil => intro b hb q hq; cases b <;> simp_all
      | cons x xs ih =>
        intro b hb q hq
        cases b with
        | nil => simp at hb
        | cons y ys =>
          simp only [copyRegister, copyGate, wires_append, wires, Instr.wires, Finset.mem_union,
            Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, or_false]
          simp only [List.mem_append, List.mem_cons] at hq
          rcases hq with (rfl | hx) | (rfl | hy)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (ih ys (by simpa using hb) q (List.mem_append_left _ hx))
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr (ih ys (by simpa using hb) q (List.mem_append_right _ hy))
    have hlen : fieldR.length = fieldY.length := by simp [fieldR, fieldY, wireBlock_length]
    intro q hq
    simp only [P_std, wires_append, Finset.mem_union]
    exact Or.inl (Or.inr (hcopy_mem fieldR fieldY hlen q hq))
  -- First prove exact equality on `s_odd := spliceRY (pullIn a) s_rec` vs `s_rec`!
  let a0 := spliceRY (pullIn a) s_rec
  let b0 := s_rec
  have hrel0 : OddRel P1Life.oddWord P1Life.oddWord a0 b0 := by
    have hb_vals_rec := encodedFieldFrame_values false origin X Y s_rec hframe
    have hb_vals : regValue fieldR b.basis = centerWord X ∧ regValue fieldY b.basis = centerWord Y := by
      constructor
      · rw [← pullIn_regValue_R]
        exact (regValue_congr _ _ _ (fun q hq => hpb_rec q (ryWires_off q ((mem_ryWires_iff q).mpr (Or.inl hq))))).trans hb_vals_rec.1
      · rw [← pullIn_regValue_Y]
        exact (regValue_congr _ _ _ (fun q hq => hpb_rec q (ryWires_off q ((mem_ryWires_iff q).mpr (Or.inr hq))))).trans hb_vals_rec.2
    have ha_vals : regValue fieldR a0.basis = P1Life.oddWord X ∧ regValue fieldY a0.basis = P1Life.oddWord Y := by
      constructor
      · rw [show regValue fieldR a0.basis = regValue fieldR (pullIn a).basis from
              regValue_congr _ _ _ (fun q hq => by simp only [a0, spliceRY, (mem_ryWires_iff q).mpr (Or.inl hq), if_true]),
            pullIn_regValue_R]
        exact hrel.2.1 X hb_vals.1
      · rw [show regValue fieldY a0.basis = regValue fieldY (pullIn a).basis from
              regValue_congr _ _ _ (fun q hq => by simp only [a0, spliceRY, (mem_ryWires_iff q).mpr (Or.inr hq), if_true]),
            pullIn_regValue_Y]
        exact hrel.2.2 Y hb_vals.2
    exact oddRel_of_agreeRY_values X Y ⟨rfl, fun q hq => by simp only [a0, b0, spliceRY, hq, if_false]⟩
      hb_vals_rec.1 hb_vals_rec.2 ha_vals.1 ha_vals.2
  have hb0_vals := encodedFieldFrame_values false origin X Y b0 hframe
  have ha0_vals : regValue fieldR a0.basis = P1Life.oddWord X ∧ regValue fieldY a0.basis = P1Life.oddWord Y :=
    ⟨hrel0.2.1 X hb0_vals.1, hrel0.2.2 Y hb0_vals.2⟩
  -- Split tape: odd `endPacket, copyN`; stock `endPacket, copyN, canon`
  let m1o := m.take (measurementCount P1o)
  let m2o := m.drop (measurementCount P1o)
  let m12s := m.take (measurementCount (P1s ++ HalfFieldOB5.copyN))
  let m1s := m12s.take (measurementCount P1s)
  let m2s := m12s.drop (measurementCount P1s)
  let m3s := m.drop (measurementCount (P1s ++ HalfFieldOB5.copyN))
  -- Step 1: endPacketDiv
  let a1 := run P1o m1o a0
  let b1 := run P1s m1s b0
  have hsig_a0 : AgreeRY (pullState (OB5.sig 511) a0) (pullState (OB5.sig 511) b0) :=
    pullState_sig511_agreeRY hrel0.1
  have h510_notRY : base 510 ∉ ryWires := by decide +kernel
  have h2409_notRY : base 2409 ∉ ryWires := by decide +kernel
  have h760_notRY : base 760 ∉ ryWires := by decide +kernel
  have h717_notRY : base 717 ∉ ryWires := by decide +kernel
  have hzero_b0 := Rolling1588.encoded_zero_region base (base 2409) false ctx.hn (ctx.hp _ (by simp))
    origin ctx.env ctx.legal X Y _ hframe
  have hzero_a0 : ∀ q, Placement5.zeroRegion q → (pullState (OB5.sig 511) a0).basis (base q) = false :=
    fun q hq => (hsig_a0.2 (base q) (base_not_ryWires_of_zeroRegion q hq)).trans (hzero_b0 q hq)
  have hXeq : X = (if (pullState (OB5.sig 511) a0).basis (base 510) then 1 else 3) * Y := by
    obtain ⟨raw, _, hpair, henc⟩ := hframe
    have hout510 : raw.basis (base 510) = origin (base 510) :=
      hpair.2.2 (base 510) (by decide +kernel) (by decide +kernel)
    have h510_b : (pullState (OB5.sig 511) b0).basis (base 510) = origin (base 510) := by
      rw [henc]
      have h510_ne : base 510 ∉ wires (Rolling1588.allEncode base false 102) := fun hw =>
        allEncode_510_free false hw
      rw [run_preserves_outside _ [] raw _ h510_ne, hout510]
    have h510_a : (pullState (OB5.sig 511) a0).basis (base 510) = origin (base 510) :=
      (hsig_a0.2 (base 510) h510_notRY).trans h510_b
    rw [h510_a]
    have hd : (X + (if origin (base 510) then Y else -Y)) / 2 = Y := by
      simpa only [Replay5.endPayload, mixedTranscriptBit, en, if_true] using hend
    have h2 : (2 : Fp) ≠ 0 := by decide
    have hmul : X + (if origin (base 510) then Y else -Y) = 2 * Y := by
      have h1 : ((X + (if origin (base 510) then Y else -Y)) / 2) * 2 = Y * 2 := congrArg (· * 2) hd
      rw [div_mul_cancel₀ _ h2] at h1
      exact h1.trans (mul_comm Y 2)
    cases h : origin (base 510) <;> simp only [h, Bool.false_eq_true, if_true, if_false] at hmul ⊢ <;> linear_combination hmul
  have hflag_b0 : (pullState (OB5.sig 511) b0).basis (base 2409) = false := by
    obtain ⟨raw, _, hpair, henc⟩ := hframe
    have hne : base 2409 ∉ wires (Rolling1588.allEncode base false 102) := fun hw =>
      absurd (List.mem_toFinset.mp (Rolling1588.allEncode_history_support base false 102 (by decide) hw))
        (by decide +kernel)
    rw [henc, run_preserves_outside _ [] raw _ hne]
    exact (hpair.2.2 (base 2409) (by decide +kernel) (by decide +kernel)).trans ctx.hg0
  have ha1_spec := OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan_frame Y
    (pullState (OB5.sig 511) a0) m1o
    (q6Clean_of_agreeRY hsig_a0 (q6Clean_of_encoded5 origin ctx X Y _ hframe))
    ((hsig_a0.2 (base 2409) h2409_notRY).trans hflag_b0)
    (by rw [fixedLayout_y_eq, pullState_sig511_regValue_Y]; exact ha0_vals.2)
    (by rw [fixedLayout_r_eq, pullState_sig511_regValue_R, ← hXeq]; exact ha0_vals.1)
    (Placement5.shifted_zero_boundary Placement5.pi0 Placement5.pi0_outside _ hzero_a0)
    ((hsig_a0.2 (base 760) h760_notRY).trans (R2SqEp760.encoded5_760 origin ctx X Y _ hframe))
    ((hsig_a0.2 (base 717) h717_notRY).trans (R2SqEp760.encoded5_717 origin ctx X Y _ hframe))
  rw [fixedLayout_r_eq] at ha1_spec
  have hb1_eq : run StairConcrete.bestLoans.divEndpoint m1s (pullState (OB5.sig 511) b0) =
      run (R2SqEp760.endPacket760 true) m1s (pullState (OB5.sig 511) b0) := by
    rw [StairConcrete.bestLoans_divEndpoint]
    exact CompareDecoder.BoundaryLoan.endPacket760DivLoan_run_eq false origin ctx en X Y hend _ m1s m1s hframe
  have hb1_spec := R2SqEp760.endPacket760_frame false true origin ctx en X Y (fun _ => hend)
    (fun h => absurd h (by decide)) (pullState (OB5.sig 511) b0) m1s hframe
  have hb1_frame : Rolling1588Frame.EncodedFieldFrame false origin Y Y b1 := by
    have hconj := run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide)) StairConcrete.bestLoans.divEndpoint m1s b0
    change Rolling1588.EncodedFieldFrame5 base (base 2409) false origin Y Y (pullState (OB5.sig 511) b1)
    rw [show pullState (OB5.sig 511) b1 = run StairConcrete.bestLoans.divEndpoint m1s (pullState (OB5.sig 511) b0) from hconj, hb1_eq]
    have hs2 := hb1_spec.2
    rw [hend] at hs2
    exact hs2
  have ha1_ag : AgreeRY a1 b1 := by
    have hconj_a := run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide))
      OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan m1o a0
    have hconj_b := run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide))
      StairConcrete.bestLoans.divEndpoint m1s b0
    have ha1p : a1.phase = a0.phase :=
      (pullState_phase _ a1).symm.trans ((congrArg State.phase hconj_a).trans
        (ha1_spec.1.trans (pullState_phase _ a0)))
    have hb1p : b1.phase = b0.phase :=
      (pullState_phase _ b1).symm.trans ((congrArg State.phase hconj_b).trans
        (((congrArg State.phase hb1_eq).trans hb1_spec.1).trans (pullState_phase _ b0)))
    have hph : a1.phase = b1.phase := ha1p.trans (hrel0.1.1.trans hb1p.symm)
    have ha1_out : ∀ q, q ∉ ryWires → (pullState (OB5.sig 511) a1).basis q = (pullState (OB5.sig 511) a0).basis q := by
      intro q hq
      rw [hconj_a]
      exact ha1_spec.2.2 q (fun hr => hq ((mem_ryWires_iff q).mpr (Or.inl hr)))
    have hb1_out : ∀ q, q ∉ ryWires → (pullState (OB5.sig 511) b1).basis q = (pullState (OB5.sig 511) b0).basis q := by
      intro q hq
      have h1 := encodedFieldFrame_agreeRY centerWord centerWord false origin Y Y X Y b1 b0 hb1p hb1_frame hframe
      exact (pullState_sig511_agreeRY h1).2 q hq
    have hp : AgreeRY (pullState (OB5.sig 511) a1) (pullState (OB5.sig 511) b1) :=
      ⟨(pullState_phase _ a1).trans (hph.trans (pullState_phase _ b1).symm),
       fun q hq => (ha1_out q hq).trans ((hsig_a0.2 q hq).trans (hb1_out q hq).symm)⟩
    have hu := pullState_sig511_agreeRY hp
    rwa [StairReplay.pullState_involutive (OB5.sig 511) (OB5.sig_invol 511 (by decide)),
         StairReplay.pullState_involutive (OB5.sig 511) (OB5.sig_invol 511 (by decide))] at hu
  have ha1_vals : regValue fieldR a1.basis = P1Life.oddWord Y ∧ regValue fieldY a1.basis = P1Life.oddWord Y := by
    have hconj_a := run_rename (OB5.sig 511) (OB5.sig_injective 511 (by decide))
      OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan m1o a0
    constructor
    · rw [← pullState_sig511_regValue_R, hconj_a]; exact ha1_spec.2.1
    · rw [← pullState_sig511_regValue_Y, hconj_a]
      exact (regValue_congr _ _ _ (fun q hq => ha1_spec.2.2 q (fun hr => fieldR_disjoint_fieldY q hr hq))).trans
        (by rw [pullState_sig511_regValue_Y]; exact ha0_vals.2)
  -- Step 2: HalfFieldOB5.copyN
  let a2 := run HalfFieldOB5.copyN m2o a1
  let b2 := run HalfFieldOB5.copyN m2s b1
  have hc_a := copyN_step ctx.hn a1 m2o
  have hc_b := copyN_step ctx.hn b1 m2s
  have hb2_frame : Rolling1588Frame.EncodedFieldFrame false origin Y 0 b2 :=
    (Rolling1588HalfFieldOB5.copy_clear ctx.hn origin Y b1 m2s hb1_frame).2
  have ha2_R : regValue fieldR a2.basis = P1Life.oddWord Y :=
    (regValue_congr _ _ _ (fun q hq => hc_a.2.1 q (fieldR_disjoint_fieldY q hq))).trans ha1_vals.1
  have ha2_Y0 : regValue fieldY a2.basis = 0 := by
    rw [hc_a.2.2, ha1_vals.1, ha1_vals.2, Nat.xor_self]
  have hb2_vals := encodedFieldFrame_values false origin Y 0 b2 hb2_frame
  have hb2_Y0 : regValue fieldY b2.basis = 0 := by rw [hb2_vals.2, HalfField.centerWord_zero]
  have ha2_agR : AgreeOutsideR a2 b2 := by
    apply agreeOutsideR_of_agreeRY
    · refine ⟨hc_a.1.trans (ha1_ag.1.trans hc_b.1.symm), fun q hq => ?_⟩
      have hny : q ∉ fieldY := fun h => hq ((mem_ryWires_iff q).mpr (Or.inr h))
      rw [hc_a.2.1 q hny, hc_b.2.1 q hny]
      exact ha1_ag.2 q hq
    · exact basis_eq_of_regValue_eq fieldY a2.basis b2.basis (ha2_Y0.trans hb2_Y0.symm)
  -- Step 3 (stock only): canon760Loan
  let b3 := run StairConcrete.bestLoans.canon m3s b2
  have hb3_eq : b3 = run R2SqEp760.canon760 m3s b2 :=
    StairBoundaryLoan.canon760Loan_run_eq origin ctx Y b2 m3s m3s hb2_frame
  have hb3_corr : b3.phase = b2.phase ∧ regValue fieldR b3.basis = (2 * Y).val ∧
      ∀ q, q ∉ fieldR → b3.basis q = b2.basis q := by
    rw [hb3_eq, StairBoundaryLoan.canon760_eq]
    have hc := HalfConvert.canonical_correct StairBoundaryLoan.converterLayout760
      StairBoundaryLoan.converterLayout760_facts.widths
      converterLayout760_wires_nodup Y b2 m3s (by rw [converterLayout760_word_eq_fieldR]; exact hb2_vals.1)
        (bcWork_clean_of_encodedField origin ctx Y b2 hb2_frame)
    rw [converterLayout760_word_eq_fieldR] at hc
    exact ⟨hc.1, hc.2.1, hc.2.2.2⟩
  have hcore : AgreeOutsideR (run P_odd m a0) (run P_std m b0) ∧
      regValue fieldR (run P_odd m a0).basis = P1Life.oddWord Y ∧
      regValue fieldR (run P_std m b0).basis = (2 * Y).val := by
    have h1 : run P_odd m a0 = a2 := run_append P1o HalfFieldOB5.copyN m a0
    have h2 : run P_std m b0 = b3 := by
      change run ((P1s ++ HalfFieldOB5.copyN) ++ StairConcrete.bestLoans.canon) m b0 = b3
      rw [run_append, run_append]
    rw [h1, h2]
    exact ⟨⟨ha2_agR.1.trans hb3_corr.1.symm, fun q hq => (ha2_agR.2 q hq).trans (hb3_corr.2.2 q hq).symm⟩,
      ha2_R, hb3_corr.2.1⟩
  -- Transfer from `(a0, b0)` to `(pullIn a, pullIn b)` via `run_local_increment`
  have hpa_a0 : ∀ q ∈ wires P_odd, (pullIn a).basis q = a0.basis q := by
    intro q hq
    by_cases hry : q ∈ ryWires
    · simp only [a0, spliceRY, hry, if_true]
    · simp only [a0, spliceRY, hry, if_false]
      exact ((pullIn_agreeRY hrel.1).2 q hry).trans (hpb_rec q (hstd_off q (hodd_sub_std hq)))
  have hpb_b0 : ∀ q ∈ wires P_std, (pullIn b).basis q = b0.basis q := fun q hq =>
    hpb_rec q (hstd_off q hq)
  have hinc_odd := Arithmetic.run_local_increment P_odd (pullIn a) a0 m hpa_a0
  have hinc_std := Arithmetic.run_local_increment P_std (pullIn b) b0 m hpb_b0
  have hpeq : (run P_odd m a0).phase = (run P_std m b0).phase := hcore.1.1
  have hinc2 : ((run P_std m (pullIn b)).phase ^^ (pullIn b).phase) = ((run P_odd m a0).phase ^^ a0.phase) := by
    rw [hpeq]; exact hinc_std.1
  have hph : (run P_odd m (pullIn a)).phase = (run P_std m (pullIn b)).phase :=
    phase_eq_of_xor hinc_odd.1 hinc2 hrel.1.1
  have hag : AgreeOutsideR (run P_odd m (pullIn a)) (run P_std m (pullIn b)) := by
    refine ⟨hph, fun q hq => ?_⟩
    by_cases h1 : q ∈ wires P_odd
    · rw [hinc_odd.2 q h1, hinc_std.2 q (hodd_sub_std h1)]
      exact hcore.1.2 q hq
    · rw [run_preserves_outside P_odd m (pullIn a) q h1]
      by_cases h2 : q ∈ wires P_std
      · rw [hinc_std.2 q h2, ← hcore.1.2 q hq, run_preserves_outside P_odd m a0 q h1]
        by_cases hry : q ∈ ryWires
        · simp only [a0, spliceRY, hry, if_true]
        · simp only [a0, spliceRY, hry, if_false]
          exact ((pullIn_agreeRY hrel.1).2 q hry).trans (hpb_rec q (hstd_off q h2))
      · rw [run_preserves_outside P_std m (pullIn b) q h2]
        exact (pullIn_agreeRY hrel.1).2 q (fun hry => h2 (hry_sub_std q hry))
  have hvR_odd : regValue fieldR (run P_odd m (pullIn a)).basis = P1Life.oddWord Y := by
    refine (regValue_congr _ _ _ (fun q hq => ?_)).trans hcore.2.1
    have hry : q ∈ ryWires := (mem_ryWires_iff q).mpr (Or.inl hq)
    by_cases h1 : q ∈ wires P_odd
    · exact hinc_odd.2 q h1
    · rw [run_preserves_outside P_odd m (pullIn a) q h1, run_preserves_outside P_odd m a0 q h1]
      simp only [a0, spliceRY, hry, if_true]
  have hvR_std : regValue fieldR (run P_std m (pullIn b)).basis = (2 * Y).val :=
    (regValue_congr _ _ _ (fun q hq =>
      hinc_std.2 q (hry_sub_std q ((mem_ryWires_iff q).mpr (Or.inl hq))))).trans hcore.2.2
  rw [StairField2V3Seg.liftF_run, StairField2V3Seg.liftF_run]
  exact ⟨pullOut_agreeOutsideR_NC hag, (pullOut_regValue_R_NC _).trans hvR_odd,
    (pullOut_regValue_R_NC _).trans hvR_std⟩

/-- NC division output relation: `a` (odd run) and `b` (stock run) agree outside `fieldR`, `a` holds
    `oddWord Yh` and `b` holds `(2 * Yh).val` on `fieldR`. -/
def DivNCOut (a b : State) : Prop :=
  ∃ Yh : Fp, AgreeOutsideR a b ∧ regValue fieldR a.basis = P1Life.oddWord Yh ∧
    regValue fieldR b.basis = (2 * Yh).val

theorem regValue_run_notFieldR_NC (P : Program) (h : ∀ q ∈ wires P, q ∉ fieldR)
    (m : List Bool) (s : State) :
    regValue fieldR (run P m s).basis = regValue fieldR s.basis :=
  regValue_congr fieldR (run P m s).basis s.basis
    (fun q hq => run_preserves_outside P m s q (fun hw => h q hw hq))

theorem divNCOut_run (P : Program) (hP : ∀ q ∈ wires P, q ∉ fieldR) {a b : State}
    (h : DivNCOut a b) (m : List Bool) : DivNCOut (run P m a) (run P m b) := by
  obtain ⟨Yh, hag, ha, hb⟩ := h
  exact ⟨Yh, agreeOutsideR_disjoint P hP hag m, (regValue_run_notFieldR_NC P hP m a).trans ha,
    (regValue_run_notFieldR_NC P hP m b).trans hb⟩

theorem tail2123_notFieldR : ∀ q ∈ wires (StairSchedule.fieldRename FourScratchWindow.unprefix ++
    StairSchedule.hostedX ++ StairSchedule.paritySetup), q ∉ fieldR := by
  have h := disjoint_ryWires_append (disjoint_ryWires_append (disjoint_ryWires_fieldRename unprefix_notRY)
    hostedX_notRY) paritySetup_notRY
  exact fun q hq hr => h q hq ((mem_ryWires_iff q).mpr (Or.inl hr))

theorem divPost_notFieldR :
    ∀ q ∈ wires (renameProgram Rolling1588Lifetime.phaseHost Stair44Outer.reverseEnd), q ∉ fieldR := by
  have h : StairWireCheck.allSites notFieldR
      (renameProgram Rolling1588Lifetime.phaseHost Stair44Outer.reverseEnd) = true := by decide +kernel
  exact fun q hq => (notFieldR_iff q).mp (StairWireCheck.allSites_sound notFieldR _ h q hq)

def stockOddDivBetweenNC : Program :=
  StairSchedule.hostedX ++ StairSchedule.fieldRename
    (WindowParityCaller.entryLowSuffixOddNC OddFullPass.P1LifeLoan.hostPlan1542) ++
    StairSchedule.hostedX

def stockOddDivHeadCutNC : Program :=
  ((Stair44Kernel.divLead ++ stockOddDivBeforeGroup) ++
    renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup true 1 84)) ++
  ((((stockOddDivPreCut ++ StairSchedule.paritySetup) ++ stockOddDivBetweenNC) ++
    StairSchedule.paritySetup) ++ stockOddDivPost)

/-- The NC division head (no `canon760OddLoan`) against the stock division head: the runs agree
outside `fieldR`; the odd run holds `oddWord Yh` there and the stock run `(2 * Yh).val`. -/
theorem stockOddDivHeadCutNC_agree_oldDivHead {tOdd tStd : State} (F : EntryFrame tStd)
    (hag0 : AgreeOutsideR tOdd tStd) (hR0 : regValue fieldR tOdd.basis = P1Life.oddWord (F.Y / 2))
    (m : List Bool) :
    ∃ n, DivNCOut (run stockOddDivHeadCutNC m tOdd) (run WindowMiddleContract.oldDivHead n tStd) := by
  -- Both `stockOddDivHead` and `oldDivHead` end with `post := renameProgram phaseHost reverseEnd`.
  -- Strip `post` and `divLead` first, then run the 24-piece lockstep!
  have hmc_divLead : measurementCount Stair44Kernel.divLead =
      measurementCount (renameProgram Rolling1588Lifetime.phaseHost (StairSchedule.firstPhase cp)) := by
    rw [WindowStockHead.shapeD, (renameProgram_counts _ _).2, (renameProgram_counts _ _).2,
        measurementCount_append, measurementCount_append, Stair44Kernel.open_count]
  let mPre := m.take (measurementCount ((Stair44Kernel.divLead ++ stockOddDivBeforeGroup) ++
      renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup true 1 84) ++
      ((((stockOddDivPreCut ++ StairSchedule.paritySetup) ++ stockOddDivBetweenNC) ++ StairSchedule.paritySetup))))
  let mPost := m.drop (measurementCount ((Stair44Kernel.divLead ++ stockOddDivBeforeGroup) ++
      renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup true 1 84) ++
      ((((stockOddDivPreCut ++ StairSchedule.paritySetup) ++ stockOddDivBetweenNC) ++ StairSchedule.paritySetup))))
  -- Step-by-step piece relation `DivCut j a b := (∃ u, b = run (cut eps j) u tStd) ∧ OddRel oddWord oddWord a b`
  let DivCut (j : Nat) (a b : State) : Prop :=
    (∃ u, b = run (cut eps j) u tStd) ∧ OddRel P1Life.oddWord P1Life.oddWord a b
  have step_disj (j : Nat) (hj : j < 25) (P : Program) (hP : (eps[j]'(eL j hj)).L = P)
      (hnot : ∀ q ∈ wires P, q ∉ ryWires) :
      ∀ a b m', DivCut j a b → DivCut (j + 1) (run P m' a) (run P m' b) := by
    rintro a b m' ⟨⟨u, rfl⟩, hrel⟩
    refine ⟨⟨WindowFieldJourney.joinTapes (cut eps j) u m', ?_⟩, oddRel_disjoint P hnot hrel m'⟩
    rw [cut_succ eps j (eL j hj), hP, WindowFieldJourney.joined]
  have step_grp (j B def_ start len : Nat) (hj : j < 25)
      (hL : (eps[j]'(eL j hj)).L = grpL StairConcrete.bestLoans def_ start len)
      (hB : B ∈ budgets) (hstartB : start + len ≤ startFor B / 5)
      (hd : def_ ≤ 43) (hdef0 : def_ ≠ 0) (h1 : 1 ≤ start) (hb : start + len ≤ 102)
      (hmem : (j, def_, start, len) ∈ [(3, 0, 1, 84), (5, 13, 85, 5), (7, 22, 90, 3), (9, 30, 93, 3),
          (11, 36, 96, 2), (13, 41, 98, 2), (17, 43, 100, 2)])
      (hsched : def_ = 43 ∨ (def_, start, len) ∈ [(0, 1, 84), (13, 85, 5), (22, 90, 3), (30, 93, 3),
          (36, 96, 2), (41, 98, 2)])
      (hpin : ∀ u, ∃ rec, FrameAt F.x start rec ∧ AgreeOutside (Δv B) (run (cut eps j) u tStd) rec) :
      ∀ a b m', DivCut j a b →
        DivCut (j + 1)
          (run (renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true (def_ + 1) start len)) m' a)
          (run (grpL StairConcrete.bestLoans def_ start len) m' b) := by
    rintro a b m' ⟨⟨u, rfl⟩, hrel⟩
    obtain ⟨rec, hframe, hagree⟩ := hpin u
    have hclIn : ∀ q ∈ (StairSchedule.exclusiveRoles.drop def_ ++ hostPlan.group true def_ start len).map lowMap,
        (run (cut eps j) u tStd).basis q = false :=
      groupsBefore_eps j def_ start len hmem tStd ⟨F⟩ u
    have hclOut : ∀ q ∈ (StairSchedule.exclusiveRoles.drop def_).map lowMap,
        (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups true def_ start len))) m' (run (cut eps j) u tStd)).basis q = false :=
      cleanCut_after (groupsRolesAfter_eps j def_ start len hmem)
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
  -- Helper to extract `FrameAt` + `AgreeOutside (Δv B)` from `ern*` + `g_R*`
  have V := StairLoanField7RR.entryReachTransportR_best StairOpenWiring.half760 F.x
  have pin_of {j B : Nat} {Z R : Program} (hecut : cut eps j = Z)
      (hern : ∃ Q, CRel (EPreX F.x) (RowRelEn F.x B R) Z Q)
      (hg : ∀ t, ReachEn F.x R t → FrameAt F.x (if B = 62 then 85 else if B = 47 then 90 else if B = 32 then 93 else if B = 22 then 96 else 98) t) :
      ∀ u, ∃ rec, FrameAt F.x (if B = 62 then 85 else if B = 47 then 90 else if B = 32 then 93 else if B = 22 then 96 else 98) rec ∧
        AgreeOutside (Δv B) (run (cut eps j) u tStd) rec := by
    intro u
    obtain ⟨Q, hcr⟩ := hern
    obtain ⟨_, hrr⟩ := hcr tStd tStd ⟨⟨F, rfl⟩, rfl⟩ u
    rw [hecut]
    exact ⟨_, hg _ hrr.2, hrr.1.1⟩
  have pin5 := pin_of ecut5 (ern5 F.x (StairOpenWiring.entryPlans F.x) V)
    (fun t ht => by obtain ⟨s0, m0, ⟨F0, fx⟩, rfl⟩ := V.r1 t ht; rw [← fx]; exact (g_R1 s0 F0 m0).1)
  have pin7 := pin_of ecut7 (ern7 F.x (StairOpenWiring.entryPlans F.x) V)
    (fun t ht => by obtain ⟨s0, m0, ⟨F0, fx⟩, rfl⟩ := V.r2 t ht; rw [← fx]; exact (g_R2 s0 F0 m0).1)
  have pin9 := pin_of ecut9 (ern9 F.x (StairOpenWiring.entryPlans F.x) V)
    (fun t ht => by obtain ⟨s0, m0, ⟨F0, fx⟩, rfl⟩ := V.r3 t ht; rw [← fx]; exact (g_R3 s0 F0 m0).1)
  have pin11 := pin_of ecut11 (ern11 F.x (StairOpenWiring.entryPlans F.x) V)
    (fun t ht => by obtain ⟨s0, m0, ⟨F0, fx⟩, rfl⟩ := V.r4 t ht; rw [← fx]; exact (g_R4 s0 F0 m0).1)
  have pin13 := pin_of ecut13 (ern13 F.x (StairOpenWiring.entryPlans F.x) V)
    (fun t ht => by obtain ⟨s0, m0, ⟨F0, fx⟩, rfl⟩ := V.r5 t ht; rw [← fx]; exact (g_R5 s0 F0 m0).1)
  -- Cut 3: `stockOddDivPrefix3` vs `cut eps 3`
  have hcut3 (m3 : List Bool) : ∃ b3, DivCut 3 (run (Stair44Kernel.divLead ++ stockOddDivBeforeGroup) m3 tOdd) b3 := by
    have hlead : run (Stair44Kernel.divLead ++ stockOddDivBeforeGroup) m3 tOdd =
        run stockOddDivPrefix3 m3 tOdd := by
      rw [stockOddDivPrefix3, run_append, run_append, divLead_eq_firstPhase_odd F hag0, hmc_divLead]
    rw [hlead]
    obtain ⟨⟨n3, hrel3⟩, _⟩ := stockOddDiv_cut3 F hag0 hR0 m3
    exact ⟨run (cut eps 3) n3 tStd, ⟨n3, rfl⟩, hrel3⟩
  -- Piece 3: `ogroup true 1 84` vs `grpL bestLoans 0 1 84`
  have step3 : ∀ a b m', DivCut 3 a b →
      DivCut 4 (run (renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup true 1 84)) m' a)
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
  -- Pieces 4..16
  have step4 := step_disj 4 (by decide) _ e4_L (disjoint_ryWires_liftF forward425_notRY)
  have step5 := step_grp 5 62 13 85 5 (by decide) e5_L (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp) (Or.inr (by simp)) pin5
  have step6 := step_disj 6 (by decide) _ e6_L (disjoint_ryWires_liftF forward450_notRY)
  have step7 := step_grp 7 47 22 90 3 (by decide) e7_L (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp) (Or.inr (by simp)) pin7
  have step8 := step_disj 8 (by decide) _ e8_L (disjoint_ryWires_liftF forward465_notRY)
  have step9 := step_grp 9 32 30 93 3 (by decide) e9_L (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp) (Or.inr (by simp)) pin9
  have step10 := step_disj 10 (by decide) _ e10_L (disjoint_ryWires_liftF forward480_notRY)
  have step11 := step_grp 11 22 36 96 2 (by decide) e11_L (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp) (Or.inr (by simp)) pin11
  have step12 := step_disj 12 (by decide) _ e12_L (disjoint_ryWires_liftF forward490_notRY)
  have step13 := step_grp 13 12 41 98 2 (by decide) (show (eps[13]'(eL 13 (by decide))).L = grpL StairConcrete.bestLoans 41 98 2 from rfl) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by simp) (Or.inr (by simp)) pin13
  have stepCut1 : ∀ a b m', DivCut 4 a b →
      ∃ b', DivCut 6 (run (liftF (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4)) m' a) b' := by
    rintro a b m' ⟨⟨u, rfl⟩, hrel⟩
    obtain ⟨m2, h⟩ := oddRowCut1 F u a hrel.1 m'
    have dA := step4 _ _ (m2.take (measurementCount (liftF (StairSchedule.forwardSegment cp 87 62 425 450)))) ⟨⟨u, rfl⟩, hrel⟩
    have dB := step5 _ _ (m2.drop (measurementCount (liftF (StairSchedule.forwardSegment cp 87 62 425 450)))) dA
    have e : liftF (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 85 (4 + 1)) =
        renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 14 85 5) :=
      ExteriorPorts.placedShape _
    rw [h, liftF_append, run_append, e]
    exact ⟨_, dB⟩
  have stepCut2 : ∀ a b m', DivCut 6 a b →
      ∃ b', DivCut 8 (run (liftF (PackCutOdd.cutRowOdd 62 47 450 465 23 90 2)) m' a) b' := by
    rintro a b m' ⟨⟨u, rfl⟩, hrel⟩
    obtain ⟨m2, h⟩ := oddRowCut2 F u a hrel.1 m'
    have dA := step6 _ _ (m2.take (measurementCount (liftF (StairSchedule.forwardSegment cp 62 47 450 465)))) ⟨⟨u, rfl⟩, hrel⟩
    have dB := step7 _ _ (m2.drop (measurementCount (liftF (StairSchedule.forwardSegment cp 62 47 450 465)))) dA
    have e : liftF (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 23 90 (2 + 1)) =
        renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 23 90 3) :=
      ExteriorPorts.placedShape _
    rw [h, liftF_append, run_append, e]
    exact ⟨_, dB⟩
  have stepCut3 : ∀ a b m', DivCut 8 a b →
      ∃ b', DivCut 10 (run (liftF (PackCutOdd.cutRowOdd 47 32 465 480 31 93 2)) m' a) b' := by
    rintro a b m' ⟨⟨u, rfl⟩, hrel⟩
    obtain ⟨m2, h⟩ := oddRowCut3 F u a hrel.1 m'
    have dA := step8 _ _ (m2.take (measurementCount (liftF (StairSchedule.forwardSegment cp 47 32 465 480)))) ⟨⟨u, rfl⟩, hrel⟩
    have dB := step9 _ _ (m2.drop (measurementCount (liftF (StairSchedule.forwardSegment cp 47 32 465 480)))) dA
    have e : liftF (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 31 93 (2 + 1)) =
        renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 31 93 3) :=
      ExteriorPorts.placedShape _
    rw [h, liftF_append, run_append, e]
    exact ⟨_, dB⟩
  have stepCut4 : ∀ a b m', DivCut 10 a b →
      ∃ b', DivCut 12 (run (liftF (PackCutOdd.cutRowOdd 32 22 480 490 37 96 1)) m' a) b' := by
    rintro a b m' ⟨⟨u, rfl⟩, hrel⟩
    obtain ⟨m2, h⟩ := oddRowCut4 F u a hrel.1 m'
    have dA := step10 _ _ (m2.take (measurementCount (liftF (StairSchedule.forwardSegment cp 32 22 480 490)))) ⟨⟨u, rfl⟩, hrel⟩
    have dB := step11 _ _ (m2.drop (measurementCount (liftF (StairSchedule.forwardSegment cp 32 22 480 490)))) dA
    have e : liftF (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 37 96 (1 + 1)) =
        renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 37 96 2) :=
      ExteriorPorts.placedShape _
    rw [h, liftF_append, run_append, e]
    exact ⟨_, dB⟩
  have stepCut5 : ∀ a b m', DivCut 12 a b →
      ∃ b', DivCut 14 (run (liftF (PackCutOdd.cutRowOdd 22 12 490 500 42 98 1)) m' a) b' := by
    rintro a b m' ⟨⟨u, rfl⟩, hrel⟩
    obtain ⟨m2, h⟩ := oddRowCut5 F u a hrel.1 m'
    have dA := step12 _ _ (m2.take (measurementCount (liftF (StairSchedule.forwardSegment cp 22 12 490 500)))) ⟨⟨u, rfl⟩, hrel⟩
    have dB := step13 _ _ (m2.drop (measurementCount (liftF (StairSchedule.forwardSegment cp 22 12 490 500)))) dA
    have e : liftF (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 42 98 (1 + 1)) =
        renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 42 98 2) :=
      ExteriorPorts.placedShape _
    rw [h, liftF_append, run_append, e]
    exact ⟨_, dB⟩
  have step14 := step_disj 14 (by decide) (liftF (StairSchedule.forwardLast cp)) (by rfl) (disjoint_ryWires_liftF forwardLast_notRY)
  have step15 := step_disj 15 (by decide) (StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.paritySetup) (by rfl) (disjoint_ryWires_append (disjoint_ryWires_fieldRename unprefix_notRY) paritySetup_notRY)
  have step16 := step_disj 16 (by decide) (StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram) (by rfl) (disjoint_ryWires_append hostedX_notRY (disjoint_ryWires_fieldRename clearProgram_notRY))
  -- Cut 17 → Exact `b17 = run R6 nR6 s0` via `EntryPlanR.lastStep`, then piece 17 (`grpL bestLoans 43 100 2`) + pieces 18–20 (`divEndTail_eq`)!
  have h17_eq_R6 : ∀ u, ∃ (s0 : State) (F0 : EntryFrame s0) (nR6 : List Bool),
      F0.x = F.x ∧ run (cut eps 17) u tStd = run R6 nR6 s0 := by
    intro u
    obtain ⟨Q13, h13⟩ := ern13 F.x (StairOpenWiring.entryPlans F.x) V
    have h14 := crel_append h13 (sharedEn F.x 12 (grpL StairConcrete.bestLoans 41 98 2)
      (R5L StairConcrete.bestLoans) (away_of_sub _ _ _ entryGroupSub_best.2.2.2.2.2 (grp_away 12 (by decide) 98 2 (by decide))))
    have hcut17 : cut eps 17 = (ES13 ++ grpL StairConcrete.bestLoans 41 98 2) ++ lastSeg cp := by
      rw [cut_succ eps 16 (eL 16 (by decide)), cut_succ eps 15 (eL 15 (by decide)),
          cut_succ eps 14 (eL 14 (by decide)), cut_succ eps 13 (eL 13 (by decide)), ecut13,
          show (eps[13]'(eL 13 (by decide))).L = grpL StairConcrete.bestLoans 41 98 2 from rfl,
          show (eps[14]'(eL 14 (by decide))).L = liftF (StairSchedule.forwardLast cp) from rfl,
          show (eps[15]'(eL 15 (by decide))).L = StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.paritySetup from rfl,
          show (eps[16]'(eL 16 (by decide))).L = StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram from rfl]
      simp only [lastSeg, List.append_assoc]
    obtain ⟨n14, hrr14⟩ := h14 tStd tStd ⟨⟨F, rfl⟩, rfl⟩
      (u.take (measurementCount (ES13 ++ grpL StairConcrete.bestLoans 41 98 2)))
    obtain ⟨nL, heqL⟩ := (StairOpenWiring.entryPlans F.x).lastStep _ _ ⟨hrr14.1, V.r6 _ hrr14.2⟩
      (u.drop (measurementCount (ES13 ++ grpL StairConcrete.bestLoans 41 98 2)))
    obtain ⟨s0, nR6, ⟨F0, fx⟩, hs0⟩ := V.r6 _ hrr14.2
    refine ⟨s0, F0, nR6, fx, ?_⟩
    rw [hcut17, run_append, heqL]
    exact (by simp [run] : run [] nL _ = _).trans hs0
  -- Step 17 (`grpL bestLoans 43 100 2`): exact `b17 = run R6 nR6 s0` gives `FrameAt F.x 100 b17` + `AgreeOutside (Δv 0) b17 b17`!
  have step17 : ∀ a b m', DivCut 17 a b →
      DivCut 18
        (run (renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 44 100 2)) m' a)
        (run (grpL StairConcrete.bestLoans 43 100 2) m' b) ∧
      (∃ (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
        (en : origin (base 2400) = true) (X Y : Fp) (s102 : State),
        (Replay5.endPayload true origin (X, Y)).1 = Y ∧
        Rolling1588Frame.EncodedFieldFrame false origin X Y s102 ∧
        (∀ q, Off q → (pullIn (run (grpL StairConcrete.bestLoans 43 100 2) m' b)).basis q = s102.basis q)) := by
    rintro a b m' ⟨⟨u, rfl⟩, hrel⟩
    obtain ⟨s0, F0, nR6, fx, heq17⟩ := h17_eq_R6 u
    have hframe17 : FrameAt F.x 100 (run (cut eps 17) u tStd) := by
      rw [heq17, ← fx]; exact (g_R6 s0 F0 nR6).1
    have hagree17 : AgreeOutside (Δv 0) (run (cut eps 17) u tStd) (run (cut eps 17) u tStd) :=
      ⟨rfl, fun _ _ => rfl⟩
    have hclIn : ∀ q ∈ (StairSchedule.exclusiveRoles.drop 43 ++ hostPlan.group true 43 100 2).map lowMap,
        (run (cut eps 17) u tStd).basis q = false :=
      groupsBefore_eps 17 43 100 2 (by simp) tStd ⟨F⟩ u
    have hclOut : ∀ q ∈ (StairSchedule.exclusiveRoles.drop 43).map lowMap,
        (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups true 43 100 2))) m' (run (cut eps 17) u tStd)).basis q = false :=
      cleanCut_after (groupsRolesAfter_eps 17 43 100 2 (by simp))
        (by rw [cut_succ eps 17 (eL 17 (by decide)),
                show (eps[17]'(eL 17 (by decide))).L = grpL StairConcrete.bestLoans 43 100 2 from rfl, grpL_eq]) tStd ⟨F⟩ u m'
    have hclIn' : ∀ q ∈ (StairSchedule.exclusiveRoles.drop 44 ++
          OddFullPass.P1LifeLoan.hostPlan1542.group true 44 100 2).map lowMap,
        (run (cut eps 17) u tStd).basis q = false := by
      intro q hq
      apply hclIn q
      rw [List.mem_map] at hq ⊢
      obtain ⟨w, hw, rfl⟩ := hq
      refine ⟨w, ?_, rfl⟩
      rcases List.mem_append.mp hw with hr | hh
      · exact List.mem_append_left _ ((List.drop_sublist_drop_left _ (by decide : 43 ≤ 44)).subset hr)
      · exact List.mem_append_right _ (hostPlan1542_group_sub true 43 100 2 (by decide) w hh)
    have hclOut' : ∀ q ∈ (StairSchedule.exclusiveRoles.drop 44).map lowMap,
        (run (liftF (renameProgram (OB5.sig 511) (StairGroups.groups true 43 100 2))) m' (run (cut eps 17) u tStd)).basis q = false := by
      intro q hq
      apply hclOut q
      rw [List.mem_map] at hq ⊢
      obtain ⟨w, hw, rfl⟩ := hq
      exact ⟨w, (List.drop_sublist_drop_left _ (by decide : 43 ≤ 44)).subset hw, rfl⟩
    have hstep := odd_hostedGroup_step true 44 43 100 2 0 F.x (hpOdd := OddFullPass.P1LifeLoan.hostPlan1542)
      (by decide) (by decide) (by decide) (by decide)
      (Or.inl rfl) (fun h => absurd rfl h) a (run (cut eps 17) u tStd) (run (cut eps 17) u tStd) m'
      hrel hframe17 (by simp only [if_true]) hclIn' hclOut' (hostPlan1542_group_notRY true 43 100 2 (by decide))
      (hostPlan1542_group_fresh_odd true 43 100 2 (by decide) (by decide) (by decide) (by decide) (Or.inl rfl))
    rw [← grpL_eq] at hstep
    -- Also show `run (grpL bestLoans 43 100 2) m' (run R6 nR6 s0) = run (R6 ++ grp 100 2) (joinTapes R6 nR6 m') s0`!
    -- Wait: `StairGroups.groups true 43 100 2` agrees with `Rolling1588.groups true 100 2` on `s7` via `StairGroups.groups_cut_frame`
    -- AND `div_cut18_frame F0` gives `EncodedFieldFrame false origin X Y s102` + `AgreeOff`!
    -- Specifically, `run (grpL bestLoans 43 100 2) m' (run R6 nR6 s0) = run (grp 100 2) m' (run R6 nR6 s0)`:
    have hgrp_eq : run (grpL StairConcrete.bestLoans 43 100 2) m' (run R6 nR6 s0) =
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
      rw [grpL_eq, grp_eq, StairField2V3Seg.liftF_run, StairField2V3Seg.liftF_run]
      apply congrArg pullOut
      exact local_eq_of_sub _ _ hsub (pullIn (run R6 nR6 s0)) s_rec m'
        (fun q hq => hagree_rec q (hoff q hq)) hrun_eq
    refine ⟨⟨⟨WindowFieldJourney.joinTapes (cut eps 17) u m', ?_⟩, hstep⟩, ?_⟩
    · rw [cut_succ eps 17 (eL 17 (by decide)),
          show (eps[17]'(eL 17 (by decide))).L = grpL StairConcrete.bestLoans 43 100 2 from rfl,
          WindowFieldJourney.joined]
    · rw [heq17, hgrp_eq, ← WindowFieldJourney.joined R6 (grp 100 2) nR6 m' s0]
      exact div_cut18_frame F0 (WindowFieldJourney.joinTapes R6 nR6 m')
  -- Assemble the full 24-piece run equality: `run odd24NC mPre tOdd = run (cut eps 24) n24 tStd`!
  let odd24NC : Program :=
    ((Stair44Kernel.divLead ++ stockOddDivBeforeGroup) ++
      renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup true 1 84)) ++
    ((((stockOddDivPreCut ++ StairSchedule.paritySetup) ++ stockOddDivBetweenNC) ++ StairSchedule.paritySetup))
  have hodd24NC_shape : odd24NC =
      (((((((((((((Stair44Kernel.divLead ++ stockOddDivBeforeGroup) ++
        renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup true 1 84)) ++
        liftF (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4)) ++
        liftF (PackCutOdd.cutRowOdd 62 47 450 465 23 90 2)) ++
        liftF (PackCutOdd.cutRowOdd 47 32 465 480 31 93 2)) ++
        liftF (PackCutOdd.cutRowOdd 32 22 480 490 37 96 1)) ++
        liftF (PackCutOdd.cutRowOdd 22 12 490 500 42 98 1)) ++
        liftF (StairSchedule.forwardLast cp)) ++
        (StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.paritySetup)) ++
        (StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram)) ++
        renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 44 100 2)) ++
        liftF (renameProgram (OB5.sig 511) OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan ++
          HalfFieldOB5.copyN)) ++
        (StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.hostedX ++ StairSchedule.paritySetup)) := by
    have hlt_eq (P : Program) : liftF P = renameProgram ExteriorPorts.fieldEquiv P :=
      ExteriorPorts.placedShape P
    have hraw : renameProgram ExteriorPorts.fieldEquiv stockOddDivRawTailCut =
        liftF (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4) ++
        liftF (PackCutOdd.cutRowOdd 62 47 450 465 23 90 2) ++
        liftF (PackCutOdd.cutRowOdd 47 32 465 480 31 93 2) ++
        liftF (PackCutOdd.cutRowOdd 32 22 480 490 37 96 1) ++
        liftF (PackCutOdd.cutRowOdd 22 12 490 500 42 98 1) ++
        liftF (StairSchedule.forwardLast cp) := by
      simp only [stockOddDivRawTailCut, Six505.rename_append, hlt_eq, List.append_assoc]
    have hbet : stockOddDivBetweenNC =
        StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram ++
        renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 44 100 2) ++
        liftF (renameProgram (OB5.sig 511) OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan ++
          HalfFieldOB5.copyN) ++
        StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.hostedX := by
      simp only [stockOddDivBetweenNC, WindowParityCaller.entryLowSuffixOddNC,
        WindowParityCaller.entryTailSuffixOddNC, fieldRename_append, Six505.rename_append,
        liftF, List.append_assoc]
      rw [← ExteriorPorts.placedShape (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 44 100 2)]
    simp only [odd24NC, stockOddDivPreCut, hraw, hbet, List.append_assoc]
  have hchain (s3 : State) (m3 m4 m6 m8 m10 m12 m14 m15 m16 m17 m1820 m2123 : List Bool)
      (h3 : ∃ b3, DivCut 3 s3 b3) :
      ∃ n24, DivNCOut
        (run (StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.hostedX ++ StairSchedule.paritySetup) m2123
          (run (liftF (renameProgram (OB5.sig 511) OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan ++
            HalfFieldOB5.copyN)) m1820
          (run (renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 44 100 2)) m17
          (run (StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram) m16
          (run (StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.paritySetup) m15
          (run (liftF (StairSchedule.forwardLast cp)) m14
          (run (liftF (PackCutOdd.cutRowOdd 22 12 490 500 42 98 1)) m12
          (run (liftF (PackCutOdd.cutRowOdd 32 22 480 490 37 96 1)) m10
          (run (liftF (PackCutOdd.cutRowOdd 47 32 465 480 31 93 2)) m8
          (run (liftF (PackCutOdd.cutRowOdd 62 47 450 465 23 90 2)) m6
          (run (liftF (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4)) m4
          (run (renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup true 1 84)) m3 s3))))))))))))
        (run (cut eps 24) n24 tStd) := by
    obtain ⟨b3, d3⟩ := h3
    have d4 := step3 _ _ m3 d3
    obtain ⟨b6, d6⟩ := stepCut1 _ _ m4 d4
    obtain ⟨b8, d8⟩ := stepCut2 _ _ m6 d6
    obtain ⟨b10, d10⟩ := stepCut3 _ _ m8 d8
    obtain ⟨b12, d12⟩ := stepCut4 _ _ m10 d10
    obtain ⟨b14, d14⟩ := stepCut5 _ _ m12 d12
    have d15 := step14 _ _ m14 d14
    have d16 := step15 _ _ m15 d15
    have d17 := step16 _ _ m16 d16
    obtain ⟨⟨⟨u18, hb18⟩, hrel18⟩, origin, ctx, en, X, Y, s102, hend, hfr102, hag102⟩ := step17 _ _ m17 d17
    rw [hb18] at hrel18 hag102
    have htail := divEndTailNC origin ctx en X Y hend _ _ s102 m1820 hrel18 hfr102 hag102
    let mTail := WindowFieldJourney.joinTapes
      (liftF (renameProgram (OB5.sig 511) StairConcrete.bestLoans.divEndpoint ++
        HalfFieldOB5.copyN ++ StairConcrete.bestLoans.canon)) m1820 m2123
    refine ⟨WindowFieldJourney.joinTapes (cut eps 18) u18 mTail, ?_⟩
    have hc24 : cut eps 24 = cut eps 18 ++
        (liftF (renameProgram (OB5.sig 511) StairConcrete.bestLoans.divEndpoint ++
          HalfFieldOB5.copyN ++ StairConcrete.bestLoans.canon) ++
        (StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.hostedX ++ StairSchedule.paritySetup)) := by
      rw [cut_succ eps 23 (eL 23 (by decide)), cut_succ eps 22 (eL 22 (by decide)),
          cut_succ eps 21 (eL 21 (by decide)), cut_succ eps 20 (eL 20 (by decide)),
          cut_succ eps 19 (eL 19 (by decide)), cut_succ eps 18 (eL 18 (by decide)),
          show (eps[18]'(eL 18 (by decide))).L = liftF (renameProgram (OB5.sig 511) StairConcrete.bestLoans.divEndpoint) from rfl,
          show (eps[19]'(eL 19 (by decide))).L = liftF HalfFieldOB5.copyN from rfl,
          show (eps[20]'(eL 20 (by decide))).L = liftF StairConcrete.bestLoans.canon from rfl,
          show (eps[21]'(eL 21 (by decide))).L = StairSchedule.fieldRename FourScratchWindow.unprefix from rfl,
          show (eps[22]'(eL 22 (by decide))).L = StairSchedule.hostedX from rfl,
          show (eps[23]'(eL 23 (by decide))).L = StairSchedule.paritySetup from rfl]
      simp only [liftF_append, List.append_assoc]
    rw [hc24, WindowFieldJourney.joined, WindowFieldJourney.joined]
    exact divNCOut_run _ tail2123_notFieldR ⟨Y, htail⟩ m2123
  have h24 : ∃ n24, DivNCOut (run odd24NC mPre tOdd) (run (cut eps 24) n24 tStd) := by
    rw [hodd24NC_shape,
        run_append _ (StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.hostedX ++ StairSchedule.paritySetup),
        run_append _ (liftF (renameProgram (OB5.sig 511) OddFullPass.CompareDecoderOdd.endPacket760DivOddLoan ++
          HalfFieldOB5.copyN)),
        run_append _ (renameProgram ExteriorPorts.fieldEquiv (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true 44 100 2)),
        run_append _ (StairSchedule.hostedX ++ StairSchedule.fieldRename FourScratchWindow.clearProgram),
        run_append _ (StairSchedule.fieldRename FourScratchWindow.unprefix ++ StairSchedule.paritySetup),
        run_append _ (liftF (StairSchedule.forwardLast cp)),
        run_append _ (liftF (PackCutOdd.cutRowOdd 22 12 490 500 42 98 1)),
        run_append _ (liftF (PackCutOdd.cutRowOdd 32 22 480 490 37 96 1)),
        run_append _ (liftF (PackCutOdd.cutRowOdd 47 32 465 480 31 93 2)),
        run_append _ (liftF (PackCutOdd.cutRowOdd 62 47 450 465 23 90 2)),
        run_append _ (liftF (PackCutOdd.cutRowOdd 87 62 425 450 14 85 4)),
        run_append _ (renameProgram ExteriorPorts.fieldEquiv (WindowFieldCosts.ogroup true 1 84))]
    exact hchain _ _ _ _ _ _ _ _ _ _ _ _ _ (hcut3 _)
  obtain ⟨n24, hn24⟩ := h24
  have hold24 : run (Stair44Kernel.divLead ++ Stair44Kernel.fieldD) n24 tStd = run (cut eps 24) n24 tStd := by
    rw [WindowStockHead.beforeD F, ← Stair44DivisionCut.selected cp hostPlan]
    unfold cut
    exact Stair44HostedCut.entry 24 tStd ⟨F⟩ n24
  refine ⟨WindowFieldJourney.joinTapes (Stair44Kernel.divLead ++ Stair44Kernel.fieldD) n24 mPost, ?_⟩
  have hsh : stockOddDivHeadCutNC = odd24NC ++ stockOddDivPost := by
    simp only [stockOddDivHeadCutNC, odd24NC, stockOddDivPost, List.append_assoc]
  have hpost : stockOddDivPost = renameProgram Rolling1588Lifetime.phaseHost Stair44Outer.reverseEnd := rfl
  have hmPre : m.take (measurementCount odd24NC) = mPre := rfl
  have hmPost : m.drop (measurementCount odd24NC) = mPost := rfl
  rw [hsh, run_append, hmPre, hmPost, hpost, WindowMiddleContract.oldDivHead, WindowFieldJourney.joined, hold24]
  exact divNCOut_run _ divPost_notFieldR hn24 mPost



attribute [local irreducible] FrontierEntry1591NativeH.inverse FrontierEntry1591Native.inverse

set_option exponentiation.threshold 1024 in
/-- The stock division tail after the head (`backward false 490` and the native inverse) never
    touches `fieldR`. -/
theorem divRawTail_notFieldR :
    ∀ q ∈ wires (renameProgram Rolling1588Lifetime.phaseHost (Stair44WalkRun.backward false 490 ++
      renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base))), q ∉ fieldR := by
  have first_fix : ∀ q ∈ fieldR, Stair44WalkMap.first q = q := by
    have h : fieldR.all (fun q => decide (Stair44WalkMap.first q = q)) = true := by decide +kernel
    intro q hq; exact of_decide_eq_true (List.all_eq_true.mp h q hq)
  have rest_fix : ∀ q ∈ fieldR, Stair44WalkMap.rest q = q := by
    have h : fieldR.all (fun q => decide (Stair44WalkMap.rest q = q)) = true := by decide +kernel
    intro q hq; exact of_decide_eq_true (List.all_eq_true.mp h q hq)
  have inv : ∀ q ∈ wires (renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base)),
      q ∉ fieldR := by
    have table : (NativeFirstDirect.prefixSites base).all
        (fun z => decide (z = base 1797) || notFieldR (Stair44WalkMap.first z)) = true := by decide +kernel
    have h511 : notFieldR (Stair44WalkMap.first (base 511)) = true := by decide +kernel
    intro q hq
    rw [renameProgram_support] at hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    have h := (FrontierEntry1591Native.support base base_pool_nodup).2
      (FrontierEntry1591NativeH.wires_sub base base_pool_nodup hx)
    have m : x ≠ base 1797 ∧ x ∈ insert (base 511) (NativeFirstDirect.prefixSites base).toFinset :=
      Finset.mem_erase.mp h
    rcases Finset.mem_insert.mp m.2 with eq | inside
    · rw [eq]; exact (notFieldR_iff _).mp h511
    · have t := List.all_eq_true.mp table x (List.mem_toFinset.mp inside)
      simp only [Bool.or_eq_true, decide_eq_true_eq] at t
      exact (notFieldR_iff _).mp (t.resolve_left m.1)
  have bwd : ∀ q ∈ wires (Stair44WalkRun.backward false 490), q ∉ fieldR := by
    intro q hq hfr
    unfold Stair44WalkRun.backward at hq
    rw [wires_append, Finset.mem_union] at hq
    rcases hq with h1 | h2
    · rw [renameProgram_support] at h1
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h1
      have eq := rest_fix _ hfr
      exact reverse_notFieldR false 490 16 (by decide) (by decide) w hw
        ((Stair44WalkMap.rest.injective eq) ▸ hfr)
    · rw [renameProgram_support] at h2
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h2
      have eq := first_fix _ hfr
      exact reverse_notFieldR false 15 1 (by decide) (by decide) w hw
        ((Stair44WalkMap.first.injective eq) ▸ hfr)
  intro q hq hfr
  rw [renameProgram_support] at hq
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
  have hw_fr : w ∈ fieldR := (Rolling1588Lifetime.phaseHost.injective (phaseHost_fix_fieldR _ hfr)) ▸ hfr
  rw [wires_append, Finset.mem_union] at hw
  exact hw.elim (fun h => bwd w h hw_fr) (fun h => inv w h hw_fr)

end ECDSAAdd.Entrant.OddStockLockstep

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorDivPieces
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly StairField13V3 StairField13V3Clean
open StairField2V3Replay StairHostsSchedule ExteriorPorts Rolling1588Lifetime
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
attribute [local irreducible] wires

def betweenOddNC := StairSchedule.hostedX ++
  StairSchedule.fieldRename (WindowParityCaller.entryLowSuffixOddNC OddFullPass.P1LifeLoan.hostPlan1542) ++
  StairSchedule.hostedX
def fieldOddCutNC (S G : Program) := (((beforeGroupOdd ++ renameProgram fieldEquiv G) ++ preOddCut) ++ S) ++ betweenOddNC ++ S

theorem correctedCutNC : WindowParityCaller.entryFieldHostedCutNC =
    fieldOddCutNC WindowFieldParity.setup (WindowFieldCosts.group84 true) := by
  simp only [fieldOddCutNC,beforeGroupOdd,preOddCut,betweenOddNC,rawTailOddCut,WindowParityCaller.entryFieldHostedCutNC,
    WindowCallerCosts.entryLowPrefixCut,WindowCallerCosts.entryTailPrefixCut,←placedShape,fieldRename_append,
    rename_append,List.append_assoc]

theorem betweenOddNC_sub : betweenOddNC.Sublist betweenOdd := by
  unfold betweenOddNC betweenOdd
  refine ((List.Sublist.refl _).append ?_).append (List.Sublist.refl _)
  rw [OddFullPass.P1LifeLoan.entryLowSuffixOdd, WindowParityCaller.entryLowSuffixOddNC,
    WindowParityCaller.entryTailSuffixOdd_eqNC]
  unfold StairSchedule.fieldRename StairSchedule.parityRename
  exact PackCutSub.rename_sub _ (PackCutSub.rename_sub _ (((List.Sublist.refl _).append
    (PackCutSub.rename_sub _ (List.sublist_append_left _ _))).append (List.Sublist.refl _)))

theorem betweenOddNCFree : Clear betweenOddNC :=
  fun q hq hw => betweenOddFree q hq (PackCutSub.wires_sub betweenOddNC_sub q hw)

end ECDSAAdd.Entrant.StairPacket.ExteriorDivPieces

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowKernelReplay
open Arithmetic MappedCompressed Secp256k1 Rolling1588Lifetime FlagEntry StairConcreteAssembly StockArchiveBanks
open WindowMiddleContract WindowStockHead
set_option linter.unusedVariables false

/-- `OddEntryContract` for the NC division head, paired with the NC stock-odd head (not the
    balanced head: the two differ on `fieldR`). -/
def OddEntryContractNC : Prop :=
  ∀ (hn : (skywalkSharedWires base).Nodup) (hlo : History5.HistoryAbove base)
    (ho : ∀ q ∈ [base 2400, base 2409, base 2410], q ∉ skywalkSharedWires base)
    (hf : MixedTranscriptReplayLayout base (base 2400) (base 2409) (base 2410) (mixedTranscriptTape base))
    (x : Nat) (Y : Fp) (hx0 : 0 < x) (hx : x < p) (s tOdd : State) (m : List Bool)
    (hin : SkywalkArithmeticInput base x Y.val s.basis)
    (hg0 : s.basis (base 2409) = false) (hs0 : s.basis (base 2410) = false)
    (hph : tOdd.phase = s.phase)
    (hsame : ∀ q, q ∉ wireBlock base 2056 256 → tOdd.basis q = s.basis q)
    (hval : regValue (wireBlock base 2056 256) tOdd.basis = P1Life.oddWord (Y / 2)),
    ∃ old, Paired false x (pullState phaseHost (run divHeadNC m tOdd))
      (pullState phaseHost (run OddStockLockstep.stockOddDivHeadCutNC old tOdd)) (StockRowVector.rows x p)

end ECDSAAdd.Entrant.StairPacket.WindowKernelReplay

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorDivReady
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly Rolling1588Lifetime
open StockArchiveBanks WindowStartStates ExteriorPorts ExteriorDivPieces WindowFieldMask WindowFieldJourney
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
attribute [local irreducible] run measurementCount wires

theorem stockOddShapeCutNC : OddStockLockstep.stockOddDivHeadCutNC =
    prefixROdd ++ WindowReturningTail.program preOddCut betweenOddNC post StairSchedule.paritySetup := by
  simp only [OddStockLockstep.stockOddDivHeadCutNC, OddStockLockstep.stockOddDivBeforeGroup,
    OddStockLockstep.stockOddDivPreCut, OddStockLockstep.stockOddDivRawTailCut,
    OddStockLockstep.stockOddDivBetweenNC, OddStockLockstep.stockOddDivPost,
    prefixROdd, refBegin, beforeGroupOdd, preOddCut, rawTailOddCut, betweenOddNC, post,
    JointOdd1588.hostedFirstPacketOdd, StairConcreteAssembly.hostPlan, WindowReturningTail.program, List.append_assoc]

theorem newShapeOddCutNC : WindowMiddleContract.divHeadNC =
    prefixWOdd ++ WindowReturningTail.program preOddCut betweenOddNC post WindowFieldParity.setup := by
  simp only [WindowMiddleContract.divHeadNC, WindowKernelPrograms.divBeforeNC, correctedCutNC, fieldOddCutNC,
    prefixWOdd, beginW, opening, pack, post, WindowReturningTail.program, Six505.rename_append, List.append_assoc]

theorem entryOddNC : WindowKernelReplay.OddEntryContractNC := by
  intro hn hl ho hf x Y hx0 hx s tOdd m input hg hs phase eq val
  let tStd := OddStockLockstep.stdOfOdd tOdd Y
  have hag : OddStockLockstep.AgreeOutsideR tOdd tStd :=
    ⟨rfl, fun q hq => by simp only [tStd, OddStockLockstep.stdOfOdd, dif_neg hq]⟩
  have hval_std : regValue OddStockLockstep.fieldR tStd.basis = BalancedField.centerWord (Y / 2) := by
    have hlt : BalancedField.centerWord (Y / 2) < 2 ^ 256 := (BalancedField.centerWord_valid (Y / 2)).1
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 256
    · have hlen : OddStockLockstep.fieldR.length = 256 := by simp [OddStockLockstep.fieldR, wireBlock_length]
      have hbit := Arithmetic.regValue_bit OddStockLockstep.fieldR i 0 tStd.basis (by omega)
      have hget : OddStockLockstep.fieldR.getD i 0 = base (2056 + i) := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        simp [OddStockLockstep.fieldR, wireBlock]
      rw [hget] at hbit
      have hmem : base (2056 + i) ∈ OddStockLockstep.fieldR :=
        List.mem_map.mpr ⟨2056 + i, by simp only [List.mem_range'_1]; omega, rfl⟩
      have hsub : base (2056 + i) - 2072 = i := by change (2056 + i) + 16 - 2072 = i; omega
      have htb : tStd.basis (base (2056 + i)) = (BalancedField.centerWord (Y / 2)).testBit i := by
        simp only [tStd, OddStockLockstep.stdOfOdd, dif_pos hmem, hsub]
      rw [htb] at hbit
      rw [Nat.testBit_eq_decide_div_mod_eq, ← hbit]
      cases (BalancedField.centerWord (Y / 2)).testBit i <;> decide
    · have hlen : OddStockLockstep.fieldR.length = 256 := by simp [OddStockLockstep.fieldR, wireBlock_length]
      have hlt1 : regValue OddStockLockstep.fieldR tStd.basis < 2 ^ 256 := hlen ▸ Arithmetic.regValue_lt OddStockLockstep.fieldR tStd.basis
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt1 (Nat.pow_le_pow_right (by decide) (by omega))),
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))]
  let FStd : EntryFrame tStd :=
    ⟨hn, hl, ho, hf, x, Y, hx0, hx, s, input, hg, hs, phase,
      fun q hq => (hag.2 q hq).symm.trans (eq q hq), hval_std⟩
  obtain ⟨old, ff⟩ := starts_odd FStd hag val m
  let mTail := m.drop (measurementCount prefixWOdd)
  let tape0 := joinTapes prefixROdd old []
  obtain ⟨nOld0, Yh0, hag0, -, -⟩ := OddStockLockstep.stockOddDivHeadCutNC_agree_oldDivHead FStd hag val tape0
  have native0 := WindowEndBytes.div_native FStd nOld0
  have known : ∀ b, nativeAt false b (StockRowVector.rows x p b)
      (run OddStockLockstep.stockOddDivHeadCutNC tape0 tOdd) := by
    intro b j
    exact (hag0.2 _ (OddStockLockstep.archives_not_fieldR b j)).trans
      (WindowReturningBytes.nativeUnpull native0.bytes b j)
  unfold tape0 at known
  rw [stockOddShapeCutNC, joined] at known
  have hkeep : WindowReturningBytes.Keeps (WindowReturningTail.program preOddCut betweenOddNC post StairSchedule.paritySetup) :=
    WindowReturningBytes.both (WindowReturningBytes.both (WindowReturningBytes.both
      (WindowReturningBytes.both (WindowReturningBytes.untouched preOddCutFree) WindowReturningBytes.parity)
      (WindowReturningBytes.untouched betweenOddNCFree)) WindowReturningBytes.parity) (WindowReturningBytes.untouched postFree)
  have here := WindowReturningBytes.nativeBack hkeep known
  have source : Paired false x (run prefixWOdd m tOdd)
      (run prefixROdd old tOdd) (StockRowVector.rows x p) :=
    pairFinished ff native0.ids here
  obtain ⟨nTail, pairTail⟩ := WindowReturningTail.carry preOddCutFree betweenOddNCFree postFree _ _ source mTail
  refine ⟨joinTapes prefixROdd old nTail, ?_⟩
  rw [newShapeOddCutNC, stockOddShapeCutNC, run_append, run_take, joined]
  exact pairPull phaseHost phaseHost.injective phaseFix pairTail

end ECDSAAdd.Entrant.StairPacket.ExteriorDivReady

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowKernelReplay
open Arithmetic MappedCompressed Secp256k1 Rolling1588Lifetime FlagEntry StairConcreteAssembly StockArchiveBanks
open WindowMiddleContract WindowStockHead
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
attribute [local irreducible] run measurementCount wires renameProgram

theorem division_oddNC (geometry : OddEntryContractNC) :
    SqOddContract.EntryCorrectOddNC WindowKernelPrograms.divisionNC := by
  intro hn hl ho hf x Y hx0 hx s tOdd m input hg hs phase eq val
  let tStd := OddStockLockstep.stdOfOdd tOdd Y
  have hag := stdOfOdd_agree tOdd Y
  let FStd : EntryFrame tStd :=
    ⟨hn, hl, ho, hf, x, Y, hx0, hx, s, input, hg, hs, phase,
      fun q hq => (hag.2 q hq).symm.trans (eq q hq), stdOfOdd_val tOdd Y⟩
  obtain ⟨head, v⟩ := geometry hn hl ho hf x Y hx0 hx s tOdd m input hg hs phase eq val
  obtain ⟨nOld, Yh, hAgHead, hValOdd, hValOld⟩ :=
    OddStockLockstep.stockOddDivHeadCutNC_agree_oldDivHead FStd hag val head
  have hEndOdd : Endpoint false x 505 (pullState phaseHost (run OddStockLockstep.stockOddDivHeadCutNC head tOdd)) := by
    obtain ⟨s0, enc, st, hpool⟩ := div_endpoint FStd nOld
    refine ⟨s0, enc, st, fun q hq => ?_⟩
    have hq_notR : phaseHost q ∉ OddStockLockstep.fieldR :=
      OddStockLockstep.fieldR_disjoint_pool (phaseHost q) (Stair44DivTerm.host_pool q (List.mem_toFinset.mp hq))
    rw [pullState_basis_tail]
    have hhp := hpool q hq
    rw [pullState_basis_tail] at hhp
    exact (hAgHead.2 (phaseHost q) hq_notR).trans hhp
  obtain ⟨post, htail⟩ := tail false 85 x hx0 hx (by decide)
    (run divHeadNC m tOdd) (run OddStockLockstep.stockOddDivHeadCutNC head tOdd)
    (renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base))
    (m.drop (measurementCount divHeadNC)) v hEndOdd
  have hdiv_eq : run WindowKernelPrograms.divisionNC m tOdd =
      run (renameProgram phaseHost (Stair44WalkRun.backward false 490 ++
        renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base)))
        post (run OddStockLockstep.stockOddDivHeadCutNC head tOdd) := by
    rw [div_head_splitNC, run_append divHeadNC, run_take]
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

end ECDSAAdd.Entrant.StairPacket.WindowKernelReplay

end

section

namespace ECDSAAdd.Entrant.SqOddContract
open ECDSAAdd Arithmetic Secp256k1 ControlledPointLayout

/-- A state that equals a `PointDialogValues` state off `point.y` and holds `oddWord (Y' / 2)` on it
    satisfies `PointDialogValuesOdd`. -/
theorem PointDialogValuesOdd.ofValues {L : ControlledPointLayout} {X Y Y' : Fp} {G : Bool}
    {origin s t : BasisState} (hn : L.wires.Nodup) (v : PointDialogValues L X Y G origin s)
    (hy : regValue L.point.y t = EntryFuseOdd.oddWord (Y' / 2)) (hf : ∀ q, q ∉ L.point.y → t q = s q) :
    PointDialogValuesOdd L X Y' G origin t := by
  have away (q : Wire) (hq : q ∈ L.point.x ++ [L.core.generic] ++ L.dialogPool) : q ∉ L.point.y := by
    intro hh
    have h := List.nodup_iff_count.mp (L.dialogUsed_nodup hn) q
    have h1 := List.count_pos_iff.mpr hq
    have h2 := List.count_pos_iff.mpr hh
    simp only [dialogUsedWires, inPlaceFlags, PointAddLayout.pointWires,
      List.count_append, List.count_cons, List.count_nil] at h h1
    omega
  refine ⟨?_, hy, ?_, ?_, ?_⟩
  · exact (regValue_congr _ _ _ (fun q hq => hf q (away q (by simp [hq])))).trans v.x
  · exact (hf _ (away _ (by simp))).trans v.generic
  · exact (regValue_congr _ _ _ (fun q hq => hf q (away q (by simp [hq])))).trans v.clean
  · intro q hq; exact (hf q (fun h => hq (List.mem_append_right _ h))).trans (v.rest q hq)

end ECDSAAdd.Entrant.SqOddContract

namespace ECDSAAdd.Entrant.OddOuterBridge
open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField Baselines
open ControlledPointLayout CompressedPointDialog CompressedAllocation CompressedFieldSupport
open DirectSkywalk EntryFuse EntryFuseFinite ExitFusionResearch
open ParityUniform FlagEntry FlagExit ParityEven ParityXEntry Stair44PointMap
open EntryFuseOdd
open MappedCompressed.LaneA FrontierEntry1591Callers StairSemanticFinal

attribute [local irreducible] run wires toffoliCount measurementCount gateSlots GatePhysical

theorem mapped_regNC (f : Wire → Wire) (r : List Wire)
    (logical physical : BasisState) (h : ∀ q ∈ r, logical q = physical (f q)) :
    regValue r logical = regValue (r.map f) physical := by
  induction r generalizing logical physical with
  | nil => rfl
  | cons a rs ih =>
    change (if logical a then 1 else 0) + 2 * regValue rs logical =
      (if physical (f a) then 1 else 0) + 2 * regValue (rs.map f) physical
    rw [h a (by simp), ih logical physical (fun q hq => h q (List.mem_cons_of_mem a hq))]

theorem entryTransferOddNC (K : Program) (correct : SqOddContract.EntryCorrectOddNC K)
    (L : ControlledPointLayout) (f : Wire → Wire) (domain : Finset Wire)
    (injective : ∀ a ∈ domain, ∀ b ∈ domain, f a = f b → a = b)
    (divisorMap : (wireBlock base 770 256).map f = L.point.x)
    (numeratorMap : (wireBlock base 2056 256).map f = L.point.y)
    (sharedWork : ∀ q ∈ skywalkSharedWires base, q ∈ domain → q ∉ wireBlock base 770 256 →
      q ∉ wireBlock base 2056 256 → f q ∈ L.dialogPool)
    (selectorG : f (base 2409) ∈ L.dialogPool) (selectorS : f (base 2410) ∈ L.dialogPool)
    (dxSites : (wireBlock base 770 256).toFinset ⊆ domain)
    (dySites : (wireBlock base 2056 256).toFinset ⊆ domain)
    (sites : wires K ⊆ domain)
    (hn : (skywalkSharedWires base).Nodup) (hlo : History5.HistoryAbove base)
    (ho : ∀ q ∈ [base 2400, base 2409, base 2410], q ∉ skywalkSharedWires base)
    (hf : MixedTranscriptReplayLayout base (base 2400) (base 2409) (base 2410) (mixedTranscriptTape base))
    (X : Nat) (Y : Fp) (hX0 : 0 < X) (hX : X < p)
    (s t : State) (m : List Bool)
    (hx : regValue L.point.x s.basis = X) (hy : regValue L.point.y s.basis = Y.val)
    (clean : regValue L.dialogPool s.basis = 0)
    (phase : t.phase = s.phase) (same : ∀ q, q ∉ L.point.y → t.basis q = s.basis q)
    (half : regValue L.point.y t.basis = oddWord (Y / 2)) :
    let out := run (renameProgram f K) m t
    out.phase = s.phase ∧
      regValue L.point.y out.basis = oddWord (skywalkArithmeticResult true X Y / 2) ∧
      ∀ q, q ∉ L.point.y → out.basis q = s.basis q := by
  let a := laneLogicalInput domain f s
  let b := laneLogicalInput domain f t
  have aBits (q : Wire) (hq : q ∈ domain) : a.basis q = s.basis (f q) := by
    simp only [a, laneLogicalInput, if_pos hq]
  have bBits (q : Wire) (hq : q ∈ domain) : b.basis q = t.basis (f q) := by
    simp only [b, laneLogicalInput, if_pos hq]
  have zero (q : Wire) (hq : f q ∈ L.dialogPool) : a.basis q = false := by
    change (if q ∈ domain then s.basis (f q) else false) = false
    split
    · exact (regValue_zero _ _).mp clean _ hq
    · rfl
  have input : SkywalkArithmeticInput base X Y.val a.basis := by
    refine ⟨?_, ?_, ?_⟩
    · change regValue (wireBlock base 770 256) a.basis = X
      rw [mapped_regNC f _ a.basis s.basis (fun q hq => aBits q (dxSites (List.mem_toFinset.mpr hq))), divisorMap]
      exact hx
    · change regValue (wireBlock base 2056 256) a.basis = Y.val
      rw [mapped_regNC f _ a.basis s.basis (fun q hq => aBits q (dySites (List.mem_toFinset.mpr hq))), numeratorMap]
      exact hy
    · intro q hq hdx hdy
      by_cases used : q ∈ domain
      · exact zero q (sharedWork q hq used hdx hdy)
      · simp only [a, laneLogicalInput, if_neg used]
  have outside (q : Wire) (hq : q ∈ domain) (haway : q ∉ wireBlock base 2056 256) : f q ∉ L.point.y := by
    rw [← numeratorMap]
    intro bad
    obtain ⟨r, hr, he⟩ := List.mem_map.mp bad
    have eq : q = r := injective q hq r (dySites (List.mem_toFinset.mpr hr)) he.symm
    exact haway (eq ▸ hr)
  have paired : ∀ q, q ∉ wireBlock base 2056 256 → b.basis q = a.basis q := by
    intro q hq
    by_cases used : q ∈ domain
    · rw [bBits q used, aBits q used]
      exact same (f q) (outside q used hq)
    · simp only [a, b, laneLogicalInput, if_neg used]
  have halfLogical : regValue (wireBlock base 2056 256) b.basis = oddWord (Y / 2) := by
    rw [mapped_regNC f _ b.basis t.basis (fun q hq => bBits q (dySites (List.mem_toFinset.mpr hq))), numeratorMap]
    exact half
  have phases : b.phase = a.phase := phase
  have strong := correct hn hlo ho hf X Y hX0 hX a b m input
    (zero _ selectorG) (zero _ selectorS) phases paired halfLogical
  have transfer := run_rename_pool f domain injective K sites m b t rfl bBits
  refine ⟨transfer.1.trans strong.1, ?_, ?_⟩
  · rw [← numeratorMap]
    exact (mapped_regNC f _ (run K m b).basis (run (renameProgram f K) m t).basis
      (fun q hq => (transfer.2 q (dySites (List.mem_toFinset.mpr hq))).symm)).symm.trans strong.2.1
  · intro q hq
    by_cases image : q ∈ domain.image f
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp image
      have away : r ∉ skywalkArithmeticNumerator base := by
        intro mem
        apply hq
        rw [← numeratorMap]
        exact List.mem_map.mpr ⟨r, mem, rfl⟩
      exact (transfer.2 r hr).trans ((strong.2.2 r away).trans (aBits r hr))
    · exact (run_rename_pool_outside f domain K sites m t q image).trans (same q hq)

theorem entry_correctD_oddNC (K : Program) (kernelSupport : wires K ⊆ callerDomain)
    (correct : SqOddContract.EntryCorrectOddNC K)
    (L : ControlledPointLayout) (hw : L.Widths) (hn : L.wires.Nodup)
    (logicalND : (skywalkSharedWires base).Nodup) (hlo : History5.HistoryAbove base)
    (logicalAway : ∀ q ∈ [base 2400, base 2409, base 2410], q ∉ skywalkSharedWires base)
    (logicalReplay : MixedTranscriptReplayLayout base (base 2400) (base 2409) (base 2410)
      (mixedTranscriptTape base))
    (X : Nat) (Y : Fp) (hX0 : 0 < X) (hX : X < p)
    (s t : State) (m : List Bool)
    (hx : regValue L.point.x s.basis = X) (hy : regValue L.point.y s.basis = Y.val)
    (clean : regValue L.dialogPool s.basis = 0) (phase : t.phase = s.phase)
    (same : ∀ q, q ∉ L.point.y → t.basis q = s.basis q)
    (half : regValue L.point.y t.basis = oddWord (Y / 2)) :
    let out := run (FrontierEntry1591Callers.entry K L) m t
    out.phase = s.phase ∧
      regValue L.point.y out.basis = oddWord (skywalkArithmeticResult true X Y / 2) ∧
      ∀ q, q ∉ L.point.y → out.basis q = s.basis q := by
  rcases placement2 L hw hn with ⟨_, divisor, numerator, _, _, selG, selS, _⟩
  exact entryTransferOddNC K correct L (wireFn2 L) callerDomain (wireFn2_injOn_caller L hw hn)
    divisor numerator (sharedWork_caller L hw) selG selS
    divisor_caller numerator_caller kernelSupport
    logicalND hlo logicalAway logicalReplay X Y hX0 hX s t m hx hy clean phase same half

/-- The NC division step: from canonical `PointDialogValues`, the odd `Y` entry and the NC division
    kernel leave `λ = (Y + k) / X` on `point.y` in odd-word form, everything else as the stock step. -/
theorem division_stepD_oddNC (K : Program) (kernelSupport : wires K ⊆ callerDomain)
    (correct : SqOddContract.EntryCorrectOddNC K)
    (L : ControlledPointLayout) (hw : L.Widths) (hn : L.wires.Nodup)
    (logicalND : (skywalkSharedWires base).Nodup) (hlo : History5.HistoryAbove base)
    (logicalAway : ∀ q ∈ [base 2400, base 2409, base 2410], q ∉ skywalkSharedWires base)
    (logicalReplay : MixedTranscriptReplayLayout base (base 2400) (base 2409) (base 2410)
      (mixedTranscriptTape base))
    (X Y k : Fp) (G : Bool) (origin : BasisState) (hX : X ≠ 0) :
    Triple (PointDialogValues L X Y G origin)
      (entryYAllOdd L k ++ FrontierEntry1591Callers.entry K L)
      (SqOddContract.PointDialogValuesOdd L X ((Y + (if G then k else 0)) / X) G origin) := by
  intro s m v
  let Z : Fp := Y + (if G then k else 0)
  let n := measurementCount (entryYAllOdd L k)
  let a := run (entryYAllOdd L k) (m.take n) s
  let c := run (fastConstAdd L L.point.y k) [] s
  have oldAdd := fastConstAdd_correct L hw hn L.point.y (Or.inr rfl) k Y.val G Y.isLt s []
    v.generic v.y v.clean
  have oldStep := fastStep_addY L hw hn X Y G origin k s [] v
  have canonical : PointDialogValues L X Z G origin c.basis := oldStep.2
  have fused := entryYAllOdd_correct L hw hn Y k s (m.take n) v.y v.clean
  change a.phase = s.phase ∧ regValue L.point.y a.basis =
    oddWord ((Y + (if s.basis L.core.generic then k else 0)) / 2) ∧
    ∀ q, q ∉ L.point.y → a.basis q = s.basis q at fused
  change c.phase = s.phase ∧ regValue L.point.y c.basis = (Y.val + (if G then k.val else 0)) % p ∧
    ∀ q, q ∉ L.point.y → c.basis q = s.basis q at oldAdd
  have phase : a.phase = c.phase := fused.1.trans oldAdd.1.symm
  have same (q : Wire) (hq : q ∉ L.point.y) : a.basis q = c.basis q :=
    (fused.2.2 q hq).trans (oldAdd.2.2 q hq).symm
  have half : regValue L.point.y a.basis = oddWord (Z / 2) := by
    simpa only [v.generic, Z] using fused.2.1
  have hp : 0 < X.val := Nat.pos_of_ne_zero (fun hz => hX ((ZMod.val_eq_zero X).mp hz))
  have res := entry_correctD_oddNC K kernelSupport correct L hw hn logicalND hlo logicalAway
    logicalReplay X.val Z hp X.isLt c a (m.drop n)
    canonical.x canonical.y canonical.clean phase same half
  dsimp only at res
  have hq : skywalkArithmeticResult true X.val Z = Z / X := by
    simp only [skywalkArithmeticResult, if_true, ZMod.natCast_zmod_val]
  rw [hq] at res
  have eqProgram : run (entryYAllOdd L k ++ FrontierEntry1591Callers.entry K L) m s =
      run (FrontierEntry1591Callers.entry K L) (m.drop n) a := run_append _ _ _ _
  rw [eqProgram]
  exact ⟨res.1.trans oldAdd.1,
    SqOddContract.PointDialogValuesOdd.ofValues hn canonical res.2.1 res.2.2⟩

end ECDSAAdd.Entrant.OddOuterBridge

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowReleaseProof
open Arithmetic MappedCompressed Secp256k1 StairSemanticFinal StairConcreteAssembly Rolling1588Lifetime
attribute [local irreducible] wires renameProgram

theorem entryLowSuffixOddNC_sub (h : StairHostsSchedule.HostPlan) :
    (WindowParityCaller.entryLowSuffixOddNC h).Sublist (OddFullPass.P1LifeLoan.entryLowSuffixOdd h) := by
  rw [OddFullPass.P1LifeLoan.entryLowSuffixOdd, WindowParityCaller.entryLowSuffixOddNC,
    WindowParityCaller.entryTailSuffixOdd_eqNC]
  exact ((List.Sublist.refl _).append (PackCutSub.rename_sub _ (List.sublist_append_left _ _))).append
    (List.Sublist.refl _)

theorem entryFieldHostedCutNC_sub :
    WindowParityCaller.entryFieldHostedCutNC.Sublist WindowParityCaller.entryFieldHostedCut := by
  unfold WindowParityCaller.entryFieldHostedCutNC WindowParityCaller.entryFieldHostedCut
  have f : (StairSchedule.fieldRename (WindowParityCaller.entryLowSuffixOddNC OddFullPass.P1LifeLoan.hostPlan1542)).Sublist
      (StairSchedule.fieldRename (OddFullPass.P1LifeLoan.entryLowSuffixOdd OddFullPass.P1LifeLoan.hostPlan1542)) := by
    unfold StairSchedule.fieldRename StairSchedule.parityRename
    exact PackCutSub.rename_sub _ (PackCutSub.rename_sub _ (entryLowSuffixOddNC_sub _))
  exact (((List.Sublist.refl _).append f).append (List.Sublist.refl _)).append (List.Sublist.refl _)

theorem divisionNC_sub : WindowKernelPrograms.divisionNC.Sublist WindowKernelPrograms.division := by
  unfold WindowKernelPrograms.divisionNC WindowKernelPrograms.division WindowKernelPrograms.divBeforeNC
    WindowKernelPrograms.divBefore
  exact ((List.Sublist.refl _).append entryFieldHostedCutNC_sub).append (List.Sublist.refl _)

/-- Kernel support of the NC division (the `divSites` field for the switch). -/
theorem divisionNC_sites : wires WindowKernelPrograms.divisionNC ⊆ callerDomain :=
  fun q hq => division ExteriorCaller.entryFieldHostedCut_corrected (PackCutSub.wires_sub divisionNC_sub q hq)

end ECDSAAdd.Entrant.StairPacket.WindowReleaseProof

end

section

namespace ECDSAAdd.Entrant.SqOddContract
open ECDSAAdd Arithmetic Secp256k1

/-- After the NC division the actual state agrees with the stock state off `point.y` (this is the
    `t`/`s` premise of `SquareOddNC`). -/
theorem agree_of_valuesOdd {L : ControlledPointLayout} {X Y : Fp} {G : Bool}
    {origin : BasisState} {s a b : State}
    (ha : a.phase = s.phase ∧ PointDialogValuesOdd L X Y G origin a.basis)
    (hb : b.phase = s.phase ∧ PointDialogValues L X Y G origin b.basis) :
    a.phase = b.phase ∧ (∀ q, q ∉ L.point.y → a.basis q = b.basis q) ∧
      regValue L.point.y a.basis = EntryFuseOdd.oddWord (Y / 2) := by
  refine ⟨ha.1.trans hb.1.symm, fun q hy => ?_, ha.2.y⟩
  by_cases hx : q ∈ L.point.x
  · exact (regValue_eq_iff _ _ _).mp (ha.2.x.trans hb.2.x.symm) q hx
  have hq : q ∉ L.point.x ++ L.point.y := by simp [hx, hy]
  exact (ha.2.rest q hq).trans (hb.2.rest q hq).symm

end ECDSAAdd.Entrant.SqOddContract

namespace ECDSAAdd.Entrant.StairPacket.WindowPointDivision
open Arithmetic MappedCompressed Secp256k1 BalancedField Baselines ControlledPointLayout
  CompressedPointDialog CompressedAllocation CompressedFieldSupport EntryFuse EntryFuseFinite FlagEntry FlagExit
  DirectSkywalk ParityUniform ParityEven ParityXEntry FrontierEntry1591Callers Stair44PlacedHead
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
attribute [local irreducible] run measurementCount fastConstAdd fusedY

/-- `part` with the NC division. -/
def partNC (cx cy : Fp) := Stair44PlacedHead.routed (-cx) (-cy) ++ WindowParityCaller.divideNC

open Stair44PointDivision
/-- `stage` for the NC division: `λ` ends on `point.y` as `oddWord (λ / 2)`. -/
theorem stageNC (enter : SqOddContract.EntryCorrectOddNC WindowKernelPrograms.divisionNC)
    (cx cy X Y : Fp) (G : Bool) (s : State) (m : List Bool)
    (v : PointDialogValues layout X Y G s.basis s.basis) (hx : X+(if G then -cx else 0)≠0) :
    let e := if s.basis layout.core.generic then decide (EntryFuseArithmetic.prime ≤ X.val+(-cx).val) else false
    let u := run (partNC cx cy) m (pullState Stair44PointMap.outer.symm (put s (pkW layout) e))
    u.phase=s.phase ∧ SqOddContract.PointDialogValuesOdd layout (X+(if G then -cx else 0))
      ((Y+(if G then -cy else 0))/(X+(if G then -cx else 0))) G s.basis u.basis := by
  intro e u
  let P := fastConstAdd layout layout.point.x (-cx) ++ EntryFuseOdd.entryYAllOdd layout (-cy)
  let F := E1QubitPlacement.tickF layout
  let K := FrontierEntry1591Callers.entry WindowKernelPrograms.divisionNC layout
  let H := Stair44PlacedHead.routed (-cx) (-cy)
  let r := m.drop (measurementCount H)
  have config := MappedCompressed.LaneA.laneLogical_config
  have above : History5.HistoryAbove base := by intro j hj; simp [base]
  have add := fastStep_addX layout layout_widths layout_nodup X Y G s.basis (-cx)
  have div := OddOuterBridge.division_stepD_oddNC WindowKernelPrograms.divisionNC
    WindowReleaseProof.divisionNC_sites enter layout layout_widths layout_nodup config.1 above config.2.1 config.2.2
    (X+(if G then -cx else 0)) Y (-cy) G s.basis hx
  have joint := add.seq div
  have equiv : (fastConstAdd layout layout.point.x (-cx) ++ (EntryFuseOdd.entryYAllOdd layout (-cy) ++ K))=P++K :=
    List.append_assoc _ _ _ |>.symm
  rw [equiv] at joint
  have ans := joint s (pfx (measurementCount P) [] ++ (pfx (measurementCount Stair44Splits.tick) [] ++ r)) v
  rw [run_pre,show K=Stair44Splits.tick++WindowParityCaller.divideNC from WindowKernelPrograms.div_splitNC,run_pre,
    show Stair44Splits.tick=renameProgram Stair44PointMap.integerFirst F from rfl,
    encodedTick _ _ (OddOuterBridge.prepClean_odd layout layout_widths layout_nodup (-cx) (-cy) X Y G s v)] at ans
  have tr := encoded_head X Y (-cx) (-cy) s (m.take (measurementCount H)) v.x v.y v.clean
  dsimp only at tr
  rw [show plain (-cx) (-cy) = EntryFuseOdd.entryYAllOdd layout (-cy) ++ entryXNew layout (pkW layout) (-cx) from rfl,
    OddOuterBridge.head_eq_odd layout layout_widths layout_nodup cx cy X Y G s _ v.x v.y v.generic v.clean (by decide +kernel)] at tr
  have replay : u=run WindowParityCaller.divideNC r (pullState Stair44PointMap.integerFirst.symm (run F [] (run P [] s))) := by
    change run (H++WindowParityCaller.divideNC) m _=_
    rw [run_append]
    exact congrArg (run WindowParityCaller.divideNC r) tr
  rw [replay]
  exact ans

end ECDSAAdd.Entrant.StairPacket.WindowPointDivision

end

-- ==== end: division ====

section






end
end
-- ==== end Main ====

end
-- ==== end MainTail ====

-- ==== begin: outer chain ====
section

namespace ECDSAAdd.Entrant.OddOuterBridge
open ECDSAAdd Arithmetic RecordedQuantum Challenge
open MappedCompressed Secp256k1 BalancedField Baselines
open ControlledPointLayout CompressedPointDialog CompressedAllocation CompressedFieldSupport
open DirectSkywalk EntryFuse EntryFuseFinite ExitFusionResearch
open ParityUniform FlagEntry FlagExit ParityEven ParityXEntry Stair44PointMap
open EntryFuseOdd
open MappedCompressed.LaneA FrontierEntry1591Callers StairSemanticFinal
open ParityXExitInverse23Kernel
attribute [local irreducible] run wires toffoliCount measurementCount gateSlots GatePhysical

/-- `wordTransferOdd` for a kernel that reads its numerator in odd-word form: the physical input `t`
agrees with the canonical source `s` off `L.point.y` and holds `oddWord (Y / 2)` there. -/
theorem wordTransferOddNC (L : ControlledPointLayout) (f : Wire → Wire) (k : Nat)
    (domain : Finset Wire)
    (injective : ∀ a ∈ domain, ∀ b ∈ domain, f a = f b → a = b)
    (divisorMap : (wireBlock base 770 256).map f = L.point.x)
    (numeratorMap : (wireBlock base 2056 256).map f = L.point.y)
    (controlMap : f (base 2400) = L.core.generic)
    (sharedWork : ∀ q ∈ skywalkSharedWires base, q ∈ domain → q ∉ wireBlock base 770 256 →
      q ∉ wireBlock base 2056 256 → f q ∈ L.dialogPool)
    (selectorG : f (base 2409) ∈ L.dialogPool)
    (selectorS : f (base 2410) ∈ L.dialogPool)
    (dxSites : (wireBlock base 770 256).toFinset ⊆ domain)
    (dySites : (wireBlock base 2056 256).toFinset ⊆ domain)
    (gSite : base 2400 ∈ domain) (pkD : pkP ∈ domain)
    (X : Nat) (Y : Fp)
    (s t : State) (m : List Bool)
    (hX : regValue L.point.x s.basis = X) (hY : regValue L.point.y s.basis = Y.val)
    (clean : regValue L.dialogPool s.basis = 0)
    (phase : t.phase = s.phase) (same : ∀ q, q ∉ L.point.y → t.basis q = s.basis q)
    (half : regValue L.point.y t.basis = oddWord (Y / 2))
    (PN PO : Program) (supN : wires PN ⊆ domain) (supO : wires PO ⊆ domain)
    (P_spec : ∀ (a b : State) (records : List Bool),
      SkywalkArithmeticInput base X Y.val a.basis →
      a.basis (base 2409) = false → a.basis (base 2410) = false →
      b.phase = a.phase → (∀ q, q ∉ wireBlock base 2056 256 → b.basis q = a.basis q) →
      regValue (wireBlock base 2056 256) b.basis = oddWord (Y / 2) →
      let out := run PN records b
      let ref := put (run PO records a) pkP (a.basis (base 2400) && decide (k < X))
      out.phase = ref.phase ∧
        regValue (wireBlock base 2056 256) out.basis = oddWord (Y * (X : Fp) / 2) ∧
        ∀ q, q ∉ wireBlock base 2056 256 → out.basis q = ref.basis q) :
    let out := run (renameProgram f PN) m t
    let ref := put (run (renameProgram f PO) m s) (f pkP) (s.basis L.core.generic && decide (k < X))
    out.phase = ref.phase ∧
      regValue L.point.y out.basis = oddWord (Y * (X : Fp) / 2) ∧
      ∀ q, q ∉ L.point.y → out.basis q = ref.basis q := by
  let a := ECDSAAdd.Entrant.selInput domain f s
  let b := ECDSAAdd.Entrant.selInput domain f t
  have aBits (q : Wire) (hq : q ∈ domain) : a.basis q = s.basis (f q) := by
    simp only [a, ECDSAAdd.Entrant.selInput, if_pos hq]
  have bBits (q : Wire) (hq : q ∈ domain) : b.basis q = t.basis (f q) := by
    simp only [b, ECDSAAdd.Entrant.selInput, if_pos hq]
  have zero (q : Wire) (hq : f q ∈ L.dialogPool) : a.basis q = false := by
    change (if q ∈ domain then s.basis (f q) else false) = false
    split
    · exact (regValue_zero _ _).mp clean _ hq
    · rfl
  have input : SkywalkArithmeticInput base X Y.val a.basis := by
    refine ⟨?_, ?_, ?_⟩
    · change regValue (wireBlock base 770 256) a.basis = X
      rw [ECDSAAdd.Entrant.selRegMap f _ a.basis s.basis
        (fun q hq => aBits q (dxSites (List.mem_toFinset.mpr hq))), divisorMap]
      exact hX
    · change regValue (wireBlock base 2056 256) a.basis = Y.val
      rw [ECDSAAdd.Entrant.selRegMap f _ a.basis s.basis
        (fun q hq => aBits q (dySites (List.mem_toFinset.mpr hq))), numeratorMap]
      exact hY
    · intro q hq hdx hdy
      by_cases used : q ∈ domain
      · exact zero q (sharedWork q hq used hdx hdy)
      · simp only [a, ECDSAAdd.Entrant.selInput, if_neg used]
  have outside (q : Wire) (hq : q ∈ domain) (haway : q ∉ wireBlock base 2056 256) : f q ∉ L.point.y := by
    rw [← numeratorMap]
    intro bad
    obtain ⟨r, hr, he⟩ := List.mem_map.mp bad
    have eq : q = r := injective q hq r (dySites (List.mem_toFinset.mpr hr)) he.symm
    exact haway (eq ▸ hr)
  have paired : ∀ q, q ∉ wireBlock base 2056 256 → b.basis q = a.basis q := by
    intro q hq
    by_cases used : q ∈ domain
    · rw [bBits q used, aBits q used]
      exact same (f q) (outside q used hq)
    · simp only [a, b, ECDSAAdd.Entrant.selInput, if_neg used]
  have halfLogical : regValue (wireBlock base 2056 256) b.basis = oddWord (Y / 2) := by
    rw [ECDSAAdd.Entrant.selRegMap f _ b.basis t.basis
      (fun q hq => bBits q (dySites (List.mem_toFinset.mpr hq))), numeratorMap]
    exact half
  have pw := P_spec a b m input (zero _ selectorG) (zero _ selectorS) phase paired halfLogical
  have trN := run_rename_pool f domain injective PN supN m b t rfl bBits
  have trO := run_rename_pool f domain injective PO supO m a s rfl aBits
  have tg : a.basis (base 2400) = s.basis L.core.generic := by rw [aBits _ gSite, controlMap]
  dsimp only at pw ⊢
  rw [tg] at pw
  refine ⟨trN.1.trans (pw.1.trans trO.1.symm), ?_, ?_⟩
  · rw [← numeratorMap]
    exact (ECDSAAdd.Entrant.selRegMap f _ (run PN m b).basis (run (renameProgram f PN) m t).basis
      (fun q hq => (trN.2 q (dySites (List.mem_toFinset.mpr hq))).symm)).symm.trans pw.2.1
  · intro q hq
    by_cases image : q ∈ domain.image f
    · obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp image
      have away : r ∉ wireBlock base 2056 256 := by
        intro mem
        apply hq
        rw [← numeratorMap]
        exact List.mem_map.mpr ⟨r, mem, rfl⟩
      rw [trN.2 r hr, pw.2.2 r away]
      by_cases e : r = pkP
      · subst e; simp [put, writeBit]
      · have ne : f r ≠ f pkP := fun h => e (injective r hr pkP pkD h)
        simp only [put, writeBit, Function.update_apply, if_neg e, if_neg ne]
        exact (trO.2 r hr).symm
    · have ne : q ≠ f pkP := fun h => image (h ▸ Finset.mem_image_of_mem _ pkD)
      rw [run_rename_pool_outside f domain PN supN m t q image]
      simp only [put, writeBit, Function.update_apply, if_neg ne]
      rw [run_rename_pool_outside f domain PO supO m s q image]
      exact same q hq
end ECDSAAdd.Entrant.OddOuterBridge

namespace ECDSAAdd.Entrant.StairPacket.WindowPointWord
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 Rolling1588Lifetime BalancedField
  ControlledPointLayout CompressedPointDialog ParityEven ParityXExitInverse23Kernel StairSemanticFinal
  Stair44Kernel Stair44PointMap Baselines StairConcreteAssembly
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
attribute [local irreducible] run wires measurementCount

def normalizedNC (k : Nat) := renameProgram outMap.symm (WindowKernelPrograms.multiplicationNC k)

theorem normSupportNC (mulSites : ∀ k, wires (WindowKernelPrograms.multiplicationNC k) ⊆ callerDomain) (k : Nat) :
    wires (normalizedNC k) ⊆ callerDomain :=
  rename_caller outMap.symm keep (WindowKernelPrograms.multiplicationNC k) (mulSites k)

theorem fullWordNC (mulSites : ∀ k, wires (WindowKernelPrograms.multiplicationNC k) ⊆ callerDomain)
    (exit : ∀ k, k < p → SqOddContract.ExitMatchesOddNC (normalizedNC k) k)
    (k X : Nat) (Y : Fp) (hk : k<p) (hp : 0<X) (hx : X<p) (s t : State) (m : List Bool)
    (sx : regValue layout.point.x s.basis=X) (sy : regValue layout.point.y s.basis=Y.val)
    (sc : regValue layout.dialogPool s.basis=0)
    (phase : t.phase = s.phase) (same : ∀ q, q ∉ layout.point.y → t.basis q = s.basis q)
    (half : regValue layout.point.y t.basis = EntryFuseOdd.oddWord (Y / 2)) :
    let C := FrontierEntry1591Callers.exit (WindowKernelPrograms.multiplicationNC k) layout
    let out := pullState outer (run C m t)
    let ref := put (run (FrontierEntry1591Callers.exit (kernelX k) layout) m s)
      (wireFn2 layout pkP) (s.basis layout.core.generic && decide (k<X))
    out.phase = ref.phase ∧ regValue layout.point.y out.basis = EntryFuseOdd.oddWord (Y * (X:Fp) / 2) ∧
      ∀ q, q ∉ layout.point.y → out.basis q = ref.basis q := by
  intro C
  rcases placement2 layout layout_widths layout_nodup with ⟨_,dx,dy,g,_,sg,ss,_⟩
  have pk : pkP∈callerDomain := by
    have a := E1QubitPlacement.sw_logical 724 (by unfold E1QubitPlacement.Rng; omega)
    exact logical_sub_caller (by simpa [E1QubitPlacement.sw,pkP] using a)
  have config := MappedCompressed.LaneA.laneLogical_config
  have above : History5.HistoryAbove base := by intro j hj; simp [base]
  have W := OddOuterBridge.wordTransferOddNC layout (wireFn2 layout) k callerDomain
    (wireFn2_injOn_caller layout layout_widths layout_nodup) dx dy g (sharedWork_caller layout layout_widths)
    sg ss divisor_caller numerator_caller generic_caller pk X Y s t m sx sy sc phase same half
    (normalizedNC k) (kernelX k) (normSupportNC mulSites k) ((kernelX_support k).trans logical_sub_caller)
    (fun a b records input hg hs hph hsame hval =>
      exit k hk config.1 above config.2.1 config.2.2 X Y hp hx a b records input hg hs hph hsame hval)
  have place : renameProgram (wireFn2 layout) (normalizedNC k)=renameProgram outer.symm C :=
    transport (wireFn2 layout) outMap.symm outer.symm (WindowKernelPrograms.multiplicationNC k) physInv
  have tc : regValue layout.dialogPool t.basis = 0 :=
    (regValue_congr _ _ _ (fun q hq => same q
      ((E1QubitPlacement.lay layout layout_widths layout_nodup q).2.1 hq).2)).trans sc
  have o : pullState outer.symm t=t := by
    have members : ∀ab∈earlyPairs,ab.1∈layout.dialogPool ∧ ab.2∈layout.dialogPool := by decide +kernel
    have f : pullState outer t=t := (clean_chain earlyPairs id t t (fun ab h =>
      ⟨(regValue_zero _ _).mp tc _ (members ab h).1,(regValue_zero _ _).mp tc _ (members ab h).2⟩)).mpr rfl
    have u := congrArg (pullState outer.symm) f
    rw [Stair44PlacedHead.unpull] at u; exact u.symm
  rw [place] at W
  have e := run_rename outer.symm outer.symm.injective C m t
  rw [o] at e
  have e2 := congrArg (pullState outer) (e.symm)
  have unp : ∀ st, pullState outer (pullState outer.symm st) = st := fun st =>
    State.extensionality _ _ rfl (funext fun q => by
      change st.basis (outer.symm (outer q)) = st.basis q
      rw [outer.symm_apply_apply])
  rw [unp] at e2
  simpa only [← e2] using W
end ECDSAAdd.Entrant.StairPacket.WindowPointWord

namespace ECDSAAdd.Entrant.StairPacket.WindowPointSecond
open Arithmetic MappedCompressed Secp256k1 BalancedField Baselines ControlledPointLayout
  CompressedPointDialog CompressedAllocation CompressedFieldSupport EntryFuse EntryFuseFinite FlagEntry FlagExit
  DirectSkywalk ParityUniform ParityEven ParityXExitInverse23Kernel ParityStageBothInverse23 A161Generic
  Stair44PointMap Stair44PlacedHead
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
attribute [local irreducible] run measurementCount fastConstAdd renameProgram wires
open Stair44PointSecond StairSemanticFinal

/-- Runs of a program that avoids register `r` on two states that agree off `r` agree off `r`. -/
theorem agreeOff_run (r : List Wire) (P : Program) (hP : ∀ q ∈ wires P, q ∉ r) {a b : State}
    (hph : a.phase = b.phase) (h : ∀ q, q ∉ r → a.basis q = b.basis q) (m : List Bool) :
    (run P m a).phase = (run P m b).phase ∧ ∀ q, q ∉ r → (run P m a).basis q = (run P m b).basis q := by
  have inc := Arithmetic.run_local_increment P a b m (fun q hq => h q (hP q hq))
  have hp : (run P m a).phase = (run P m b).phase := by
    have h1 := inc.1; rw [hph] at h1
    revert h1
    generalize (run P m a).phase = x
    generalize (run P m b).phase = y
    generalize b.phase = z
    cases x <;> cases y <;> cases z <;> decide
  refine ⟨hp, fun q hq => ?_⟩
  by_cases hp' : q ∈ wires P
  · exact inc.2 q hp'
  · rw [run_preserves_outside P m a q hp', run_preserves_outside P m b q hp']
    exact h q hq

theorem walkFirst_fix_numerator : ∀ q ∈ wireBlock base 2056 256, Stair44WalkMap.first q = q := by
  have h : (wireBlock base 2056 256).all (fun q => decide (Stair44WalkMap.first q = q)) = true := by decide +kernel
  intro q hq; exact of_decide_eq_true (List.all_eq_true.mp h q hq)

theorem phaseHost_fix_numerator : ∀ q ∈ wireBlock base 2056 256, Rolling1588Lifetime.phaseHost q = q :=
  OddStockLockstep.phaseHost_fix_fieldR

theorem perm_away (e : Equiv.Perm Wire) (fix : ∀ q ∈ wireBlock base 2056 256, e q = q)
    (r : Wire) (hr : r ∉ wireBlock base 2056 256) : e r ∉ wireBlock base 2056 256 := by
  intro h
  have h2 := fix _ h
  rw [e.injective h2] at h
  exact hr h

/-- The placed first tick never touches `layout.point.y`. -/
theorem tick_notY (mulSites : wires (WindowKernelPrograms.multiplication 0) ⊆ callerDomain) :
    ∀ q ∈ wires Stair44Splits.tick, q ∉ layout.point.y := by
  intro q hq hy
  have hq' : q ∈ wires (renameProgram (wireFn2 layout)
      (renameProgram Rolling1588Lifetime.phaseHost Stair44Kernel.firstR)) := by
    rw [← Stair44Splits.tick_eq] at hq; exact hq
  rw [renameProgram_support] at hq'
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq'
  have hdom : r ∈ callerDomain := by
    apply mulSites
    simp only [WindowKernelPrograms.multiplication, WindowKernelPrograms.mulBefore, WindowKernelPrograms.openWalk,
      Six505.rename_append, wires_append, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hr))))
  have hnum : r ∉ wireBlock base 2056 256 := by
    rw [renameProgram_support] at hr
    obtain ⟨r1, hr1, rfl⟩ := Finset.mem_image.mp hr
    rw [Stair44Kernel.firstR, renameProgram_support] at hr1
    obtain ⟨r0, hr0, rfl⟩ := Finset.mem_image.mp hr1
    have hpool : r0 ∈ skywalkPoolWires base := by
      apply List.mem_toFinset.mp
      apply ParityXExitInverse23Kernel.first_pool false
      simp only [Rolling1588.firstPhase, wires_append, Finset.mem_union]
      exact Or.inl (Or.inl hr0)
    exact perm_away _ phaseHost_fix_numerator _
      (perm_away _ walkFirst_fix_numerator _ (FrontierEntry1591Kernel.pool_away_numerator r0 hpool))
  rcases placement2 layout layout_widths layout_nodup with ⟨_, _, dy, _⟩
  rw [← dy] at hy
  obtain ⟨n, hn, he⟩ := List.mem_map.mp hy
  have := wireFn2_injOn_caller layout layout_widths layout_nodup n (numerator_caller (List.mem_toFinset.mpr hn)) r hdom he
  exact hnum (this ▸ hn)


theorem productCutNC (mulSites0 : wires (WindowKernelPrograms.multiplication 0) ⊆ callerDomain)
    (mulSites : ∀ k, wires (WindowKernelPrograms.multiplicationNC k) ⊆ callerDomain)
    (exit : ∀ k, k < p → SqOddContract.ExitMatchesOddNC (WindowPointWord.normalizedNC k) k)
    (cx X Y : Fp) (G : Bool) (origin : BasisState) (w v v' : State) (rm : List Bool)
    (values : PointDialogValues layout X Y G origin w.basis) (hp : 0<X.val)
    (eq : v=pullState integerFirst.symm (run (E1QubitPlacement.tickF layout) [] w))
    (hph : v'.phase = v.phase) (hout : ∀ q, q ∉ layout.point.y → v'.basis q = v.basis q)
    (hy : regValue layout.point.y v'.basis = EntryFuseOdd.oddWord (Y / 2)) :
    let F := E1QubitPlacement.tickF layout
    let d := pfx (measurementCount F) [] ++ rm
    let a := run (FrontierEntry1591Callers.exit (kernelX cx.val) layout) d w
    let out := pullState outer (run (WindowParityCaller.multiplyNC cx.val) rm v')
    out.phase = a.phase ∧ regValue layout.point.y out.basis = EntryFuseOdd.oddWord (Y * X / 2) ∧
      ∀ q, q ∉ layout.point.y → out.basis q = (put a (pkW layout) (G && decide (cx.val < X.val))).basis q := by
  intro F d a out
  let w' : State := ⟨w.phase, fun q => if q ∈ layout.point.y then v'.basis q else w.basis q⟩
  have w'same : ∀ q, q ∉ layout.point.y → w'.basis q = w.basis q := by
    intro q hq; simp only [w', if_neg hq]
  have w'y : regValue layout.point.y w'.basis = EntryFuseOdd.oddWord (Y / 2) :=
    (regValue_congr _ _ v'.basis (fun q hq => by simp only [w', if_pos hq])).trans hy
  have ww := WindowPointWord.fullWordNC mulSites exit cx.val X.val Y cx.isLt hp X.isLt w w' d
    values.x values.y values.clean rfl w'same w'y
  have dt : d = pfx (measurementCount Stair44Splits.tick) [] ++ rm :=
    congrArg (fun z => pfx z [] ++ rm) (renameProgram_counts _ _).2.symm
  have tickv : run Stair44Splits.tick [] w = v := by
    rw [show Stair44Splits.tick = renameProgram integerFirst F from rfl, eq]
    exact encodedTick w [] values.clean
  have tickv' : run Stair44Splits.tick [] w' = v' := by
    have ag := agreeOff_run layout.point.y Stair44Splits.tick (tick_notY mulSites0) (a := w') (b := w) rfl w'same []
    apply State.extensionality
    · rw [ag.1, tickv]; exact hph.symm
    · funext q
      by_cases hq : q ∈ layout.point.y
      · rw [run_preserves_outside _ [] w' q (fun hw => tick_notY mulSites0 q hw hq)]
        simp only [w', if_pos hq]
      · rw [ag.2 q hq, tickv, hout q hq]
  have hrun : run (FrontierEntry1591Callers.exit (WindowKernelPrograms.multiplicationNC cx.val) layout) d w' =
      run (WindowParityCaller.multiplyNC cx.val) rm v' := by
    rw [WindowKernelPrograms.mul_splitNC, dt, run_pre, tickv']
  have hX : ((X.val : Nat) : Fp) = X := ZMod.natCast_zmod_val X
  have hput_ph : ∀ (st : State) (q : Wire) (b : Bool), (put st q b).phase = st.phase := fun _ _ _ => rfl
  rcases ww with ⟨h1, h2, h3⟩
  have ha_eq : a = run (FrontierEntry1591Callers.exit (kernelX cx.val) layout) d w := rfl
  have hout_eq : out = pullState outer (run (WindowParityCaller.multiplyNC cx.val) rm v') := rfl
  rw [hrun, hput_ph, ← ha_eq, ← hout_eq] at h1
  rw [hrun, hX, ← hout_eq] at h2
  rw [hrun, values.generic, pk_wire, ← ha_eq, ← hout_eq] at h3
  exact ⟨h1, h2, h3⟩
end ECDSAAdd.Entrant.StairPacket.WindowPointSecond

namespace ECDSAAdd.Entrant.StairPacket.WindowPointSecond
open Arithmetic MappedCompressed Secp256k1 BalancedField Baselines ControlledPointLayout
  CompressedPointDialog CompressedAllocation CompressedFieldSupport EntryFuse EntryFuseFinite FlagEntry FlagExit
  DirectSkywalk ParityUniform ParityEven ParityXExitInverse23Kernel ParityStageBothInverse23 A161Generic
  Stair44PointMap Stair44PlacedHead
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
attribute [local irreducible] run measurementCount fastConstAdd
open Stair44PointSecond StairSemanticFinal

def secondNC (P : Program) (cy cx : Fp) := P ++ WindowParityCaller.multiplyNC cx.val ++
  encodeY (EntryFuseOdd.exitYAllOdd layout cy)

theorem actualNC (mulSites0 : wires (WindowKernelPrograms.multiplication 0) ⊆ callerDomain)
    (mulSites : ∀ k, wires (WindowKernelPrograms.multiplicationNC k) ⊆ callerDomain)
    (exit : ∀ k, k < p → SqOddContract.ExitMatchesOddNC (WindowPointWord.normalizedNC k) k)
    (P : Program) (k : Fp) (sq : SqOddContract.SquareOddNC P k)
    (cy cx X Y : Fp) (G : Bool) (origin : BasisState) (s s' : State)
    (v : PointDialogValues layout X Y G origin s.basis)
    (hph : s'.phase = s.phase) (hout : ∀ q, q ∉ layout.point.y → s'.basis q = s.basis q)
    (hy : regValue layout.point.y s'.basis = EntryFuseOdd.oddWord (Y / 2))
    (hx : X-(if G then Y*Y else 0)+(if G then (SquareCarryLoan719BF.K:Fp) else 0)+(if G then k else 0)≠0)
    (m : List Bool) : ∃ n,run (secondNC P cy cx) m s'=pullState outer.symm (run (secondStageN layout k cy cx) n s) := by
  let square := Stair44Square.program k
  let mul := WindowParityCaller.multiplyNC cx.val
  let A := SquareCarryLoan719BF.program layout ++ fastConstAdd layout layout.point.x k
  let Z := X-(if G then Y*Y else 0)+(if G then (SquareCarryLoan719BF.K:Fp) else 0)
  let X' := Z+(if G then k else 0)
  obtain ⟨w,ew⟩ : ∃z : State, run A [] s=z := ⟨_,rfl⟩
  let F := E1QubitPlacement.tickF layout
  let u := run F [] w
  let sm := m.take (measurementCount P)
  let tail := m.drop (measurementCount P)
  let rm := tail.take (measurementCount mul)
  let ym := tail.drop (measurementCount mul)
  let d := pfx (measurementCount F) [] ++ rm
  obtain ⟨plainOut,ep⟩ : ∃z : State,run (FrontierEntry1591Callers.exit (kernelX cx.val) layout) d w=z := ⟨_,rfl⟩
  let flag := G && decide (cx.val<X'.val)
  let oldSq := squareEntry layout k
  let oldMul := restXXN layout cx.val
  have sqA := SquareCarryLoan719BF.step layout layout_widths layout_nodup X Y G origin
  have add := fastStep_addX layout layout_widths layout_nodup Z Y G origin k
  have vw : PointDialogValues layout X' Y G origin w.basis := by
    rw [←ew];exact ((sqA.seq add) s [] v).2
  have hp : 0<X'.val := Nat.pos_of_ne_zero (fun eq => hx ((ZMod.val_eq_zero X').mp eq))
  have core : run oldSq [] s=u := stockCut k X Y G origin s w v ew
  have realSquare : run square sm s=pullState integerFirst.symm u := squareCut k X Y G origin s w sm v ew X'.val vw.x X'.isLt vw.clean
  have sqo := sq X Y G origin s s' sm v hph hout hy
  have nw : (pullState outer (run mul rm (run P sm s'))).phase = plainOut.phase ∧
      regValue layout.point.y (pullState outer (run mul rm (run P sm s'))).basis = EntryFuseOdd.oddWord (Y * X' / 2) ∧
      ∀ q, q ∉ layout.point.y → (pullState outer (run mul rm (run P sm s'))).basis q = (put plainOut (pkW layout) flag).basis q := by
    rw [←ep]
    exact productCutNC mulSites0 mulSites exit cx X' Y G origin w (run square sm s) (run P sm s') rm vw hp realSquare
      sqo.1 sqo.2.2 sqo.2.1
  have o := exitX_correct layout layout_widths layout_nodup cx.val cx.isLt X'.val Y.val X'.isLt hp Y.isLt
    w d vw.x vw.y vw.clean
  rw [ep] at o
  have oc : regValue layout.dialogPool plainOut.basis=0 := (regValue_congr _ _ _ (fun q hq =>
    o.2.2.2 q (((E1QubitPlacement.lay layout layout_widths layout_nodup q).2.1 hq).2)
      (((E1QubitPlacement.lay layout layout_widths layout_nodup q).2.1 hq).1))).trans vw.clean
  have oy : regValue layout.point.y plainOut.basis=centerWord ((Y*X')/2) := by simpa only [ZMod.natCast_zmod_val] using o.2.1
  have stock := rest_pw layout layout_widths layout_nodup k cx X Y G origin s v hx [] rm
  have oldRest : run (restXX layout cx.val) rm (run oldSq [] s)=plainOut := by
    rw [←ep,exit_splitX,show d=pfx (measurementCount F) []++rm from rfl,run_pre,core]
  rw [oldRest] at stock
  let actual := run mul rm (run P sm s')
  have final := OddOuterBridge.pointSecond_rejoin_odd ((Y*X')/2) cy plainOut actual ym flag oy oc nw.1 nw.2.1 nw.2.2
  refine ⟨pfx (measurementCount oldSq) [] ++ (pfx (measurementCount oldMul) rm ++ ym),?_⟩
  change run ((P++mul)++_) m s'=pullState outer.symm (run ((oldSq++oldMul)++_) _ s)
  rw [tripleRun P mul,chosenRun oldSq oldMul,stock]
  exact final
end ECDSAAdd.Entrant.StairPacket.WindowPointSecond

namespace ECDSAAdd.Entrant.StairPacket.WindowReleaseProof
open Arithmetic MappedCompressed Secp256k1 StairSemanticFinal StairConcreteAssembly Rolling1588Lifetime
set_option maxRecDepth 17000
set_option maxHeartbeats 3500000
attribute [local irreducible] wires renameProgram

theorem rename_wires_mono (f : Wire → Wire) {P Q : Program} (h : wires P ⊆ wires Q) :
    wires (renameProgram f P) ⊆ wires (renameProgram f Q) := by
  rw [renameProgram_support, renameProgram_support]
  exact Finset.image_subset_image h

theorem exitFieldHostedNC_sub :
    wires (WindowParityCaller.exitFieldHostedNC checkpointPrimitives) ⊆
      wires (WindowParityCaller.exitFieldHosted checkpointPrimitives) := by
  have hHead : wires (WindowParityCaller.exitHeadPrefixOddNC OddFullPass.P1LifeLoan.hostPlan1542) ⊆
      wires (OddFullPass.P1LifeLoan.exitHeadPrefixOdd OddFullPass.P1LifeLoan.hostPlan1542) := by
    have e : OddFullPass.P1LifeLoan.exitHeadPrefixOdd OddFullPass.P1LifeLoan.hostPlan1542 =
        OddFullPass.HalfConvertOdd.center760OddLoan ++
          WindowParityCaller.exitHeadPrefixOddNC OddFullPass.P1LifeLoan.hostPlan1542 := by
      simp only [OddFullPass.P1LifeLoan.exitHeadPrefixOdd, WindowParityCaller.exitHeadPrefixOddNC, List.append_assoc]
    rw [e, wires_append]
    exact Finset.subset_union_right
  have hLow : wires (WindowParityCaller.exitLowPrefixOddNC OddFullPass.P1LifeLoan.hostPlan1542) ⊆
      wires (OddFullPass.P1LifeLoan.exitLowPrefixOdd OddFullPass.P1LifeLoan.hostPlan1542) := by
    simp only [WindowParityCaller.exitLowPrefixOddNC, OddFullPass.P1LifeLoan.exitLowPrefixOdd, wires_append]
    exact Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _)
      (rename_wires_mono _ hHead)) (Finset.Subset.refl _)
  have hF : wires (StairSchedule.fieldRename (WindowParityCaller.exitLowPrefixOddNC OddFullPass.P1LifeLoan.hostPlan1542)) ⊆
      wires (StairSchedule.fieldRename (OddFullPass.P1LifeLoan.exitLowPrefixOdd OddFullPass.P1LifeLoan.hostPlan1542)) := by
    rw [StairField13V3.fieldRename_eq, StairField13V3.fieldRename_eq]
    exact rename_wires_mono _ hLow
  simp only [WindowParityCaller.exitFieldHostedNC, WindowParityCaller.exitFieldHosted, wires_append]
  exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union
    (Finset.union_subset_union (Finset.Subset.refl _) hF) (Finset.Subset.refl _)) (Finset.Subset.refl _))
    (Finset.Subset.refl _)

theorem multiplicationNC_sites (k : Nat) : wires (WindowKernelPrograms.multiplicationNC k) ⊆ callerDomain := by
  refine Finset.Subset.trans ?_ (multiplication k ExteriorCaller.exitFieldHosted_corrected)
  simp only [WindowKernelPrograms.multiplicationNC, WindowKernelPrograms.multiplication,
    WindowKernelPrograms.mulBeforeNC, WindowKernelPrograms.mulBefore, wires_append]
  exact Finset.union_subset_union (Finset.union_subset_union (Finset.union_subset_union (Finset.Subset.refl _)
    exitFieldHostedNC_sub) (Finset.Subset.refl _)) (Finset.Subset.refl _)
end ECDSAAdd.Entrant.StairPacket.WindowReleaseProof

namespace ECDSAAdd.Entrant.StairPacket.WindowGeneric
open Arithmetic MappedCompressed Secp256k1 BalancedField Baselines ControlledPointLayout
  CompressedPointDialog CompressedAllocation CompressedFieldSupport EntryFuse EntryFuseFinite FlagEntry FlagExit
  DirectSkywalk ParityUniform ParityEven ParityXExitInverse23Kernel ParityStageBothInverse23 A161Generic
  Stair44PointMap Stair44PlacedHead
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000
attribute [local irreducible] run measurementCount
open StairSemanticFinal

/-- Kernel and square contracts of the circuit without the two field converters. -/
structure ContractsNC : Prop where
  mulSites0 : wires (WindowKernelPrograms.multiplication 0) ⊆ callerDomain
  mulSites : ∀ k, wires (WindowKernelPrograms.multiplicationNC k) ⊆ callerDomain
  enter : SqOddContract.EntryCorrectOddNC WindowKernelPrograms.divisionNC
  exit : ∀ k, k < p → SqOddContract.ExitMatchesOddNC
    (renameProgram Stair44Kernel.outMap.symm (WindowKernelPrograms.multiplicationNC k)) k
  square : ∀ k, SqOddContract.SquareOddNC (WindowParityCaller.squareNC k) k

theorem generic_eqDNC (K : ContractsNC) (cx cy X Y : Fp) (G : Bool) (s : State) (e : Bool)
    (hv : PointDialogValues layout X Y G s.basis s.basis)
    (he : e=(if s.basis layout.core.generic then decide (EntryFuseArithmetic.prime ≤ X.val+(-cx).val) else false))
    (hg : pkW layout≠layout.core.generic)
    (hx1 : X+(if G then -cx else 0)≠0)
    (hx2 : (X+(if G then -cx else 0))-
      (if G then ((Y+(if G then -cy else 0))/(X+(if G then -cx else 0)))*
        ((Y+(if G then -cy else 0))/(X+(if G then -cx else 0))) else 0)+
      (if G then (SquareCarryLoan719BF.K:Fp) else 0)+(if G then ReflectionE1.correction cx else 0)≠0)
    (m : List Bool) : ∃ m',run (WindowParityCaller.generic cx cy) m (pullState outer.symm (put s (pkW layout) e))=
      pullState outer.symm (run (genericN layout cx cy) m' (put s (pkW layout) e)) := by
  subst e
  let H := WindowPointDivision.partNC cx cy
  let H0 := (entryYAll layout (-cy) ++ entryXNew layout (pkW layout) (-cx)) ++ restEntry layout
  let flag := if s.basis layout.core.generic then decide (EntryFuseArithmetic.prime ≤ X.val+(-cx).val) else false
  let s0 := put s (pkW layout) flag
  let s1 := run H0 [] s0
  have hv0 := entryStageAll_step layout layout_widths layout_nodup X Y (-cx) (-cy) G s.basis hx1
    s (padE layout cy cx []) hv
  rw [←(head_pad layout layout_widths layout_nodup cx cy X Y s hv.x hv.y hv.clean hg).run_eq []] at hv0
  have hv1 := WindowPointDivision.stageNC K.enter cx cy X Y G s (m.take (measurementCount H)) hv hx1
  have ag := SqOddContract.agree_of_valuesOdd hv1 hv0
  obtain ⟨n,hn⟩ := WindowPointSecond.actualNC K.mulSites0 K.mulSites K.exit
    (WindowParityCaller.squareNC (ReflectionE1.correction cx)) (ReflectionE1.correction cx) (K.square _)
    cy cx _ _ G s.basis s1 _ hv0.2 ag.1 ag.2.1 ag.2.2 hx2 (m.drop (measurementCount H))
  refine ⟨pfx (measurementCount H0) []++n,?_⟩
  have structureEq : WindowParityCaller.generic cx cy=H++WindowPointSecond.secondNC
      (WindowParityCaller.squareNC (ReflectionE1.correction cx)) cy cx := by
    simp only [H,WindowPointDivision.partNC,WindowPointSecond.secondNC,WindowParityCaller.generic,WindowParityCaller.genericNC,
      Stair44PlacedHead.routed,OddOuterBridge.routedOdd,List.append_assoc]
  rw [structureEq,run_append,genericN,run_pre]
  exact hn

theorem certificateNC (K : ContractsNC) :
    Challenge.Certificate WindowParityRelease.entryNC WindowParityRelease.boundsNC :=
  WindowPointCertificate.certificate (generic_eqDNC K)
end ECDSAAdd.Entrant.StairPacket.WindowGeneric

end
-- ==== end: outer chain ====

section

namespace ECDSAAdd.Entrant.Point1541Stock

def entry : Challenge.Entry := StairPacket.WindowParityRelease.entryNC
def bounds : Challenge.Bounds := StairPacket.WindowParityRelease.boundsNC
theorem certificate : Challenge.Certificate entry bounds :=
  StairPacket.WindowGeneric.certificateNC
    ⟨StairPacket.WindowReleaseProof.multiplication 0 StairPacket.ExteriorCaller.exitFieldHosted_corrected,
     StairPacket.WindowReleaseProof.multiplicationNC_sites,
     StairPacket.WindowKernelReplay.division_oddNC StairPacket.ExteriorDivReady.entryOddNC,
     StairPacket.WindowKernelReplay.multiplication_oddNC StairPacket.WindowExitReady.exitOddNC,
     StairPacket.WindowParityCaller.squareNC_correct⟩

end ECDSAAdd.Entrant.Point1541Stock

end

section

/- Point assembly SHA-256 dfce0465efddcf129b85b28ebde24cfda8c426d24444e504e6106a475a714711.
   Reverse-21 Main SHA-256 69a8daaed1afdd5c972b4a94b0f6ccd9c39c757d751a555d77c3a48345b3ee35. -/

set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.WidthTerminal45Endpoints

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 BalancedField BalancedCircuit
open StairLoan StairEndpointLoan44 DecoderBiasReuse CompareDecoder
open OddFullPass.CompareDecoderOdd

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
attribute [local irreducible] run wires measurementCount window760Odd0

section Division

def divRoles : List Wire := StairBoundaryLoan.exclusiveHoles ++ [base 696]
def divHosts : List Wire := rHosts44 ++ [fixedLayout.R 57]

def divWindow : Program := rebindMany divRoles divHosts window760Odd0

def divCell : Program := k5PreOdd ++ (divWindow ++ k5SufOdd)
def divEndpoint : Program := CompareDecoder.BoundaryLoan.k5Wrap divCell

theorem extra_in_carry : base 696 ∈ fixedLayout.carry := by decide +kernel

theorem role_in_carry (q : Wire) (hq : q ∈ divRoles) : q ∈ fixedLayout.carry := by
  simp only [divRoles, List.mem_append, List.mem_singleton] at hq
  rcases hq with h | rfl
  · exact CompareDecoder.BoundaryLoan.Inclusion.holes_in_carry q h
  · exact extra_in_carry

theorem host57_away : fixedLayout.R 57 ∉ wires window760Odd0 := by
  have scan : StairWireCheck.allSites (fun q => q != fixedLayout.R 57)
      window760Odd0 = true := by decide +kernel
  intro used
  have hit := StairWireCheck.allSites_sound _ _ scan _ used
  simp at hit

theorem carry_away_from_mask (q : Wire) (hq : q ∈ fixedLayout.carry) :
    q ≠ fixedLayout.sigma ∧ q ≠ fixedLayout.h ∧
      q ∉ (List.range 13).map fixedLayout.R := by
  let ok := fun w => decide (w ≠ fixedLayout.sigma ∧ w ≠ fixedLayout.h ∧
    w ∉ (List.range 13).map fixedLayout.R)
  have scan : fixedLayout.carry.all ok = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp scan q hq)

/-- The premises are the existing `her.cleared`, `hw_carry` and
`window760Odd0_correct` at the stock cell's comparison cut. -/
theorem divWindow_run_eq (w : State) (m : List Bool)
    (erased : ∀ i, i < 243 → w.basis (fixedLayout.R (13 + i)) = false)
    (carry : ∀ q ∈ fixedLayout.carry, w.basis q = false)
    (window : run (window760Odd0 ++ [.X fixedLayout.sigma]) m w =
      ⟨w.phase, maskBasis ((List.range 13).map fixedLayout.R)
        (writeBit w.basis fixedLayout.h false)⟩) :
    run divWindow m w =
      run (rebindMany StairBoundaryLoan.exclusiveHoles rHosts44 window760Odd0) m w := by
  have roleStart : ∀ q ∈ divRoles, w.basis q = false :=
    fun q hq => carry q (role_in_carry q hq)
  have hostStart : ∀ q ∈ divHosts, w.basis q = false := by
    intro q hq
    simp only [divHosts, List.mem_append, List.mem_singleton] at hq
    rcases hq with h | rfl
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      have bounds := List.mem_range'_1.mp hi
      simpa only [show 13 + (i - 13) = i by omega] using erased (i - 13) (by omega)
    · exact erased 44 (by decide)
  have roleEnd : ∀ q ∈ divRoles, (run window760Odd0 m w).basis q = false := by
    intro q hq
    obtain ⟨hs, hh, hm⟩ := carry_away_from_mask q (role_in_carry q hq)
    rw [run_append, run_take, BalancedCleanupOffset.x_run] at window
    have obs := congrArg (fun u : State => u.basis q) window
    simp only [writeBit, Function.update_of_ne hs, Function.update_of_ne hh, maskBasis, if_neg hm] at obs
    exact obs.trans (roleStart q hq)
  have hostEnd : ∀ q ∈ divHosts, (run window760Odd0 m w).basis q = false := by
    intro q hq
    have fresh : q ∉ wires window760Odd0 := by
      simp only [divHosts, List.mem_append, List.mem_singleton] at hq
      rcases hq with h | rfl
      · exact rHosts44_disjoint.2 q h
      · exact host57_away
    exact (run_preserves_outside _ m w q fresh).trans (hostStart q hq)
  have newer := rebindMany_run divRoles divHosts window760Odd0 w m
    (fun q hq => (List.mem_append.mp hq).elim (roleStart q) (hostStart q))
    (fun q hq => (List.mem_append.mp hq).elim (roleEnd q) (hostEnd q))
  have older := window760OddLoan_run_eq w m
    (fun q hq => roleStart q (List.mem_append_left _ hq))
    (fun q hq => hostStart q (List.mem_append_left _ hq))
    (fun q hq => roleEnd q (List.mem_append_left _ hq))
  exact newer.trans older.symm

theorem divWindow_counts :
    toffoliCount divWindow =
      toffoliCount (rebindMany StairBoundaryLoan.exclusiveHoles rHosts44 window760Odd0) ∧
    measurementCount divWindow =
      measurementCount (rebindMany StairBoundaryLoan.exclusiveHoles rHosts44 window760Odd0) := by
  have a := rebindMany_counts divRoles divHosts window760Odd0
  have b := rebindMany_counts StairBoundaryLoan.exclusiveHoles rHosts44 window760Odd0
  exact ⟨a.1.trans b.1.symm, a.2.trans b.2.symm⟩

/-- Scopes the stock decoder admission facts to the gate list that produces them. -/
theorem divCell_run_eq (s : State) (m : List Bool)
    (erased : ∀ i, i < 243 → (run k5PreOdd m s).basis (fixedLayout.R (13 + i)) = false)
    (carry : ∀ q ∈ fixedLayout.carry, (run k5PreOdd m s).basis q = false)
    (window : ∀ n, run (window760Odd0 ++ [.X fixedLayout.sigma]) n (run k5PreOdd m s) =
      ⟨(run k5PreOdd m s).phase, maskBasis ((List.range 13).map fixedLayout.R)
        (writeBit (run k5PreOdd m s).basis fixedLayout.h false)⟩) :
    run divCell m s = run cellDecoderOddLoan m s := by
  simp only [divCell, cellDecoderOddLoan_k5, List.append_assoc, run_append, run_take,
    divWindow_counts.2]
  rw [divWindow_run_eq _ _ erased carry (window _), run_take]

end Division

section Multiplication

abbrev L := StairEndpointLoan44.endpointL
def mulRoles : List Wire := StairEndpointLoan44.roles44 ++ [base 696]
def rebase : Program := signComplement L.ymsb L.r
def bits := mappedConstant (some L.parity) 256 p
def mulCore : Program :=
  mappedSubLoan 45 mulRoles bits L.r (L.carry.take 255) L.one
def mulCorrection : Program := rebase ++ mulCore ++ rebase

def mulBefore : Program :=
  OddFullPass.InverseTailCOdd.decisionOddLoan44 L ++ OddFullPass.InverseTailCOdd.rawOddLoan44 L
def mulAfter : Program :=
  [.CX L.r0 L.parity, .CX (L.ylow.headD L.ymsb) L.parity, .CX L.sign L.parity]
def mulTail : Program := mulBefore ++ (mulCorrection ++ mulAfter)

def mulHalf : Program :=
  [.X L.sign] ++ renameProgram (InverseTailC.borrowSwap L) mulTail ++ [.X L.sign]

def mulEndpoint : Program :=
  renameProgram (Equiv.swap (base 760) (base 717))
    (renameProgram (shifted Placement5.pi0)
      (ControlLoan1589.loanWindow (base 510) (base 2409) (base 719)
        (mulHalf ++ List.replicate 256 (Instr.measureX (base 512) [] []))))

theorem tail45 (q : Wire) (hq : q ∈ mulRoles.take 45) :
    q ∈ (L.carry.take 255).drop 46 := by
  have scan : (mulRoles.take 45).all
      (fun w => (StairLoan.maskOf ((L.carry.take 255).drop 46)).testBit w) = true := by
    decide +kernel
  exact StairLoan.mem_of_maskOf (List.all_eq_true.mp scan q hq)

/-- The same correction on the clean pre-correction state, for independent tapes. -/
theorem mulCorrection_run_eq (s : State) (m n : List Bool)
    (clean : ∀ q ∈ L.carry.take 255, s.basis q = false) :
    run mulCorrection m s = run (StairEndpointLoan44.correctionLoan44 L) n s := by
  have hn := Rolling1588Lifetime.half_ports_nodup
  have rND : L.r.Nodup := (List.nodup_append'.mp (InverseTailC.yrND hn)).2.1
  have yAway : L.ymsb ∉ L.r := InverseTailC.ysignAwayR hn
  have first := signComplement_correct L.ymsb L.r rND yAway s []
  have off : (L.carry.take 255).all (fun q => decide (q ∉ L.r)) = true := by decide +kernel
  have cleanU : ∀ q ∈ L.carry.take 255, (run rebase [] s).basis q = false :=
    fun q hq => (first.2.1 q (of_decide_eq_true (List.all_eq_true.mp off q hq))).trans (clean q hq)
  have nd : (L.one :: (L.r ++ L.carry.take 255)).Nodup :=
    PeakNodup.nodup_of_mask _ (by decide +kernel)
  have away : ∀ q ∈ mappedWires bits, q ∉ L.one :: (L.r ++ L.carry.take 255) := by
    intro q hq
    have h := mappedConstant_wires (some L.parity) 256 p q hq
    simp only [Option.mem_some_iff] at h
    subst q
    decide +kernel
  have zero : measurementCount rebase = 0 := (signComplement_counts L.ymsb L.r).2
  have middle : ∀ x y, run mulCore x (run rebase [] s) =
      run (mappedSub bits L.r (L.carry.take 255) L.one) y (run rebase [] s) :=
    fun x y => mappedSubLoan_run_eq 45 mulRoles bits L.r (L.carry.take 255) L.one
      (run rebase [] s) x y nd away (by decide +kernel) (by decide +kernel)
      (by decide +kernel) cleanU tail45
  have eq : run mulCorrection m s = run (InverseTailC.correction L) [] s :=
    StairLoan.run_sandwich_independent rebase mulCore _ rebase s m [] zero middle
      (fun x y => FifthCarry.no_records rebase zero _ x y)
  exact eq.trans (StairEndpointLoan44.correctionLoan44_run_eq s n [] clean).symm

/-- Use the actual stock decision and raw prefix to obtain the clean carries,
and do not pass the new correction's extra record to the stock suffix. -/
theorem mulTail_run_eq (s : State) (m : List Bool)
    (clean : ∀ q ∈ L.carry.take 255, (run mulBefore m s).basis q = false) :
    run mulTail m s = run (OddFullPass.InverseTailCOdd.tailProgramOddLoan44 L) m s := by
  have shape : OddFullPass.InverseTailCOdd.tailProgramOddLoan44 L =
      mulBefore ++ (StairEndpointLoan44.correctionLoan44 L ++ mulAfter) := by
    simp only [OddFullPass.InverseTailCOdd.tailProgramOddLoan44, mulBefore, mulAfter, List.append_assoc]
  have middle := mulCorrection_run_eq (run mulBefore m s)
    (m.drop (measurementCount mulBefore)) (m.drop (measurementCount mulBefore)) clean
  simp only [mulTail, shape, run_append, run_take]
  rw [middle]
  exact FifthCarry.no_records mulAfter (by simp [mulAfter, measurementCount]) _ _ _

theorem mulCorrection_counts :
    toffoliCount mulCorrection = toffoliCount (StairEndpointLoan44.correctionLoan44 L) + 1 ∧
    measurementCount mulCorrection = measurementCount (StairEndpointLoan44.correctionLoan44 L) + 1 := by
  have fresh := mappedSubLoan_counts 45 mulRoles bits L.r (L.carry.take 255) L.one
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have stock := mappedSubLoan_counts 44 StairEndpointLoan44.roles44 bits L.r (L.carry.take 255) L.one
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have shape : StairEndpointLoan44.correctionLoan44 L =
      rebase ++ mappedSubLoan 44 StairEndpointLoan44.roles44 bits L.r (L.carry.take 255) L.one ++ rebase := rfl
  rw [shape]
  simp only [mulCorrection, mulCore, toffoliCount_append, measurementCount_append]
  exact ⟨by omega, by omega⟩

end Multiplication

end ECDSAAdd.Entrant.WidthTerminal45Endpoints
namespace ECDSAAdd.Entrant.WidthTerminal45

open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1 BalancedField BalancedCircuit
open StairPacket StairLoan
open OddFullPass.P1LifeLoan (p1Seed prepareCompare exposure)
open ECDSAAdd.Entrant.OddFullPassBridge (basePacketWith)
open ECDSAAdd.Entrant.OddFullPassBridge (packet_with_cut_frame)

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
attribute [local irreducible] run wires measurementCount

abbrev L := Q6EndpointCell.ports base (base 2409)

def shortRoles : List Wire := retiredRoles.take 38 ++ [base 696]

def compactShort (d : Bool) : Program :=
  rebindMany (LiteralTop.Bank.moved 44) (LiteralTop.Bank.hosts 44)
    (emitLoan 39 shortRoles (LiteralTop.lower d) (LiteralTop.smallTop d)) ++ [.X (L.low.getD 2 0)]

def half (d : Bool) : Program :=
  let s : Program := [.X (base 2409)]
  let ready := BalancedCleanup.prepareSign L.toLayout
  let short := Q6LifetimeResearch.move (base 760) L.rmsb (compactShort d)
  let compare := prepareCompare L ++ exposure L ++ OddFullPass.P1LifeLoan.compareBlockLoan 45 d L ++
    (exposure L).reverse ++ (prepareCompare L).reverse
  let body := if d then
      p1Seed L ++ OddFullPass.P1LifeLoan.rawAddLoan 45 L ++ OneReuse.newPrepare L ++
        rotateRight (BalancedCircuit.rawTarget L) ++ OddFullPass.P1LifeLoan.foldLoan 45 L ++
        ready ++ BiasedCircuit.flipBias L ++ compare ++ short ++ ready.reverse
    else
      ready ++ short ++ compare ++ BiasedInverse.unbiasView L ++
        OddFullPass.P1LifeLoan.unfoldLoan 45 L ++ rotateLeft (BalancedCircuit.rawTarget L) ++
        [.CX L.parity L.r0] ++ OddFullPass.P1LifeLoan.rawSubLoan 45 L
  s ++ body ++ s

def packetWith (d : Bool) (P : Program) (k : Nat) : Program :=
  renameProgram (shifted (Placement5.pi k)) (basePacketWith d P k)

def groupWith (d : Bool) (P : Program) : Program := PacketSequence.program d (packetWith d P) 100 2
def group (d : Bool) : Program := groupWith d (half d)
def stockGroup (d : Bool) : Program := OddFullPass.P1LifeLoan.groups d 44 100 2

abbrev Frame := RouteA.Rolling1588.CutFrame P1Life.oddWord P1Life.oddWord

section PacketSupport

attribute [local irreducible] Rolling1588.cell Rolling1588.onPacket RouteA.Rolling1588.cellWith

theorem packet_support (d : Bool) (P : Program) (k : Nat)
    (support : RouteA.Rolling1588.HalfSupport P) :
    wires (basePacketWith d P k) ⊆ wires (Rolling1588.basePacket d k) := by
  let appendSub := StairLoanGroupSupport.append_sub
  cases d
  · have cell := StairLoanGroupSupport.c45_oddCell_sub_false P support k
    simp only [basePacketWith, Rolling1588.basePacket, Bool.false_eq_true, if_false]
    refine appendSub _ _ _ _ (appendSub _ _ _ _ (Finset.Subset.refl _) ?_) (Finset.Subset.refl _)
    exact appendSub _ _ _ _ (appendSub _ _ _ _ (appendSub _ _ _ _ (appendSub _ _ _ _
      (appendSub _ _ _ _ (appendSub _ _ _ _ (cell 4 2) (Finset.Subset.refl _)) (cell 3 2)) (cell 4 2))
      (Finset.Subset.refl _)) (cell 4 2)) (cell 3 2)
  · have cell := StairLoanGroupSupport.c45_oddCell_sub P support k
    simp only [basePacketWith, Rolling1588.basePacket, if_true]
    refine appendSub _ _ _ _ (appendSub _ _ _ _ (Finset.Subset.refl _) ?_) (Finset.Subset.refl _)
    exact appendSub _ _ _ _ (appendSub _ _ _ _ (appendSub _ _ _ _ (appendSub _ _ _ _
      (appendSub _ _ _ _ (appendSub _ _ _ _ (cell 3 2) (cell 4 2)) (Finset.Subset.refl _)) (cell 4 2)) (cell 3 2))
      (Finset.Subset.refl _)) (cell 4 2)

end PacketSupport

theorem group_frame (d : Bool) (P : Program)
    (law : RouteA.Rolling1588.HalfLaw P d P1Life.oddWord P1Life.oddWord)
    (support : RouteA.Rolling1588.HalfSupport P)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enable : origin (base 2400) = true) (X Y : Fp) :
    Rolling1588.StateTriple (Frame (if d then 100 else 102) origin X Y) (groupWith d P)
      (fun state => let V := Replay5.groupsPayload d origin 100 2 (X, Y)
        Frame (if d then 102 else 100) origin V.1 V.2 state) :=
  RouteA.Rolling1588.route_cut_sequence_frame d (packetWith d P)
    (fun k V => CompressedFieldSupport.directionalPayload (!d)
      (mixedTranscriptControls origin (base 2400) (Replay5.letters k)) V)
    (fun k (V : Fp × Fp) => Frame k origin V.1 V.2) 102
    (fun k lo hi V => packet_with_cut_frame P d law support k lo hi (packet_support d P k support)
      origin ctx enable V.1 V.2)
    100 2 (by decide) (by decide) (X, Y)

theorem group_run_eq (d : Bool) (P : Program)
    (law : RouteA.Rolling1588.HalfLaw P d P1Life.oddWord P1Life.oddWord)
    (support : RouteA.Rolling1588.HalfSupport P)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enable : origin (base 2400) = true) (X Y : Fp)
    (s : State) (m n : List Bool) (frame : Frame (if d then 100 else 102) origin X Y s) :
    run (groupWith d P) m s = run (stockGroup d) n s := by
  have fresh := group_frame d P law support origin ctx enable X Y s m frame
  have old := OddFullPassBridge.groups_oddLoan_cut_frame 44 d (by decide)
    100 2 (by decide) (by decide) origin ctx enable X Y s n frame
  exact State.extensionality _ _ (fresh.1.trans old.1.symm)
    (WindowFieldView.cutFrame_basis_unique _ _ _ _ _ _ _ fresh.2 old.2)

/-- Retain both blocks' actual tape splits, even if the new block consumes
more records. The second equation uses the common state after the first. -/
theorem run_chain_eq {A B C D : Program} {s : State} (m n : List Bool)
    (first : run A (m.take (measurementCount A)) s = run B (n.take (measurementCount B)) s)
    (next : run C (m.drop (measurementCount A)) (run B (n.take (measurementCount B)) s) =
      run D (n.drop (measurementCount B)) (run B (n.take (measurementCount B)) s)) :
    run (A ++ C) m s = run (B ++ D) n s := by
  rw [run_append, run_append, first, next]

abbrev endpointSwap := Equiv.swap (base 760) (base 717)
abbrev packetMap := shifted Placement5.pi0
abbrev carrySwap := Equiv.swap (base 719) (base 510)
def endpointPrefix : Program := [.CX (base 510) (base 2409), .CX (base 2409) (base 510)]
def endpointSuffix : Program := [.CX (base 2409) (base 510), .measureX (base 2409) [] [.Z (base 510)]]
def padding (n : Nat) : Program := List.replicate n (.measureX (base 512) [] [])

def endpointInput (s : State) : State :=
  pullState carrySwap (run endpointPrefix [] (pullState packetMap (pullState endpointSwap s)))

def endpointWrap (n : Nat) (P : Program) : Program :=
  renameProgram endpointSwap (renameProgram packetMap
    (ControlLoan1589.loanWindow (base 510) (base 2409) (base 719) (P ++ padding n)))

theorem perm_run_eq (f : Equiv.Perm Wire) {P Q : Program}
    (m n : List Bool) (s : State) (eq : run P m (pullState f s) = run Q n (pullState f s)) :
    run (renameProgram f P) m s = run (renameProgram f Q) n s := by
  apply MappedCompressed.pullState_perm_injective f
  rw [run_rename f f.injective P m s, run_rename f f.injective Q n s, eq]

/-- Division uses 507 padding records and multiplication uses 256. Retape
the changed body, then preserve the input tape of the final selector reset. -/
theorem endpointWrap_run_eq {P Q : Program} (pad : Nat) (s : State) (m : List Bool)
    (body : ∀ t, ∃ u, run P t (endpointInput s) = run Q u (endpointInput s)) :
    ∃ n, run (endpointWrap pad P) m s = run (endpointWrap pad Q) n s := by
  let v := pullState packetMap (pullState endpointSwap s)
  have middle (t : List Bool) :
      ∃ u, run (renameProgram carrySwap (P ++ padding pad)) t (run endpointPrefix [] v) =
        run (renameProgram carrySwap (Q ++ padding pad)) u (run endpointPrefix [] v) := by
    obtain ⟨u, eq⟩ := body (t.take (measurementCount P))
    obtain ⟨n, padded⟩ := StairLoanInverse.join_records Q (padding pad) (endpointInput s)
      u (t.drop (measurementCount P))
    refine ⟨n, ?_⟩
    apply perm_run_eq
    change run (P ++ padding pad) t (endpointInput s) = run (Q ++ padding pad) n (endpointInput s)
    rw [run_append, padded, eq]
  have prefixZero : measurementCount endpointPrefix = 0 := by simp [endpointPrefix, measurementCount]
  have split (W : Program) :
      ControlLoan1589.loanWindow (base 510) (base 2409) (base 719) W =
        endpointPrefix ++ (renameProgram carrySwap W ++ endpointSuffix) := by
    simp only [ControlLoan1589.loanWindow, endpointPrefix, endpointSuffix, List.append_assoc]
  obtain ⟨n, eq⟩ := StairLoanInverse.replace_block_exists endpointPrefix (renameProgram carrySwap (P ++ padding pad))
    (renameProgram carrySwap (Q ++ padding pad)) endpointSuffix v m (fun t => by
      rw [prefixZero, List.take_zero]
      exact middle t)
  refine ⟨n, ?_⟩
  apply perm_run_eq
  apply perm_run_eq
  simpa only [split] using eq

/-- The actual caller can differ from the record model outside the two
support sets and in its initial phase. -/
theorem model_run_eq {P Q : Program} (m n : List Bool) (s model : State)
    (reads : ∀ q ∈ wires P ∪ wires Q, s.basis q = model.basis q)
    (same : run P m model = run Q n model) : run P m s = run Q n s := by
  have left := run_local_increment P s model m (fun q hq => reads q (Finset.mem_union_left _ hq))
  have right := run_local_increment Q s model n (fun q hq => reads q (Finset.mem_union_right _ hq))
  apply State.extensionality
  · have phaseSame := congrArg (fun st : State => st.phase ^^ model.phase) same
    have eq := left.1.trans (phaseSame.trans right.1.symm)
    cases hp : (run P m s).phase <;> cases hq : (run Q n s).phase <;>
      cases hs : s.phase <;> simp_all
  · funext q
    by_cases hp : q ∈ wires P <;> by_cases hq : q ∈ wires Q
    · exact (left.2 q hp).trans ((congrArg (fun st : State => st.basis q) same).trans (right.2 q hq).symm)
    · rw [left.2 q hp, same, run_preserves_outside Q n model q hq, run_preserves_outside Q n s q hq]
      exact (reads q (Finset.mem_union_left _ hp)).symm
    · rw [right.2 q hq, ← same, run_preserves_outside P m model q hp, run_preserves_outside P m s q hp]
      exact reads q (Finset.mem_union_right _ hq)
    · rw [run_preserves_outside P m s q hp, run_preserves_outside Q n s q hq]

/-- Independent-tape equality survives the non-surjective physical placement. -/
theorem place_run_eq (f : Wire → Wire) {scope : Finset Wire} {P Q : Program}
    (inj : ∀ a ∈ scope, ∀ b ∈ scope, f a = f b → a = b)
    (hP : wires P ⊆ scope) (hQ : wires Q ⊆ scope) (m n : List Bool) (s : State)
    (same : run P m (pullState f s) = run Q n (pullState f s)) :
    run (renameProgram f P) m s = run (renameProgram f Q) n s := by
  have a := run_rename_pool f scope inj P hP m (pullState f s) s rfl (by intro q hq; rfl)
  have b := run_rename_pool f scope inj Q hQ n (pullState f s) s rfl (by intro q hq; rfl)
  rw [same] at a
  apply State.extensionality
  · exact a.1.trans b.1.symm
  · funext q
    by_cases member : q ∈ scope.image f
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp member
      exact (a.2 x hx).trans (b.2 x hx).symm
    · rw [run_rename_pool_outside f scope P hP m s q member,
        run_rename_pool_outside f scope Q hQ n s q member]

def hold : Equiv.Perm Wire := Equiv.swap 9814 5458

def low (P : Program) : Program :=
  renameProgram StairOuterPlacement.kernelPlace (StairSchedule.fieldRename P)
def terminalPlace (P : Program) : Program :=
  renameProgram StairOuterPlacement.outerPlace P
def setup : Program :=
  renameProgram StairOuterPlacement.kernelPlace (WindowFieldParity.setup ++ StairSchedule.hostedX)
def close : Program :=
  renameProgram StairOuterPlacement.kernelPlace (StairSchedule.hostedX ++ WindowFieldParity.setup)

/-- Use divEndpoint or mulEndpoint from Terminal45Endpoints at its real call. -/
def placedCore (d : Bool) (endpoint : Program) : Program :=
  let g := terminalPlace (renameProgram (OB5.sig 511) (group d))
  let e := terminalPlace (renameProgram (OB5.sig 511) endpoint)
  let c := terminalPlace HalfFieldOB5.copyN
  if d then g ++ e ++ c else c ++ e ++ g

/-- The interval from the entry switch to the next sign operation or switch.
The multiplication sign clear runs after this interval, before the exit switch. -/
def heldTerminal (d : Bool) (endpoint : Program) : Program :=
  let package := low FourScratchWindow.clearProgram ++ placedCore d endpoint ++ low FourScratchWindow.unprefix
  renameProgram hold
    (if d then
      terminalPlace (StairSchedule.forwardLast StairConcreteAssembly.checkpointPrimitives) ++
        low FourScratchWindow.unprefix ++ setup ++ package ++ close
    else setup ++ package ++ setup ++ low FourScratchWindow.clearProgram ++
      terminalPlace (StairSchedule.reverseLast StairConcreteAssembly.checkpointPrimitives))

theorem held_run_eq {P Q : Program} (m n : List Bool) (s : State)
    (same : run P m s = run Q n s) :
    run (renameProgram hold P) m (pullState hold s) = pullState hold (run Q n s) := by
  have invol : ∀ q : Wire, hold (hold q) = q := Equiv.swap_apply_self 9814 5458
  rw [StairRename.rename_run_conjugate hold hold.injective invol,
    StairReplay.pullState_involutive hold invol, same]

theorem held_omits (P : Program) (free : 5458 ∉ wires P) :
    9814 ∉ wires (renameProgram hold P) := by
  rw [renameProgram_support]
  intro hit
  obtain ⟨q, used, eq⟩ := Finset.mem_image.mp hit
  have peer : hold 5458 = 9814 := Equiv.swap_apply_right 9814 5458
  have same : q = 5458 := hold.injective (eq.trans peer.symm)
  exact free (same ▸ used)


/-- These are the common admissions at the two actual stock endpoint calls. -/
structure EndpointReady (s : State) : Prop where
  clean : Q6EndpointCell.Clean base s.basis
  flag : s.basis (base 2409) = false
  packet : pullState (shifted Placement5.pi0) s = s
  work : s.basis (base 760) = false
  hole : s.basis (base 717) = false

/-- Pulling the endpoint placement and the carry swap leaves the selector
copy in 2409. Both carry-swap wires are clean immediately before the body. -/
theorem endpointInput_frame (s : State) (ready : EndpointReady s) :
    Q6EndpointCell.Clean base (endpointInput s).basis ∧
    (endpointInput s).basis (base 2409) = s.basis (base 510) ∧
    ∀ q, q ≠ base 510 → q ≠ base 2409 → (endpointInput s).basis q = s.basis q := by
  let g := base 510
  let flag := base 2409
  let c := base 719
  have hgf : g ≠ flag := by decide +kernel
  have hcg : c ≠ g := by decide +kernel
  have hcf : c ≠ flag := by decide +kernel
  have hfl : s.basis flag = false := ready.flag
  obtain ⟨u, uDef⟩ : ∃ u : State, u = run ([.CX g flag, .CX flag g] : Program) [] s := ⟨_, rfl⟩
  have hu : u = ⟨s.phase, writeBit (writeBit s.basis flag (s.basis flag ^^ s.basis g)) g
      (s.basis g ^^ (s.basis flag ^^ s.basis g))⟩ := by
    rw [uDef]; simp [run, writeBit, hgf]
  have ug : u.basis g = false := by
    rw [hu]; simp only [writeBit, Function.update_self, hfl, Bool.false_xor, Bool.xor_self]
  have uf : u.basis flag = s.basis g := by
    rw [hu]; simp only [writeBit, Function.update_of_ne hgf.symm, Function.update_self, hfl, Bool.false_xor]
  have keep (q : Wire) (hqg : q ≠ g) (hqf : q ≠ flag) : u.basis q = s.basis q := by
    rw [hu]; simp [writeBit, hqg, hqf]
  have uc : u.basis c = false := (keep c hcg hcf).trans (ready.clean c (by decide +kernel))
  have outer : pullState (Equiv.swap (base 760) (base 717)) s = s :=
    NewFieldFrameOB5.pull_swap_zero _ _ s ready.work ready.hole
  have input : endpointInput s = u := by
    unfold endpointInput
    rw [show pullState endpointSwap s = s from outer,
      show pullState packetMap s = s from ready.packet]
    change pullState carrySwap (run ([.CX g flag, .CX flag g] : Program) [] s) = u
    rw [← uDef]
    exact NewFieldFrameOB5.pull_swap_zero _ _ u uc ug
  rw [input]
  refine ⟨?_, uf, keep⟩
  intro q hq
  have scan : (Q6EndpointCell.workIds.map base).all (fun w => decide (w ≠ g ∧ w ≠ flag)) = true := by
    decide +kernel
  have away := of_decide_eq_true (List.all_eq_true.mp scan q hq)
  exact (keep q away.1 away.2).trans (ready.clean q hq)

theorem endpointInput_word (s : State) (ready : EndpointReady s) (R : List Wire)
    (hg : base 510 ∉ R) (hf : base 2409 ∉ R) :
    regValue R (endpointInput s).basis = regValue R s.basis :=
  regValue_congr _ _ _ (fun q hq => (endpointInput_frame s ready).2.2 q
    (fun e => hg (e ▸ hq)) (fun e => hf (e ▸ hq)))

def endpointSig : Equiv.Perm Wire where
  toFun := OB5.sig 511
  invFun := OB5.sig 511
  left_inv := OB5.sig_invol 511 (by decide)
  right_inv := OB5.sig_invol 511 (by decide)

open WidthTerminal45Endpoints

section Division

open TerminalGraph DirectDecoder DecoderCells5 DecoderMeasuredTail DecoderBiasReuse DecoderCellCarryMath
open CompareDecoder CompareDecoder.BoundaryLoan OddFullPass.CompareDecoderOdd
open CodecBitSliceVerify
open OddFullPass (oddWord)
open private frontFastOdd_spec oddRbit odd_bits_spec odd_upperStages_correct window760Odd0_correct
  from ECDSAAdd.Submission.Entrant.OddField

attribute [local irreducible] frontFastOdd upperStages window760Odd0

/-- The stock normalization and upper sweep establish the three premises of
`divCell_run_eq`, on their own tape sections. -/
theorem divBody_stock (Y : Fp) (sigma : Bool) (s : State) (m : List Bool)
    (ys : regValue fixedLayout.y s.basis = oddWord Y)
    (rs : regValue fixedLayout.r s.basis = oddWord ((if sigma then 1 else 3) * Y))
    (sig : s.basis fixedLayout.sigma = sigma)
    (hc : s.basis fixedLayout.h = false) (bc : s.basis fixedLayout.bias = false)
    (cc : ∀ q ∈ fixedLayout.carry, s.basis q = false) :
    run divCell m s = run cellDecoderOddLoan m s := by
  let L := fixedLayout
  obtain ⟨f, hfDef⟩ : ∃ f : State, f = run (frontFastOdd L) (m.take (measurementCount (frontFastOdd L))) s := ⟨_, rfl⟩
  have hf := frontFastOdd_spec Y sigma s (m.take (measurementCount (frontFastOdd L))) ys rs sig hc bc cc
  dsimp only at hf
  rw [← hfDef] at hf
  obtain ⟨_, hf_sig, hf_h, hf_bias, hf_carry, hf_sc, _, _⟩ := hf
  have hf_excl : (f.basis L.sigma && f.basis L.h) = false := by
    rw [hf_sig, hf_h]; cases sigma <;> simp
  have hf_sc' : regValue L.r f.basis =
      ((if f.basis L.sigma then regValue (L.y.take 255) f.basis else 3 * regValue (L.y.take 255) f.basis + 1) +
        (f.basis L.h).toNat * (2 ^ 32 + 977)) % 2 ^ 256 := by
    rw [hf_sig, hf_h]; exact hf_sc
  have hbits : ∀ j, j < 256 → f.basis (L.R j) = oddRbit L f.basis j :=
    odd_bits_spec L fixed_widths f.basis hf_sc'
  have hca : ∀ k, k < 255 → f.basis (L.A k) = false := fun k hk => hf_carry _ (a_mem L fixed_widths k hk)
  let m1 := m.drop (measurementCount (frontFastOdd L))
  obtain ⟨w, hwDef⟩ : ∃ w : State, w = run (upperStages L) (m1.take (measurementCount (upperStages L))) f := ⟨_, rfl⟩
  have her := odd_upperStages_correct f.basis hbits hf_excl f rfl hca (m1.take (measurementCount (upperStages L)))
  rw [← hwDef] at her
  have hw_src : SourceData L f.basis w :=
    range_source L fixed_widths fixed_nodup 13 243 (by decide) f.basis f w her ⟨fun _ _ => rfl, rfl, rfl⟩
  have hw_rs : Pending L f.basis 13 w :=
    range_pending L fixed_widths fixed_nodup 13 243 (by decide) f.basis f w her (fun _ _ => rfl)
  have hw_carry : ∀ q ∈ L.carry, w.basis q = false := fun q hq => by
    have hnr : q ∉ L.r := fun hr => source_r_away L fixed_nodup q (Or.inr (Or.inl hq)) hr
    exact (range_outside L fixed_widths 13 243 (by decide) f w her q hnr).trans (hf_carry q hq)
  have hw_bias : w.basis L.bias = false :=
    (range_outside L fixed_widths 13 243 (by decide) f w her L.bias
      (source_r_away L fixed_nodup L.bias (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))).trans hf_bias
  have hw_quot : w.basis L.h = (!w.basis L.sigma && !(decide (regValue (L.y.take 255) w.basis < K))) := by
    have hvy : regValue (L.y.take 255) w.basis = regValue (L.y.take 255) f.basis := by
      apply regValue_congr; intro q hq
      exact range_outside L fixed_widths 13 243 (by decide) f w her q
        (source_r_away L fixed_nodup q (Or.inl (List.mem_of_mem_take hq)))
    rw [hw_src.h, hw_src.sigma, hvy, hf_sig]; exact hf_h
  have split : k5PreOdd = frontFastOdd L ++ upperStages L := by
    simp only [k5PreOdd, upperStages, L, List.append_assoc]
  have reached : run k5PreOdd m s = w := by
    rw [split, run_append, ← hfDef, hwDef, run_take]
  apply divCell_run_eq s m
  · rw [reached]; exact her.cleared
  · rw [reached]; exact hw_carry
  · rw [reached]
    exact window760Odd0_correct f.basis hbits hf_sc' hf_excl w hw_src hw_rs hw_carry hw_bias hw_quot

theorem divEndpoint_stock (Y : Fp) (s : State) (m : List Bool) (ready : EndpointReady s)
    (hY : regValue fixedLayout.y s.basis = oddWord Y)
    (hR : regValue fixedLayout.r s.basis = oddWord ((if s.basis (base 510) then 1 else 3) * Y)) :
    ∃ n, run divEndpoint m s = run endPacket760DivOddLoan n s := by
  let u := endpointInput s
  have hc := (endpointInput_frame s ready).1
  have hsig : fixedLayout.sigma = base 2409 := by decide +kernel
  have hy : regValue fixedLayout.y u.basis = oddWord Y :=
    (endpointInput_word s ready _ (by decide +kernel) (by decide +kernel)).trans hY
  have hr : regValue fixedLayout.r u.basis = oddWord ((if u.basis fixedLayout.sigma then 1 else 3) * Y) := by
    rw [hsig, show u.basis (base 2409) = s.basis (base 510) from (endpointInput_frame s ready).2.1]
    exact (endpointInput_word s ready _ (by decide +kernel) (by decide +kernel)).trans hR
  have carries : ∀ q ∈ fixedLayout.carry, u.basis q = false := by
    have scan : fixedLayout.carry.all (fun w => decide (w ∈ Q6EndpointCell.workIds.map base)) = true := by
      decide +kernel
    intro q hq
    exact hc q (of_decide_eq_true (List.all_eq_true.mp scan q hq))
  change ∃ n, run (endpointWrap 507 divCell) m s = run (endpointWrap 507 cellDecoderOddLoan) n s
  exact endpointWrap_run_eq 507 s m (fun t => ⟨t, divBody_stock Y (u.basis fixedLayout.sigma) u t
    hy hr rfl (hc _ (by decide +kernel)) (hc _ (by decide +kernel)) carries⟩)

/-- Same frame as the `ha1_spec` call in `Main.divEndTailNC`, with the deployed
OB5 map and the new endpoint's arbitrary record. -/
theorem divEndpoint_placed_stock (Y : Fp) (s : State) (m : List Bool)
    (ready : EndpointReady (pullState (OB5.sig 511) s))
    (hY : regValue fixedLayout.y (pullState (OB5.sig 511) s).basis = oddWord Y)
    (hR : regValue fixedLayout.r (pullState (OB5.sig 511) s).basis =
      oddWord ((if (pullState (OB5.sig 511) s).basis (base 510) then 1 else 3) * Y)) :
    ∃ n, run (renameProgram (OB5.sig 511) divEndpoint) m s =
      run (renameProgram (OB5.sig 511) endPacket760DivOddLoan) n s := by
  obtain ⟨n, same⟩ := divEndpoint_stock Y (pullState (OB5.sig 511) s) m ready hY hR
  exact ⟨n, perm_run_eq endpointSig m n s same⟩

def divGroup44 (h : StairHostsSchedule.HostPlan) : Program :=
  OddFullPass.P1LifeLoan.hostedGroup h true 44 100 2

/-- The endpoint-only change at the actual division tail. The group keeps
its records and the following copy starts after the changed endpoint. -/
def divTailWithEndpoint (h : StairHostsSchedule.HostPlan) : Program :=
  divGroup44 h ++ (renameProgram (OB5.sig 511) divEndpoint ++ HalfFieldOB5.copyN)

theorem divTailWithEndpoint_run_eq (h : StairHostsSchedule.HostPlan)
    (Y : Fp) (s : State) (m : List Bool)
    (u : State)
    (cut : u = pullState (OB5.sig 511) (run (divGroup44 h) (m.take (measurementCount (divGroup44 h))) s))
    (ready : EndpointReady u)
    (hY : regValue fixedLayout.y u.basis = oddWord Y)
    (hR : regValue fixedLayout.r u.basis = oddWord ((if u.basis (base 510) then 1 else 3) * Y)) :
    ∃ n, run (divTailWithEndpoint h) m s =
      run (StairPacket.WindowParityCaller.entryTailSuffixOddNC h) n s := by
  have shape : StairPacket.WindowParityCaller.entryTailSuffixOddNC h =
      divGroup44 h ++ (renameProgram (OB5.sig 511) endPacket760DivOddLoan ++ HalfFieldOB5.copyN) := by
    simp only [StairPacket.WindowParityCaller.entryTailSuffixOddNC, divGroup44, List.append_assoc]
  rw [divTailWithEndpoint, shape]
  apply StairLoanInverse.replace_block_exists
  intro t
  rw [cut] at ready hY hR
  exact divEndpoint_placed_stock Y _ t ready hY hR

end Division

section Multiplication

open BalancedCircuit OddFullPass.InverseTailCOdd
open OddFullPass (oddWord oddRep oddRep_bounds)
open private rawOddLoan44_correct
  from ECDSAAdd.Submission.Entrant.OddField

abbrev mulL := StairEndpointLoan44.endpointL

/-- Decision writes only parity. Raw generation writes only R. The correction
therefore starts with the full carry list clear on every input tape. -/
theorem mulBefore_carries (X : Fp) (s : State) (m : List Bool)
    (hR : regValue mulL.r s.basis = oddWord X)
    (hY : regValue mulL.y s.basis = oddWord X)
    (hc : ∀ q ∈ BalancedCircuit.work mulL, s.basis q = false) :
    ∀ q ∈ mulL.carry.take 255, (run mulBefore m s).basis q = false := by
  let D := decisionOddLoan44 mulL
  let U := rawOddLoan44 mulL
  let t := m.take (measurementCount D)
  let v := run D t s
  have hw : mulL.Widths := Q6EndpointCell.ports_widths base (base 2409)
  have hn : mulL.wires.Nodup := Rolling1588Lifetime.half_ports_nodup
  have hv : v = ⟨s.phase, writeBit s.basis mulL.parity
      (s.basis mulL.parity ^^ reducedFlagOdd (s.basis mulL.sign) (oddRep X))⟩ :=
    decisionOddLoan44_correct mulL hw hn (oddRep X) (oddRep_bounds X) s t (hR.trans hY.symm) hY
  have keep (q : Wire) (h : q ≠ mulL.parity) : v.basis q = s.basis q := by
    rw [hv]; simp [writeBit, h]
  have awayR : mulL.parity ∉ mulL.r := by decide +kernel
  have awayY : mulL.parity ∉ mulL.y := by decide +kernel
  have h1r : regValue mulL.r v.basis = regValue mulL.y v.basis := by
    rw [regValue_congr mulL.r _ s.basis (fun q hq => keep q (fun e => awayR (e ▸ hq))),
      regValue_congr mulL.y _ s.basis (fun q hq => keep q (fun e => awayY (e ▸ hq))), hR, hY]
  have scan : (mulL.carry.take 255).all (fun q => decide (q ≠ mulL.parity ∧ q ∉ mulL.r)) = true := by
    decide +kernel
  intro q hq
  have off := of_decide_eq_true (List.all_eq_true.mp scan q hq)
  have hwork : q ∈ BalancedCircuit.work mulL := by
    simp [BalancedCircuit.work, List.mem_of_mem_take hq]
  have raw := rawOddLoan44_correct mulL hw hn v (m.drop (measurementCount D)) h1r
  have complete : run mulBefore m s = run U (m.drop (measurementCount D)) v := by
    change run (D ++ U) m s = _
    rw [run_append]
  rw [complete]
  exact (raw.2.2 q off.2).trans ((keep q off.1).trans (hc q hwork))

/-- The input sign flip and carry-role swap leave the arithmetic words intact
and preserve the stock tail admission. -/
theorem mulHalf_stock (X : Fp) (s : State) (m : List Bool)
    (hR : regValue mulL.r s.basis = oddWord X)
    (hY : regValue mulL.y s.basis = oddWord X)
    (hc : ∀ q ∈ BalancedCircuit.work mulL, s.basis q = false) :
    run mulHalf m s = run (halfOddLoan44 mulL) m s := by
  let S : Program := [.X mulL.sign]
  let F := InverseTailC.borrowSwap mulL
  let u := run S [] s
  have hw : mulL.Widths := Q6EndpointCell.ports_widths base (base 2409)
  have hn : mulL.wires.Nodup := Rolling1588Lifetime.half_ports_nodup
  have hux : u = ⟨s.phase, writeBit s.basis mulL.sign (!s.basis mulL.sign)⟩ :=
    BalancedCleanupOffset.x_run mulL.sign s []
  have keep (q : Wire) (hq : q ≠ mulL.sign) : u.basis q = s.basis q := by
    rw [hux]; simp [writeBit, hq]
  have hsr : mulL.sign ∉ mulL.r := by decide +kernel
  have hsy : mulL.sign ∉ mulL.y := by decide +kernel
  have ur : regValue mulL.r u.basis = oddWord X :=
    (regValue_congr _ _ _ (fun q hq => keep q (fun e => hsr (e ▸ hq)))).trans hR
  have uy : regValue mulL.y u.basis = oddWord X :=
    (regValue_congr _ _ _ (fun q hq => keep q (fun e => hsy (e ▸ hq)))).trans hY
  have uc : ∀ q ∈ BalancedCircuit.work mulL, u.basis q = false := fun q hq =>
    (keep q (fun e => OwnQ6Core5.sign_work mulL hn (e ▸ hq))).trans (hc q hq)
  have last : u.basis (InverseTailC.last mulL) = false :=
    uc _ (by simp [BalancedCircuit.work, InverseTailC.last_mem mulL hw])
  have lower : u.basis mulL.lower = false := uc _ (by simp [BalancedCircuit.work])
  have fixed : pullState F u = u :=
    NewFieldFrameOB5.pull_swap_zero _ _ u last lower
  have tail (t : List Bool) : run (renameProgram F mulTail) t u =
      run (renameProgram F (tailProgramOddLoan44 mulL)) t u := by
    apply perm_run_eq F
    rw [fixed]
    exact mulTail_run_eq u t (mulBefore_carries X u t ur uy uc)
  have fresh : mulHalf = S ++ (renameProgram F mulTail ++ S) := by
    simp only [mulHalf, S, F, List.append_assoc]
  have stock : halfOddLoan44 mulL = S ++ (renameProgram F (tailProgramOddLoan44 mulL) ++ S) := by
    simp only [halfOddLoan44, tailBorrowedOddLoan44, S, F, List.append_assoc]
  have zero : measurementCount S = 0 := by simp [S, measurementCount]
  simp only [fresh, stock, run_append, run_take, zero, List.take_zero, List.drop_zero]
  rw [show run S [] s = u from rfl, tail m]
  exact FifthCarry.no_records S zero _ _ _

theorem mulEndpoint_stock (X : Fp) (s : State) (m : List Bool) (ready : EndpointReady s)
    (hR : regValue mulL.r s.basis = oddWord X)
    (hY : regValue mulL.y s.basis = oddWord X) :
    ∃ n, run mulEndpoint m s = run endPacket760OddLoan44 n s := by
  let u := endpointInput s
  have ur : regValue mulL.r u.basis = oddWord X :=
    (endpointInput_word s ready _ (by decide +kernel) (by decide +kernel)).trans hR
  have uy : regValue mulL.y u.basis = oddWord X :=
    (endpointInput_word s ready _ (by decide +kernel) (by decide +kernel)).trans hY
  have uc := Q6EndpointCell.clean_work base (base 2409) u.basis (endpointInput_frame s ready).1
  change ∃ n, run (endpointWrap 256 mulHalf) m s = run (endpointWrap 256 (halfOddLoan44 mulL)) n s
  exact endpointWrap_run_eq 256 s m (fun t => ⟨t, mulHalf_stock X u t ur uy uc⟩)

/-- Same frame as the `ha3_spec` call on the deployed OB5 map, with the new
endpoint's arbitrary record. -/
theorem mulEndpoint_placed_stock (X : Fp) (s : State) (m : List Bool)
    (ready : EndpointReady (pullState (OB5.sig 511) s))
    (hR : regValue mulL.r (pullState (OB5.sig 511) s).basis = oddWord X)
    (hY : regValue mulL.y (pullState (OB5.sig 511) s).basis = oddWord X) :
    ∃ n, run (renameProgram (OB5.sig 511) mulEndpoint) m s =
      run (renameProgram (OB5.sig 511) endPacket760OddLoan44) n s := by
  obtain ⟨n, same⟩ := mulEndpoint_stock X (pullState (OB5.sig 511) s) m ready hR hY
  exact ⟨n, perm_run_eq endpointSig m n s same⟩

def mulGroup44 (h : StairHostsSchedule.HostPlan) : Program :=
  OddFullPass.P1LifeLoan.hostedGroup h false 44 100 2

/-- The endpoint-only change at the actual multiplication head. The copy
keeps its records and the following group starts after the changed endpoint. -/
def mulHeadWithEndpoint (h : StairHostsSchedule.HostPlan) : Program :=
  HalfFieldOB5.copyN ++ (renameProgram (OB5.sig 511) mulEndpoint ++ mulGroup44 h)

theorem mulHeadWithEndpoint_run_eq (h : StairHostsSchedule.HostPlan)
    (X : Fp) (s : State) (m : List Bool)
    (u : State)
    (cut : u = pullState (OB5.sig 511) (run HalfFieldOB5.copyN (m.take (measurementCount HalfFieldOB5.copyN)) s))
    (ready : EndpointReady u)
    (hR : regValue mulL.r u.basis = oddWord X)
    (hY : regValue mulL.y u.basis = oddWord X) :
    ∃ n, run (mulHeadWithEndpoint h) m s =
      run (StairPacket.WindowParityCaller.exitHeadPrefixOddNC h) n s := by
  have shape : StairPacket.WindowParityCaller.exitHeadPrefixOddNC h =
      HalfFieldOB5.copyN ++ (renameProgram (OB5.sig 511) endPacket760OddLoan44 ++ mulGroup44 h) := by
    simp only [StairPacket.WindowParityCaller.exitHeadPrefixOddNC, mulGroup44, List.append_assoc]
  rw [mulHeadWithEndpoint, shape]
  apply StairLoanInverse.replace_block_exists
  intro t
  rw [cut] at ready hR hY
  exact mulEndpoint_placed_stock X _ t ready hR hY

end Multiplication

end ECDSAAdd.Entrant.WidthTerminal45

namespace ECDSAAdd.Entrant.WidthTerminal45LiteralShort

open ECDSAAdd Arithmetic MappedCompressed Secp256k1 BalancedField BalancedCircuit

set_option maxRecDepth 24000
set_option maxHeartbeats 4000000
attribute [local irreducible] run wires measurementCount

abbrev L := Q6EndpointCell.ports base (base 2409)
abbrev xs := L.low.drop 3
abbrev cs := L.carry.take 251
abbrev cin := L.low.getD 2 0

def short (k : Nat) : Program :=
  StairLoan.literalConstAddLoan 45 StairLoan.retiredRoles xs cs cin L.one (k / 8) ++ [.X cin]

abbrev constant (d : Bool) : Nat := if d then h.toNat else encodeWord 255 (-h)

/-- Roles 763 and 764 do not occur in the short sweep. After the last swap
moves 696, that role can also serve as an inactive proof role for both swaps. -/
def proofRoles : List Wire := StairLoan.retiredRoles.take 42 ++ List.replicate 3 (base 696)

theorem short_shape (d : Bool) :
    short (constant d) =
      StairLoan.literalConstAddLoan 45 proofRoles xs cs cin L.one (constant d / 8) ++ [.X cin] := by
  cases d <;> decide +kernel

theorem roles_tail : ∀ q ∈ proofRoles.take 45, q ∈ cs.drop 46 := by
  have scan : (proofRoles.take 45).all (fun q => (StairLoan.maskOf (cs.drop 46)).testBit q) = true := by
    decide +kernel
  exact fun q hq => StairLoan.mem_of_maskOf (List.all_eq_true.mp scan q hq)

theorem short_run_eq (d : Bool) (s : State) (m n : List Bool)
    (hone : s.basis L.one = false) (hcar : ∀ q ∈ L.carry, s.basis q = false) :
    run (short (constant d)) m s = run (P1Life.shortConstAdd L (constant d)) n s := by
  have nd : (L.one :: cin :: (xs ++ cs)).Nodup := PeakNodup.nodup_of_mask _ (by decide +kernel)
  have bound : constant d / 8 < 2 ^ xs.length := by cases d <;> decide +kernel
  have eq := StairLoan.literalConstAddLoan_run_eq 45 proofRoles xs cs cin L.one (constant d / 8) s m n
    nd (by decide +kernel) bound (by decide +kernel) hone
    (fun q hq => hcar q (List.mem_of_mem_take hq)) roles_tail
  simp only [short_shape, P1Life.shortConstAdd, run_append, run_take]
  rw [eq]
  exact FifthCarry.no_records [.X cin] (by simp [measurementCount]) _ _ _

/-- A terminal half can use the literal depth-45 short add before the
compact role-39 proof is available. The stock half supplies these bits. -/
theorem short_move_run_eq (d : Bool) (s : State) (m : List Bool)
    (hrmsb : s.basis L.rmsb = false) (hone : s.basis L.one = false)
    (hcar : ∀ q ∈ L.carry, s.basis q = false) :
    ∃ n, run (Q6LifetimeResearch.move (base 760) L.rmsb (short (constant d))) m s =
      run (Q6LifetimeResearch.move (base 760) L.rmsb (P1Life.shortConstAdd L (constant d))) n s := by
  let f := Equiv.swap (base 760) L.rmsb
  refine ⟨[], ?_⟩
  change run (renameProgram f (short (constant d))) m s =
    run (renameProgram f (P1Life.shortConstAdd L (constant d))) [] s
  apply StairLoan.renameProgram_run_eq_of f
  have one : (pullState f s).basis L.one = false := by
    have eq : f L.one = L.one := by decide +kernel
    change s.basis (f L.one) = false
    rwa [eq]
  have carry : ∀ q ∈ L.carry, (pullState f s).basis q = false := by
    intro q hq
    change s.basis (f q) = false
    by_cases first : q = base 760
    · subst q
      rw [show f (base 760) = L.rmsb from Equiv.swap_apply_left _ _]
      exact hrmsb
    · have away : L.rmsb ∉ L.carry := by decide +kernel
      rw [show f q = q from Equiv.swap_apply_of_ne_of_ne first (fun e => away (e ▸ hq))]
      exact hcar q hq
  exact short_run_eq d (pullState f s) m [] one carry

/- Append this section before the end of `WidthTerminal45LiteralShort`.
   The terminal half uses the literal short add that the exact operand scan covered. -/

section TerminalHalf

open OddFullPass.P1LifeLoan

def body (divide : Bool) : Program :=
  let ready := BalancedCleanup.prepareSign L.toLayout
  let compare := prepareCompare L ++ exposure L ++ compareBlockLoan 45 divide L ++
    (exposure L).reverse ++ (prepareCompare L).reverse
  if divide then
    p1Seed L ++ rawAddLoan 45 L ++ OneReuse.newPrepare L ++
      rotateRight (BalancedCircuit.rawTarget L) ++ foldLoan 45 L ++
      ready ++ BiasedCircuit.flipBias L ++ compare ++
      Q6LifetimeResearch.move (base 760) L.rmsb (short h.toNat) ++ ready.reverse
  else
    ready ++ Q6LifetimeResearch.move (base 760) L.rmsb (short (encodeWord 255 (-h))) ++
      compare ++ BiasedInverse.unbiasView L ++ unfoldLoan 45 L ++
      rotateLeft (BalancedCircuit.rawTarget L) ++ [.CX L.parity L.r0] ++ rawSubLoan 45 L

def half (divide : Bool) : Program := [.X (base 2409)] ++ (body divide ++ [.X (base 2409)])

theorem half_support (divide : Bool) : RouteA.Rolling1588.HalfSupport (half divide) := by
  let sites := L.sign :: L.parity :: L.lower :: L.one :: (L.r ++ L.y ++ L.carry.take 254)
  let accepts := fun q => (StairLoan.maskOf sites).testBit q && (q != base 760)
  have scan : StairWireCheck.allSites accepts (half divide) = true := by
    cases divide <;> decide +kernel
  intro q used
  have hit := StairWireCheck.allSites_sound accepts _ scan q used
  change ((StairLoan.maskOf sites).testBit q && (q != base 760)) = true at hit
  obtain ⟨inside, cleared⟩ := Bool.and_eq_true_iff.mp hit
  exact Finset.mem_erase.mpr ⟨by simpa using cleared, List.mem_toFinset.mpr (StairLoan.mem_of_maskOf inside)⟩

def stockBody (divide : Bool) : Program :=
  if divide then P1Life.forward (base 760) L else P1Life.inverse (base 760) L

/-- Transfer the depth-45 body simulation to the stock half frame. This gives
the law needed by `packet_with_cut_frame` for packets 100 and 101. -/
theorem half_law (divide : Bool)
    (replay : ∀ (X Y : Fp) (s : State) (m : List Bool),
      (∀ q ∈ L.carry, s.basis q = false) →
      DirectPass.AfterHalf L (base 760) s.basis (P1Life.oddRep X) (P1Life.oddRep Y) s.basis →
      ∃ n, run (body divide) m s = run (stockBody divide) n s) :
    RouteA.Rolling1588.HalfLaw (half divide) divide P1Life.oddWord P1Life.oddWord := by
  intro origin clean X Y s m input
  have nd : L.wires.Nodup := Rolling1588Lifetime.half_ports_nodup760
  have mem : base 760 ∈ (L.carry.take 254).drop 1 := R2Life760.member760
  have shape : P1Life.half (base 760) divide base (base 2409) =
      [.X (base 2409)] ++ (stockBody divide ++ [.X (base 2409)]) := by
    cases divide <;> simp [P1Life.half, stockBody, L]
  have same : ∃ n, run (half divide) m s =
      run (P1Life.half (base 760) divide base (base 2409)) n s := by
    rw [half, shape]
    apply StairLoanInverse.replace_block_exists
    intro x
    let S : Program := [.X (base 2409)]
    have zero : measurementCount S = 0 := by simp [S, measurementCount]
    change ∃ n, run (body divide) x (run S (m.take (measurementCount S)) s) = _
    rw [zero, List.take_zero]
    let u := run S [] s
    have cl := Q6EndpointCell.clean_work base (base 2409) origin clean
    have hsr : base 2409 ∉ L.r := by decide +kernel
    have hsy : base 2409 ∉ L.y := by decide +kernel
    have keep (q : Wire) (hq : q ≠ base 2409) : u.basis q = s.basis q := by
      change (run [.X (base 2409)] [] s).basis q = _
      rw [BalancedCleanupOffset.x_run]
      simp [writeBit, hq]
    have uc : ∀ q ∈ BalancedCircuit.work L, u.basis q = false := by
      intro q hq
      have away := DirectPass.work_outside L nd q hq
      exact (keep q away.2.2).trans ((input.2.2 q away.1 away.2.1).trans (cl q hq))
    have adm : DirectPass.AfterHalf L (base 760) u.basis (P1Life.oddRep X) (P1Life.oddRep Y) u.basis := by
      refine ⟨?_, ?_, ⟨uc _ (by simp [BalancedCircuit.work]), uc _ (by simp [BalancedCircuit.work]),
        uc _ (by simp [BalancedCircuit.work])⟩, ?_, fun _ _ _ _ _ => rfl⟩
      · exact (regValue_congr _ _ _ (fun q hq => keep q (fun e => hsr (e ▸ hq)))).trans input.1
      · exact (regValue_congr _ _ _ (fun q hq => keep q (fun e => hsy (e ▸ hq)))).trans input.2.1
      · intro q hq _; exact uc q (by simp [BalancedCircuit.work, List.mem_of_mem_take hq])
    exact replay X Y u x (fun q hq => uc q (by simp [BalancedCircuit.work, hq])) adm
  obtain ⟨n, eq⟩ := same
  rw [eq]
  exact P1Life.half_frame (base 760) divide base (base 2409) nd mem origin clean X Y s n input

end TerminalHalf


open Challenge OddFullPass.P1LifeLoan
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible]
  OddFullPass.P1LifeLoan.rawAddLoan OddFullPass.P1LifeLoan.foldLoan
  OddFullPass.P1LifeLoan.unfoldLoan OddFullPass.P1LifeLoan.compareBlockLoan
  OddFullPass.P1LifeLoan.rawSubLoan
  P1Life.rawAdd P1Life.fold P1Life.unfoldStep P1Life.compare P1Life.rawSub
  P1Life.shortConstAdd P1Life.forward P1Life.inverse




























theorem rawAddLoan_760_run_eq_up_to_68 (d : Nat) (hd : d ≤ 68) (s : State) (m : List Bool)
    (hready : P1Life.OddRawReady L s.basis)
    (hlow : s.basis L.lower = false)
    (hcar : ∀ q ∈ L.carry, s.basis q = false) :
    ∃ n, run (rawAddLoan d L) m s = run (P1Life.rawAdd (base 760) L) n s := by
  let a := L.ylow.getD 0 0
  let b := L.low.getD 0 0
  let cs := (Q6Structural.q6Carry L).take 255
  let c := cs.getD 0 0
  let clear : Program := [.CX L.parity b, .CX a b, .X b]
  let Pre := signComplement L.sign L.y ++ orMajor a b c ++ clear
  let Post := clear.reverse ++ orErase a b c ++ [.CX a b, .X b] ++ signComplement L.sign L.y
  let MidP := Q6LifetimeResearch.move (base 760) b
    (StairLoan.addPrefixLoan d StairLoan.retiredRoles (L.ylow.drop 1) (L.low.drop 1)
      (cs.drop 1) L.ymsb L.rmsb L.one c)
  let MidQ := Q6LifetimeResearch.move (base 760) b
    (StairLoan.addPrefixLoan 0 StairLoan.retiredRoles (L.ylow.drop 1) (L.low.drop 1)
      (cs.drop 1) L.ymsb L.rmsb L.one c)
  have hshapeP : rawAddLoan d L = Pre ++ (MidP ++ Post) := by
    delta rawAddLoan; simp only [Pre, MidP, Post, a, b, cs, c, clear, List.append_assoc]
  have hshapeQ : P1Life.rawAdd (base 760) L = Pre ++ (MidQ ++ Post) := by
    delta P1Life.rawAdd; dsimp only
    rw [show CoherentTail.addPrefix (L.ylow.drop 1) (L.low.drop 1) (cs.drop 1)
        L.ymsb L.rmsb L.one c =
        StairLoan.addPrefixLoan 0 StairLoan.retiredRoles (L.ylow.drop 1) (L.low.drop 1)
          (cs.drop 1) L.ymsb L.rmsb L.one c from (StairLoan.addPrefixLoan_zero _ _ _ _ _ _ _ _).symm]
    simp only [Pre, MidQ, Post, a, b, cs, c, clear, orMajor, orErase, P1Life.orMajor, P1Life.orErase, List.append_assoc]
  rw [hshapeP, hshapeQ]
  apply OddFullPassBridge.replace_mid Pre MidP MidQ Post s m
  intro x
  refine ⟨[], ?_⟩
  let u := run Pre (m.take (measurementCount Pre)) s
  have hPreM : measurementCount Pre = 0 := by
    have hsc : measurementCount (signComplement L.sign L.y) = 0 := (signComplement_counts _ _).2
    have hom : measurementCount (orMajor a b c) = 0 := by decide +kernel
    have hcl : measurementCount clear = 0 := by decide +kernel
    simp only [Pre, measurementCount_append, hsc, hom, hcl]
  have huEq : u = run clear [] (run (orMajor a b c) [] (run (signComplement L.sign L.y) [] s)) := by
    dsimp only [u]
    rw [OddFullPassBridge.run_zero_meas Pre hPreM _ [], show Pre = signComplement L.sign L.y ++ orMajor a b c ++ clear from rfl,
        run_append, run_append]
    simp [List.take_nil, List.drop_nil]
  have hyND : L.y.Nodup := PeakNodup.nodup_of_mask _ (by decide +kernel)
  have hsignY : L.sign ∉ L.y := by decide +kernel
  let s1 := run (signComplement L.sign L.y) [] s
  have hs1 (q : Wire) : s1.basis q = if q ∈ L.y then s.basis q ^^ s.basis L.sign else s.basis q :=
    GuardCompression.complement_bit L.sign L.y hyND hsignY s [] q
  have hnotY : ∀ (q : Nat), q ∈ [L.one, L.rmsb, L.parity, L.lower, b] ++ L.carry → s1.basis q = s.basis q := by
    intro q hq
    have hny : q ∉ L.y := by
      rw [OddFullPassBridge.mem_L760_y_iff]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, OddFullPassBridge.mem_L760_carry_iff] at hq
      rcases hq with (rfl | rfl | rfl | rfl | rfl) | hc
      · decide
      · decide
      · decide
      · decide
      · decide
      · omega
    rw [hs1, if_neg hny]
  have haY : a ∈ L.y := by decide +kernel
  have hs1a : s1.basis a = (s.basis a ^^ s.basis L.sign) := by rw [hs1, if_pos haY]
  have habc_away : ∀ q, q ≠ c → (run (orMajor a b c) [] s1).basis q = s1.basis q := by
    intro q hqc
    have hab : a ≠ b := by decide +kernel
    have hac : a ≠ c := by decide +kernel
    have hbc : b ≠ c := by decide +kernel
    by_cases hqa : q = a
    · subst hqa; simp [orMajor, run, writeBit, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
    · by_cases hqb : q = b
      · subst hqb; simp [orMajor, run, writeBit, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
      · simp [orMajor, run, writeBit, hqa, hqb, hqc]
  have hclear_away : ∀ q, q ≠ b → (run clear [] (run (orMajor a b c) [] s1)).basis q = (run (orMajor a b c) [] s1).basis q := by
    intro q hqb
    simp [clear, run, writeBit, hqb]
  have hu_b : u.basis b = false := by
    rw [huEq]
    have hpb : L.parity ≠ b := by decide +kernel
    have hab : a ≠ b := by decide +kernel
    have hpc : L.parity ≠ c := by decide +kernel
    have hac : a ≠ c := by decide +kernel
    have hbc : b ≠ c := by decide +kernel
    have h1 : (run clear [] (run (orMajor a b c) [] s1)).basis b =
        !(((run (orMajor a b c) [] s1).basis b ^^ (run (orMajor a b c) [] s1).basis L.parity) ^^
          (run (orMajor a b c) [] s1).basis a) := by
      simp [clear, run, writeBit, hpb, hab]
    rw [h1, habc_away b hbc, habc_away L.parity hpc, habc_away a hac,
        hnotY b (by simp), hnotY L.parity (by simp), hs1a]
    have hpar : s.basis L.parity = (s.basis b ^^ s.basis a ^^ (s.basis L.sign ^^ true)) := hready.2
    rw [hpar]
    cases s.basis b <;> cases s.basis a <;> cases s.basis L.sign <;> rfl
  have hu_keep : ∀ q ∈ [L.one, L.rmsb, L.lower] ++ L.carry.drop 1, u.basis q = s.basis q := by
    have hchk : ([L.one, L.rmsb, L.lower] ++ L.carry.drop 1).all
        (fun q => decide (q ≠ b ∧ q ≠ c)) = true := by decide +kernel
    intro q hq
    have hne := of_decide_eq_true (List.all_eq_true.mp hchk q hq)
    rw [huEq, hclear_away q hne.1, habc_away q hne.2]
    apply hnotY q
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    rcases hq with (rfl | rfl | rfl) | hc'
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (List.mem_of_mem_drop hc')
  apply OddFullPassBridge.move_run_eq (base 760) b _ _ u x []
  apply addPrefixLoan_760_run_eq d (by omega) (pullState (Equiv.swap (base 760) b) u) x []
  · simp only [pullState,
      Equiv.swap_apply_of_ne_of_ne (by decide : L.one ≠ base 760) (by decide : L.one ≠ b),
      Equiv.swap_apply_of_ne_of_ne (by decide : L.rmsb ≠ base 760) (by decide : L.rmsb ≠ b)]
    rw [hu_keep L.one (by simp), hu_keep L.rmsb (by simp)]
    exact hready.1
  · intro q hq
    by_cases hq760 : q = base 760
    · subst hq760; simp only [pullState, Equiv.swap_apply_left]; exact hu_b
    · have hqb : q ≠ b := by
        have hchk : (cs.drop 1 ++ [L.carry.getD 255 0]).all (fun z => decide (z ≠ b)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hchk q hq)
      simp only [pullState, Equiv.swap_apply_of_ne_of_ne hq760 hqb]
      have hmem : q = L.lower ∨ q ∈ L.carry.drop 1 := by
        have hchk : (cs.drop 1 ++ [L.carry.getD 255 0]).all
            (fun z => decide (z = L.lower ∨ z ∈ L.carry.drop 1)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hchk q hq)
      rcases hmem with rfl | hcd
      · rw [hu_keep L.lower (by simp)]; exact hlow
      · rw [hu_keep q (List.mem_append_right _ hcd)]; exact hcar q (List.mem_of_mem_drop hcd)

theorem foldLoan_760_run_eq_up_to_68 (d : Nat) (hd : d ≤ 68) (s : State) (m : List Bool)
    (hlow : s.basis L.lower = s.basis L.rmsb)
    (hcar : ∀ q ∈ L.carry, s.basis q = false) :
    ∃ n, run (foldLoan d L) m s = run (P1Life.fold (base 760) L) n s := by
  let Pre : Program := [.CCX L.parity L.lower L.one, .CX L.lower L.rmsb]
  let Post : Program := [.CX L.lower L.rmsb, .CX L.parity L.rmsb, .X L.rmsb,
    .CX L.parity L.lower, .CX L.rmsb L.lower, .X L.lower,
    .measureX L.one [] [.CZ L.parity L.rmsb]]
  let MidP := Q6LifetimeResearch.move (base 760) L.rmsb
    (FoldLoanTop.choose d L false)
  let MidQ := Q6LifetimeResearch.move (base 760) L.rmsb
    (StairLoan.mappedAddLoan 0 StairLoan.retiredRoles (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one)
  have hP : foldLoan d L = Pre ++ (MidP ++ Post) := by
    delta foldLoan; simp only [Pre, MidP, Post, List.append_assoc]
  have hQ : P1Life.fold (base 760) L = Pre ++ (MidQ ++ Post) := by
    delta P1Life.fold
    rw [show mappedAdd (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one =
        StairLoan.mappedAddLoan 0 StairLoan.retiredRoles (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one from
        (StairLoan.mappedAddLoan_zero _ _ _ _ _).symm]
    simp only [Pre, MidQ, Post, List.append_assoc]
  rw [hP, hQ]
  apply OddFullPassBridge.replace_mid Pre MidP MidQ Post s m
  intro x
  refine ⟨[], ?_⟩
  let u := run Pre (m.take (measurementCount Pre)) s
  have huEq : u = run Pre [] s := OddFullPassBridge.run_zero_meas Pre (by decide +kernel) _ [] s
  have hurmsb : u.basis L.rmsb = false := by
    rw [huEq]
    have h1 : L.lower ≠ L.one := by decide +kernel
    have h2 : L.rmsb ≠ L.one := by decide +kernel
    simp [Pre, run, writeBit, h1, h2, hlow]
  apply OddFullPassBridge.move_run_eq (base 760) L.rmsb _ _ u x []
  have clean : ∀ q ∈ L.carry.take 254, (pullState (Equiv.swap (base 760) L.rmsb) u).basis q = false := by
    intro q hq
    by_cases hq760 : q = base 760
    · subst hq760; simp only [pullState, Equiv.swap_apply_left]; exact hurmsb
    · have hqAway : q ≠ L.rmsb ∧ q ≠ L.one := by
        have hchk : (L.carry.take 254).all (fun z => decide (z ≠ L.rmsb ∧ z ≠ L.one)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hchk q hq)
      simp only [pullState, Equiv.swap_apply_of_ne_of_ne hq760 hqAway.1]
      rw [huEq]
      simp only [Pre, run, writeBit, Function.update_of_ne hqAway.1, Function.update_of_ne hqAway.2]
      exact hcar q (List.mem_of_mem_take hq)
  exact FoldLoanTop.choose_run d false _ x [] clean (mappedAddLoan_760_run_eq d (by omega) _ x [] clean)

theorem unfoldLoan_760_run_eq_up_to_68 (d : Nat) (hd : d ≤ 68) (s : State) (m : List Bool)
    (hlow : s.basis L.lower = false)
    (hcar : ∀ q ∈ L.carry, s.basis q = false) :
    ∃ n, run (unfoldLoan d L) m s = run (P1Life.unfoldStep (base 760) L) n s := by
  let Pre : Program := [.CX L.parity L.lower, .CX L.rmsb L.lower, .X L.lower,
    .CCX L.parity L.lower L.one, .CX L.lower L.rmsb,
    .CX L.parity L.rmsb, .X L.rmsb]
  let Post : Program := [.CX L.lower L.rmsb, .CX L.rmsb L.lower,
    .measureX L.one [] [.CZ L.parity L.rmsb]]
  let MidP := Q6LifetimeResearch.move (base 760) L.rmsb
    (FoldLoanTop.choose d L true)
  let MidQ := Q6LifetimeResearch.move (base 760) L.rmsb
    (StairLoan.mappedSubLoan 0 StairLoan.retiredRoles (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one)
  have hP : unfoldLoan d L = Pre ++ (MidP ++ Post) := by
    delta unfoldLoan; simp only [Pre, MidP, Post, List.append_assoc]
  have hQ : P1Life.unfoldStep (base 760) L = Pre ++ (MidQ ++ Post) := by
    delta P1Life.unfoldStep
    rw [show mappedSub (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one =
        StairLoan.mappedSubLoan 0 StairLoan.retiredRoles (ShortBiasedFold.lowBits L) L.low (L.carry.take 254) L.one from
        (StairLoan.mappedSubLoan_zero _ _ _ _ _).symm]
    simp only [Pre, MidQ, Post, List.append_assoc]
  rw [hP, hQ]
  apply OddFullPassBridge.replace_mid Pre MidP MidQ Post s m
  intro x
  refine ⟨[], ?_⟩
  let u := run Pre (m.take (measurementCount Pre)) s
  have huEq : u = run Pre [] s := OddFullPassBridge.run_zero_meas Pre (by decide +kernel) _ [] s
  have hurmsb : u.basis L.rmsb = false := by
    rw [huEq]
    have h1 : L.parity ≠ L.lower := by decide +kernel
    have h2 : L.parity ≠ L.one := by decide +kernel
    have h3 : L.parity ≠ L.rmsb := by decide +kernel
    have h4 : L.rmsb ≠ L.lower := by decide +kernel
    have h5 : L.rmsb ≠ L.one := by decide +kernel
    have h6 : L.lower ≠ L.one := by decide +kernel
    simp only [Pre, run, writeBit, Function.update_self,
      Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
      Function.update_of_ne h4, Function.update_of_ne h5, Function.update_of_ne h6,
      Function.update_of_ne h1.symm, Function.update_of_ne h2.symm, Function.update_of_ne h3.symm,
      Function.update_of_ne h4.symm, Function.update_of_ne h5.symm, Function.update_of_ne h6.symm, hlow]
    cases s.basis L.parity <;> cases s.basis L.rmsb <;> rfl
  apply OddFullPassBridge.move_run_eq (base 760) L.rmsb _ _ u x []
  have clean : ∀ q ∈ L.carry.take 254, (pullState (Equiv.swap (base 760) L.rmsb) u).basis q = false := by
    intro q hq
    by_cases hq760 : q = base 760
    · subst hq760; simp only [pullState, Equiv.swap_apply_left]; exact hurmsb
    · have hqAway : q ≠ L.rmsb ∧ q ≠ L.one ∧ q ≠ L.lower := by
        have hchk : (L.carry.take 254).all (fun z => decide (z ≠ L.rmsb ∧ z ≠ L.one ∧ z ≠ L.lower)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hchk q hq)
      simp only [pullState, Equiv.swap_apply_of_ne_of_ne hq760 hqAway.1]
      rw [huEq]
      simp only [Pre, run, writeBit, Function.update_of_ne hqAway.1, Function.update_of_ne hqAway.2.1,
        Function.update_of_ne hqAway.2.2]
      exact hcar q (List.mem_of_mem_take hq)
  exact FoldLoanTop.choose_run d true _ x [] clean (mappedSubLoan_760_run_eq d (by omega) _ x [] clean)

theorem compareBlockLoan_760_eq_p1_up_to_68 (d : Nat) (hd : d ≤ 68) (fwd : Bool)
    (s : State) (m : List Bool)
    (oneZero : s.basis L.one = false)
    (carryZero : ∀ q ∈ L.carry, s.basis q = false)
    (lowerZero : s.basis L.lower = false)
    (flag : fwd = true → s.basis L.parity = decide (regValue L.r s.basis < regValue L.y s.basis)) :
    ∃ n, run (compareBlockLoan d fwd L) m s = run (P1Life.compare (base 760) fwd L) n s := by
  refine ⟨[], ?_⟩
  have h0 : P1Life.compare (base 760) fwd L = compareBlockLoan 0 fwd L := by
    delta P1Life.compare compareBlockLoan; dsimp only
    rw [StairLoan.compareLoan_zero]
  rw [h0]
  exact compareBlockLoan_760_run_eq d (by omega) fwd s m [] oneZero carryZero lowerZero flag

theorem rawSubLoan_760_run_eq_up_to_68 (d : Nat) (hd : d ≤ 68)
    (origin : BasisState) (B : Bool) (R Y : Int)
    (hr : P1Life.OddDomain R) (hy : P1Life.OddDomain Y) (hsign : origin L.sign = B)
    (s : State) (m : List Bool)
    (hraw : DirectPass.AfterRaw DirectPass.standardEncoding L (base 760) origin (P1Life.oddSum B R Y) Y s.basis)
    (hcar : ∀ q ∈ L.carry, s.basis q = false) :
    ∃ n, run (rawSubLoan d L) m s = run (P1Life.rawSub (base 760) L) n s := by
  let xs := GuardCompression.source L
  let ys := BalancedCircuit.rawTarget L
  let cs := (Q6Structural.q6Carry L).take 255
  let a := xs.getD 0 0
  let b := ys.getD 0 0
  let c := cs.getD 0 0
  let Pre := signComplement L.sign L.y ++ notRegister ys ++ orMajor a b c ++ [.X b, .CX L.parity b]
  let Post := [.CX L.parity b, .X b] ++ orErase a b c ++ [.CX a b, .X b] ++
    notRegister ys ++ signComplement L.sign L.y ++
    [.CX b L.parity, .CX (L.ylow.getD 0 0) L.parity, .CX L.sign L.parity,
     .X L.parity, .CX L.rmsb L.one]
  let MidP := Q6LifetimeResearch.move (base 760) b
    (StairLoan.addTopLoan d StairLoan.retiredRoles (xs.drop 1) (ys.drop 1) (cs.drop 1) c)
  let MidQ := Q6LifetimeResearch.move (base 760) b
    (StairLoan.addTopLoan 0 StairLoan.retiredRoles (xs.drop 1) (ys.drop 1) (cs.drop 1) c)
  have hP : rawSubLoan d L = Pre ++ (MidP ++ Post) := by
    delta rawSubLoan; simp only [Pre, MidP, Post, xs, ys, cs, a, b, c, List.append_assoc]
  have hQ : P1Life.rawSub (base 760) L = Pre ++ (MidQ ++ Post) := by
    delta P1Life.rawSub; dsimp only
    rw [show Q6LifetimeResearch.addTop (xs.drop 1) (ys.drop 1) (cs.drop 1) c =
        StairLoan.addTopLoan 0 StairLoan.retiredRoles (xs.drop 1) (ys.drop 1) (cs.drop 1) c from
        (StairLoan.addTopLoan_zero _ _ _ _ _).symm]
    simp only [Pre, MidQ, Post, xs, ys, cs, a, b, c, orMajor, orErase, P1Life.orMajor, P1Life.orErase, List.append_assoc]
  rw [hP, hQ]
  apply OddFullPassBridge.replace_mid Pre MidP MidQ Post s m
  intro x
  refine ⟨[], ?_⟩
  let u := run Pre (m.take (measurementCount Pre)) s
  have hPreM : measurementCount Pre = 0 := by
    have h1 := (signComplement_counts L.sign L.y).2
    have h2 := (notRegister_counts ys).2
    have h3 : measurementCount (orMajor a b c) = 0 := by decide +kernel
    have h4 : measurementCount [.X b, .CX L.parity b] = 0 := by decide +kernel
    simp only [Pre, measurementCount_append, h1, h2, h3, h4]
  have huEq : u = run [.X b, .CX L.parity b] []
      (run (orMajor a b c) [] (run (notRegister ys) [] (run (signComplement L.sign L.y) [] s))) := by
    dsimp only [u]
    rw [OddFullPassBridge.run_zero_meas Pre hPreM _ [],
        show Pre = signComplement L.sign L.y ++ notRegister ys ++ orMajor a b c ++ [.X b, .CX L.parity b] from rfl,
        run_append, run_append, run_append]
    simp [List.take_nil, List.drop_nil]
  have hyND : L.y.Nodup := PeakNodup.nodup_of_mask _ (by decide +kernel)
  have hysND : ys.Nodup := PeakNodup.nodup_of_mask _ (by decide +kernel)
  have hsignY : L.sign ∉ L.y := by decide +kernel
  let st1 := run (signComplement L.sign L.y) [] s
  let st2 := run (notRegister ys) [] st1
  let st3 := run (orMajor a b c) [] st2
  have hst1 (q : Wire) : st1.basis q = if q ∈ L.y then s.basis q ^^ s.basis L.sign else s.basis q :=
    GuardCompression.complement_bit L.sign L.y hyND hsignY s [] q
  have hst2 (q : Wire) : st2.basis q = if q ∈ ys then !st1.basis q else st1.basis q :=
    congrFun (congrArg State.basis (notRegister_correct ys hysND st1 [])) q
  have hst3_away (q : Wire) (hqc : q ≠ c) : st3.basis q = st2.basis q := by
    have hab : a ≠ b := by decide +kernel
    have hac : a ≠ c := by decide +kernel
    have hbc : b ≠ c := by decide +kernel
    by_cases hqa : q = a
    · subst hqa; simp [st3, orMajor, run, writeBit, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
    · by_cases hqb : q = b
      · subst hqb; simp [st3, orMajor, run, writeBit, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
      · simp [st3, orMajor, run, writeBit, hqa, hqb, hqc]
  have hu_away (q : Wire) (hqb : q ≠ b) : u.basis q = st3.basis q := by
    rw [huEq]; simp [st3, st2, st1, run, writeBit, hqb]
  have hpar_eq_b : s.basis L.parity = s.basis b := by
    have tlen : ys.length = 257 := by decide +kernel
    have htd : signedRegValue ys s.basis = P1Life.oddSum B R Y := by
      unfold signedRegValue; rw [tlen, hraw.1]
      have ht := P1Life.oddSum_signed B R Y hr hy
      exact decode_encodeWord 257 (by decide) _ ht
    have hbit : s.basis L.r0 = originalParity (P1Life.oddSum B R Y) := by
      apply word_parity L.r0 (L.rtail ++ [L.rmsb, L.one]) s.basis _
      simpa only [ys, BalancedCircuit.rawTarget, BalancedCleanup.Layout.r, BalancedCleanup.Layout.low,
        List.cons_append, List.append_assoc, List.singleton_append] using htd
    exact hraw.2.2.1.trans hbit.symm
  have hu_b : u.basis b = false := by
    rw [huEq]
    have hpb : L.parity ≠ b := by decide +kernel
    have hpc : L.parity ≠ c := by decide +kernel
    have hbc : b ≠ c := by decide +kernel
    have hbYs : b ∈ ys := by decide +kernel
    have hpYs : L.parity ∉ ys := by decide +kernel
    have hbY : b ∉ L.y := by decide +kernel
    have hpY : L.parity ∉ L.y := by decide +kernel
    change (run [.X b, .CX L.parity b] [] st3).basis b = false
    simp only [run, writeBit, Function.update_self, Function.update_of_ne hpb]
    rw [hst3_away b hbc, hst3_away L.parity hpc, hst2 b, hst2 L.parity,
        if_pos hbYs, if_neg hpYs, hst1 b, hst1 L.parity, if_neg hbY, if_neg hpY, hpar_eq_b]
    cases s.basis b <;> rfl
  have hclean_u : ∀ (q : Nat), q ∈ cs.drop 1 ++ [L.carry.getD 255 0] →
      (pullState (Equiv.swap (base 760) b) u).basis q = false := by
    intro q hq
    have hlast : (L.carry.getD 255 0 : Nat) = 1042 := by decide +kernel
    have hq_rng : (529 ≤ q ∧ q < 781) ∨ q = 1556 ∨ q = 1813 ∨ q = 1042 := by
      simp only [List.mem_append, List.mem_singleton, hlast] at hq
      rcases hq with h1 | rfl
      · have h1' := (OddFullPassBridge.mem_q6Carry255_drop1_iff q).mp h1
        rcases h1' with a | b | c'
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr (Or.inl c'))
      · exact Or.inr (Or.inr (Or.inr rfl))
    by_cases hq760 : q = base 760
    · subst hq760; simp only [pullState, Equiv.swap_apply_left]; exact hu_b
    · have hb_val : (b : Nat) = 2072 := rfl
      have hc_val : (c : Nat) = 528 := by decide +kernel
      have hqb : q ≠ b := by rw [hb_val]; omega
      have hqc : q ≠ c := by rw [hc_val]; omega
      have hqy : q ∉ L.y := by rw [OddFullPassBridge.mem_L760_y_iff]; omega
      have hqys : q ∉ ys := by
        simp only [ys, BalancedCircuit.rawTarget, List.mem_append, List.mem_singleton, OddFullPassBridge.mem_L760_r_iff]
        have ho_val : (L.one : Nat) = 1043 := rfl
        rw [ho_val]; omega
      simp only [pullState, Equiv.swap_apply_of_ne_of_ne hq760 hqb]
      rw [hu_away q hqb, hst3_away q hqc, hst2 q, if_neg hqys, hst1 q, if_neg hqy]
      by_cases hlo : q = L.lower
      · rw [hlo]; exact hraw.2.2.2.1
      · have hlo_val : (L.lower : Nat) = 1813 := rfl
        rw [hlo_val] at hlo
        exact hcar q ((OddFullPassBridge.mem_L760_carry_iff q).mpr (by omega))
  apply OddFullPassBridge.move_run_eq (base 760) b _ _ u x []
  apply addTopLoan_760_run_eq d (by omega) (pullState (Equiv.swap (base 760) b) u) x [] hclean_u
  -- Post-condition: after `addInPlace` on `v0 = pullState (swap (base 760) b) u`, `L.one = L.rmsb`.
  let v0 := pullState (Equiv.swap (base 760) b) u
  have hmv : ∀ (ws : List Wire) (bs : BasisState), mappedValue (mappedRead ws false) bs = regValue ws bs := by
    intro ws bs; induction ws with
    | nil => rfl
    | cons w ws ih =>
      have hstep : mappedValue (mappedRead (w :: ws) false) bs =
          (bs w).toNat + 2 * mappedValue (mappedRead ws false) bs := by
        simp [mappedRead, mappedValue, MappedBit.value]
      have hreg : regValue (w :: ws) bs = (if bs w = true then 1 else 0) + 2 * regValue ws bs := rfl
      rw [hstep, hreg, ih]; cases bs w <;> simp
  have hadd_eq : ∀ (bs as cs : List Wire) (cin : Wire),
      as.length = bs.length → cs.length + 1 = bs.length →
      addInPlace as bs cs cin = mappedAdd (mappedRead as false) bs cs cin := by
    intro bs
    induction bs with
    | nil =>
      intro as cs cin _ hc; simp at hc
    | cons b bs ih =>
      intro as cs cin ha hc
      cases as with
      | nil => simp at ha
      | cons a as =>
        cases bs with
        | nil =>
          cases as with
          | cons _ _ => simp at ha
          | nil =>
            cases cs with
            | cons _ _ => simp at hc
            | nil => rfl
        | cons b2 bs2 =>
          cases as with
          | nil => simp at ha
          | cons a2 as2 =>
            cases cs with
            | nil => simp at hc
            | cons c cs =>
              simp only [addInPlace, mappedAdd, mappedRead, List.map_cons,
                mappedMajority, mappedEraseCarry, mappedSum]
              rw [ih (a2 :: as2) cs c (by simpa using ha) (by simpa using hc)]
              rfl
  have hnd_add : (c :: ((L.low.drop 1 ++ [L.rmsb, L.one]) ++
      (cs.drop 1 ++ [L.carry.getD 255 0]))).Nodup :=
    PeakNodup.nodup_of_mask _ (by decide +kernel)
  have haway_add : ∀ (q : Nat), q ∈ mappedWires (mappedRead (L.ylow.drop 1 ++ [L.ymsb, L.ymsb]) false) →
      q ∉ c :: ((L.low.drop 1 ++ [L.rmsb, L.one]) ++ (cs.drop 1 ++ [L.carry.getD 255 0])) := by
    intro q hq
    have hw := OddFullPassBridge.mem_mappedWires_read _ q hq
    have hqy_rng : 786 ≤ q ∧ q < 1042 := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hdrop | rfl | rfl
      · exact (OddFullPassBridge.mem_L760_y_iff q).mp (List.mem_append_left _ (List.mem_of_mem_drop hdrop))
      · have hy_val : (L.ymsb : Nat) = 1041 := rfl; rw [hy_val]; omega
      · have hy_val : (L.ymsb : Nat) = 1041 := rfl; rw [hy_val]; omega
    have hlast : (L.carry.getD 255 0 : Nat) = 1042 := by decide +kernel
    have hc_val : (c : Nat) = 528 := by decide +kernel
    have hrm_val : (L.rmsb : Nat) = 2327 := rfl
    have ho_val : (L.one : Nat) = 1043 := rfl
    rw [hlast]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    rintro (rfl | ((hlow | rfl | rfl) | (hcar | rfl)))
    · rw [hc_val] at hqy_rng; omega
    · have hrr := (OddFullPassBridge.mem_L760_r_iff q).mp (List.mem_append_left _ (List.mem_of_mem_drop hlow)); omega
    · rw [hrm_val] at hqy_rng; omega
    · rw [ho_val] at hqy_rng; omega
    · have hcar' := (OddFullPassBridge.mem_q6Carry255_drop1_iff q).mp hcar; omega
    · omega
  have hmc := mappedAdd_correct (mappedRead (L.ylow.drop 1 ++ [L.ymsb, L.ymsb]) false)
    (L.low.drop 1 ++ [L.rmsb, L.one]) (cs.drop 1 ++ [L.carry.getD 255 0]) c
    hnd_add haway_add (by decide +kernel) (by decide +kernel) v0 [] hclean_u
  rw [hadd_eq _ _ _ _ (by decide +kernel) (by decide +kernel)]
  have hrv : regValue (L.low.drop 1 ++ [L.rmsb, L.one])
      (run (mappedAdd (mappedRead (L.ylow.drop 1 ++ [L.ymsb, L.ymsb]) false)
        (L.low.drop 1 ++ [L.rmsb, L.one]) (cs.drop 1 ++ [L.carry.getD 255 0]) c) [] v0).basis =
      (regValue (L.ylow.drop 1 ++ [L.ymsb, L.ymsb]) v0.basis +
       regValue (L.low.drop 1 ++ [L.rmsb, L.one]) v0.basis + (v0.basis c).toNat) % 2 ^ 256 := by
    rw [hmc.2.2, hmv]; rfl
  apply DirectPass.extended_bits (L.low.drop 1) L.rmsb L.one _
  rw [show (L.low.drop 1).length = 254 by decide +kernel, hrv]
  -- Relate v0 on xs.drop 1, ys.drop 1, c back to st2
  have hv0_xs : regValue (L.ylow.drop 1 ++ [L.ymsb, L.ymsb]) v0.basis =
      regValue (L.ylow.drop 1 ++ [L.ymsb, L.ymsb]) st2.basis := by
    apply regValue_congr; intro q hq
    have hchk : (L.ylow.drop 1 ++ [L.ymsb, L.ymsb]).all
        (fun z => decide (z ≠ base 760 ∧ z ≠ b ∧ z ≠ c)) = true := by decide +kernel
    have hf := of_decide_eq_true (List.all_eq_true.mp hchk q hq)
    simp only [v0, pullState, Equiv.swap_apply_of_ne_of_ne hf.1 hf.2.1]
    rw [hu_away q hf.2.1, hst3_away q hf.2.2]
  have hv0_ys : regValue (L.low.drop 1 ++ [L.rmsb, L.one]) v0.basis =
      regValue (L.low.drop 1 ++ [L.rmsb, L.one]) st2.basis := by
    apply regValue_congr; intro q hq
    have hchk : (L.low.drop 1 ++ [L.rmsb, L.one]).all
        (fun z => decide (z ≠ base 760 ∧ z ≠ b ∧ z ≠ c)) = true := by decide +kernel
    have hf := of_decide_eq_true (List.all_eq_true.mp hchk q hq)
    simp only [v0, pullState, Equiv.swap_apply_of_ne_of_ne hf.1 hf.2.1]
    rw [hu_away q hf.2.1, hst3_away q hf.2.2]
  have hv0_c : v0.basis c = carryBit (st2.basis a) (st2.basis b) true := by
    have hcb : c ≠ b := by decide +kernel
    have hc760 : c ≠ base 760 := by decide +kernel
    have hcYs : c ∉ ys := by decide +kernel
    have hcY : c ∉ L.y := by decide +kernel
    have hc0 : st2.basis c = false := by
      rw [hst2 c, if_neg hcYs, hst1 c, if_neg hcY]
      exact hcar c (by decide +kernel)
    simp only [v0, pullState, Equiv.swap_apply_of_ne_of_ne hc760 hcb]
    rw [hu_away c hcb]
    have hab : a ≠ b := by decide +kernel
    have hac : a ≠ c := by decide +kernel
    have hbc : b ≠ c := by decide +kernel
    change (run (orMajor a b c) [] st2).basis c = _
    have hc_run : (run (orMajor a b c) [] st2).basis c =
        !((st2.basis c) ^^ ((!st2.basis a) && (!st2.basis b))) := by
      simp [orMajor, run, writeBit, hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc]
    rw [hc_run, hc0]
    cases st2.basis a <;> cases st2.basis b <;> rfl
  rw [hv0_xs, hv0_ys, hv0_c]
  have hxs_split : xs = a :: (L.ylow.drop 1 ++ [L.ymsb, L.ymsb]) := by decide +kernel
  have hys_split : ys = b :: (L.low.drop 1 ++ [L.rmsb, L.one]) := by decide +kernel
  have hsum_st2 : (regValue xs st2.basis + regValue ys st2.basis + 1) % 2 ^ 257 =
      2 ^ 257 - 1 - encodeWord 257 R := by
    have hsign_s : s.basis L.sign = B := by
      have haway : L.sign ∉ ys ∧ L.sign ≠ L.parity ∧ L.sign ≠ L.lower ∧ L.sign ≠ L.one := by
        decide +kernel
      have hnr : L.sign ∉ L.r := by decide +kernel
      exact (hraw.2.2.2.2.2 L.sign hnr haway.2.1 haway.2.2.1 haway.2.2.2).trans hsign
    have hgen : ∀ (ws : List Wire) (b1 b2 : BasisState),
        (∀ q ∈ ws, b1 q = !b2 q) → regValue ws b1 = 2 ^ ws.length - 1 - regValue ws b2 := by
      intro ws b1 b2 hf
      induction ws with
      | nil => simp [regValue]
      | cons w ws ih =>
        have hlt := regValue_lt ws b2
        have ih' := ih (fun q hq => hf q (List.mem_cons_of_mem w hq))
        have hw0 := hf w (List.mem_cons_self ..)
        change (if b1 w = true then 1 else 0) + 2 * regValue ws b1 =
          2 ^ (ws.length + 1) - 1 - ((if b2 w = true then 1 else 0) + 2 * regValue ws b2)
        rw [ih', hw0, Nat.pow_succ]
        cases b2 w <;> simp <;> omega
    have hst2_ys : regValue ys st2.basis = 2 ^ 257 - 1 - encodeWord 257 (P1Life.oddSum B R Y) := by
      have hst1_ys : regValue ys st1.basis = regValue ys s.basis := by
        apply regValue_congr; intro (q : Nat) hq
        have hny : q ∉ L.y := by
          simp only [ys, BalancedCircuit.rawTarget, List.mem_append, List.mem_singleton, OddFullPassBridge.mem_L760_r_iff] at hq
          rw [OddFullPassBridge.mem_L760_y_iff]
          rcases hq with hr | rfl
          · omega
          · have ho_val : (L.one : Nat) = 1043 := rfl; rw [ho_val]; omega
        rw [hst1 q, if_neg hny]
      have hflip := hgen ys st2.basis st1.basis (fun q hq => by rw [hst2 q, if_pos hq])
      have hlen_ys : ys.length = 257 := by decide +kernel
      rw [hflip, hlen_ys, hst1_ys, hraw.1]; rfl
    have hst2_xs : regValue xs st2.basis =
        if B then 2 ^ 257 - 1 - encodeWord 257 Y else encodeWord 257 Y := by
      have hxs_in_y : ∀ (q : Nat), q ∈ xs → q ∈ L.y := by
        intro q hq
        have hxs_def : xs = L.y ++ [L.ymsb] := rfl
        rw [hxs_def, List.mem_append, List.mem_singleton] at hq
        rcases hq with hqy | hlast
        · exact hqy
        · rw [hlast, OddFullPassBridge.mem_L760_y_iff]; have hy_val : (L.ymsb : Nat) = 1041 := rfl; rw [hy_val]; omega
      have hst2_eq_st1 : regValue xs st2.basis = regValue xs st1.basis := by
        apply regValue_congr; intro (q : Nat) hq
        have hnys : q ∉ ys := by
          have hy := (OddFullPassBridge.mem_L760_y_iff q).mp (hxs_in_y q hq)
          simp only [ys, BalancedCircuit.rawTarget, List.mem_append, List.mem_singleton, OddFullPassBridge.mem_L760_r_iff]
          rintro (hr | rfl)
          · omega
          · have ho_val : (L.one : Nat) = 1043 := rfl; rw [ho_val] at hy; omega
        rw [hst2 q, if_neg hnys]
      rw [hst2_eq_st1]
      have hsrc_s : regValue xs s.basis = encodeWord 257 Y := by
        have widths := BalancedCleanup.widths L.toLayout OddFullPassBridge.hw760
        have yd : signedRegValue L.y s.basis = Y := by
          unfold signedRegValue; rw [widths.2.2.1, hraw.2.1]
          exact decode_encodeWord 256 (by decide) Y (P1Life.oddDomain_signed Y hy)
        have sd : signedRegValue xs s.basis = Y :=
          (signed_extension L.ylow L.ymsb L.ymsb s.basis rfl).trans yd
        exact word_encoding xs 257 (by decide +kernel) s.basis Y sd
      cases hB : B
      · rw [if_neg Bool.false_ne_true, ← hsrc_s]
        apply regValue_congr; intro q hq
        rw [hst1 q, hsign_s, hB]; split_ifs <;> simp
      · rw [if_pos rfl, ← hsrc_s]
        have hcomp : ∀ q ∈ xs, st1.basis q = !s.basis q := by
          intro q hq
          rw [hst1 q, if_pos (hxs_in_y q hq), hsign_s, hB]
          simp
        simpa only [show xs.length = 257 by decide +kernel] using hgen xs st1.basis s.basis hcomp
    have hadd := P1Life.oddSum_encoded 257 B R Y
    have hltR : encodeWord 257 R < 2 ^ 257 := encodeWord_bound 257 R
    have hltT : encodeWord 257 (P1Life.oddSum B R Y) < 2 ^ 257 := encodeWord_bound 257 _
    have hltY : encodeWord 257 Y < 2 ^ 257 := encodeWord_bound 257 Y
    rw [hst2_xs, hst2_ys]
    cases B <;> simp only [Bool.false_eq_true, if_false, if_true] at hadd ⊢ <;> omega
  have hext_comp : DirectPass.Extended 255 (2 ^ 257 - 1 - encodeWord 257 R) := by
    have heR := DirectPass.encoded_extended 255 R (P1Life.oddDomain_signed R hr)
    have hltR := encodeWord_bound 257 R
    rw [show (255 : Nat) + 2 = 257 from rfl] at heR
    unfold DirectPass.Extended at heR ⊢
    omega
  apply DirectPass.extended_tail (st2.basis a) (st2.basis b) true
    (regValue (L.ylow.drop 1 ++ [L.ymsb, L.ymsb]) st2.basis)
    (regValue (L.low.drop 1 ++ [L.rmsb, L.one]) st2.basis) 254
  have hcons : ∀ (bs : BasisState) (w : Wire) (ws : List Wire),
      regValue (w :: ws) bs = (bs w).toNat + 2 * regValue ws bs := by
    intro bs w ws; simp [regValue, Bool.toNat]
  have hxs_val : regValue xs st2.basis =
      (st2.basis a).toNat + 2 * regValue (L.ylow.drop 1 ++ [L.ymsb, L.ymsb]) st2.basis := by
    rw [hxs_split]; exact hcons _ _ _
  have hys_val : regValue ys st2.basis =
      (st2.basis b).toNat + 2 * regValue (L.low.drop 1 ++ [L.rmsb, L.one]) st2.basis := by
    rw [hys_split]; exact hcons _ _ _
  simpa only [← hxs_val, ← hys_val, Bool.toNat_true, hsum_st2] using hext_comp

theorem compare_after_prepare_run_eq_up_to_68 (d : Nat) (hd : d ≤ 68) (fwd : Bool)
    (U Y : Int) (B Neg : Bool)
    (hu_b : -((2 ^ 254 : Nat) : Int) ≤ U ∧ U < ((2 ^ 254 : Nat) : Int))
    (hy_b : -((2 ^ 255 : Nat) : Int) ≤ Y ∧ Y < ((2 ^ 255 : Nat) : Int))
    (u0 : State) (m x : List Bool)
    (hrv : regValue L.r u0.basis = encodeWord 255 U)
    (hyu : regValue L.y u0.basis = encodeWord 256 Y)
    (hsign : u0.basis L.sign = B)
    (hlower : u0.basis L.lower = Neg)
    (hone : u0.basis L.one = false)
    (hcar0 : ∀ q ∈ L.carry, u0.basis q = false)
    (hpar : fwd = true → u0.basis L.parity =
      DirectPass.comparisonPredicate true B Neg U Y) :
    ∃ y, run (compareBlockLoan d fwd L) x
        (run (P1Life.prepareCompare L ++ P1Life.exposure L) m u0) =
      run (P1Life.compare (base 760) fwd L) y
        (run (P1Life.prepareCompare L ++ P1Life.exposure L) m u0) := by
  let n0 : L.toLayout.wires.Nodup := (List.nodup_append'.mp OddFullPassBridge.hn760).2.1
  have hpc_eq : P1Life.prepareCompare L = DirectPass.comparePrepareMode true L.toLayout := rfl
  have hex_eq : P1Life.exposure L = DirectPass.compareExposeMode true L := rfl
  have hp0 : measurementCount (P1Life.prepareCompare L) = 0 :=
    properProgram_measurementCount _ (DirectPass.prepare_compare_proper_mode true L.toLayout n0)
  have he0 : measurementCount (P1Life.exposure L) = 0 := by decide +kernel
  rw [run_append, OddFullPassBridge.run_zero_meas (P1Life.prepareCompare L) hp0 _ [],
      OddFullPassBridge.run_zero_meas (P1Life.exposure L) he0 _ []]
  have hvals := DirectPass.prepare_compare_value_mode true L.toLayout OddFullPassBridge.hw760 n0
    U Y B Neg hu_b hy_b u0 [] hrv hyu hsign hlower
  have hrel := DirectPass.prepare_compare_low_mode true L.toLayout OddFullPassBridge.hw760 n0
    U Y B Neg hu_b hy_b u0 [] hrv hyu hsign hlower
  rw [← hpc_eq] at hvals hrel
  generalize hu1_def : run (P1Life.prepareCompare L) [] u0 = u1
  rw [hu1_def] at hvals hrel
  have hu1_sign : u1.basis L.sign = B :=
    (hvals.2.2 L.sign (OddFullPassBridge.not_mem_L760_r_of_eq 2425 rfl (by omega))
      (OddFullPassBridge.not_mem_L760_y_of_eq 2425 rfl (by omega))).trans hsign
  have hu1_low : u1.basis L.lower = Neg :=
    (hvals.2.2 L.lower (OddFullPassBridge.not_mem_L760_r_of_eq 1813 rfl (by omega))
      (OddFullPassBridge.not_mem_L760_y_of_eq 1813 rfl (by omega))).trans hlower
  have hexp := DirectPass.expose_correct_mode true L (by decide +kernel) (by decide +kernel)
    u1 [] B Neg hu1_sign hu1_low hrel
  rw [← hex_eq] at hexp
  generalize hu2_def : run (P1Life.exposure L) [] u1 = u2
  rw [hu2_def] at hexp
  have hu2_one : u2.basis L.one = false :=
    (hexp.2.2 L.one OddFullPassBridge.L760_one_ne_lower).trans
      ((hvals.2.2 L.one (OddFullPassBridge.not_mem_L760_r_of_eq 1043 rfl (by omega))
        (OddFullPassBridge.not_mem_L760_y_of_eq 1043 rfl (by omega))).trans hone)
  have hu2_car : ∀ q ∈ L.carry, u2.basis q = false := by
    intro q hq
    have hf := OddFullPassBridge.L760_carry_away q hq
    exact (hexp.2.2 q hf.1).trans ((hvals.2.2 q hf.2.1 hf.2.2).trans (hcar0 q hq))
  refine compareBlockLoan_760_eq_p1_up_to_68 d hd fwd u2 x hu2_one hu2_car hexp.2.1 ?_
  intro hfwd
  have hp_keep : u2.basis L.parity = DirectPass.comparisonPredicate true B Neg U Y :=
    (hexp.2.2 L.parity OddFullPassBridge.L760_parity_ne_lower).trans
      ((hvals.2.2 L.parity (OddFullPassBridge.not_mem_L760_r_of_eq 784 rfl (by omega))
        (OddFullPassBridge.not_mem_L760_y_of_eq 784 rfl (by omega))).trans (hpar hfwd))
  have hvr : (regValue L.r u2.basis : Int) =
      DirectPass.compareLeftValue true B Neg U + ((2 ^ 255 : Nat) : Int) := by
    rw [regValue_congr L.r u2.basis u1.basis (fun q hq =>
      hexp.2.2 q (fun heq => by
        have h := (OddFullPassBridge.mem_L760_r_iff q).mp hq
        have hl : (L.lower : Nat) = 1813 := rfl
        rw [heq, hl] at h; omega))]
    exact hvals.1
  have hvy : (regValue L.y u2.basis : Int) =
      DirectPass.compareViewedValue B Neg Y + ((2 ^ 255 : Nat) : Int) := by
    rw [regValue_congr L.y u2.basis u1.basis (fun q hq =>
      hexp.2.2 q (fun heq => by
        have h := (OddFullPassBridge.mem_L760_y_iff q).mp hq
        have hl : (L.lower : Nat) = 1813 := rfl
        rw [heq, hl] at h; omega))]
    exact hvals.2.1
  have hiff : regValue L.r u2.basis < regValue L.y u2.basis ↔
      DirectPass.compareLeftValue true B Neg U < DirectPass.compareViewedValue B Neg Y := by
    rw [← Int.ofNat_lt, hvr, hvy]
    exact Int.add_lt_add_iff_right _
  rw [hp_keep]
  simp only [DirectPass.comparisonPredicate, if_true]
  exact (decide_eq_decide.mpr hiff).symm

theorem forwardLoan_760_run_eq_literal45
    (origin : BasisState) (horig : ∀ q ∈ L.carry, origin q = false)
    (R Y : Int) (hr : P1Life.OddDomain R) (hy : P1Life.OddDomain Y)
    (s : State) (m : List Bool)
    (hs : DirectPass.AfterHalf L (base 760) origin R Y s.basis) :
    ∃ n, run (body true) m s = run (P1Life.forward (base 760) L) n s := by
  let T := P1Life.oddSum (origin L.sign) R Y
  have ht := P1Life.oddSum_bounds (origin L.sign) R Y hr hy
  have hf := P1Life.oddFold_bounds T ht
  have mt : base 760 ∈ L.carry.take 254 := List.mem_of_mem_drop OddFullPassBridge.mem760
  have hshapeP : body true =
      P1Life.p1Seed L ++ (rawAddLoan 45 L ++
        (OneReuse.newPrepare L ++ rotateRight (BalancedCircuit.rawTarget L) ++
          (foldLoan 45 L ++
            (BalancedCleanup.prepareSign L.toLayout ++ BiasedCircuit.flipBias L ++
              P1Life.prepareCompare L ++ P1Life.exposure L ++
              (compareBlockLoan 45 true L ++
                ((P1Life.exposure L).reverse ++ (P1Life.prepareCompare L).reverse ++
                  (Q6LifetimeResearch.move (base 760) L.rmsb (short h.toNat) ++
                    (BalancedCleanup.prepareSign L.toLayout).reverse))))))) := by
    simp only [body, Bool.false_eq_true, if_true, OddFullPassBridge.p1Seed_eq, OddFullPassBridge.prepareCompare_eq, OddFullPassBridge.exposure_eq, List.append_assoc]
  rw [hshapeP]
  -- Step 1: replace `rawAddLoan 45 L` with `P1Life.rawAdd (base 760) L`
  have h1 : ∃ n1, run (P1Life.p1Seed L ++ (rawAddLoan 45 L ++
        (OneReuse.newPrepare L ++ rotateRight (BalancedCircuit.rawTarget L) ++
          (foldLoan 45 L ++
            (BalancedCleanup.prepareSign L.toLayout ++ BiasedCircuit.flipBias L ++
              P1Life.prepareCompare L ++ P1Life.exposure L ++
              (compareBlockLoan 45 true L ++
                ((P1Life.exposure L).reverse ++ (P1Life.prepareCompare L).reverse ++
                  (Q6LifetimeResearch.move (base 760) L.rmsb (short h.toNat) ++
                    (BalancedCleanup.prepareSign L.toLayout).reverse)))))))) m s =
      run (P1Life.p1Seed L ++ (P1Life.rawAdd (base 760) L ++
        (OneReuse.newPrepare L ++ rotateRight (BalancedCircuit.rawTarget L) ++
          (foldLoan 45 L ++
            (BalancedCleanup.prepareSign L.toLayout ++ BiasedCircuit.flipBias L ++
              P1Life.prepareCompare L ++ P1Life.exposure L ++
              (compareBlockLoan 45 true L ++
                ((P1Life.exposure L).reverse ++ (P1Life.prepareCompare L).reverse ++
                  (Q6LifetimeResearch.move (base 760) L.rmsb (short h.toNat) ++
                    (BalancedCleanup.prepareSign L.toLayout).reverse)))))))) n1 s := by
    apply OddFullPassBridge.replace_mid
    intro x
    have hsp := DirectPass.seed_prepare true (base 760) L OddFullPassBridge.hw760 OddFullPassBridge.hn760 OddFullPassBridge.mem760 origin R Y
      (P1Life.oddDomain_signed R hr) (P1Life.oddDomain_signed Y hy) s
      (m.take (measurementCount (P1Life.p1Seed L))) hs
    rcases hsp with ⟨_, htop, hpv, _, _, _, _, hcleanQ, hframe⟩
    have hlow : (run (P1Life.p1Seed L) (m.take (measurementCount (P1Life.p1Seed L))) s).basis L.lower = false :=
      hcleanQ L.lower (by decide +kernel) (by decide +kernel)
    have hclean254 : DirectPass.CleanExcept (L.carry.take 254) (base 760)
        (run (P1Life.p1Seed L) (m.take (measurementCount (P1Life.p1Seed L))) s).basis := by
      intro q hq hne
      exact hcleanQ q (by rw [DirectPass.active_carry_shape L OddFullPassBridge.hw760]; exact List.mem_append_left _ hq) hne
    have hcar := OddFullPassBridge.carry_all_zero_of_afterHalf origin horig _ hclean254 hframe
    exact rawAddLoan_760_run_eq_up_to_68 45 (by decide) _ x ⟨htop, hpv⟩ hlow hcar
  obtain ⟨n1, hn1⟩ := h1; rw [hn1]
  -- Step 2: replace `foldLoan 45 L` with `P1Life.fold (base 760) L`
  let A2 := (P1Life.p1Seed L ++ P1Life.rawAdd (base 760) L) ++
    (OneReuse.newPrepare L ++ rotateRight (BalancedCircuit.rawTarget L))
  let B2 := BalancedCleanup.prepareSign L.toLayout ++ BiasedCircuit.flipBias L ++
    P1Life.prepareCompare L ++ P1Life.exposure L ++
    (compareBlockLoan 45 true L ++
      ((P1Life.exposure L).reverse ++ (P1Life.prepareCompare L).reverse ++
        (Q6LifetimeResearch.move (base 760) L.rmsb (short h.toNat) ++
          (BalancedCleanup.prepareSign L.toLayout).reverse)))
  have h2re : P1Life.p1Seed L ++ (P1Life.rawAdd (base 760) L ++
        (OneReuse.newPrepare L ++ rotateRight (BalancedCircuit.rawTarget L) ++
          (foldLoan 45 L ++ B2))) = A2 ++ (foldLoan 45 L ++ B2) := by
    simp only [A2, List.append_assoc]
  rw [h2re]
  have htr2 : Triple (DirectPass.AfterHalf L (base 760) origin R Y) A2
      (DirectPass.AfterShift L (base 760) origin T Y) := by
    have hrng : -((2 ^ 256 : Nat) : Int) ≤ T ∧ T < ((2 ^ 256 : Nat) : Int) := by
      have hp_lt : (p : Int) < ((2 ^ 256 : Nat) : Int) := by decide
      omega
    exact Triple.seq (P1Life.seed_to_raw (base 760) L OddFullPassBridge.hw760 OddFullPassBridge.hn760 OddFullPassBridge.mem760 origin R Y hr hy)
      (DirectPass.shift_boundary_full (base 760) L OddFullPassBridge.hw760 OddFullPassBridge.hn760 origin T Y hrng)
  have h2 : ∃ n2, run (A2 ++ (foldLoan 45 L ++ B2)) n1 s =
      run (A2 ++ (P1Life.fold (base 760) L ++ B2)) n2 s := by
    apply OddFullPassBridge.replace_mid
    intro x
    have hsh := (htr2 s (n1.take (measurementCount A2)) hs).2
    rcases hsh with ⟨_, _, ⟨_, hlow, _⟩, hrmsb, hclean, hframe⟩
    exact foldLoan_760_run_eq_up_to_68 45 (by decide) _ x (hlow.trans hrmsb.symm)
      (OddFullPassBridge.carry_all_zero_of_afterHalf origin horig _ hclean hframe)
  obtain ⟨n2, hn2⟩ := h2; rw [hn2]
  -- Step 3: replace `compareBlockLoan 45 true L` with `P1Life.compare (base 760) true L`
  let A3f := (P1Life.p1Seed L ++ P1Life.rawAdd (base 760) L) ++
    (OneReuse.newPrepare L ++ rotateRight (BalancedCircuit.rawTarget L) ++ P1Life.fold (base 760) L) ++
    (BalancedCleanup.prepareSign L.toLayout ++ BiasedCircuit.flipBias L)
  let Front3 := P1Life.prepareCompare L ++ P1Life.exposure L
  let A3 := A3f ++ Front3
  let B3 := (P1Life.exposure L).reverse ++ (P1Life.prepareCompare L).reverse ++
    (Q6LifetimeResearch.move (base 760) L.rmsb (short h.toNat) ++
      (BalancedCleanup.prepareSign L.toLayout).reverse)
  have h3re : A2 ++ (P1Life.fold (base 760) L ++ B2) = A3 ++ (compareBlockLoan 45 true L ++ B3) := by
    simp only [A2, B2, A3, A3f, Front3, B3, List.append_assoc]
  rw [h3re]
  have htr3f : Triple (DirectPass.AfterHalf L (base 760) origin R Y) A3f
      (DirectPass.InverseComparison DirectPass.oddEncoding L (base 760) origin T (P1Life.oddFold T) Y) :=
    Triple.seq (Triple.seq (P1Life.seed_to_raw (base 760) L OddFullPassBridge.hw760 OddFullPassBridge.hn760 OddFullPassBridge.mem760 origin R Y hr hy)
      (P1Life.raw_to_fold (base 760) L OddFullPassBridge.hw760 OddFullPassBridge.hn760 mt origin T Y ht))
      (P1Life.fold_view (base 760) L OddFullPassBridge.hw760 OddFullPassBridge.hn760 origin T (P1Life.oddFold T) Y hf)
  have h3 : ∃ n3, run (A3 ++ (compareBlockLoan 45 true L ++ B3)) n2 s =
      run (A3 ++ (P1Life.compare (base 760) true L ++ B3)) n3 s := by
    apply OddFullPassBridge.replace_mid
    intro x
    rw [show A3 = A3f ++ (P1Life.prepareCompare L ++ P1Life.exposure L) from rfl, run_append]
    have hinv := (htr3f s ((n2.take (measurementCount A3)).take (measurementCount A3f)) hs).2
    generalize hu0_def : run A3f ((n2.take (measurementCount A3)).take (measurementCount A3f)) s = u0
    rw [hu0_def] at hinv
    rcases hinv with ⟨hlow, hrmsb, hyu, ⟨hpar, hlower, hone⟩, hclean, hframe⟩
    have hrv : regValue L.r u0.basis = encodeWord 255 (P1Life.oddNormalized (P1Life.oddFold T)) := by
      change regValue (L.low ++ [L.rmsb]) u0.basis = _
      rw [regValue_append, hlow, OddFullPassBridge.oddEncoding_norm, OddFullPassBridge.regValue_singleton_false _ _ hrmsb, Nat.mul_zero, Nat.add_zero]
    have hsign : u0.basis L.sign = origin L.sign :=
      hframe L.sign (OddFullPassBridge.not_mem_L760_r_of_eq 2425 rfl (by omega))
        OddFullPassBridge.L760_sign_ne_parity OddFullPassBridge.L760_sign_ne_lower OddFullPassBridge.L760_sign_ne_one
    have hu_b : -((2 ^ 254 : Nat) : Int) ≤ P1Life.oddNormalized (P1Life.oddFold T) ∧
        P1Life.oddNormalized (P1Life.oddFold T) < ((2 ^ 254 : Nat) : Int) := by
      have hb := P1Life.oddNormalized_bounds (P1Life.oddFold T) hf
      have hc := constants; omega
    have hpar_eq : true = true → u0.basis L.parity =
        DirectPass.comparisonPredicate true (origin L.sign) (negative (P1Life.oddFold T))
          (P1Life.oddNormalized (P1Life.oddFold T)) Y := fun _ => by
      rw [hpar, P1Life.odd_comparison_predicate]
      exact P1Life.oddComparison_parity (origin L.sign) R Y hr hy
    exact compare_after_prepare_run_eq_up_to_68 45 (by decide) true (P1Life.oddNormalized (P1Life.oddFold T)) Y
      (origin L.sign) (negative (P1Life.oddFold T)) hu_b (P1Life.oddDomain_signed Y hy)
      u0 _ x hrv hyu hsign hlower hone (OddFullPassBridge.carry_all_zero_of_afterHalf origin horig u0.basis hclean hframe) hpar_eq
  obtain ⟨n3, hn3⟩ := h3; rw [hn3]
  -- Step 4: replace `short h.toNat` with `P1Life.shortConstAdd L h.toNat`
  let A4 := (P1Life.p1Seed L ++ P1Life.rawAdd (base 760) L) ++
    (OneReuse.newPrepare L ++ rotateRight (BalancedCircuit.rawTarget L) ++ P1Life.fold (base 760) L) ++
    (BalancedCleanup.prepareSign L.toLayout ++ BiasedCircuit.flipBias L ++
      P1Life.prepareCompare L ++ P1Life.exposure L ++ P1Life.compare (base 760) true L ++
      (P1Life.exposure L).reverse ++ (P1Life.prepareCompare L).reverse)
  let B4 := (BalancedCleanup.prepareSign L.toLayout).reverse
  have h4re : A3 ++ (P1Life.compare (base 760) true L ++ B3) =
      A4 ++ (Q6LifetimeResearch.move (base 760) L.rmsb (short h.toNat) ++ B4) := by
    simp only [A3, A3f, Front3, B3, A4, B4, List.append_assoc]
  rw [h4re]
  have htr4 : Triple (DirectPass.AfterHalf L (base 760) origin R Y) A4
      (DirectPass.AfterComparison DirectPass.oddEncoding L (base 760) origin (P1Life.oddFold T) Y) :=
    Triple.seq (Triple.seq (P1Life.seed_to_raw (base 760) L OddFullPassBridge.hw760 OddFullPassBridge.hn760 OddFullPassBridge.mem760 origin R Y hr hy)
      (P1Life.raw_to_fold (base 760) L OddFullPassBridge.hw760 OddFullPassBridge.hn760 mt origin T Y ht))
      (P1Life.fold_to_comparison (base 760) L OddFullPassBridge.hw760 OddFullPassBridge.hn760 OddFullPassBridge.mem760 origin R Y hr hy)
  have h4 : ∃ n4, run (A4 ++ (Q6LifetimeResearch.move (base 760) L.rmsb (short h.toNat) ++ B4)) n3 s =
      run (A4 ++ (Q6LifetimeResearch.move (base 760) L.rmsb (P1Life.shortConstAdd L h.toNat) ++ B4)) n4 s := by
    apply OddFullPassBridge.replace_mid
    intro x
    have hc := (htr4 s (n3.take (measurementCount A4)) hs).2
    rcases hc with ⟨_, hrmsb, _, ⟨hpar, _, hone⟩, hclean, hframe⟩
    exact short_move_run_eq true _ x hrmsb hone
      (OddFullPassBridge.carry_all_zero_of_afterHalf origin horig _ hclean hframe)
  obtain ⟨n4, hn4⟩ := h4
  refine ⟨n4, hn4.trans ?_⟩
  have hQ : A4 ++ (Q6LifetimeResearch.move (base 760) L.rmsb (P1Life.shortConstAdd L h.toNat) ++ B4) =
      P1Life.forward (base 760) L := by
    rw [P1Life.forward_chunks]; simp only [A4, B4, List.append_assoc]
  rw [hQ]

theorem inverseLoan_760_run_eq_literal45
    (origin : BasisState) (horig : ∀ q ∈ L.carry, origin q = false)
    (F Y : Int) (hf : P1Life.OddDomain F) (hy : P1Life.OddDomain Y)
    (s : State) (m : List Bool)
    (hs : DirectPass.AfterHalf L (base 760) origin F Y s.basis) :
    ∃ n, run (body false) m s = run (P1Life.inverse (base 760) L) n s := by
  let B := origin L.sign
  let R := P1Life.oddInverse B F Y
  let T := P1Life.oddSum B R Y
  have hr : P1Life.OddDomain R := P1Life.oddRep_bounds _
  have ht := P1Life.oddSum_bounds B R Y hr hy
  have hres : P1Life.oddFold T = F := P1Life.oddForward_inverse B F Y hf hy
  have hival : originalParity T = decide (P1Life.oddComparisonLeft F < P1Life.oddComparisonY B F Y) := by
    have h0 := P1Life.oddComparison_parity B R Y hr hy
    rwa [hres] at h0
  have mt : base 760 ∈ L.carry.take 254 := List.mem_of_mem_drop OddFullPassBridge.mem760
  have hshapeP : body false =
      BalancedCleanup.prepareSign L.toLayout ++
        (Q6LifetimeResearch.move (base 760) L.rmsb (short (encodeWord 255 (-h))) ++
          (P1Life.prepareCompare L ++ P1Life.exposure L ++
            (compareBlockLoan 45 false L ++
              ((P1Life.exposure L).reverse ++ (P1Life.prepareCompare L).reverse ++
                BiasedInverse.unbiasView L ++
                (unfoldLoan 45 L ++
                  (rotateLeft (BalancedCircuit.rawTarget L) ++ [.CX L.parity L.r0] ++
                    rawSubLoan 45 L)))))) := by
    simp only [body, Bool.false_eq_true, if_false, OddFullPassBridge.prepareCompare_eq, OddFullPassBridge.exposure_eq, List.append_assoc]
  rw [hshapeP]
  -- Step 1: shortConstAddLoan
  have h1 : ∃ n1, run (BalancedCleanup.prepareSign L.toLayout ++
        (Q6LifetimeResearch.move (base 760) L.rmsb (short (encodeWord 255 (-h))) ++
          (P1Life.prepareCompare L ++ P1Life.exposure L ++
            (compareBlockLoan 45 false L ++
              ((P1Life.exposure L).reverse ++ (P1Life.prepareCompare L).reverse ++
                BiasedInverse.unbiasView L ++
                (unfoldLoan 45 L ++
                  (rotateLeft (BalancedCircuit.rawTarget L) ++ [.CX L.parity L.r0] ++
                    rawSubLoan 45 L))))))) m s =
      run (BalancedCleanup.prepareSign L.toLayout ++
        (Q6LifetimeResearch.move (base 760) L.rmsb (P1Life.shortConstAdd L (encodeWord 255 (-h))) ++
          (P1Life.prepareCompare L ++ P1Life.exposure L ++
            (compareBlockLoan 45 false L ++
              ((P1Life.exposure L).reverse ++ (P1Life.prepareCompare L).reverse ++
                BiasedInverse.unbiasView L ++
                (unfoldLoan 45 L ++
                  (rotateLeft (BalancedCircuit.rawTarget L) ++ [.CX L.parity L.r0] ++
                    rawSubLoan 45 L))))))) n1 s := by
    apply OddFullPassBridge.replace_mid
    intro x
    have hu := (P1Life.prepare_sign_odd (base 760) L OddFullPassBridge.hw760 OddFullPassBridge.hn760 origin F Y hf s
      (m.take (measurementCount (BalancedCleanup.prepareSign L.toLayout))) hs).2
    rcases hu with ⟨_, hrmsb, _, ⟨hpar, _, hone⟩, hclean, hframe⟩
    exact short_move_run_eq false _ x hrmsb hone
      (OddFullPassBridge.carry_all_zero_of_afterHalf origin horig _ hclean hframe)
  obtain ⟨n1, hn1⟩ := h1; rw [hn1]
  -- Step 2: compareBlockLoan 45 false L
  let A2f := BalancedCleanup.prepareSign L.toLayout ++
    Q6LifetimeResearch.move (base 760) L.rmsb (P1Life.shortConstAdd L (encodeWord 255 (-h)))
  let A2 := A2f ++ (P1Life.prepareCompare L ++ P1Life.exposure L)
  let B2 := (P1Life.exposure L).reverse ++ (P1Life.prepareCompare L).reverse ++
    BiasedInverse.unbiasView L ++
    (unfoldLoan 45 L ++
      (rotateLeft (BalancedCircuit.rawTarget L) ++ [.CX L.parity L.r0] ++ rawSubLoan 45 L))
  have h2re : BalancedCleanup.prepareSign L.toLayout ++
        (Q6LifetimeResearch.move (base 760) L.rmsb (P1Life.shortConstAdd L (encodeWord 255 (-h))) ++
          (P1Life.prepareCompare L ++ P1Life.exposure L ++ (compareBlockLoan 45 false L ++ B2))) =
      A2 ++ (compareBlockLoan 45 false L ++ B2) := by
    simp only [A2, A2f, List.append_assoc]
  rw [h2re]
  have htr2f : Triple (DirectPass.AfterHalf L (base 760) origin F Y) A2f
      (DirectPass.AfterComparison DirectPass.oddEncoding L (base 760) origin F Y) :=
    Triple.seq (P1Life.prepare_sign_odd (base 760) L OddFullPassBridge.hw760 OddFullPassBridge.hn760 origin F Y hf)
      (P1Life.normalize_boundary (base 760) L OddFullPassBridge.hw760 OddFullPassBridge.hn760 OddFullPassBridge.mem760 origin F Y)
  have h2 : ∃ n2, run (A2 ++ (compareBlockLoan 45 false L ++ B2)) n1 s =
      run (A2 ++ (P1Life.compare (base 760) false L ++ B2)) n2 s := by
    apply OddFullPassBridge.replace_mid
    intro x
    rw [show A2 = A2f ++ (P1Life.prepareCompare L ++ P1Life.exposure L) from rfl, run_append]
    have hcomp := (htr2f s ((n1.take (measurementCount A2)).take (measurementCount A2f)) hs).2
    generalize hu0_def : run A2f ((n1.take (measurementCount A2)).take (measurementCount A2f)) s = u0
    rw [hu0_def] at hcomp
    rcases hcomp with ⟨hlow, hrmsb, hyu, ⟨_, hlower, hone⟩, hclean, hframe⟩
    have hrv : regValue L.r u0.basis = encodeWord 255 (P1Life.oddNormalized F) := by
      change regValue (L.low ++ [L.rmsb]) u0.basis = _
      rw [regValue_append, hlow, OddFullPassBridge.oddEncoding_norm, OddFullPassBridge.regValue_singleton_false _ _ hrmsb, Nat.mul_zero, Nat.add_zero]
    have hsign : u0.basis L.sign = B :=
      hframe L.sign (OddFullPassBridge.not_mem_L760_r_of_eq 2425 rfl (by omega))
        OddFullPassBridge.L760_sign_ne_parity OddFullPassBridge.L760_sign_ne_lower OddFullPassBridge.L760_sign_ne_one
    have hu_b : -((2 ^ 254 : Nat) : Int) ≤ P1Life.oddNormalized F ∧ P1Life.oddNormalized F < ((2 ^ 254 : Nat) : Int) := by
      have hb := P1Life.oddNormalized_bounds F hf; have hc := constants; omega
    exact compare_after_prepare_run_eq_up_to_68 45 (by decide) false (P1Life.oddNormalized F) Y B (negative F)
      hu_b (P1Life.oddDomain_signed Y hy) u0 _ x hrv hyu hsign hlower hone
      (OddFullPassBridge.carry_all_zero_of_afterHalf origin horig u0.basis hclean hframe)
      (fun e => absurd e Bool.false_ne_true)
  obtain ⟨n2, hn2⟩ := h2; rw [hn2]
  -- Step 3: unfoldLoan
  let A3 := A2f ++ (P1Life.prepareCompare L ++ P1Life.exposure L ++
    P1Life.compare (base 760) false L ++ (P1Life.exposure L).reverse ++
    (P1Life.prepareCompare L).reverse ++ BiasedInverse.unbiasView L)
  let B3 := rotateLeft (BalancedCircuit.rawTarget L) ++ [.CX L.parity L.r0] ++ rawSubLoan 45 L
  have h3re : A2 ++ (P1Life.compare (base 760) false L ++ B2) = A3 ++ (unfoldLoan 45 L ++ B3) := by
    simp only [A2, B2, A3, B3, List.append_assoc]
  rw [h3re]
  have htr3 : Triple (DirectPass.AfterHalf L (base 760) origin F Y) A3
      (DirectPass.AfterFold DirectPass.oddEncoding L (base 760) origin T F Y) :=
    Triple.seq htr2f (P1Life.comparison_to_fold (base 760) L OddFullPassBridge.hw760 OddFullPassBridge.hn760 OddFullPassBridge.mem760 origin T F Y hf hy hival)
  have h3 : ∃ n3, run (A3 ++ (unfoldLoan 45 L ++ B3)) n2 s =
      run (A3 ++ (P1Life.unfoldStep (base 760) L ++ B3)) n3 s := by
    apply OddFullPassBridge.replace_mid
    intro x
    have haf := (htr3 s (n2.take (measurementCount A3)) hs).2
    rcases haf with ⟨_, _, ⟨_, hlow, _⟩, hclean, hframe⟩
    exact unfoldLoan_760_run_eq_up_to_68 45 (by decide) _ x hlow (OddFullPassBridge.carry_all_zero_of_afterHalf origin horig _ hclean hframe)
  obtain ⟨n3, hn3⟩ := h3; rw [hn3]
  -- Step 4: rawSubLoan
  let A4 := A3 ++ (P1Life.unfoldStep (base 760) L ++ rotateLeft (BalancedCircuit.rawTarget L) ++ [.CX L.parity L.r0])
  have h4re : A3 ++ (P1Life.unfoldStep (base 760) L ++ B3) = A4 ++ rawSubLoan 45 L := by
    simp only [A4, B3, List.append_assoc]
  rw [h4re]
  have htr4 : Triple (DirectPass.AfterHalf L (base 760) origin F Y) A4
      (DirectPass.AfterRaw DirectPass.standardEncoding L (base 760) origin T Y) := by
    have hfr := P1Life.fold_to_raw (base 760) L OddFullPassBridge.hw760 OddFullPassBridge.hn760 mt origin T Y ht
    rw [hres] at hfr
    exact Triple.seq htr3 hfr
  have h4 : ∃ n4, run (A4 ++ rawSubLoan 45 L) n3 s =
      run (A4 ++ P1Life.rawSub (base 760) L) n4 s := by
    apply OddFullPassBridge.replace_last
    intro x
    have hraw := (htr4 s (n3.take (measurementCount A4)) hs).2
    have hcar := OddFullPassBridge.carry_all_zero_of_afterHalf origin horig _ hraw.2.2.2.2.1 hraw.2.2.2.2.2
    exact rawSubLoan_760_run_eq_up_to_68 45 (by decide) origin B R Y hr hy rfl _ x hraw hcar
  obtain ⟨n4, hn4⟩ := h4
  refine ⟨n4, hn4.trans ?_⟩
  have hQ : A4 ++ P1Life.rawSub (base 760) L = P1Life.inverse (base 760) L := by
    rw [P1Life.inverse_chunks]; simp only [A4, A3, A2f, List.append_assoc]
  rw [hQ]

theorem literal_half_law (divide : Bool) :
    RouteA.Rolling1588.HalfLaw (half divide) divide P1Life.oddWord P1Life.oddWord := by
  apply half_law
  intro X Y s m clean ready
  cases divide
  · exact inverseLoan_760_run_eq_literal45 s.basis clean _ _
      (P1Life.oddRep_bounds X) (P1Life.oddRep_bounds Y) s m ready
  · exact forwardLoan_760_run_eq_literal45 s.basis clean _ _
      (P1Life.oddRep_bounds X) (P1Life.oddRep_bounds Y) s m ready


end ECDSAAdd.Entrant.WidthTerminal45LiteralShort
