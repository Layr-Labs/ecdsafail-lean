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
import ECDSAAdd.Submission.Entrant.MainC1
-- (split from 6c298856 Main.lean lines 11227-18837; scoped state replayed)
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Arithmetic.MappedCompressed
section
section
section
section

end

end


section

section

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldParity
open Arithmetic MappedCompressed CodecBitSliceVerify WindowParityDirty
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
def addr (i : Nat) := OB5.sig 511 (NewHistory5.payloadWire base i)
def block (j : Nat) := (List.range 16).map (8*j+·)
def stable0 := List.range 80
def stable1 := List.range' 96 8
def stable2 := List.range' 120 8
def stable3 := List.range' 144 8
def stable4 := List.range' 168 8
def stable5 := List.range' 192 8
def stable6 := List.range' 216 8
def stable7 := List.range' 240 8
def stable8 := List.range' 264 16
def stable9 := List.range' 296 16
def stable10 := List.range' 328 16
def stable11 := List.range' 360 16
def stable12 := List.range' 392 16
def stable13 := List.range' 424 16
def stable14 := List.range' 456 16
def stable15 := List.range' 488 16
def stable16 := List.range' 520 16
def stable17 := List.range' 552 8
def stable18 := List.range' 576 8
def stable19 := List.range' 600 8
def stable20 := List.range' 624 8
def stable21 := List.range' 648 8
def stable22 := List.range' 672 144
theorem split : List.range 816 = stable0 ++ block 10 ++ stable1 ++ block 13 ++ stable2 ++ block 16 ++ stable3 ++ block 19 ++ stable4 ++ block 22 ++ stable5 ++ block 25 ++ stable6 ++ block 28 ++ stable7 ++ block 31 ++ stable8 ++ block 35 ++ stable9 ++ block 39 ++ stable10 ++ block 43 ++ stable11 ++ block 47 ++ stable12 ++ block 51 ++ stable13 ++ block 55 ++ stable14 ++ block 59 ++ stable15 ++ block 63 ++ stable16 ++ block 67 ++ stable17 ++ block 70 ++ stable18 ++ block 73 ++ stable19 ++ block 76 ++ stable20 ++ block 79 ++ stable21 ++ block 82 ++ stable22 := by decide +kernel
theorem join (l r : List Bool) : TraceParity5.parity (l++r) = (TraceParity5.parity l ^^ TraceParity5.parity r) := by
  induction l with
  | nil => simp [TraceParity5.parity]
  | cons x xs ih => simp only [List.cons_append,TraceParity5.parity,ih,Bool.xor_assoc]
theorem reduce (cs : Cols) (r : Nat) (l : List Nat) :
    TraceParity5.parity (l.map (fun i=>(get cs i).testBit r)) =
    (((l.map (get cs)).foldr (· ^^^ ·) 0).testBit r) := by
  induction l with
  | nil => simp [TraceParity5.parity]
  | cons i xs ih => simp only [List.map_cons,List.foldr_cons,TraceParity5.parity,ih,Nat.testBit_xor]
def sum (l : List Nat) (s : State) := TraceParity5.parity (l.map (fun i=>s.basis (addr i)))
theorem fromData (s : State) (j : Nat) (cs : Cols) (r : Nat)
    (bits : ∀ i<16,s.basis (site j i)=(get cs i).testBit r) :
    sum (block j) s=(parity cs).testBit r := by
  unfold sum block parity
  rw [List.map_map,←reduce]
  congr 1
  apply List.map_congr_left
  intro i hi; exact bits i (List.mem_range.mp hi)
theorem stable_sum (l : List Nat) (a b : State)
    (eq : ∀i∈l,a.basis (addr i)=b.basis (addr i)) : sum l a=sum l b :=
  congrArg TraceParity5.parity (List.map_congr_left eq)
def Elsewhere (i : Nat) := i<80 ∨ (96 ≤ i ∧ i<104) ∨ (120 ≤ i ∧ i<128) ∨ (144 ≤ i ∧ i<152) ∨ (168 ≤ i ∧ i<176) ∨ (192 ≤ i ∧ i<200) ∨ (216 ≤ i ∧ i<224) ∨ (240 ≤ i ∧ i<248) ∨ (264 ≤ i ∧ i<280) ∨ (296 ≤ i ∧ i<312) ∨ (328 ≤ i ∧ i<344) ∨ (360 ≤ i ∧ i<376) ∨ (392 ≤ i ∧ i<408) ∨ (424 ≤ i ∧ i<440) ∨ (456 ≤ i ∧ i<472) ∨ (488 ≤ i ∧ i<504) ∨ (520 ≤ i ∧ i<536) ∨ (552 ≤ i ∧ i<560) ∨ (576 ≤ i ∧ i<584) ∨ (600 ≤ i ∧ i<608) ∨ (624 ≤ i ∧ i<632) ∨ (648 ≤ i ∧ i<656) ∨ (672 ≤ i ∧ i<816)
def stockParity (s : State) := TraceParity5.parity (FrontierEntry1591Field.controls.map s.basis)
theorem allSum (s : State) : stockParity s=
    ((((((((((((((((((((((((((((((((((((((((((((sum stable0 s ^^ sum (block 10) s) ^^ sum stable1 s) ^^ sum (block 13) s) ^^ sum stable2 s) ^^ sum (block 16) s) ^^ sum stable3 s) ^^ sum (block 19) s) ^^ sum stable4 s) ^^ sum (block 22) s) ^^ sum stable5 s) ^^ sum (block 25) s) ^^ sum stable6 s) ^^ sum (block 28) s) ^^ sum stable7 s) ^^ sum (block 31) s) ^^ sum stable8 s) ^^ sum (block 35) s) ^^ sum stable9 s) ^^ sum (block 39) s) ^^ sum stable10 s) ^^ sum (block 43) s) ^^ sum stable11 s) ^^ sum (block 47) s) ^^ sum stable12 s) ^^ sum (block 51) s) ^^ sum stable13 s) ^^ sum (block 55) s) ^^ sum stable14 s) ^^ sum (block 59) s) ^^ sum stable15 s) ^^ sum (block 63) s) ^^ sum stable16 s) ^^ sum (block 67) s) ^^ sum stable17 s) ^^ sum (block 70) s) ^^ sum stable18 s) ^^ sum (block 73) s) ^^ sum stable19 s) ^^ sum (block 76) s) ^^ sum stable20 s) ^^ sum (block 79) s) ^^ sum stable21 s) ^^ sum (block 82) s) ^^ sum stable22 s) := by
  unfold stockParity FrontierEntry1591Field.controls ParityHost5.payloadControls
  rw [split]
  simp only [List.map_append,List.map_map,join,sum,Function.comp_def,addr]
theorem pair_step (p q s x y : Bool) : (((p ^^ x) ^^ s) ^^ ((q ^^ y) ^^ s)) = ((p ^^ q) ^^ (x ^^ y)) := by
  cases p <;> cases q <;> cases s <;> cases x <;> cases y <;> rfl
theorem fold_pair (rows : Nat→Nat) (dirs : Nat→Bool) (a b : State)
    (rest : ∀i,Elsewhere i→a.basis (addr i)=b.basis (addr i))
    (custom : ∀j,j=10 ∨ j=13 ∨ j=16 ∨ j=19 ∨ j=22 ∨ j=25 ∨ j=28 ∨ j=31 ∨ j=35 ∨ j=39 ∨ j=43 ∨ j=47 ∨ j=51 ∨ j=55 ∨ j=59 ∨ j=63 ∨ j=67 ∨ j=70 ∨ j=73 ∨ j=76 ∨ j=79 ∨ j=82 → ∀i<16,a.basis (site j i)=(get (ArchivePortAction.code (dirs j)) i).testBit (rows j))
    (stock : ∀j,j=10 ∨ j=13 ∨ j=16 ∨ j=19 ∨ j=22 ∨ j=25 ∨ j=28 ∨ j=31 ∨ j=35 ∨ j=39 ∨ j=43 ∨ j=47 ∨ j=51 ∨ j=55 ∨ j=59 ∨ j=63 ∨ j=67 ∨ j=70 ∨ j=73 ∨ j=76 ∨ j=79 ∨ j=82 → ∀i<16,b.basis (site j i)=(get (StairArchiveNativeCut.canonical (dirs j) (dirs j)) i).testBit (rows j)) :
    (stockParity a ^^ stockParity b) =
    (((((((((((((((((((((((parity (ArchivePortAction.code (dirs 10))).testBit (rows 10) ^^ (parity (StairArchiveNativeCut.canonical (dirs 10) (dirs 10))).testBit (rows 10)) ^^ ((parity (ArchivePortAction.code (dirs 13))).testBit (rows 13) ^^ (parity (StairArchiveNativeCut.canonical (dirs 13) (dirs 13))).testBit (rows 13))) ^^ ((parity (ArchivePortAction.code (dirs 16))).testBit (rows 16) ^^ (parity (StairArchiveNativeCut.canonical (dirs 16) (dirs 16))).testBit (rows 16))) ^^ ((parity (ArchivePortAction.code (dirs 19))).testBit (rows 19) ^^ (parity (StairArchiveNativeCut.canonical (dirs 19) (dirs 19))).testBit (rows 19))) ^^ ((parity (ArchivePortAction.code (dirs 22))).testBit (rows 22) ^^ (parity (StairArchiveNativeCut.canonical (dirs 22) (dirs 22))).testBit (rows 22))) ^^ ((parity (ArchivePortAction.code (dirs 25))).testBit (rows 25) ^^ (parity (StairArchiveNativeCut.canonical (dirs 25) (dirs 25))).testBit (rows 25))) ^^ ((parity (ArchivePortAction.code (dirs 28))).testBit (rows 28) ^^ (parity (StairArchiveNativeCut.canonical (dirs 28) (dirs 28))).testBit (rows 28))) ^^ ((parity (ArchivePortAction.code (dirs 31))).testBit (rows 31) ^^ (parity (StairArchiveNativeCut.canonical (dirs 31) (dirs 31))).testBit (rows 31))) ^^ ((parity (ArchivePortAction.code (dirs 35))).testBit (rows 35) ^^ (parity (StairArchiveNativeCut.canonical (dirs 35) (dirs 35))).testBit (rows 35))) ^^ ((parity (ArchivePortAction.code (dirs 39))).testBit (rows 39) ^^ (parity (StairArchiveNativeCut.canonical (dirs 39) (dirs 39))).testBit (rows 39))) ^^ ((parity (ArchivePortAction.code (dirs 43))).testBit (rows 43) ^^ (parity (StairArchiveNativeCut.canonical (dirs 43) (dirs 43))).testBit (rows 43))) ^^ ((parity (ArchivePortAction.code (dirs 47))).testBit (rows 47) ^^ (parity (StairArchiveNativeCut.canonical (dirs 47) (dirs 47))).testBit (rows 47))) ^^ ((parity (ArchivePortAction.code (dirs 51))).testBit (rows 51) ^^ (parity (StairArchiveNativeCut.canonical (dirs 51) (dirs 51))).testBit (rows 51))) ^^ ((parity (ArchivePortAction.code (dirs 55))).testBit (rows 55) ^^ (parity (StairArchiveNativeCut.canonical (dirs 55) (dirs 55))).testBit (rows 55))) ^^ ((parity (ArchivePortAction.code (dirs 59))).testBit (rows 59) ^^ (parity (StairArchiveNativeCut.canonical (dirs 59) (dirs 59))).testBit (rows 59))) ^^ ((parity (ArchivePortAction.code (dirs 63))).testBit (rows 63) ^^ (parity (StairArchiveNativeCut.canonical (dirs 63) (dirs 63))).testBit (rows 63))) ^^ ((parity (ArchivePortAction.code (dirs 67))).testBit (rows 67) ^^ (parity (StairArchiveNativeCut.canonical (dirs 67) (dirs 67))).testBit (rows 67))) ^^ ((parity (ArchivePortAction.code (dirs 70))).testBit (rows 70) ^^ (parity (StairArchiveNativeCut.canonical (dirs 70) (dirs 70))).testBit (rows 70))) ^^ ((parity (ArchivePortAction.code (dirs 73))).testBit (rows 73) ^^ (parity (StairArchiveNativeCut.canonical (dirs 73) (dirs 73))).testBit (rows 73))) ^^ ((parity (ArchivePortAction.code (dirs 76))).testBit (rows 76) ^^ (parity (StairArchiveNativeCut.canonical (dirs 76) (dirs 76))).testBit (rows 76))) ^^ ((parity (ArchivePortAction.code (dirs 79))).testBit (rows 79) ^^ (parity (StairArchiveNativeCut.canonical (dirs 79) (dirs 79))).testBit (rows 79))) ^^ ((parity (ArchivePortAction.code (dirs 82))).testBit (rows 82) ^^ (parity (StairArchiveNativeCut.canonical (dirs 82) (dirs 82))).testBit (rows 82))) := by
  have h0 := stable_sum stable0 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable0,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h1 := stable_sum stable1 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable1,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h2 := stable_sum stable2 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable2,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h3 := stable_sum stable3 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable3,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h4 := stable_sum stable4 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable4,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h5 := stable_sum stable5 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable5,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h6 := stable_sum stable6 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable6,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h7 := stable_sum stable7 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable7,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h8 := stable_sum stable8 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable8,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h9 := stable_sum stable9 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable9,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h10 := stable_sum stable10 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable10,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h11 := stable_sum stable11 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable11,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h12 := stable_sum stable12 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable12,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h13 := stable_sum stable13 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable13,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h14 := stable_sum stable14 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable14,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h15 := stable_sum stable15 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable15,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h16 := stable_sum stable16 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable16,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h17 := stable_sum stable17 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable17,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h18 := stable_sum stable18 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable18,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h19 := stable_sum stable19 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable19,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h20 := stable_sum stable20 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable20,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h21 := stable_sum stable21 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable21,List.mem_range,List.mem_range'_1] at hi
    omega))
  have h22 := stable_sum stable22 a b (fun i hi=>rest i (by
    unfold Elsewhere
    simp only [stable22,List.mem_range,List.mem_range'_1] at hi
    omega))
  rw [allSum a,
    allSum b,
    h0,
    h1,
    h2,
    h3,
    h4,
    h5,
    h6,
    h7,
    h8,
    h9,
    h10,
    h11,
    h12,
    h13,
    h14,
    h15,
    h16,
    h17,
    h18,
    h19,
    h20,
    h21,
    h22,
    fromData _ _ _ _ (custom 10 (by decide)),
    fromData _ _ _ _ (custom 13 (by decide)),
    fromData _ _ _ _ (custom 16 (by decide)),
    fromData _ _ _ _ (custom 19 (by decide)),
    fromData _ _ _ _ (custom 22 (by decide)),
    fromData _ _ _ _ (custom 25 (by decide)),
    fromData _ _ _ _ (custom 28 (by decide)),
    fromData _ _ _ _ (custom 31 (by decide)),
    fromData _ _ _ _ (custom 35 (by decide)),
    fromData _ _ _ _ (custom 39 (by decide)),
    fromData _ _ _ _ (custom 43 (by decide)),
    fromData _ _ _ _ (custom 47 (by decide)),
    fromData _ _ _ _ (custom 51 (by decide)),
    fromData _ _ _ _ (custom 55 (by decide)),
    fromData _ _ _ _ (custom 59 (by decide)),
    fromData _ _ _ _ (custom 63 (by decide)),
    fromData _ _ _ _ (custom 67 (by decide)),
    fromData _ _ _ _ (custom 70 (by decide)),
    fromData _ _ _ _ (custom 73 (by decide)),
    fromData _ _ _ _ (custom 76 (by decide)),
    fromData _ _ _ _ (custom 79 (by decide)),
    fromData _ _ _ _ (custom 82 (by decide)),
    fromData _ _ _ _ (stock 10 (by decide)),
    fromData _ _ _ _ (stock 13 (by decide)),
    fromData _ _ _ _ (stock 16 (by decide)),
    fromData _ _ _ _ (stock 19 (by decide)),
    fromData _ _ _ _ (stock 22 (by decide)),
    fromData _ _ _ _ (stock 25 (by decide)),
    fromData _ _ _ _ (stock 28 (by decide)),
    fromData _ _ _ _ (stock 31 (by decide)),
    fromData _ _ _ _ (stock 35 (by decide)),
    fromData _ _ _ _ (stock 39 (by decide)),
    fromData _ _ _ _ (stock 43 (by decide)),
    fromData _ _ _ _ (stock 47 (by decide)),
    fromData _ _ _ _ (stock 51 (by decide)),
    fromData _ _ _ _ (stock 55 (by decide)),
    fromData _ _ _ _ (stock 59 (by decide)),
    fromData _ _ _ _ (stock 63 (by decide)),
    fromData _ _ _ _ (stock 67 (by decide)),
    fromData _ _ _ _ (stock 70 (by decide)),
    fromData _ _ _ _ (stock 73 (by decide)),
    fromData _ _ _ _ (stock 76 (by decide)),
    fromData _ _ _ _ (stock 79 (by decide)),
    fromData _ _ _ _ (stock 82 (by decide))]
  rw [pair_step,pair_step,pair_step,pair_step,pair_step,pair_step,pair_step,pair_step,pair_step,pair_step,pair_step,pair_step,pair_step,pair_step,pair_step,pair_step,pair_step,pair_step,pair_step,pair_step,pair_step,pair_step,Bool.xor_self,Bool.false_xor]
end ECDSAAdd.Entrant.StairPacket.WindowFieldParity

end

section

namespace ECDSAAdd.Entrant.Stair44Kernel
open Arithmetic MappedCompressed Secp256k1 DirectSkywalk StairConcreteAssembly
open Rolling1588Lifetime
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
attribute [local irreducible] run measurementCount wires renameProgram

abbrev divLead := renameProgram phaseHost (openR true 409 ++ checkpointPrimitives.firstPack)
abbrev fieldD := StairHostsSchedule.entryFieldHosted checkpointPrimitives hostPlan
def division := (divLead ++ fieldD) ++ renameProgram phaseHost Stair44DivTerm.routedClose

theorem reallead : StairSchedule.firstPhase checkpointPrimitives =
    openS true 409 ++ checkpointPrimitives.firstPack := by
  simp only [openS,StairSchedule.firstPhase,StairSchedule.stackForward6,List.append_assoc]

theorem leadCount : measurementCount divLead =
    measurementCount (renameProgram phaseHost (StairSchedule.firstPhase checkpointPrimitives)) := by
  rw [reallead,(renameProgram_counts _ _).2,(renameProgram_counts _ _).2,measurementCount_append,measurementCount_append,open_count]

theorem leadRun {t : State} (F : EntryFrame t) (m : List Bool) :
    run divLead m t=run (renameProgram phaseHost (StairSchedule.firstPhase checkpointPrimitives)) m t := by
  apply MappedCompressed.pullState_perm_injective phaseHost
  rw [run_rename _ phaseHost.injective,run_rename _ phaseHost.injective,
    StairField13V3Clean.pull_phaseHost_entry F,reallead]
  exact with_tail true 409 F.x _ (by decide) F.x_pos F.x_lt F.sharedNodup t (StairField13V3Clean.entryInput F) _ m

theorem transferPool (v old target : State) (e : pullState phaseHost old=target)
    (h : v.phase=old.phase ∧ ∀q∈skywalkPoolWires base,v.basis q=old.basis q) :
    (pullState phaseHost v).phase=target.phase ∧
      ∀q∈skywalkPoolWires base,(pullState phaseHost v).basis q=target.basis q := by
  subst target
  exact ⟨h.1,fun q hq => h.2 _ (Stair44DivTerm.host_pool q hq)⟩

theorem division_run {t : State} (F : EntryFrame t) (m : List Bool) :
    run division m t = run (StairHostsSchedule.entryKernel checkpointPrimitives hostPlan) m t := by
  let A := Stair44DivisionCut.beforeClose checkpointPrimitives hostPlan
  let L := renameProgram phaseHost (InverseFive23.lastPhase15 false)
  have stock : StairHostsSchedule.entryKernel checkpointPrimitives hostPlan=A++L := rfl
  have same (u : List Bool) : run (divLead ++ fieldD) u t=run A u t := by
    change _=run (_++_) u t
    rw [run_append,run_append,leadCount,leadRun F]
  have cnt : measurementCount (divLead++fieldD)=measurementCount A := by
    change _=measurementCount (_++_)
    rw [measurementCount_append,measurementCount_append,leadCount]
  rw [division,stock,run_append (divLead++fieldD),run_append A,cnt,same]
  obtain ⟨v,ev⟩ : ∃ v : State,run A (m.take (measurementCount A)) t=v := ⟨_,rfl⟩
  rw [ev]
  have h := Stair44DivisionCut.pool F (m.take (measurementCount A))
  change (run A _ t).phase=_ ∧ ∀q∈skywalkPoolWires base,(run A _ t).basis q=_ at h
  rw [ev] at h
  let P := Rolling1588TickGap.firstPhase false
  have first := StairLoanField7Values.first_phase_hosted false F.sharedNodup F.historyAbove F.x _
    F.x_pos F.x_lt t [] (StairField13V3Clean.entryInput F)
  have before := run_rename phaseHost phaseHost.injective P [] t
  change pullState phaseHost (run (renameProgram phaseHost (Rolling1588TickGap.firstPhase false)) [] t)=_ at before
  rw [first,StairField13V3Clean.pull_phaseHost_entry F] at before
  apply MappedCompressed.pullState_perm_injective phaseHost
  change pullState phaseHost (run (renameProgram phaseHost _) _ v)=pullState phaseHost (run (renameProgram phaseHost _) _ v)
  rw [run_rename _ phaseHost.injective,run_rename _ phaseHost.injective]
  have good := transferPool v _ _ before h
  exact Stair44DivTerm.close F.x _ F.x_pos F.x_lt F.sharedNodup t _ (StairField13V3Clean.entryInput F) good.1 good.2 _

theorem hostReplay : ∀ k,StairSemanticComposition.HostedReplayInterface k :=
  StairSemanticComposition.hostedReplayInterface_of
    (StairHostReplayField.hostReplay_of_field (StairOpenWiring.host_replay_of StairOpenWiring.remaining))
    (StairCertificate.replay_interfaces (StairOpenWiring.stairOpen_of_remaining StairOpenWiring.remaining))

theorem division_correct : FrontierEntry1591Callers.EntryCorrect division := by
  intro hn hl ho hf x Y hx0 hx s t m input hg hs phase eq val
  let F : EntryFrame t := ⟨hn,hl,ho,hf,x,Y,hx0,hx,s,input,hg,hs,phase,eq,val⟩
  have old := StairCallerReplay.hostedEntry_correct hostReplay hn hl ho hf x Y hx0 hx s t m input hg hs phase eq val
  dsimp only at old ⊢
  rw [division_run F]
  exact old

end ECDSAAdd.Entrant.Stair44Kernel

end

section

namespace ECDSAAdd.Entrant.Stair44Kernel
open Arithmetic MappedCompressed Stair44WalkMap
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

def rawOut := Stair44PointMap.chain [(base 1542,base 500),(base 1026,base 501),(base 1541,base 502),
  (base 723,base 503),(base 724,base 504)]
def rawX := rawOut.trans (Equiv.swap (base 501) (base 514))
def changeList := [1542,1026,1541,723,724,500,501,502,503,504,514].map base

theorem off (w : Wire) (h : w∉changeList) : rawOut.symm w=w ∧ rawX.symm w=w ∧ first.symm w=w := by
  simp only [changeList,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l⟩ := h
  simp [rawOut,rawX,Stair44PointMap.chain,first,shared,Equiv.swap_apply_def,a,b,c,d,e,f,g,i,j,k,l]

theorem encode_eq (f g : Equiv.Perm Wire) (z : List Wire)
    (chk : ∀q∈changeList,f.symm q=g.symm q ∨ f.symm q∈z ∧ g.symm q∈z)
    (far : ∀q,q∉changeList → f.symm q=g.symm q) (u : State) (hu : ∀q∈z,u.basis q=false) :
    pullState f.symm u = pullState g.symm u := by
  apply State.extensionality
  · rfl
  · funext q;change u.basis (f.symm q)=u.basis (g.symm q)
    by_cases h : q∈changeList
    · rcases chk q h with eq|⟨a,b⟩
      · rw [eq]
      · rw [hu _ a,hu _ b]
    · rw [far q h]

theorem xBefore (u : State) (hz : ∀j∈Stair44WalkExit.firstClean,u.basis (base j)=false) :
    pullState first.symm u=pullState rawX.symm u := by
  apply encode_eq first rawX (Stair44WalkExit.firstClean.map base) (by decide +kernel)
    (fun q h => (off q h).2.2.trans (off q h).2.1.symm)
  intro q h
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  exact hz _ hj

theorem xAfter (u : State) (a : u.basis (base 1026)=false) (b : u.basis (base 514)=false) :
    pullState rawX.symm u=pullState rawOut.symm u := by
  apply encode_eq rawX rawOut [base 1026,base 514] (by decide +kernel)
    (fun q h => (off q h).2.1.trans (off q h).1.symm)
  intro q h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact a
  · exact b

attribute [local irreducible] run wires measurementCount Rolling1588.reverse Rolling1588TickGap.forward
  Rolling1588.Integer.regularForward Stair44WalkRun.backward ParityXExitInverse23Kernel.x1N

theorem routed_at_X (a x : Nat) (cut : 16+a∈[425,505,506]) (hx0 : 0<x) (hx : x<p) (s1 : State) (firstStage :
    W.CompactSkywalkStage base (SkywalkRails.encode false false (x:Int) (p:Int)) 1 s1.basis)
    (t : State) (enc : List Bool) (atCut : t=run (Rolling1588TickGap.forward true 1 (15+a)) enc s1)
    (mr : List Bool) :
    run (Stair44WalkRun.backward true a) mr t = pullState rawX.symm (run (Rolling1588.reverse true 1 (15+a)) mr t) := by
  have r := Rolling1588TickGap.forward_gen true x hx0 hx (15+a) 1 (by decide) (by simp only [List.mem_cons,List.not_mem_nil,or_false] at cut;omega) s1 enc
    (Rolling1588.Integer.stage_one base true x p s1 firstStage)
  have init : pullState (OB5.sig 0) s1=s1 := by
    apply State.extensionality
    · rfl
    · funext q; exact congrArg s1.basis (OB5.sig_zero q)
  rw [show 1-1=0 by decide,init] at r
  obtain ⟨raw,er⟩ : ∃ u : State,run (Rolling1588.Integer.regularForward base true 1 (15+a)) enc s1=u := ⟨_,rfl⟩
  rw [er] at r
  have et : t=pullState (OB5.sig (16+a-1)) raw := atCut.trans (by simpa only [show 1+(15+a)=16+a by omega] using r)
  have h1 := Rolling1588.Integer.stage_one base true x p s1 firstStage
  have eqb (q : Wire) (_ : q∈skywalkPoolWires base) := (congrArg (fun u : State => u.basis q) er).symm
  let R := Rolling1588.reverse true 1 (15+a)
  obtain ⟨v,ev⟩ : ∃ w,run R mr t=w := ⟨_,rfl⟩
  obtain ⟨act,ea⟩ : ∃ w,run (Stair44WalkRun.backward true a) mr t=w := ⟨_,rfl⟩
  have dec : pullState first act=v := by
    rw [←ea,←ev,et]
    exact Stair44WalkCuts.backward_record true a x cut hx0 hx s1 raw enc mr h1 eqb
  have pool : ∀q∈skywalkPoolWires base,v.basis q = s1.basis q := by
    rw [←ev,et]
    exact Stair44WalkCuts.restore_raw true a x cut hx0 hx s1 raw enc mr h1 eqb
  have z (j : Nat) (hj : j∈Stair44WalkExit.firstClean) : v.basis (base j)=false :=
    (pool _ (OB5.base_pool _ (by simp [Stair44WalkExit.firstClean] at hj; omega))).trans
      (Stair44WalkExit.first_ready true x p s1 h1 j hj)
  have revertEq (e : Equiv.Perm Wire) (u : State) : pullState e.symm (pullState e u)=u := by
    apply State.extensionality
    · rfl
    · funext q; exact congrArg u.basis (e.apply_symm_apply q)
  have registered := congrArg (pullState first.symm) dec
  rw [revertEq,xBefore v z] at registered
  change run (Stair44WalkRun.backward true a) mr t=pullState rawX.symm (run R mr t)
  rw [ea,ev]; exact registered

theorem reverseX (k x : Nat) (hx0 : 0<x) (hx : x<p) (s1 : State) (firstStage :
    W.CompactSkywalkStage base (SkywalkRails.encode false false (x:Int) (p:Int)) 1 s1.basis)
    (t : State) (enc : List Bool) (atCut : t=run (Rolling1588TickGap.forward true 1 424) enc s1)
    (m : List Bool) :
    let R := Rolling1588.reverse true 1 424
    let X := ParityXExitInverse23Kernel.x1N k
    let old := run (R++X) m t
    run (Stair44WalkRun.backward true 409 ++ renameProgram rawX X) m t = pullState rawX.symm old := by
  dsimp only
  rw [run_append,run_append,(Stair44WalkRun.metrics true 409).2.2.1,
    routed_at_X 409 x (by decide) hx0 hx s1 firstStage t enc atCut]
  apply MappedCompressed.pullState_perm_injective rawX
  rw [run_rename _ rawX.injective]
  have flip (u : State) : pullState rawX (pullState rawX.symm u)=u := by
    apply State.extensionality
    · rfl
    · funext q; exact congrArg u.basis (rawX.symm_apply_apply q)
  rw [flip,flip]

end ECDSAAdd.Entrant.Stair44Kernel

end

section

namespace ECDSAAdd.Entrant.StairPacket.OrdinaryChain
open Arithmetic MappedCompressed WideReference IntegerPacket ArchiveHistoryCompare
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
attribute [local irreducible] run
theorem early (i q:Nat) (h:oldRange i q):Earlier i q := by
  obtain a|b:=h
  · exact ⟨q-16,by omega,Or.inl (by simp only [base,Wire];omega)⟩
  · exact ⟨q-1044,by omega,Or.inr (by simp only [base,Wire];omega)⟩
end ECDSAAdd.Entrant.StairPacket.OrdinaryChain

end

-- ==== w4: step 9: build-w4b drop-ins StockWindowW, FinalW_inst, OrdinaryChainW (+ holes) ====
-- BEGIN par-d2 StockWindowW (parallel chain: Tail752; needs Tail10d9 (WideReference, ArchiveStockRows), HBJ/FirstHit, PointMap/QTop; no Stair44Stock/BO)
section

namespace ECDSAAdd.Entrant.StairPacket.StockWindowGeo
open Arithmetic MappedCompressed
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-! par-d2 (job D2): geometry of the stock comparison over an `n`-block window, generic in the first block
start `s1` and `n`. The blocks start at `s1, s1+15, ..., s1+15(n-1)` and the exit is at `e = s1+15n`.
- The stock walk over the window packs `3n+1` groups at ticks `s1-5, s1, ..., e-5` (`gstart`).
- The window packs the `plain` groups itself: the pre-window letters, then each block's own pack.
- Bank `b`'s archive holds the two `packed` groups `2+3b` and `3+3b`. Their letters 5 and 9 are the `holes`; the
  other 16 letters are the bank's 16 code cells.
This replaces dadon's `decide +kernel` checks over `Fin 13` and `Fin 4 × Fin 16` (`StockGroups.sparse/distinct/
holeSlot`, `StockArchiveBanks.chart`, `ArchiveStockSuffix.sites*`). Every lemma is a 16-way or 10-way case split
plus `omega`, so the cost is O(1) in `n`. -/

/-- Start tick of pack group `i` of the window. -/
def gstart (s1 i : Nat) : Nat := s1-5+5*i
def slot (s1 i : Nat) : Fin 10 → Wire := History5.historyMap base (gstart s1 i)
/-- Groups the window packs itself: the five pre-window letters, then the pack of each block. -/
def plain (n : Nat) : List Nat := 0 :: (List.range n).map (fun b => 1+3*b)
/-- Groups the archives hold: two per bank. -/
def packed (n : Nat) : List Nat := (List.range n).flatMap (fun b => [2+3*b, 3+3*b])
/-- The two letters of each archived group that no code cell keeps (letters 5 and 9). -/
def holes (s1 n : Nat) : List Wire :=
  (packed n).flatMap (fun i => [base (1028+gstart s1 i+2), base (1028+gstart s1 i+4)])

def logical (sw : Bool) (r : Nat) : Wire := if sw then base (1028+r) else base r
/-- A history cell of tick `r < e` in the exit-tick frame. -/
def site (e : Nat) (sw : Bool) (r : Nat) : Wire := OB5.sig e (logical sw r)
def offset (j : Fin 16) : Nat := 5*(j.val/8)+[0,0,1,1,2,3,3,4].getD (j.val%8) 0
def swap (j : Fin 16) : Bool := j.val%8∈[1,3,6]
def index (j : Fin 16) : Fin 10 := ⟨if j.val%8<5 then j.val%8 else j.val%8+1,by split <;> omega⟩
def group (b : Nat) (j : Fin 16) : Nat := 2+3*b+j.val/8
/-- Block start of bank `b` (the archive of block `j1+b`, or the exit archive for `b = n-1`). -/
def tick (s1 b : Nat) : Nat := s1+15*b
/-- Code cell `j` of bank `b`: the first 16 code ports of the archive at tick `tick s1 b+15`. -/
def bankSite (s1 b : Nat) (j : Fin 16) : Wire := (Partial.cellsRestoreP (tick s1 b+15)).getD j 0
def packet (s1 i : Nat) : Nat := s1+15*((i-2)/3)
def high (i : Nat) : Bool := decide ((i-2)%3=1)
/-- `StockArchiveTruth.tile` (same body, so the two agree by `rfl`). -/
def tile (k : Nat) (hi : Bool) : Nat := k+5+(if hi then 5 else 0)
/-- All archive cells of the window. -/
def archives (s1 n : Nat) : List Wire := (List.range n).flatMap (fun b => (List.finRange 16).map (bankSite s1 b))

/-- `OB5.sig` keeps the history cell of tick `r` fixed in every frame later than `r`. -/
theorem stable (i e r : Nat) (hi : i ≤ 511) (he : e ≤ 511) (ri : r < i) (re : r < e) (sw : Bool) :
    OB5.sig i (logical sw r)=site e sw r := by
  show OB5.sigNat i (logical sw r)=OB5.sigNat e (logical sw r)
  cases sw <;> simp only [logical,base,Bool.false_eq_true,if_false,if_true,OB5.sigNat] <;>
    split_ifs with h1 h2 h2 <;> (try rcases h1 with h1|h1) <;> (try rcases h2 with h2|h2) <;> omega

/-- The 16 code cells of the archive at tick `t` are the history cells of ticks `t-10..t-1`. -/
theorem cells (t : Nat) (lo : 10≤t) (hi : t≤511) (j : Fin 16) :
    (Partial.cellsRestoreP t).getD j 0=OB5.sig t (logical (swap j) (t-10+offset j)) := by
  show _=OB5.sigNat t (logical (swap j) (t-10+offset j))
  rcases j with ⟨j,hj⟩
  interval_cases j <;>
    simp only [Partial.cellsRestoreP,List.getD_cons_zero,List.getD_cons_succ,logical,swap,offset,base,
      OB5.sig_nat,List.mem_cons,List.not_mem_nil,or_false,List.getD,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.getD_some] <;>
    first | rfl | (simp only [OB5.sigNat]; split_ifs with h1 h2 <;> (try rcases h1 with h1|h1) <;>
      (try rcases h2 with h2|h2) <;> omega) | (norm_num [OB5.sigNat]; split_ifs <;> omega)

/-- Bank cells in the exit frame: tick `tick s1 b+5+offset j`, older than the exit. -/
theorem bank_site (s1 b e : Nat) (lo : 5≤s1) (hb : tick s1 b+15≤e) (he : e≤511) (j : Fin 16) :
    bankSite s1 b j=site e (swap j) (tick s1 b+5+offset j) ∧ tick s1 b+5+offset j<e := by
  have ho:offset j≤9:=by
    rcases j with ⟨j,hj⟩; interval_cases j <;> simp [offset]
  refine ⟨?_,by omega⟩
  rw [bankSite,cells _ (by simp only [tick]; omega) (by omega)]
  rw [show tick s1 b+15-10+offset j=tick s1 b+5+offset j by omega]
  exact stable _ e _ (by omega) he (by omega) (by omega) _

/-- `StockArchiveBanks.chart`, generic: bank cell `j` of bank `b` is letter `index j` of group `group b j`, a
packed group whose packet tick is the bank's block start. -/
theorem chart (s1 n b e : Nat) (lo : 5≤s1) (hb : b<n) (he : e=s1+15*n) (le : e≤511) (j : Fin 16) :
    bankSite s1 b j=OB5.sig e (slot s1 (group b j) (index j)) ∧ packet s1 (group b j)=tick s1 b ∧
      group b j∈packed n ∧ high (group b j)=decide (8≤j.val) := by
  have bs:=(bank_site s1 b e lo (by simp only [tick]; omega) le j).1
  refine ⟨?_,?_,?_,?_⟩
  · rw [bs,site]
    congr 1
    rcases j with ⟨j,hj⟩
    interval_cases j <;> simp [logical,swap,offset,slot,History5.historyMap,History5.historyId,index,group,
      gstart,tick,base] <;> omega
  · simp only [packet,group]; rw [show (2+3*b+j.val/8-2)/3=b by have:=j.isLt; omega]; rfl
  · simp only [packed,group,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨b,hb,by have:=j.isLt; omega⟩
  · simp only [high,group]; have:=j.isLt; congr 1; apply propext; omega

theorem bank_mem (s1 n b : Nat) (hb : b<n) (j : Fin 16) : bankSite s1 b j∈archives s1 n := by
  simp only [archives,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_finRange,true_and]
  exact ⟨b,hb,j,rfl⟩

/-- Every archive cell is a history cell of a tick older than the exit (the stock suffix never touches it). -/
theorem archive_old (s1 n e : Nat) (lo : 5≤s1) (he : e=s1+15*n) (le : e≤511) :
    ∀q∈archives s1 n,∃sw r,r<e ∧ q=site e sw r := by
  intro q hq
  simp only [archives,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_finRange,true_and] at hq
  obtain ⟨b,hb,j,rfl⟩:=hq
  obtain ⟨eq,lt⟩:=bank_site s1 b e lo (by simp only [tick]; omega) le j
  exact ⟨_,_,lt,eq⟩

/-- `StockGroups.sparse`, generic: each letter of an archived group is a hole (letters 5, 9) or, in the exit
frame, an archive cell. -/
theorem sparse (s1 n e : Nat) (lo : 5≤s1) (he : e=s1+15*n) (le : e≤511) :
    ∀i∈packed n,∀j:Fin 10,(j=5 ∨ j=9) ∧ slot s1 i j∈holes s1 n ∨ OB5.sig e (slot s1 i j)∈archives s1 n := by
  intro i hi j
  have hi':=hi
  simp only [packed,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at hi'
  obtain ⟨b,hb,hib⟩:=hi'
  by_cases hole:j=5 ∨ j=9
  · left
    refine ⟨hole,?_⟩
    simp only [holes,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false]
    refine ⟨i,hi,?_⟩
    rcases hole with rfl|rfl
    · left; simp [slot,History5.historyMap,History5.historyId,base] <;> omega
    · right; simp [slot,History5.historyMap,History5.historyId,base] <;> omega
  · right
    -- the bank cell holding letter `j` of group `i`
    let k:Nat:=8*(i-2-3*b)+(if j.val<5 then j.val else j.val-1)
    have hk:k<16:=by have:=j.isLt; simp only [k]; split <;> omega
    have gi:group b ⟨k,hk⟩=i:=by simp only [group,k]; split <;> omega
    have ij:index ⟨k,hk⟩=j:=by
      apply Fin.ext; simp only [index,k]
      have:=j.isLt
      have h5:j.val≠5:=fun h=>hole (Or.inl (Fin.ext h))
      have h9:j.val≠9:=fun h=>hole (Or.inr (Fin.ext h))
      split <;> split <;> omega
    have c:=(chart s1 n b e lo hb he le ⟨k,hk⟩).1
    rw [gi,ij] at c
    rw [←c]
    exact bank_mem s1 n b hb _

theorem hole_slot (s1 n : Nat) : ∀q∈holes s1 n,∃i∈packed n,∃j:Fin 10,q=slot s1 i j := by
  intro q hq
  simp only [holes,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at hq
  obtain ⟨i,hi,e|e⟩:=hq
  · exact ⟨i,hi,5,by simp [e,slot,History5.historyMap,History5.historyId,base] <;> omega⟩
  · exact ⟨i,hi,9,by simp [e,slot,History5.historyMap,History5.historyId,base] <;> omega⟩

/-- `StockGroups.distinct`, generic: different groups use different history cells. -/
theorem distinct (s1 : Nat) (lo : 5≤s1) (i h : Nat) (hi : gstart s1 i+5≤1028) (hh : gstart s1 h+5≤1028)
    (ne : i≠h) (a b : Fin 10) : slot s1 i a≠slot s1 h b := by
  have:=a.isLt; have:=b.isLt
  intro eq
  have e2:History5.historyId (gstart s1 i) a+16=History5.historyId (gstart s1 h) b+16:=eq
  simp only [History5.historyId,gstart] at e2 hi hh
  split_ifs at e2 <;> omega

theorem split (n i : Nat) (hi : i<3*n+1) : i∈plain n ∨ i∈packed n := by
  simp only [plain,packed,List.mem_cons,List.mem_map,List.mem_range,List.mem_flatMap,List.not_mem_nil,or_false]
  rcases Nat.lt_or_ge i 1 with h|h
  · left; left; omega
  · have:=Nat.mod_lt (i-1) (show 0<3 by decide)
    rcases (show (i-1)%3=0 ∨ (i-1)%3=1 ∨ (i-1)%3=2 by omega) with r|r|r
    · left; right; exact ⟨(i-1)/3,by omega,by omega⟩
    · right; exact ⟨(i-1)/3,by omega,by omega⟩
    · right; exact ⟨(i-1)/3,by omega,by omega⟩

end ECDSAAdd.Entrant.StairPacket.StockWindowGeo

end

-- ArchiveStockRows.FinalW / bankPorts / FinalW.bank: in Window (build-chain switch)

section

namespace ECDSAAdd.Entrant.StairPacket.ArchiveStockSuffixW
open Arithmetic MappedCompressed StockWindowGeo
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-! par-d2: `ArchiveStockSuffix`, generic in the exit tick `e` (dadon: 270, a multiple of 5) and over the
window's archive cells `StockWindowGeo.archives s1 n` (dadon: four banks). The stock suffix ticks after `e`
never touch an archive cell. The proofs are dadon's with 270/271 replaced by `e`/`e+1`. Ticks `e+1..e+4` are not
due, which dadon special-cased as `i < 275`; here the `packDue` split alone handles them. -/

theorem no_pack (e i:Nat) (e5:e%5=0) (lo:e+1 ≤ i) (hi:i < 512) (r:Nat) (old:r < e) (d sw:Bool):
    logical sw r∉wires (Rolling1588.Integer.packFirst base d i) ∧
    logical sw r∉wires (Rolling1588.unpackAtTick d i):=by
  have disjoint (due:History5.packDue i=true) (j:Fin 10):logical sw r≠History5.historyMap base (i-5) j:=by
    simp only [History5.packDue,decide_eq_true_eq] at due
    have lim:=j.isLt
    cases sw <;> simp only [logical,Bool.false_eq_true,if_false,if_true,History5.historyMap,History5.historyId,base,Wire]
    all_goals split_ifs <;> omega
  constructor
  · intro h
    rw [Rolling1588.Integer.packFirst,if_neg (show i≠5 by omega),Rolling1588.Integer.pack_support_eq] at h
    unfold History5.packAfter at h
    split at h
    · rename_i due
      obtain ⟨j,eq⟩:=History5.history_gate_mem base (i-5) _ (Or.inl rfl) _ h
      exact disjoint due j eq
    · simp [wires] at h
  · intro h
    rw [←Rolling1588.Integer.unpackFirst_base,Rolling1588.Integer.unpackFirst,if_neg (show i≠5 by omega),
      Rolling1588.Integer.decodeBefore_support_eq] at h
    unfold History5.decodeBefore at h
    split at h
    · rename_i due
      obtain ⟨j,eq⟩:=History5.history_gate_mem base (i-5) _ (Or.inr rfl) _ h
      exact disjoint due j eq
    · simp [wires] at h

theorem one (e:Nat) (e5:e%5=0) (he:e≤511) (d sw:Bool) (r i:Nat) (old:r < e) (lo:e+1 ≤ i) (hi:i < 512):
    site e sw r∉wires (renameProgram (OB5.sig i) (TickRanges.tick base i ++ Rolling1588.Integer.packFirst base d i)) ∧
    site e sw r∉wires (renameProgram (OB5.sig i) (Rolling1588.unpackAtTick d i ++ W.ReverseCarry.compactReceiverTick base i)):=by
  have past:WideReference.Earlier i (logical sw r):=⟨r,by omega,by cases sw <;> simp [logical]⟩
  have off:=WideReference.away hi past
  have pack:=no_pack e i e5 lo hi r old d sw
  have pre (q:Wire) (eq:OB5.sig i q=site e sw r):q=logical sw r:=by
    -- `StairPacket.stable` (parent) hides the opened name
    rw [←StockWindowGeo.stable i e r (by omega) he (by omega) old sw] at eq
    have inj:Function.Injective (OB5.sig i):=(OB5.sig_injective i (by omega))
    exact inj eq
  constructor <;> intro h <;> rw [renameProgram_support] at h <;>
    obtain ⟨q,mem,eq⟩:=Finset.mem_image.mp h <;> rw [pre q eq,wires_append,Finset.mem_union] at mem
  · rcases mem with tick|packet
    · exact off (List.mem_toFinset.mp (W.repairedTick_support base i hi base_pool_nodup (TickRanges.tick_support base i hi base_pool_nodup tick)))
    · exact pack.1 packet
  · rcases mem with packet|tick
    · exact pack.2 packet
    · exact off (List.mem_toFinset.mp (W.ReverseCarry.compactReceiverTick_support base i hi base_pool_nodup tick))

theorem suffix (e:Nat) (e5:e%5=0) (he:e≤511) (d sw:Bool) (r i n:Nat) (old:r < e) (lo:e+1 ≤ i) (hi:i+n≤512):
    site e sw r∉wires (Rolling1588TickGap.forward d i n) ∧ site e sw r∉wires (Rolling1588.reverse d i n):=by
  induction n generalizing i with
  | zero=>simp [Rolling1588TickGap.forward,Rolling1588.reverse,wires]
  | succ n ih=>
    have a:=one e e5 he d sw r i old lo (by omega)
    have b:=ih (i+1) (by omega) (by omega)
    simp only [Rolling1588TickGap.forward,Rolling1588.reverse,wires_append,Finset.mem_union,not_or]
    exact ⟨⟨a.1,b.1⟩,⟨b.2,a.2⟩⟩

/-- `ArchiveStockSuffix.safe`, generic over the window's archive cells. -/
theorem safe (s1 n e:Nat) (lo5:5≤s1) (he:e=s1+15*n) (le:e≤511) (e5:e%5=0) (d:Bool) (i m:Nat) (lo:e+1 ≤ i)
    (hi:i+m≤512) (q:Wire) (mem:q∈archives s1 n):
    q∉wires (Rolling1588TickGap.forward d i m) ∧ q∉wires (Rolling1588.reverse d i m):=by
  obtain ⟨sw,r,old,rfl⟩:=archive_old s1 n e lo5 he le q mem
  exact suffix e e5 le d sw r i m old lo hi

def Same (s1 n:Nat) (a b:State):Prop:=a.phase=b.phase ∧ ∀q,q∉archives s1 n → a.basis q=b.basis q
theorem independent (s1 n:Nat) (P:Program) (off:∀q∈archives s1 n,q∉wires P)
    (m:List Bool) (s t:State) (same:Same s1 n s t):
    Same s1 n (run P m s) (run P m t) ∧ ∀q∈archives s1 n,(run P m s).basis q=s.basis q:=by
  have eqs:=pool_run_agrees P (wires P) (Finset.Subset.refl _) m s t same.1
    (fun q h=>same.2 q (fun mem=>off q mem h))
  refine ⟨⟨eqs.1,?_⟩,fun q mem=>run_preserves_outside _ m s _ (off q mem)⟩
  intro q ext
  by_cases use:q∈wires P
  · exact eqs.2 q use
  · rw [run_preserves_outside _ m s _ use,run_preserves_outside _ m t _ use]
    exact same.2 q ext
end ECDSAAdd.Entrant.StairPacket.ArchiveStockSuffixW

end

section

namespace ECDSAAdd.Entrant.StairPacket.StockGroupsW
open Arithmetic MappedCompressed StockWindowGeo
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

/-! par-d2: `StockGroups` for the `n`-block window from `s1`. Group `i < 3n+1` packs ticks `gstart s1 i .. +4`.
Groups are `Nat` indices; dadon used `Fin 13`. dadon's `stockEq` was `rfl` at 210/61; here it is an induction
over the window's due ticks. -/

def ports (s1 i:Nat):Finset Wire:=Finset.univ.image (slot s1 i)
def one (s1:Nat) (d:Bool) (i:Nat):Program:=Rolling1588.encodeAt base d (gstart s1 i)
def batch (s1:Nat) (d:Bool) (seq:List Nat):Program:=seq.flatMap (one s1 d)
def all (n:Nat):List Nat:=List.range (3*n+1)
/-- `packs`, restated here (parallel chain); `StockTailW.packs_bridge` equates the two. -/
def packs (d:Bool) (i:Nat):Nat→Program
  | 0=>[]
  | n+1=>Rolling1588.Integer.packAfter base d i ++ packs d (i+1) n

theorem packs_add (d:Bool) (i a b:Nat):
    packs d i (a+b)=packs d i a++packs d (i+a) b:=by
  induction a generalizing i with
  | zero=>simp [packs]
  | succ a ih=>
    rw [show a+1+b=(a+b)+1 by omega,packs,packs,ih (i+1),List.append_assoc,
      show i+1+a=i+(a+1) by omega]

theorem pack_idle (d:Bool) (k:Nat) (hk:k%5≠0):Rolling1588.Integer.packAfter base d k=[]:=by
  unfold Rolling1588.Integer.packAfter
  rw [if_neg (by simp only [History5.packDue,decide_eq_true_eq]; omega)]

theorem packs_idle (d:Bool) (i:Nat) (h:i%5=1):packs d i 4=[]:=by
  simp only [packs,List.append_nil]
  rw [pack_idle d i (by omega),pack_idle d (i+1) (by omega),pack_idle d (i+1+1) (by omega),
    pack_idle d (i+1+1+1) (by omega)]
  rfl

theorem packs_due (d:Bool) (i:Nat) (h5:10≤ i) (h:i%5=0):
    packs d i 1=Rolling1588.encodeAt base d (i-5):=by
  simp only [packs,List.append_nil]
  unfold Rolling1588.Integer.packAfter Rolling1588.Integer.encode
  rw [if_pos (by simp only [History5.packDue,decide_eq_true_eq]; omega),if_neg (by omega)]

/-- `StockGroups.stockEq`, generic: the stock walk's packs over the window are the batch of its `3n+1` groups. -/
theorem stockEq (d:Bool) (s1 n:Nat) (lo:10≤s1) (h5:s1%5=0):
    packs d s1 (15*n+1)=batch s1 d (all n):=by
  have g:∀ m k,packs d (s1+5*k) (5*m+1)=(List.range' k (m+1)).flatMap (one s1 d):=by
    intro m
    induction m with
    | zero=>
      intro k
      rw [show 5*0+1=1 by rfl,packs_due d _ (by omega) (by omega)]
      simp only [List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,List.append_nil,one,gstart]
      congr 1; omega
    | succ m ih=>
      intro k
      rw [show 5*(m+1)+1=1+(4+(5*m+1)) by omega,packs_add,packs_add,packs_due d _ (by omega) (by omega),
        packs_idle d _ (by omega),show s1+5*k+1+4=s1+5*(k+1) by omega,ih (k+1)]
      -- unfold both sides together; a `rw` of `range'_succ` hits only the left copy
      simp only [List.append_nil,List.range'_succ,List.flatMap_cons,List.nil_append,one,gstart]
      rw [show s1 - 5 + 5 * k = s1 + 5 * k - 5 by omega]
  have e:=g (3*n) 0
  rw [show 5*(3*n)+1=15*n+1 by omega,show s1+5*0=s1 by omega] at e
  rw [e,batch,all,List.range_eq_range']

theorem allNodup (n:Nat):(all n).Nodup:=List.nodup_range
theorem inAll {n i:Nat} (h:i<3*n+1):i∈all n:=List.mem_range.mpr h
theorem plainNodup (n:Nat):(plain n).Nodup:=by
  simp only [plain,List.nodup_cons,List.mem_map,List.mem_range,not_exists,not_and]
  refine ⟨fun b _ e=>by omega,?_⟩
  exact (List.nodup_range).map (fun a b e=>by omega)

theorem cover (s1:Nat) (d:Bool) (i:Nat):wires (one s1 d i)⊆ports s1 i:=by
  intro q h
  change q∈wires (renameProgram (MeasuredCodec5.label (slot s1 i)) (Rolling1588.codeEncode d)) at h
  rw [renameProgram_support] at h
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp h
  rw [(Rolling1588.code_support d).1,Finset.mem_range] at ha
  exact Finset.mem_image.mpr ⟨⟨a,ha⟩,Finset.mem_univ _,by simp [MeasuredCodec5.label,ha]⟩

theorem distant (s1:Nat) (lo:5≤s1) {i h:Nat} (hi:gstart s1 i+5≤1028) (hh:gstart s1 h+5≤1028) (ne:i≠h)
    {q:Wire} (mem:q∈ports s1 i):q∉ports s1 h:=by
  intro hit
  obtain ⟨a,_,ea⟩:=Finset.mem_image.mp mem
  obtain ⟨b,_,eb⟩:=Finset.mem_image.mp hit
  exact distinct s1 lo i h hi hh ne a b (ea.trans eb.symm)

theorem batch_cover (s1:Nat) (d:Bool) (seq:List Nat) (q:Wire) (hit:q∈wires (batch s1 d seq)):
    ∃i∈seq,q∈ports s1 i:=by
  induction seq with
  | nil=>simp [batch,wires] at hit
  | cons h t ih=>
    change q∈wires (one s1 d h++batch s1 d t) at hit
    rw [wires_append,Finset.mem_union] at hit
    rcases hit with a|b
    · exact ⟨h,by simp,cover _ _ _ a⟩
    · obtain ⟨i,ii,v⟩:=ih b
      exact ⟨i,by simp [ii],v⟩
theorem outside (s1:Nat) (d:Bool) (seq:List Nat) (s:State) (q:Wire) (off:∀i∈seq,q∉ports s1 i):
    (run (batch s1 d seq) [] s).basis q=s.basis q:=by
  apply run_preserves_outside
  intro hit;obtain ⟨i,mem,h⟩:=batch_cover s1 d seq q hit;exact off i mem h
theorem isolated (s1:Nat) (lo:5≤s1) (d:Bool) (seq:List Nat) (nd:seq.Nodup) (small:∀i∈seq,gstart s1 i+5≤1028)
    (s:State) (i:Nat) (mem:i∈seq) (q:Wire) (hq:q∈ports s1 i):
    (run (batch s1 d seq) [] s).basis q=(run (one s1 d i) [] s).basis q:=by
  induction seq generalizing s with
  | nil=>simp at mem
  | cons h t ih=>
    change (run (one s1 d h++batch s1 d t) [] s).basis q=_
    rw [run_append,run_take,List.drop_nil]
    obtain ⟨not,unique⟩:=List.nodup_cons.mp nd
    have sh:gstart s1 h+5≤1028:=small h (by simp)
    have st:∀k∈t,gstart s1 k+5≤1028:=fun k hk=>small k (by simp [hk])
    rcases List.mem_cons.mp mem with rfl|im
    · exact outside s1 d t _ q (fun j jj=>distant s1 lo sh (st j jj) (fun eq=>not (eq.symm ▸ jj)) hq)
    · have ne:i≠h:=fun eq=>not (eq ▸ im)
      have si:=st i im
      have hd:Disjoint (wires (one s1 d i)) (wires (one s1 d h)):=by
        rw [Finset.disjoint_left]
        intro q' a b
        exact distant s1 lo si sh ne (cover _ _ _ a) (cover _ _ _ b)
      rw [ih unique st (run (one s1 d h) [] s) im,run_disjoint_commute _ _ hd]
      exact run_preserves_outside _ _ _ _ (fun bad=>distant s1 lo si sh ne hq (cover _ _ _ bad))

/-- Window groups stay inside the history pool. -/
theorem small_all (s1 n:Nat) (ge:5≤s1) (le:s1+15*n≤511) :∀i∈all n,gstart s1 i+5≤1028:=by
  intro i hi; have:=List.mem_range.mp hi; simp only [gstart]; omega
theorem small_plain (s1 n:Nat) (ge:5≤s1) (le:s1+15*n≤511) :∀i∈plain n,gstart s1 i+5≤1028:=by
  intro i hi
  simp only [plain,List.mem_cons,List.mem_map,List.mem_range] at hi
  rcases hi with rfl|⟨b,hb,rfl⟩ <;> simp only [gstart] <;> omega

/-- dadon's instance: the 13 groups of 210..270. -/
example (d:Bool) : packs d 210 61=batch 210 d (all 4) := stockEq d 210 4 (by decide) (by decide)
end ECDSAAdd.Entrant.StairPacket.StockGroupsW

end

section

namespace ECDSAAdd.Entrant.StairPacket.StockArchiveReferenceW
open Arithmetic MappedCompressed WideReference StockWindowGeo
set_option linter.unusedVariables false
/-- par-d2: `StockArchiveReference.common` for the `n`-block window from `s1` (exit `s1+15n`). The native packs
of the window are the batch of its `plain` groups. -/
def ordinary (s1 n:Nat) (d:Bool):Program:=StockGroupsW.batch s1 d (plain n)
def common (s1 n:Nat) (d:Bool) (raw:State):State:=
  pullState (OB5.sig (s1+15*n)) (eraseSites (holes s1 n) (run (ordinary s1 n d) [] (run (span s1 (15*n+1)) [] raw)))
end ECDSAAdd.Entrant.StairPacket.StockArchiveReferenceW


namespace ECDSAAdd.Entrant.StairPacket.StockBaselineW
open Arithmetic MappedCompressed Secp256k1 WideReference StockWindowGeo StockGroupsW
open StairArchiveNativeRows CodecBitSliceVerify
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
attribute [local irreducible] run span WideReference.canonical

theorem high_lo (b:Nat):high (2+3*b)=false:=by simp only [high]; rw [decide_eq_false_iff_not]; omega
theorem high_hi (b:Nat):high (3+3*b)=true:=by simp only [high]; rw [decide_eq_true_eq]; omega
theorem packed_lt {n i:Nat} (h:i∈StockWindowGeo.packed n):i<3*n+1:=by
  -- `StairPacket.packed` (parent) hides `StockWindowGeo.packed`
  simp only [StockWindowGeo.packed,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at h
  obtain ⟨b,hb,h|h⟩:=h <;> omega
theorem plain_lt {n i:Nat} (h:i∈plain n):i<3*n+1:=by
  simp only [plain,List.mem_cons,List.mem_map,List.mem_range] at h
  rcases h with rfl|⟨b,hb,rfl⟩ <;> omega

/-- `StockBaseline.chart`, generic: an archived group is the young/old half of its bank's tile. -/
theorem chart (s1 n i:Nat) (lo:5≤s1) (hi:i∈StockWindowGeo.packed n):gstart s1 i=tile (packet s1 i) (high i) ∧
    s1≤packet s1 i ∧ packet s1 i+15≤s1+15*n ∧ ∃b<n,packet s1 i=s1+15*b:=by
  simp only [StockWindowGeo.packed,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false] at hi
  obtain ⟨b,hb,h|h⟩:=hi <;> subst h
  · rw [high_lo]
    simp only [gstart,tile,packet,Bool.false_eq_true,if_false]
    exact ⟨by omega,by omega,by omega,b,hb,by omega⟩
  · rw [high_hi]
    simp only [gstart,tile,packet,if_true]
    exact ⟨by omega,by omega,by omega,b,hb,by omega⟩

theorem small512 (s1 n:Nat) (ge:5≤s1) (le:s1+15*n≤511) (seq:List Nat) (bound:∀i∈seq,i<3*n+1):∀i∈seq,gstart s1 i+5≤512:=by
  intro i hi; have:=bound i hi; simp only [gstart]; omega

theorem phase_batch (s1:Nat) (d:Bool) (seq:List Nat) (small:∀i∈seq,gstart s1 i+5≤512) (s:State):
    (run (batch s1 d seq) [] s).phase=s.phase:=by
  induction seq generalizing s with
  | nil=>simp only [batch,List.flatMap_nil,run]
  | cons h t ih=>
    change (run (one s1 d h++batch s1 d t) [] s).phase=_
    rw [run_append,run_take,List.drop_nil,ih (fun k hk=>small k (by simp [hk]))]
    exact Rolling1588.codeEncodeAt_zero_phase d (slot s1 h)
      (History5.historyMap_injective base base_pool_nodup (gstart s1 h) (small h (by simp))) s

end ECDSAAdd.Entrant.StairPacket.StockBaselineW

namespace ECDSAAdd.Entrant.StairPacket.StockArchiveBanksW
open Arithmetic MappedCompressed Secp256k1 WideReference StockWindowGeo StockGroupsW
open ArchivePortAction StairArchiveNativeRows CodecBitSliceVerify
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 100000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
attribute [local irreducible] run span

/-! par-d2: `StockArchiveBanks` for the window of blocks `j1 .. jn` (`n = jn-j1+1` banks, exit at
`start j1+15n`). Bank `b < n` is the archive of block `j1+b`, or the exit archive for the last bank.
`exitCells` is the one fact needed from par-c2's exit form: its first 16 code ports are the cells of the exit
tick. `ArchiveBoundary270.codePortsList` starts with `cellsRestoreP 270`, as the generic exit form will. -/

theorem window_cells (k:Fin 26) (j:Fin 16):
    ArchiveJ7.codePorts k ⟨j.val,by omega⟩=(Partial.cellsRestoreP (start k+15)).getD j 0:=by
  rw [ArchiveJ7.codePorts,ArchiveJ7.code_split,List.append_assoc,
    List.getD_append _ _ _ _ (by simp [Partial.cellsRestoreP])]

def siteAt (j1 jn:Fin 26) (exitPorts:Ports) (b:Nat) (j:Fin 16):Wire:=
  ArchiveStockRows.bankPorts j1 jn exitPorts b ⟨j.val,by omega⟩

theorem site_eq (j1 jn:Fin 26) (exitPorts:Ports)
    (exitCells:∀j:Fin 16,exitPorts ⟨j.val,by omega⟩=(Partial.cellsRestoreP (start jn+15)).getD j 0)
    (b:Nat) (hb:j1.val+b≤jn.val) (j:Fin 16):siteAt j1 jn exitPorts b j=bankSite (start j1) b j:=by
  simp only [siteAt,ArchiveStockRows.bankPorts,bankSite,tick]
  split
  · rw [ArchiveJ7.head_port_eq _ j, window_cells]; congr 2; simp only [start]; omega
  · rw [exitCells]; congr 2; simp only [start]; omega

/-- dadon's `byte`, now independent of the bank: one small decide over `Bool × Fin 16`. -/
theorem byte:∀(d:Bool)(j:Fin 16),
    get (storage (native d (decide (8≤j.val)))) (index j)=get (StairArchiveNativeCut.canonical d d) j:=by decide +kernel

def nativeAt (ps:Fin 16→Wire) (d:Bool) (r:Nat) (s:State):Prop:=
  ∀j:Fin 16,s.basis (ps j)=(get (StairArchiveNativeCut.canonical d d) j).testBit r

theorem readback (e:Nat) (he:e≤511) (z:State) (q w:Wire) (eq:q=OB5.sig e w):
    (pullState (OB5.sig e) z).basis q=z.basis w:=by
  change z.basis (OB5.sig e q)=z.basis w
  rw [eq,OB5.sig_invol e he]

end ECDSAAdd.Entrant.StairPacket.StockArchiveBanksW

end
-- END par-d2 StockWindowW

-- BEGIN par-d2 OrdinaryChainW (Tail8dd, serial tail; after ArchiveHistoryCompare)
section

namespace ECDSAAdd.Entrant.StairPacket.OrdinaryChainW
open Arithmetic MappedCompressed WideReference ArchiveHistoryCompare
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
attribute [local irreducible] run

/-! par-d2: the mask/program half of dadon's `OrdinaryChain` (`mask{s}`, `progW{s}`, `add{s}`), as a fold over the
window's blocks from `s1`. Block `k` (start `s1+15k`) has two parts:
- its exit hands the previous block's archive cells (ticks `s-10..s-1`) to the stock frame (`newBank`, empty for
  the first block; dadon's `Logical{s}Exit.newBank`);
- its ordinary program is the stock encoder of its plain group (`s1-5` for the first block, `s-15` after).
dadon's three per-step decides over the growing masks (`maskEarly`, `progEarly`, `apart`) become `omega` bounds:
mask cells are older than `s-15`, and program cells are older than `s-10`. -/

/-- History cells of ticks `t .. t+9`. -/
def cells10 (t:Nat):List Wire:=(List.range' t 10).flatMap (fun r=>[base r,base (1028+r)])
def newBank (s1 s:Nat):List Wire:=if s=s1 then [] else cells10 (s-10)
/-- Plain group of block `k`. -/
def group (s1 k:Nat):Nat:=if k=0 then s1-5 else s1+15*k-15
def mask (s1:Nat):Nat→List Wire
  | 0=>[]
  | k+1=>mask s1 k++newBank s1 (s1+15*k)
def progW (s1:Nat) (d:Bool):Nat→Program
  | 0=>[]
  | k+1=>progW s1 d k++Rolling1588.encodeAt base d (group s1 k)

theorem mask_cells (s1:Nat) (lo:10≤s1) : ∀k,∀q∈mask s1 k,∃r,r+16≤s1+15*k ∧ (q=base r ∨ q=base (1028+r))
  | 0,q,h=>by simp [mask] at h
  | k+1,q,h=>by
    simp only [mask,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨r,hr,e⟩:=mask_cells s1 lo k q h
      exact ⟨r,by omega,e⟩
    · unfold newBank at h
      split at h
      · simp at h
      · simp only [cells10,List.mem_flatMap,List.mem_range'_1,List.mem_cons,List.not_mem_nil,or_false] at h
        obtain ⟨r,⟨r1,r2⟩,e⟩:=h
        exact ⟨r,by omega,e⟩

theorem encode_cells (d:Bool) (t:Nat) : ∀q∈wires (Rolling1588.encodeAt base d t),
    ∃r,t≤r ∧ r≤t+4 ∧ (q=base r ∨ q=base (1028+r)) := by
  intro q h
  change q∈wires (renameProgram (MeasuredCodec5.label (History5.historyMap base t)) (Rolling1588.codeEncode d)) at h
  rw [renameProgram_support] at h
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp h
  rw [(Rolling1588.code_support d).1,Finset.mem_range] at ha
  refine ⟨t+a/2,by omega,by omega,?_⟩
  simp only [MeasuredCodec5.label,ha,dif_pos,History5.historyMap,History5.historyId]
  split
  · left; rfl
  · right; congr 1; omega

theorem prog_cells (s1:Nat) (lo:10≤s1) (d:Bool) : ∀k,∀q∈wires (progW s1 d k),∃r,r+11≤s1+15*k ∧ (q=base r ∨ q=base (1028+r))
  | 0,q,h=>by simp [progW,wires] at h
  | k+1,q,h=>by
    simp only [progW,wires_append,Finset.mem_union] at h
    rcases h with h|h
    · obtain ⟨r,hr,e⟩:=prog_cells s1 lo d k q h
      exact ⟨r,by omega,e⟩
    · obtain ⟨r,r1,r2,e⟩:=encode_cells d _ q h
      refine ⟨r,?_,e⟩
      simp only [group] at r1 r2
      split at r1 <;> split at r2 <;> omega

/-- `OrdinaryChain.add{s}`, generic: block `k ≥ 1` extends the mask and the ordinary program by one block. -/
theorem add (s1:Nat) (lo:10≤s1) (k:Nat) (hk:1≤k) (lim:s1+15*k+15≤512) (d:Bool) (raw baseRaw out:State)
    (old:Except (mask s1 k) raw (run (progW s1 d k) [] (run (span s1 (15*k)) [] baseRaw)))
    (step:Except (newBank s1 (s1+15*k)) out
      (run (Rolling1588.encodeAt base d (group s1 k)) [] (run (span (s1+15*k) 15) [] raw))) :
    Except (mask s1 (k+1)) out (run (progW s1 d (k+1)) [] (run (span s1 (15*(k+1))) [] baseRaw)) := by
  have h:=extend (s1+15*k) 15 lim _ _ _ _ raw (run (span s1 (15*k)) [] baseRaw) out old step
    (fun q hit=>by obtain ⟨r,hr,e⟩:=mask_cells s1 lo k q hit; exact ⟨r,by omega,e⟩)
    (fun q hit=>by obtain ⟨r,hr,e⟩:=prog_cells s1 lo d k q hit; exact ⟨r,by omega,e⟩)
    (fun q hit used=>by
      obtain ⟨r,hr,e⟩:=mask_cells s1 lo k q hit
      obtain ⟨r',r1,r2,e'⟩:=encode_cells d _ q used
      simp only [group,if_neg (show k≠0 by omega)] at r1 r2
      rcases e with rfl|rfl <;> rcases e' with e'|e' <;> simp only [base,Wire] at e' <;> omega)
  have chronology:run (span s1 (15*(k+1))) [] baseRaw=run (span (s1+15*k) 15) [] (run (span s1 (15*k)) [] baseRaw):=by
    rw [show 15*(k+1)=15*k+15 by omega,spanAppend s1 (15*k) 15,run_append,run_take,List.drop_nil]
  rw [chronology]
  exact h

/-- The exit tick (`OrdinaryChain.add270`, generic): the stock tick `e` itself and the last archive's cells. -/
theorem add_last (s1:Nat) (lo:10≤s1) (n:Nat) (hn:1≤n) (lim:s1+15*n+1≤512) (d:Bool) (raw baseRaw out:State)
    (old:Except (mask s1 n) raw (run (progW s1 d n) [] (run (span s1 (15*n)) [] baseRaw)))
    (step:Except (cells10 (s1+15*n-10)) out
      (run (Rolling1588.encodeAt base d (s1+15*n-15)) [] (run (span (s1+15*n) 1) [] raw))) :
    Except (mask s1 n++cells10 (s1+15*n-10)) out
      (run (progW s1 d n++Rolling1588.encodeAt base d (s1+15*n-15)) [] (run (span s1 (15*n+1)) [] baseRaw)) := by
  have h:=extend (s1+15*n) 1 lim _ _ _ _ raw (run (span s1 (15*n)) [] baseRaw) out old step
    (fun q hit=>by obtain ⟨r,hr,e⟩:=mask_cells s1 lo n q hit; exact ⟨r,by omega,e⟩)
    (fun q hit=>by obtain ⟨r,hr,e⟩:=prog_cells s1 lo d n q hit; exact ⟨r,by omega,e⟩)
    (fun q hit used=>by
      obtain ⟨r,hr,e⟩:=mask_cells s1 lo n q hit
      obtain ⟨r',r1,r2,e'⟩:=encode_cells d _ q used
      rcases e with rfl|rfl <;> rcases e' with e'|e' <;> simp only [base,Wire] at e' <;> omega)
  have chronology:run (span s1 (15*n+1)) [] baseRaw=run (span (s1+15*n) 1) [] (run (span s1 (15*n)) [] baseRaw):=by
    rw [spanAppend s1 (15*n) 1,run_append,run_take,List.drop_nil]
  rw [chronology]
  exact h

/-! First ship 120..255 (s1 = 120, n = 10 blocks, exit 270). -/
example : group 120 0=115 ∧ group 120 9=240 ∧ newBank 120 120=[] ∧ newBank 120 135=cells10 125 := ⟨rfl,rfl,rfl,rfl⟩

-- needs par-a WideReference patch (oldSites, endRaw_inside_gen/outside_gen); goes inside OrdinaryChainW after `add_last`
/-! Hole carry, generic (`OrdinaryChain.carry240/255` and `holes225/240/255`).
dadon decided `q∉sites` and `oldRange` per block. Here both are hypotheses, so the proof
does not grow with the window. `clear` is par-c2's `cleared_holes` (still per block).
`endRaw_inside_gen` reads the snapshot through `OB5.sig (s+14)`, which is the identity
on these wires only while `Fixed s` holds; the statement does not assume that. -/

theorem carry (s:Nat) (hs:s+14≤511) (holes:List Wire)
    (off:∀q∈holes,q∉oldSites s) (aged:∀q∈holes,oldRange s q)
    (raw history:State) (clear:∀q∈holes,raw.basis q=false) :
    ∀q∈holes,(endRaw s raw history).basis q=false := by
  intro q hq
  rw [endRaw_outside_gen s hs raw history q (off q hq)]
  rw [run_preserves_outside (span s 15) [] raw q
    (pastOffSpan s 15 q (by omega) (OrdinaryChain.early s q (aged q hq)))]
  exact clear q hq

end ECDSAAdd.Entrant.StairPacket.OrdinaryChainW

end
-- END par-d2 OrdinaryChainW

-- ==== w4: build-w4b StockTailW + StockRowVectorW ====
-- BEGIN par-d2 StockTailW (serial tail: Tail8dd; only what needs StockDelayed.window / StockArchiveByte)
section

namespace ECDSAAdd.Entrant.StairPacket.StockGroupsW
set_option linter.unusedVariables false
/-- The parallel chain's `packs` is dadon's `StockDelayed.packs`. -/
theorem packs_bridge (d:Bool) (i n:Nat):StockDelayed.packs d i n=packs d i n:=by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>rw [StockDelayed.packs,packs,ih]
end ECDSAAdd.Entrant.StairPacket.StockGroupsW

namespace ECDSAAdd.Entrant.StairPacket.StockArchiveTruthW
open Arithmetic MappedCompressed WideReference SkywalkRails StairArchiveTrace StairArchiveRaw StairArchiveNativeRows CodecBitSliceVerify
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
attribute [local irreducible] run SkywalkNat.step span WideReference.canonical StairArchiveRaw.rawCol SkywalkTrace.trace

theorem observeSite (b:BasisState) (t:Nat) (q:Fin 10) (v:Bool×Bool)
    (a:b (base (t+q.val/2))=v.1) (c:b (base (1028+(t+q.val/2)))=v.2):
    b (History5.historyMap base t q)=letterBit v q:=by
  unfold History5.historyMap History5.historyId letterBit
  by_cases h:q.val%2=0
  · simpa only [if_pos h] using a
  · simpa only [if_neg h,Nat.add_assoc] using c

/-- `StockArchiveTruth.raw_for`, generic in the window start `s1` and length `len` (dadon: 210, 61). -/
theorem raw_for (s1 len x p:Nat) (lim:s1+len≤512) (good:Bounds x p) (s:State) (dom:Domain s1 x p s)
    (k:Nat) (start:s1≤k) (stop:k+15≤s1+len)
    (row:Nat) (truth:ArchiveStockRows.Chronology k x p row) (hi:Bool) (q:Fin 10):
    (run (span s1 len) [] s).basis (History5.historyMap base (StockWindowGeo.tile k hi) q)=
      (rawCol ((if hi then 10 else 0)+q.val)).testBit row:=by
  let e:Nat:=(if hi then 10 else 0)+q.val
  have bound:e<20:=by cases hi <;> simp [e] <;> omega
  have lo:s1≤StockWindowGeo.tile k hi+q.val/2:=by unfold StockWindowGeo.tile;omega
  have lim':StockWindowGeo.tile k hi+q.val/2<s1+len:=by cases hi <;> simp [StockWindowGeo.tile] <;> omega
  have obs:=trace_sites s1 len x p lim good s [] dom (StockWindowGeo.tile k hi+q.val/2) lo lim'
  have exactBit:=observeSite (run (span s1 len) [] s).basis (StockWindowGeo.tile k hi) q _ obs.1 obs.2
  have label:=StockArchiveTruth.observedLabel k x p row truth ⟨e,bound⟩
  change (rawCol e).testBit row=letterBit (SkywalkTrace.code (WideReference.canonical (k+(5+e/2)) x p)) e at label
  have shift : k+(5+e/2)=StockWindowGeo.tile k hi+q.val/2:=by cases hi <;> simp [StockWindowGeo.tile,e] <;> omega
  have parity:e%2=q.val%2:=by
    cases hi <;> simp [e]
    omega
  rw [shift] at label
  have bit (v:Bool×Bool):letterBit v e=letterBit v q:=by simp only [letterBit,parity]
  exact exactBit.trans ((bit _).symm.trans label.symm)

theorem native_byte (s1 len x p:Nat) (lim:s1+len≤512) (good:Bounds x p) (s:State) (dom:Domain s1 x p s)
    (k:Nat) (start:s1≤k) (stop:k+15≤s1+len)
    (row:Nat) (lm:row<63145) (truth:ArchiveStockRows.Chronology k x p row) (d hi:Bool) (m:List Bool):
    let raw:=run (span s1 len) [] s
    let f:=History5.historyMap base (StockWindowGeo.tile k hi)
    let out:=run (Rolling1588.codeEncodeAt d f) m raw
    out.phase=raw.phase ∧ ∀q:Fin 10,out.basis (f q)=(get (storage (native d hi)) q).testBit row:=by
  exact StockArchiveByte.run_byte d hi row lm _ (History5.historyMap_injective base base_pool_nodup _
    (by cases hi <;> simp [StockWindowGeo.tile] <;> omega)) _ m
    (raw_for s1 len x p lim good s dom k start stop row truth hi)
end ECDSAAdd.Entrant.StairPacket.StockArchiveTruthW


namespace ECDSAAdd.Entrant.StairPacket.StockBaselineW
open Arithmetic MappedCompressed Secp256k1 WideReference StockWindowGeo StockGroupsW
open StairArchiveNativeRows CodecBitSliceVerify
set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
attribute [local irreducible] run span WideReference.canonical

theorem receipt (s1 n:Nat) (lo:10≤s1) (le:s1+15*n≤511) (d:Bool) (x:Nat) (good:Bounds x p) (s:State)
    (dom:Domain s1 x p s) (i:Nat) (active:i∈StockWindowGeo.packed n) (row:Nat) (lim:row<63145)
    (truth:ArchiveStockRows.Chronology (packet s1 i) x p row) (j:Fin 10):
    let raw:=run (span s1 (15*n+1)) [] s
    (run (batch s1 d (all n)) [] raw).basis (slot s1 i j)=(get (storage (native d (high i))) j).testBit row:=by
  have ⟨shape,lo',hi',_⟩:=chart s1 n i (by omega) active
  let raw:=run (span s1 (15*n+1)) [] s
  have obs:=StockArchiveTruthW.native_byte s1 (15*n+1) x p (by omega) good s dom (packet s1 i) lo' (by omega)
    row lim truth d (high i) []
  have bit:=obs.2 j
  change (run (batch s1 d (all n)) [] raw).basis (slot s1 i j)=_
  rw [isolated s1 (by omega) d (all n) (allNodup n) (small_all s1 n (by omega) le) raw i (inAll (packed_lt active)) (slot s1 i j)
    (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)]
  change (run (Rolling1588.codeEncodeAt d (History5.historyMap base (gstart s1 i))) [] raw).basis
    (History5.historyMap base (gstart s1 i) j)=_
  rwa [shape]

/-- `StockBaseline.from_final`, generic over the window's banks. -/
theorem from_final {j1 jn:Fin 26} {exitPorts:ArchivePortAction.Ports} (n:Nat) (hn:jn.val+1=j1.val+n) (d:Bool)
    (x:Nat) (a:State) (results:ArchiveStockRows.FinalW j1 jn exitPorts d x p a) (i:Nat) (active:i∈StockWindowGeo.packed n) :
    ∃row<63145,ArchiveStockRows.Chronology (packet (start j1) i) x p row:=by
  obtain ⟨-,-,-,b,hb,eq⟩:=chart (start j1) n i (by simp only [start]; omega) active
  obtain ⟨r,l,t,_⟩:=results.bank b (by omega)
  exact ⟨r,l,by rw [eq]; exact t⟩

/-- `StockBaseline.comparison`, generic: after the window, the stock walk and the window's reference state agree
off the archive cells. -/
theorem comparison {j1 jn:Fin 26} {exitPorts:ArchivePortAction.Ports} (n:Nat) (hn:jn.val+1=j1.val+n)
    (le:start j1+15*n≤511) (d:Bool) (x:Nat) (good:Bounds x p) (s a:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p (start j1) s.basis)
    (results:ArchiveStockRows.FinalW j1 jn exitPorts d x p a):
    ArchiveStockSuffixW.Same (start j1) n
      (run (Rolling1588TickGap.forward d (start j1) (15*n+1)) m (pullState (OB5.sig (start j1-1)) s))
      (StockArchiveReferenceW.common (start j1) n d s):=by
  have lo:10≤start j1:=by simp only [start]; omega
  have h5:start j1%5=0:=by simp only [start]; omega
  let s1:=start j1
  let raw:=run (span s1 (15*n+1)) [] s
  have stock:=StockDelayed.window d x good.nonzero good.small s1 (15*n+1) (by omega) (by omega) s m stage
  rw [show s1+(15*n+1)-1=s1+15*n by omega] at stock
  change run (Rolling1588TickGap.forward d s1 (15*n+1)) m (pullState (OB5.sig (s1-1)) s)=
    pullState (OB5.sig (s1+15*n)) (run (StockDelayed.packs d s1 (15*n+1)) [] raw) at stock
  rw [stock,packs_bridge,stockEq d s1 n lo h5,StockArchiveReferenceW.common,StockArchiveReferenceW.ordinary]
  refine ⟨(phase_batch s1 d (all n) (small512 s1 n (by omega) le _ (fun i hi=>List.mem_range.mp hi)) raw).trans
    (phase_batch s1 d (plain n) (small512 s1 n (by omega) le _ (fun i hi=>plain_lt hi)) raw).symm,?_⟩
  intro q safe
  let y:=OB5.sig (s1+15*n) q
  change (run (batch s1 d (all n)) [] raw).basis y=
    (if y∈holes s1 n then false else (run (batch s1 d (plain n)) [] raw).basis y)
  have away:OB5.sig (s1+15*n) y∉archives s1 n:=by simpa only [y,OB5.sig_invol (s1+15*n) (by omega)] using safe
  by_cases old:∃i∈StockWindowGeo.packed n,y∈ports s1 i
  · obtain ⟨i,used,inside⟩:=old
    obtain ⟨j,_,atSite⟩:=Finset.mem_image.mp inside
    have hs:=sparse s1 n (s1+15*n) (by omega) rfl le i used j
    rcases hs with ⟨blank,hit⟩|covered
    · rw [←atSite,if_pos hit]
      obtain ⟨row,lim,history⟩:=from_final n hn d x a results i used
      have dom:=WideReference.initial s1 x p (by omega) d s stage
      have bit:=receipt s1 n lo le d x good s dom i used row lim history j
      have cleared (k:Nat) (ok:k=5 ∨ k=9):CodecBitSliceVerify.get (storage (native d (high i))) k=0:=by
        rcases ok with rfl|rfl <;> rfl
      exact bit.trans ((congrArg (fun a:Nat=>a.testBit row) (cleared j (by rcases blank with rfl|rfl <;> decide))).trans
        (Nat.zero_testBit row))
    · exact (away (atSite ▸ covered)).elim
  · have nh:y∉holes s1 n:=by
      intro h;obtain ⟨i,used,j,e⟩:=hole_slot s1 n y h
      exact old ⟨i,used,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e.symm⟩⟩
    rw [if_neg nh]
    by_cases saved:∃i∈plain n,y∈ports s1 i
    · obtain ⟨i,mem,h⟩:=saved
      exact (isolated s1 (by omega) d (all n) (allNodup n) (small_all s1 n (by omega) le) raw i (inAll (plain_lt mem)) y h).trans
        (isolated s1 (by omega) d (plain n) (plainNodup n) (small_plain s1 n (by omega) le) raw i mem y h).symm
    · have off (i:Nat) (hi:i<3*n+1):y∉ports s1 i:=by
        intro h;rcases StockWindowGeo.split n i hi with m|m
        · exact saved ⟨i,m,h⟩
        · exact old ⟨i,m,h⟩
      exact (outside s1 d (all n) raw y (fun i hi=>off i (List.mem_range.mp hi))).trans
        (outside s1 d (plain n) raw y (fun i hi=>off i (plain_lt hi))).symm

end ECDSAAdd.Entrant.StairPacket.StockBaselineW

namespace ECDSAAdd.Entrant.StairPacket.StockArchiveBanksW
open Arithmetic MappedCompressed Secp256k1 WideReference StockWindowGeo StockGroupsW
open ArchivePortAction StairArchiveNativeRows CodecBitSliceVerify
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 100000
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
attribute [local irreducible] run span

/-! par-d2: `StockArchiveBanks` for the window of blocks `j1 .. jn` (`n = jn-j1+1` banks, exit at
`start j1+15n`). Bank `b < n` is the archive of block `j1+b`, or the exit archive for the last bank.
`exitCells` is the one fact needed from par-c2's exit form: its first 16 code ports are the cells of the exit
tick. `ArchiveBoundary270.codePortsList` starts with `cellsRestoreP 270`, as the generic exit form will. -/

theorem stock_state (s1 n:Nat) (lo:10≤s1) (h5:s1%5=0) (le:s1+15*n≤511) (d:Bool) (x:Nat) (good:Bounds x p)
    (s:State) (m:List Bool) (stage:Rolling1588.Integer.Stage base d x p s1 s.basis):
    run (Rolling1588TickGap.forward d s1 (15*n+1)) m (pullState (OB5.sig (s1-1)) s)=
    pullState (OB5.sig (s1+15*n)) (run (batch s1 d (all n)) [] (run (span s1 (15*n+1)) [] s)):=by
  rw [←stockEq d s1 n lo h5,←packs_bridge]
  have w:=StockDelayed.window d x good.nonzero good.small s1 (15*n+1) (by omega) (by omega) s m stage
  rwa [show s1+(15*n+1)-1=s1+15*n by omega] at w

theorem stored (j1 jn:Fin 26) (exitPorts:Ports)
    (exitCells:∀j:Fin 16,exitPorts ⟨j.val,by omega⟩=(Partial.cellsRestoreP (start jn+15)).getD j 0)
    (n:Nat) (hn:jn.val+1=j1.val+n) (le:start j1+15*n≤511) (d:Bool) (x:Nat) (good:Bounds x p) (s:State)
    (m:List Bool) (stage:Rolling1588.Integer.Stage base d x p (start j1) s.basis) (b:Nat) (hb:b<n) (row:Nat)
    (lim:row<63145) (truth:ArchiveStockRows.Chronology (start j1+15*b) x p row):
    nativeAt (siteAt j1 jn exitPorts b) d row
      (run (Rolling1588TickGap.forward d (start j1) (15*n+1)) m (pullState (OB5.sig (start j1-1)) s)):=by
  have lo:10≤start j1:=by simp only [start]; omega
  have h5:start j1%5=0:=by simp only [start]; omega
  intro j
  obtain ⟨addr,clock,used,hj⟩:=chart (start j1) n b (start j1+15*n) (by omega) hb rfl le j
  have dom:=WideReference.initial (start j1) x p (by omega) d s stage
  have bit:=StockBaselineW.receipt (start j1) n lo le d x good s dom (group b j) used row lim
    (by rw [clock]; exact truth) (index j)
  rw [stock_state (start j1) n lo h5 le d x good s m stage,
    readback _ (by omega) _ _ _ ((site_eq j1 jn exitPorts exitCells b (by omega) j).trans addr)]
  exact bit.trans (congrArg (fun a:Nat=>a.testBit row) (by rw [hj]; exact byte d j))

structure Paired (j1 jn:Fin 26) (exitPorts:Ports) (n:Nat) (d:Bool) (x:Nat) (a s:State) (rows:Nat→Nat):Prop where
  equality:ArchiveStockSuffixW.Same (start j1) n a s
  labels:∀b<n,rows b<63145 ∧ ArchiveStockRows.Chronology (start j1+15*b) x p (rows b)
  custom:∀b<n,Kept (ArchiveStockRows.bankPorts j1 jn exitPorts b) d (rows b) a
  stock:∀b<n,nativeAt (siteAt j1 jn exitPorts b) d (rows b) s

theorem Paired.through {j1 jn exitPorts n d x a s rows}
    (exitCells:∀j:Fin 16,exitPorts ⟨j.val,by omega⟩=(Partial.cellsRestoreP (start jn+15)).getD j 0)
    (hn:jn.val+1=j1.val+n) (le:start j1+15*n≤511)
    (pair:Paired j1 jn exitPorts n d x a s rows) (P:Program)
    (off:∀q∈archives (start j1) n,q∉wires P) (m:List Bool):Paired j1 jn exitPorts n d x (run P m a) (run P m s) rows:=by
  have h:=ArchiveStockSuffixW.independent (start j1) n P off m a s pair.equality
  have mem (b:Nat) (hb:b<n) (j:Fin 16):siteAt j1 jn exitPorts b j∈archives (start j1) n:=by
    rw [site_eq j1 jn exitPorts exitCells b (by omega) j]; exact bank_mem _ n b hb j
  refine ⟨h.1,pair.labels,?_,?_⟩
  · intro b hb j
    exact (h.2 (siteAt j1 jn exitPorts b j) (mem b hb j)).trans (pair.custom b hb j)
  · intro b hb j
    exact (run_preserves_outside P m s (siteAt j1 jn exitPorts b j) (off _ (mem b hb j))).trans (pair.stock b hb j)
end ECDSAAdd.Entrant.StairPacket.StockArchiveBanksW

end
-- END par-d2 StockTailW

-- BEGIN build-w4b StockRowVectorW (B2-a)
-- Main (w4r): after par-d2's StockTailW section (StockArchiveBanksW) and after dadon's StockRowVector (uses its
-- `historical`, generic already).
section

namespace ECDSAAdd.Entrant.StairPacket.StockRowVectorW
open Arithmetic MappedCompressed Secp256k1 StockCanonicalRow StockStrongChain StockArchiveBanksW
open StairArchiveRaw WideReference ArchivePortAction Partial
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false

/-- dadon's `cross{s}`, for every block: the bank-high crossing bit of the leave's true middle. -/
def crossW (j : Fin 26) (z : SkywalkNat.State) : Bool := HighBankSum.crossBit (LeaveJ7.TrueMiddle.d j z)
/-- dadon's `StockRowVector.keys`, for the window of blocks `j1, j1+1, …`: bank `b` is block `j1+b`'s archive key. -/
noncomputable def keys (j1 : Fin 26) (x p b : Nat) : Nat → Bool :=
  if h : j1.val + b < 26 then value x p (start j1 + 15*b) (Shadow7.sbP (start j1 + 15*b)) (crossW ⟨j1.val+b, h⟩)
  else fun _ => false
/-- dadon's `StockRowVector.rows`: a function of `(x, p)` only (the pairing across runs needs that). -/
noncomputable def rows (j1 : Fin 26) (x p : Nat) (b : Nat) : Nat := select (keys j1 x p b)

/-- dadon's `StockStrongChain.final`, generic: every bank holds its key-selected row. -/
def final (j1 jn : Fin 26) (exitPorts : Ports) (d : Bool) (x p : Nat) (s : State) : Prop :=
  ∀ b, j1.val + b ≤ jn.val → SavedKey (keys j1 x p b) (ArchiveStockRows.bankPorts j1 jn exitPorts b) d s

theorem trace {j1 jn exitPorts d x p s} (h : final j1 jn exitPorts d x p s) (b : Nat) (hb : j1.val + b ≤ jn.val) :
    ArchiveStockRows.Chronology (start j1 + 15*b) x p (rows j1 x p b) := by
  have k := (h b hb).2.1
  have lt : j1.val + b < 26 := by have := jn.isLt; omega
  simp only [rows, keys, dif_pos lt] at k ⊢
  exact StockRowVector.historical _ _ x p _ _ k

/-- dadon's `StockRowVector.binding`, generic over the window's banks. -/
theorem binding (j1 jn : Fin 26) (exitPorts : Ports)
    (exitCells : ∀ j : Fin 16, exitPorts ⟨j.val, by omega⟩ = (Partial.cellsRestoreP (start jn+15)).getD j 0)
    (n : Nat) (hn : jn.val+1 = j1.val+n) (le : start j1+15*n ≤ 511) (d : Bool) (x : Nat) (good : Bounds x p)
    (raw a : State) (m : List Bool) (stage : Rolling1588.Integer.Stage base d x p (start j1) raw.basis)
    (stored : final j1 jn exitPorts d x p a)
    (same : ArchiveStockSuffixW.Same (start j1) n a
      (run (Rolling1588TickGap.forward d (start j1) (15*n+1)) m (pullState (OB5.sig (start j1-1)) raw))) :
    Paired j1 jn exitPorts n d x a
      (run (Rolling1588TickGap.forward d (start j1) (15*n+1)) m (pullState (OB5.sig (start j1-1)) raw)) (rows j1 x p) := by
  refine ⟨same, fun b hb => ⟨(stored b (by omega)).1, trace stored b (by omega)⟩, fun b hb => (stored b (by omega)).2.2,
    fun b hb => ?_⟩
  exact StockArchiveBanksW.stored j1 jn exitPorts exitCells n hn le d x good raw m stage b hb _ (stored b (by omega)).1
    (trace stored b (by omega))

end ECDSAAdd.Entrant.StairPacket.StockRowVectorW

end
-- END build-w4b StockRowVectorW
-- ==== w4: end stocktail ====

-- ==== build-main2: generic OrdinaryChain (build-leaves OrdW) ====
/-! build-ordinary (build-leaves): the generic `OrdinaryChain` Ref half for the window 120..255 (exit 270).
Replaces dadon's literal `OrdinaryChain` (`Ref240/255/270`, `begin225`, `next240/255`, `last270`, `terminal`, `finish`,
`project`, `readOld`, `keepTick`, `keepEncode`, `holes240/255`, `carry255`, `seven`, `wires`) by one induction over
the fold's blocks. Every proof here is O(1) in the number of blocks: no decide over the window's growing lists. -/

-- ===== Part 1: generic list facts and the finish (any window `s1`, `n` blocks, exit `s1+15n`) =====
section
namespace ECDSAAdd.Entrant.StairPacket.OrdinaryChainG
open Arithmetic MappedCompressed WideReference ArchiveHistoryCompare
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] run

theorem plain_succ (n : Nat) : StockWindowGeo.plain (n+1)=StockWindowGeo.plain n++[1+3*n] := by
  simp only [StockWindowGeo.plain,List.range_succ,List.map_append,List.map_cons,List.map_nil,List.cons_append]

theorem packed_succ (n : Nat) : StockWindowGeo.packed (n+1)=StockWindowGeo.packed n++[2+3*n,3+3*n] := by
  simp only [StockWindowGeo.packed,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil]

theorem holes_succ (s1 n : Nat) : StockWindowGeo.holes s1 (n+1)=StockWindowGeo.holes s1 n++
    [base (1028+StockWindowGeo.gstart s1 (2+3*n)+2),base (1028+StockWindowGeo.gstart s1 (2+3*n)+4),
     base (1028+StockWindowGeo.gstart s1 (3+3*n)+2),base (1028+StockWindowGeo.gstart s1 (3+3*n)+4)] := by
  simp only [StockWindowGeo.holes,packed_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.cons_append,List.nil_append]

theorem batch_append (s1 : Nat) (d : Bool) (a b : List Nat) :
    StockGroupsW.batch s1 d (a++b)=StockGroupsW.batch s1 d a++StockGroupsW.batch s1 d b := by
  simp only [StockGroupsW.batch,List.flatMap_append]

/-- The window's ordinary program after `n+1` blocks is the reference's batch of the `plain` groups. -/
theorem progW_plain (s1 : Nat) (lo : 5≤s1) (d : Bool) :
    ∀n,OrdinaryChainW.progW s1 d (n+1)=StockGroupsW.batch s1 d (StockWindowGeo.plain n)
  | 0=>by
    show []++Rolling1588.encodeAt base d (OrdinaryChainW.group s1 0)=_
    simp only [OrdinaryChainW.group,↓reduceIte,List.nil_append,StockWindowGeo.plain,List.range_zero,List.map_nil,
      StockGroupsW.batch,List.flatMap_cons,List.flatMap_nil,List.append_nil,StockGroupsW.one,StockWindowGeo.gstart,
      Nat.mul_zero,Nat.add_zero]
  | n+1=>by
    have e:OrdinaryChainW.progW s1 d (n+1+1)=OrdinaryChainW.progW s1 d (n+1)++
      Rolling1588.encodeAt base d (OrdinaryChainW.group s1 (n+1)):=rfl
    rw [e,progW_plain s1 lo d n,plain_succ,batch_append]
    congr 1
    simp only [StockGroupsW.batch,List.flatMap_cons,List.flatMap_nil,List.append_nil,StockGroupsW.one,
      OrdinaryChainW.group,if_neg (show n+1≠0 by omega),StockWindowGeo.gstart]
    congr 1; omega

theorem progW_last (s1 n : Nat) (lo : 5≤s1) (hn : 1≤n) (d : Bool) :
    OrdinaryChainW.progW s1 d n++Rolling1588.encodeAt base d (s1+15*n-15)=
      StockGroupsW.batch s1 d (StockWindowGeo.plain n) := by
  rw [←progW_plain s1 lo d n]
  show _=OrdinaryChainW.progW s1 d n++Rolling1588.encodeAt base d (OrdinaryChainW.group s1 n)
  rw [OrdinaryChainW.group,if_neg (by omega)]

/-- Every hole is a B-side history cell of a tick inside the window (after its first five ticks). -/
theorem hole_cell (s1 n : Nat) (lo : 5≤s1) :
    ∀w∈StockWindowGeo.holes s1 n,∃r:Nat,s1+7≤r ∧ r+1≤s1+15*n ∧ w=base (1028+r) := by
  intro w hw
  simp only [StockWindowGeo.holes,StockWindowGeo.packed,List.mem_flatMap,List.mem_range,List.mem_cons,
    List.not_mem_nil,or_false] at hw
  obtain ⟨i,⟨b,hb,hi⟩,e⟩:=hw
  simp only [StockWindowGeo.gstart] at e
  rcases hi with rfl|rfl <;> rcases e with rfl|rfl
  · exact ⟨s1-5+5*(2+3*b)+2,by omega,by omega,by congr 1⟩
  · exact ⟨s1-5+5*(2+3*b)+4,by omega,by omega,by congr 1⟩
  · exact ⟨s1-5+5*(3+3*b)+2,by omega,by omega,by congr 1⟩
  · exact ⟨s1-5+5*(3+3*b)+4,by omega,by omega,by congr 1⟩

/-- Letter `a` of bank `b`'s ten ticks is a letter of one of its two archived groups. -/
theorem cell_letter (s1 b a : Nat) (lo : 5≤s1) (ha : a<10) :
    base (s1+15*b+5+a)=StockWindowGeo.slot s1 (2+3*b+a/5) ⟨2*(a%5),by omega⟩ ∧
    base (1028+(s1+15*b+5+a))=StockWindowGeo.slot s1 (2+3*b+a/5) ⟨2*(a%5)+1,by omega⟩ := by
  simp only [StockWindowGeo.slot,History5.historyMap,History5.historyId,StockWindowGeo.gstart,Fin.val_mk]
  constructor
  · rw [if_pos (by omega)]; congr 1; omega
  · rw [if_neg (by omega)]; congr 1; omega

/-- `StockGroups.sparse` read on bank `b`'s ten ticks: each cell is a hole or, in the exit frame, an archive cell. -/
theorem cells_census (s1 n b : Nat) (lo : 5≤s1) (hb : b<n) (le : s1+15*n≤511) :
    ∀w∈OrdinaryChainW.cells10 (s1+15*b+5),
      w∈StockWindowGeo.holes s1 n ∨ OB5.sig (s1+15*n) w∈StockWindowGeo.archives s1 n := by
  intro w hw
  simp only [OrdinaryChainW.cells10,List.mem_flatMap,List.mem_range'_1,List.mem_cons,List.not_mem_nil,
    or_false] at hw
  obtain ⟨r,⟨r1,r2⟩,e⟩:=hw
  have hi:2+3*b+(r-(s1+15*b+5))/5∈StockWindowGeo.packed n:=by
    simp only [StockWindowGeo.packed,List.mem_flatMap,List.mem_range,List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨b,hb,by omega⟩
  have hr:s1+15*b+5+(r-(s1+15*b+5))=r:=by omega
  have cl:=cell_letter s1 b (r-(s1+15*b+5)) lo (by omega)
  rw [hr] at cl
  have sp:=StockWindowGeo.sparse s1 n (s1+15*n) lo rfl le _ hi
  rcases e with rfl|rfl
  · rw [cl.1]
    rcases sp ⟨2*((r-(s1+15*b+5))%5),by omega⟩ with ⟨_,h⟩|h
    · exact Or.inl h
    · exact Or.inr h
  · rw [cl.2]
    rcases sp ⟨2*((r-(s1+15*b+5))%5)+1,by omega⟩ with ⟨_,h⟩|h
    · exact Or.inl h
    · exact Or.inr h

theorem mask_mem (s1 : Nat) : ∀k,∀w∈OrdinaryChainW.mask s1 k,∃b,b+1<k ∧ w∈OrdinaryChainW.cells10 (s1+15*b+5)
  | 0,w,h=>by simp [OrdinaryChainW.mask] at h
  | k+1,w,h=>by
    have e:OrdinaryChainW.mask s1 (k+1)=OrdinaryChainW.mask s1 k++OrdinaryChainW.newBank s1 (s1+15*k):=rfl
    rw [e,List.mem_append] at h
    rcases h with h|h
    · obtain ⟨b,hb,m⟩:=mask_mem s1 k w h
      exact ⟨b,by omega,m⟩
    · unfold OrdinaryChainW.newBank at h
      split at h
      · simp at h
      · rename_i hne
        refine ⟨k-1,by omega,?_⟩
        have e2:s1+15*k-10=s1+15*(k-1)+5:=by omega
        rw [←e2]; exact h

/-- dadon's `census` (`finish`), generic: the masked cells are holes or archive cells in the exit frame. -/
theorem census (s1 n : Nat) (lo : 5≤s1) (hn : 1≤n) (le : s1+15*n≤511) :
    ∀w∈OrdinaryChainW.mask s1 n++OrdinaryChainW.cells10 (s1+15*n-10),
      w∈StockWindowGeo.holes s1 n ∨ OB5.sig (s1+15*n) w∈StockWindowGeo.archives s1 n := by
  intro w hw
  rcases List.mem_append.mp hw with h|h
  · obtain ⟨b,hb,m⟩:=mask_mem s1 n w h
    exact cells_census s1 n b lo (by omega) le w m
  · have e:s1+15*n-10=s1+15*(n-1)+5:=by omega
    rw [e] at h
    exact cells_census s1 n (n-1) lo (by omega) le w h

/-- dadon's `OrdinaryChain.finish`, generic: the stock-masked exit state plus clear holes is the reference off the
archive cells. -/
theorem finishW (s1 n : Nat) (lo : 5≤s1) (hn : 1≤n) (le : s1+15*n≤511) (d:Bool) (out initial:State)
    (all:Except (OrdinaryChainW.mask s1 n++OrdinaryChainW.cells10 (s1+15*n-10)) (pullState (OB5.sig (s1+15*n)) out)
      (run (OrdinaryChainW.progW s1 d n++Rolling1588.encodeAt base d (s1+15*n-15)) [] (run (span s1 (15*n+1)) [] initial)))
    (zero:∀w∈StockWindowGeo.holes s1 n,out.basis (OB5.sig (s1+15*n) w)=false) :
    ∀q∉StockWindowGeo.archives s1 n,out.basis q=(StockArchiveReferenceW.common s1 n d initial).basis q := by
  intro q away
  have inv:OB5.sig (s1+15*n) (OB5.sig (s1+15*n) q)=q:=OB5.sig_invol (s1+15*n) le q
  generalize ey:OB5.sig (s1+15*n) q=y at inv
  have goal:(StockArchiveReferenceW.common s1 n d initial).basis q=(eraseSites (StockWindowGeo.holes s1 n)
      (run (StockArchiveReferenceW.ordinary s1 n d) [] (run (span s1 (15*n+1)) [] initial))).basis y:=by
    rw [←ey]; rfl
  rw [goal]
  by_cases hole:y∈StockWindowGeo.holes s1 n
  · simp only [eraseSites,if_pos hole]
    have z:=zero y hole
    rw [inv] at z
    exact z
  · have free:y∉OrdinaryChainW.mask s1 n++OrdinaryChainW.cells10 (s1+15*n-10):=by
      intro hit
      rcases census s1 n lo hn le y hit with h|h
      · exact hole h
      · rw [inv] at h; exact away h
    have value:=all y free
    change out.basis (OB5.sig (s1+15*n) y)=_ at value
    rw [inv,progW_last s1 n lo hn d] at value
    simpa only [eraseSites,if_neg hole,StockArchiveReferenceW.ordinary] using value

end ECDSAAdd.Entrant.StairPacket.OrdinaryChainG
end

-- ===== Part 2: the exit at 270 (dadon's `terminal`, without `At270`'s saved keys) =====
section
namespace ECDSAAdd.Entrant.StairPacket.OrdinaryChainG
open Arithmetic IntegerPacket MappedCompressed Secp256k1 WideReference SkywalkRails NativePack270 Partial ParkEndpoint StockWindowTicket
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
attribute [local irreducible] run

end ECDSAAdd.Entrant.StairPacket.OrdinaryChainG
end

-- ===== Part 3: the window's reference hand-off `RefW` and the exit block (dadon's `Ref270`, `last270`) =====
section
namespace ECDSAAdd.Entrant.StairPacket.OrdinaryChainG
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial ArchivePortAction ArchiveStockRows
open StockWindowTicket WindowFold WindowChain Secp256k1 ArchiveHistoryCompare StockWindowW7
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
attribute [local irreducible] run measurementCount

/-- dadon's `Ref240/255/270` for any block `j` of the window from block `f` (tick `start f`): the block's stock hand-off (build-chain's
`AtJ`), the logical state agrees with the stock run of `j-3` blocks off the archived cells (par-d2's `mask`/`progW`),
and the holes of the banks of blocks `3..j-2` (cleared by blocks `4..j-1`) are zero. -/
def RefW (f j : Fin 26) (d:Bool) (x:Nat) (initial s:State) : Prop :=
  ∃raw g sg pg ps,AtJ j d x p raw s g sg pg ps ∧
    Except (OrdinaryChainW.mask (start f) (j.val-f.val)) raw
      (run (OrdinaryChainW.progW (start f) d (j.val-f.val)) [] (run (span (start f) (15*(j.val-f.val))) [] initial)) ∧
    ∀q∈StockWindowGeo.holes (start f) (j.val-f.val-1),raw.basis q=false

end ECDSAAdd.Entrant.StairPacket.OrdinaryChainG
end

-- ===== Part 4: interior blocks 4..12 (dadon's `next240/255`), first block (`begin225`), the fold, `wiresW` =====
section
namespace ECDSAAdd.Entrant.StairPacket.OrdinaryChainG
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial ArchivePortAction ArchiveStockRows
open StockWindowTicket WindowFold WindowChain Secp256k1 ArchiveHistoryCompare StockWindowW7
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
attribute [local irreducible] run measurementCount Shadow7.body

/-- L11 (new, first form at 90 (block 1); dadon's `StockWindowTicket.ordinary225`): the first block's logical end state is
the stock run of its 15 ticks with the five pre-window letters (group 85) encoded. -/
abbrev FirstOrdinarySpec : Prop :=
  ∀ (d:Bool) (x p:Nat) (good:Bounds x p) (raw:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 45 raw.basis),
    Except [] (endRaw 45 raw (run (Shadow7.portalP 45 ++ NativeFirstJ7.enteredWindow WindowParams.first d) m
        (pullState (OB5.sig 44) raw)))
      (run (Rolling1588.encodeAt base d 40) [] (run (span 45 15) [] raw))

theorem not_firstF (f k : Fin 26) (hfb : start f=firstBlock) (hk : f.val<k.val) : start k≠firstBlock := by
  rw [←hfb]; simp only [StairPacket.start]; omega

/-- build-chain's `FirstSpec` for any first block `f` (next block `k1`); `FirstSpec = FirstSpecF first ⟨4⟩`. -/
abbrev FirstSpecF (f k1 : Fin 26) : Prop :=
  ∀ (d:Bool) (x p:Nat) (good:Bounds x p) (raw:State) (m n:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p (start f) raw.basis),
    ∃g s:Bool,
      InputAt (start f) (encode g s (unsigned (start f) x p).u (unsigned (start f) x p).v) raw ∧
      LeaveJ7.Admission.Inputs f
        (run (Shadow7.portalP (start f) ++ NativeFirstJ7.enteredWindow f d) m (pullState (OB5.sig (start f-1)) raw))
        (unsigned (start f) x p) g s ∧
      PackedCut (EnterJ7.lowerPairs k1) (EnterJ7.upperPairs k1) (EnterJ7.gate k1)
        (EnterJ7.flagN k1) (EnterJ7.flagF k1) (EnterJ7.flagU k1)
        (PortalValues.negative (LeaveJ7.Admission.flags (unsigned (start f) x p) g s).2 (unsigned (start f+15) x p).u)
        (decide (Shadow.far (Shadow7.sbP (start f+15)) 15 (unsigned (start f+15) x p)))
        (decide (Shadow.far (Shadow7.sbP (start f+15)) 15 (unsigned (start f+15) x p) ∧ 2^(Shadow7.sbP (start f+15))≤(unsigned (start f+15) x p).u))
        (pullState (EnterJ7.pull k1)
          (endRaw (start f) raw (run (Shadow7.portalP (start f) ++ NativeFirstJ7.enteredWindow f d) m (pullState (OB5.sig (start f-1)) raw))))
        (eraseSites (EnterJ7.pending k1) (run (Shadow7.leaveP f) n
          (run (Shadow7.portalP (start f) ++ NativeFirstJ7.enteredWindow f d) m (pullState (OB5.sig (start f-1)) raw)))) ∧
      PastFacts f (ArchiveJ7.rawPorts f) (Shadow7.sbP (start f)) (unsigned (start f) x p) g s
        (HighBankSum.crossBit (LeaveJ7.TrueMiddle.d f (unsigned (start f) x p)))
        (run (Shadow7.leaveP f) n
          (run (Shadow7.portalP (start f) ++ NativeFirstJ7.enteredWindow f d) m (pullState (OB5.sig (start f-1)) raw)))

theorem first_ship (F:FirstSpec) : FirstSpecF WindowParams.first ⟨1,by decide⟩ := F

/-- `FirstOrdinarySpec` for any first block `f`. -/
abbrev FirstOrdinarySpecF (f : Fin 26) : Prop :=
  ∀ (d:Bool) (x p:Nat) (good:Bounds x p) (raw:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p (start f) raw.basis),
    Except [] (endRaw (start f) raw (run (Shadow7.portalP (start f) ++ NativeFirstJ7.enteredWindow f d) m
        (pullState (OB5.sig (start f-1)) raw)))
      (run (Rolling1588.encodeAt base d (start f-5)) [] (run (span (start f) 15) [] raw))

theorem firstOrdinary_ship (FO:FirstOrdinarySpec) : FirstOrdinarySpecF WindowParams.first := FO

theorem first_eqF (d:Bool) (f:Fin 26) :
    (CRTBarrel.params.portal (start f) :: firstF CRTBarrel.params d f).flatten=
      (Shadow7.portalP (start f)++NativeFirstJ7.enteredWindow f d)++CRTBarrel.leave f := by
  simp only [firstF,CRTBarrel.params,Shadow7.params,ofParts,List.flatten_cons,List.flatten_nil,List.append_nil,
    NativeFirstJ7.enteredWindow,NativeFirstJ7.window,Shadow7.body,NativeFirstJ7.program,List.append_assoc]

/-- The move leave of the first block `f` runs like its reference leave (`FirstSpecF` gives the leave input). -/
theorem firstSameF (f k1:Fin 26) (hf1:0≤f.val) (hf20:f.val≤24) (hk1:k1.val=f.val+1) (F:FirstSpecF f k1) (d:Bool) (x p:Nat)
    (good:Bounds x p) (raw:State) (m n:List Bool) (stage:Rolling1588.Integer.Stage base d x p (start f) raw.basis) :
    run (CRTBarrel.leave f) n (run (Shadow7.portalP (start f)++NativeFirstJ7.enteredWindow f d) m (pullState (OB5.sig (start f-1)) raw))=
      run (Shadow7.leaveP f) n (run (Shadow7.portalP (start f)++NativeFirstJ7.enteredWindow f d) m (pullState (OB5.sig (start f-1)) raw)) := by
  obtain ⟨g,sg,input,hin,cut,facts⟩:=F d x p good raw m n stage
  exact (LeaveJ7.Admission.Inputs.crt_pair (by omega) hf20 hin).1 n

theorem run_nil_eq (m:List Bool) (s:State) : run [] m s=s := by
  with_unfolding_all rfl


end ECDSAAdd.Entrant.StairPacket.OrdinaryChainG
end

-- ===== Part 5: the first block's ordinary (`FirstOrdinarySpec`) from the portal frame at 120 =====
section
namespace ECDSAAdd.Entrant.StairPacket.OrdinaryChainG
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial ArchivePortAction
open StockWindowTicket Secp256k1 ArchiveHistoryCompare StockWindowW7
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
attribute [local irreducible] run Shadow7.body Shadow7.routed measurementCount

/-- The five pre-window letters of the first block `j` (group `start j-5`). -/
def plainF (j : Fin 26) : Fin 10 → Wire := History5.historyMap base (start j-5)

theorem plainF_cell (j : Fin 26) (i : Fin 10) :
    (i.val%2=0 ∧ (plainF j i:Nat)=start j-5+i.val/2+16) ∨ (i.val%2≠0 ∧ (plainF j i:Nat)=start j-5+i.val/2+1044) := by
  simp only [plainF,History5.historyMap,History5.historyId,base,Wire]
  split
  · left; constructor; assumption; omega
  · right; constructor; assumption; omega

theorem plainF_inj (j : Fin 26) : Function.Injective (plainF j) := by
  intro a b e
  have ha:=a.isLt; have hb:=b.isLt
  have ca:=plainF_cell j a; have cb:=plainF_cell j b
  have e':(plainF j a:Nat)=plainF j b:=e
  apply Fin.ext
  simp only [Wire] at ca cb e'
  omega

/-- `OB5.sig s` and `OB5.sig (s+14)` agree on the first block's letters. -/
theorem sigF_same (j : Fin 26) (i : Fin 10) :
    (OB5.sig (start j) (plainF j i):Nat)=OB5.sig (start j+14) (plainF j i) := by
  have c:=plainF_cell j i
  have hj:=j.isLt; have hi:=i.isLt
  simp only [OB5.sig,Wire]
  simp only [start,Wire] at *
  split <;> split <;> omega

theorem pastInputF (j : Fin 26) (h1 : 0≤j.val) (h21 : j.val≤24) (x p:Nat) (good:Bounds x p) (raw:State)
    (dom:Domain (start j) x p raw) (i:Fin 10) :
    raw.basis (plainF j i)=(run (span (start j) 15) [] raw).basis (plainF j i) := by
  have pp:=preservePast (start j) 15 x p (start j-5+i.val/2) (by simp only [start]; omega) good raw dom
    (by simp only [start]; omega) []
  rcases plainF_cell j i with ⟨-,e⟩|⟨-,e⟩
  · rw [e]; exact pp.1.symm
  · rw [e,show start j-5+i.val/2+1044=base (1028+(start j-5+i.val/2)) by simp only [base]; omega]; exact pp.2.symm

theorem encodeF (j : Fin 26) (h1 : 0≤j.val) (d:Bool) (a b:State) (tape:List Bool)
    (agree:∀i,a.basis (NativeFirstJ7.history j i)=b.basis (plainF j i)) (i:Fin 10) :
    (run (NativeFirstJ7.program j d) tape a).basis (NativeFirstJ7.history j i)=
      (run (Rolling1588.encodeAt base d (start j-5)) [] b).basis (plainF j i) := by
  rw [(NativeFirstJ7.equals j h1 d).1]
  exact ArchiveOrdinaryFive.stock_relocated d (NativeFirstJ7.history j) (plainF j) (NativeFirstJ7.histInj j)
    (plainF_inj j) a b tape [] agree i

/-- `Ordinary225Exit.result` for the first block `j`. -/
theorem resultF (j : Fin 26) (h1 : 0≤j.val) (h21 : j.val≤24)
    (old:∀i,oldRange (start j+1) (windowNet j (NativeFirstJ7.history j i))) (d:Bool) (raw s:State) (m:List Bool)
    (x p:Nat) (good:Bounds x p) (dom:Domain (start j) x p raw)
    (input:∀i,(run (Shadow7.routed j 0 1) m s).basis (NativeFirstJ7.history j i)=raw.basis (plainF j i)) :
    ∀i,(run (Shadow7.body j (NativeFirstJ7.program j d)) m s).basis (NativeFirstJ7.history j i)=
      (run (Rolling1588.encodeAt base d (start j-5)) [] (run (span (start j) 15) [] raw)).basis (plainF j i) := by
  intro i
  rw [OrdinaryJ.kept j _ m s _ (old i)]
  exact encodeF j h1 d _ _ _ (fun k=>(input k).trans (pastInputF j h1 h21 x p good raw dom k)) i

/-- `Logical225Exit.window` for the first block `j` (old cells = the five ticks before it). -/
theorem windowF (j : Fin 26) (h1 : 0≤j.val) (h21 : j.val≤24)
    (first:oldStart (start j)=start j-5 ∧ oldCount (start j)=5) (d:Bool) (raw historyState:State)
    (ordinaryBits:∀i,historyState.basis (NativeFirstJ7.history j i)=
      (run (Rolling1588.encodeAt base d (start j-5)) [] (run (span (start j) 15) [] raw)).basis (plainF j i))
    (q:Wire) :
    (endRaw (start j) raw historyState).basis q=
      (run (Rolling1588.encodeAt base d (start j-5)) [] (run (span (start j) 15) [] raw)).basis q := by
  have bound:start j+14≤511:=by simp only [start]; omega
  have s5:5≤start j:=by simp only [start]; omega
  by_cases inside:q∈oldSites (start j)
  · obtain ⟨r,r1,r2,hq⟩:=old_cell inside
    rw [first.1] at r1 r2
    rw [first.2] at r2
    have ex:∃i:Fin 10,q=plainF j i:=by
      simp only [Wire] at *
      rcases hq with hq|hq
      · refine ⟨⟨2*(r-(start j-5)),by omega⟩,?_⟩
        rcases plainF_cell j ⟨2*(r-(start j-5)),by omega⟩ with ⟨-,e⟩|⟨od,-⟩
        · rw [e]; dsimp only; omega
        · exfalso; simp only at od; omega
      · refine ⟨⟨2*(r-(start j-5))+1,by omega⟩,?_⟩
        rcases plainF_cell j ⟨2*(r-(start j-5))+1,by omega⟩ with ⟨ev,-⟩|⟨-,e⟩
        · exfalso; simp only at ev; omega
        · rw [e]; dsimp only; omega
    obtain ⟨i,rfl⟩:=ex
    rw [endRaw_inside_gen _ bound _ _ _ inside,← sigF_same j i]
    exact ordinaryBits i
  · rw [endRaw_outside_gen _ bound _ _ _ inside]
    apply (run_preserves_outside _ _ _ q _).symm
    intro used
    obtain ⟨r,r1,r2,hq⟩:=OrdinaryJ.encode_cells d _ q used
    apply inside
    simp only [oldSites,first.1,first.2,List.mem_flatMap,List.mem_range'_1,List.mem_cons,List.not_mem_nil,
      or_false,base]
    simp only [Wire] at *
    exact ⟨r,⟨by omega,by omega⟩,by omega⟩

theorem old_first : ∀i:Fin 10,oldRange (start WindowParams.first+1)
    (windowNet WindowParams.first (NativeFirstJ7.history WindowParams.first i)) := by decide +kernel

/-- `FirstOrdinarySpec` (dadon's `ordinary225` at 120), from build-chain's `NativeFirstJ7.first_core` (portal frame). -/
theorem firstOrdinary : FirstOrdinarySpec := by
  intro d x p good raw m stage
  let j:=WindowParams.first
  let z:=unsigned 45 x p
  let origin:=pullState (OB5.sig 44) raw
  let cut:=run (Shadow7.portalP 45) m origin
  let n:=m.drop (measurementCount (Shadow7.portalP 45))
  let pre:=run (Shadow7.enterP j) n cut
  let tape:=n.drop (measurementCount (Shadow7.enterP j))
  let T:=Shadow.reduced (Shadow7.sbP 45) 15 z
  obtain ⟨G,S,inputAt,frame,-⟩:=NativeFirstJ7.first_core d x p good raw m stage
  have eqg:(SkywalkRails.encode G S (unsigned 45 x p).u (unsigned 45 x p).v).g=G:=by cases G <;> rfl
  have input:SkywalkIntegerInput (W.compactSkywalkTickLayout base 45)
      (SkywalkRails.encode G S (unsigned 45 x p).u (unsigned 45 x p).v).a
      (SkywalkRails.encode G S (unsigned 45 x p).u (unsigned 45 x p).v).b G raw.basis:=by
    unfold InputAt at inputAt; rwa [eqg] at inputAt
  have nums:=LeaveJ7.Admission.actualNumbers j (by decide) (by decide) x p good
  have dom:=initial 45 x p (by decide) d raw stage
  have hist:=pulled_history j rfl dom
  have sh:∀r:Fin 15,(IntegerPacket.ports (Shadow7.shape j) ↑r).history=(IntegerPacket.ports (StairPacket.shape j) ↑r).history:=by
    decide +kernel
  have hist':∀r:Fin 15,raw.basis (EnterJ7.pull j (windowNet j (IntegerPacket.ports (Shadow7.shape j) ↑r).history))=false:=by
    intro r; rw [sh r]; exact hist r
  have ready:=EnterJ7.ready_from_cut_at j raw cut z G S n nums.farSmall frame input hist'
  have to':T.v%2=1:=shadow_odd_shadow7 (Shadow7.sbP 45) z nums.farSmall nums.odd
  have parity:((encode G S T.u T.v).a+(encode G S T.u T.v).b)%2=1:=encode_odd_sum G S _ _ (by omega)
  have inp:=NativeFirstJ7.history_from_stock j (by decide) (by decide) raw cut pre frame n tape rfl _ parity ready.2
  have res:=resultF j (by decide) (by decide) old_first d raw pre tape x p good dom inp
  have fb:start j=firstBlock:=rfl
  have firstB:oldStart (start j)=start j-5 ∧ oldCount (start j)=5:=by
    rw [fb]; exact ⟨oldStart_first,oldCount_first⟩
  intro q _
  have w:=windowF j (by decide) (by decide) firstB d raw _ res q
  have e:run (Shadow7.portalP 45++NativeFirstJ7.enteredWindow WindowParams.first d) m origin=
      run (Shadow7.body j (NativeFirstJ7.program j d)) tape pre:=by
    simp only [NativeFirstJ7.enteredWindow,NativeFirstJ7.window,run_append,run_take]; rfl
  rw [e]
  exact w

end ECDSAAdd.Entrant.StairPacket.OrdinaryChainG
end

section
namespace ECDSAAdd.Entrant.StairPacket.OrdinaryChainG
open Arithmetic MappedCompressed WideReference Secp256k1 StockWindowW7

end ECDSAAdd.Entrant.StairPacket.OrdinaryChainG
end



-- ==== window405: Main's exit-270 pieces at the exit 405 (build-chain's exit360/renderM360.py via helpers/window405/main/renderM_x.py, from Main 74aa223): the exit's
-- blank holes, dadon's finalBank receipt (selected_*), the terminal bank (Ordinary420Terminal) and resultW405. ====
section

namespace ECDSAAdd.Entrant.StairPacket
open Arithmetic MappedCompressed IntegerPacket SkywalkRails ArchivePortAction
set_option maxRecDepth 18000
set_option maxHeartbeats 2300000
attribute [local irreducible] run routed measurementCount body
namespace NativePack4207
open ArchiveBoundary4207
def fourHoles : List Wire := [1657,1655,1652,1650]
theorem blank_slots : ∀q∈fourHoles,∃i:Fin 157,16 ≤ i.val ∧ codePorts i=q := by decide +kernel
theorem cleared_holes (d:Bool) (row:Nat) (s:State) (frame:Frame codePorts (code d) row s) :
    ∀q∈fourHoles,s.basis q=false := by
  intro q hq
  obtain ⟨i,hi,rfl⟩:=blank_slots q hq
  rw [frame,archive_blank d i hi,Nat.zero_testBit]
end NativePack4207
end ECDSAAdd.Entrant.StairPacket

end

section

namespace ECDSAAdd.Entrant.StairPacket.NativePack4207
open Arithmetic MappedCompressed Secp256k1 IntegerPacket ArchivePortAction ArchiveBoundary4207
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
attribute [local irreducible] run
open StockCanonicalRow ArchiveBoundary4207 ParkEndpoint4207 Portal420Flag7 Secp256k1 SkywalkRails StairArchiveTrace
theorem selected_generic (p q:Program) (d:Bool) (s:State) (m:List Bool) (step:Transition q s (run p m s))
    (past:SkywalkNat.State) (G S cross:Bool) (odd:past.v%2=1) (small:Shadow7.SmallIfFar 46 15 past)
    (prior:PastFacts sourceIdx rawPorts 46 past G S cross s) :
    let out:=run (p ++ (program d ++ (Shadow7.exitLoadP 420) d)) m s
    out.phase=s.phase ∧ (let v:=key 46 past cross (SkywalkTrace.trace 15 (encode G S past.u past.v)); select v<63145 ∧ Encodes v (select v) ∧ Frame codePorts (code d) (select v) out) ∧
      ∀n,run ((Shadow7.exitRestoreP 420) d ++ (reverse d ++ q)) n out=s := by
  let tick:=run p m s
  let e:=m.drop (measurementCount p)
  let pre:=run (program d) e tick
  let f:=e.drop (measurementCount (program d))
  have ⟨legal,row,limit,frame⟩:=archive_ready d s tick e past G S cross odd small prior step.keptFive step.keptBank step.scratch
  have truth:=frame_key sourceIdx rawPorts chronological row 46 past G S cross s pre prior
    (fun i=>(outside d _ (bank_out i) e tick).trans (step.keptBank i)) frame
  have spec:=select_spec ⟨row,limit,truth⟩
  have fresh:=reframe limit truth rawPorts pre frame
  have enc:=source_law d tick e legal
  have act:=load_run d _ spec.1 pre f fresh
  exact sequence_law p (program d) ((Shadow7.exitLoadP 420) d) ((Shadow7.exitRestoreP 420) d)
    (reverse d) q s m (fun out=>let v:=key 46 past cross (SkywalkTrace.trace 15 (encode G S past.u past.v)); select v<63145 ∧ Encodes v (select v) ∧ Frame codePorts (code d) (select v) out)
    tick rfl step.phase step.undo pre rfl enc.1 enc.2 (run ((Shadow7.exitLoadP 420) d) f pre) rfl act.1
    ⟨spec.1,spec.2,act.2.1⟩ (fun n=>roundtrip d _ spec.1 pre f n fresh)

theorem selected_slice (d:Bool) (s:State) (m:List Bool) (step:TickStep s (run EndTick4207.physP m s))
    (past:SkywalkNat.State) (G S cross:Bool) (odd:past.v%2=1) (small:Shadow7.SmallIfFar 46 15 past)
    (prior:PastFacts sourceIdx rawPorts 46 past G S cross s) :
    let out:=run (endSlice d) m s
    out.phase=s.phase ∧ (let v:=key 46 past cross (SkywalkTrace.trace 15 (encode G S past.u past.v)); select v<63145 ∧ Encodes v (select v) ∧ Frame codePorts (code d) (select v) out) ∧
      ∀n,run (endUndo d) n out=s :=
  selected_generic EndTick4207.physP EndTick4207.physQ d s m step past G S cross odd small prior
theorem selected_last (d:Bool) (x:Nat) (hx0:0<x) (hx:x<p) (raw original s:State) (m:List Bool)
    (read:EndTick4207.Reads raw original) (stage:Rolling1588.Integer.Stage base d x p 420 original.basis)
    (hist:raw.basis (base (1028+420))=false) (swapSlot:raw.basis (base (2053-420))=false)
    (hosts:∀k:Fin 134,512≤k.val+420 → raw.basis (790+k.val)=false)
    (z:SkywalkNat.State) (small:Shadow7.SmallIfFar 39 15 z) (G S:Bool)
    (input:SkywalkIntegerInput EndTick4207.L (encode G S z.u z.v).a (encode G S z.u z.v).b G raw.basis)
    (cut:PackedCut loPairs hiPairs 435 1618 1616 1617 (PortalValues.negative S z.u)
      (decide (2*2^54≤z.u+z.v)) (decide (2*2^54≤z.u+z.v ∧ 2^39≤z.u)) (pullState (OB5.sig 419) raw) (eraseSites src s))
    (empty:∀q∈dst,s.basis q=false) (past:SkywalkNat.State) (pg ps cross:Bool) (odd:past.v%2=1) (pm:Shadow7.SmallIfFar 46 15 past)
    (records:Shadow7.physicalCells sourceIdx s=SkywalkTrace.trace 15 (encode pg ps past.u past.v))
    (mode:s.basis 1619=decide (Shadow.far 46 15 past))
    (angle:s.basis 1620=(decide (Shadow.far 46 15 past) && afterFlags (decide (past.v<past.u)) ((Shadow7.physicalCells sourceIdx s).take 5)))
    (flipped:s.basis 1621=(decide (Shadow.far 46 15 past) && cross)) :
    let out:=run (lastWindow d) m s
    out.phase=s.phase ∧ (let v:=key 46 past cross (SkywalkTrace.trace 15 (encode pg ps past.u past.v)); select v<63145 ∧ Encodes v (select v) ∧ ArchivePortAction.Frame codePorts (code d) (select v) out) ∧
      ∀t,run (lastUnwind d) t out=s := by
  let n:=m.drop (measurementCount (Shadow7.parkP 420))
  let one:=run (Shadow7.portalInvP 420) n (run (Shadow7.parkP 420) m s)
  let tape:=n.drop (measurementCount (Shadow7.portalInvP 420))
  have restored:=parked_release z small raw s m n G S input cut empty
  have facts:=after_park raw s _ _ _ cut past pg ps cross records mode angle flipped
  have tick:=observe_tick d x hx0 hx raw original s read stage hist swapSlot hosts tape
  have eqOne:one=stash s (pullState (OB5.sig 419) raw):=restored.1
  have A:PastFacts sourceIdx rawPorts 46 past pg ps cross one :=by rw [eqOne];exact facts
  have B:TickStep one (run EndTick4207.physP tape one):=by rw [eqOne];exact tick
  have body:=selected_slice d one tape B past pg ps cross odd pm A
  have phase:one.phase=s.phase:=(congrArg State.phase restored.1).trans cut.phase.symm
  dsimp only [lastWindow,lastUnwind]
  simp only [run_append,run_take]
  refine ⟨body.1.trans phase,body.2.1,?_⟩
  intro t
  rw [body.2.2 t]
  exact restored.2 _ _
theorem selected_from_domain (d:Bool) (x:Nat) (hx0:0<x) (hx:x<p) (raw s:State) (m:List Bool)
    (domain:WideReference.Domain 420 x p raw) (z:SkywalkNat.State) (small:Shadow7.SmallIfFar 39 15 z) (G S:Bool)
    (input:SkywalkIntegerInput EndTick4207.L (encode G S z.u z.v).a (encode G S z.u z.v).b G raw.basis)
    (cut:PackedCut loPairs hiPairs 435 1618 1616 1617 (PortalValues.negative S z.u)
      (decide (2*2^54≤z.u+z.v)) (decide (2*2^54≤z.u+z.v ∧ 2^39≤z.u)) (pullState (OB5.sig 419) raw) (eraseSites src s))
    (past:SkywalkNat.State) (pg ps cross:Bool) (odd:past.v%2=1) (pm:Shadow7.SmallIfFar 46 15 past)
    (records:Shadow7.physicalCells sourceIdx s=SkywalkTrace.trace 15 (encode pg ps past.u past.v))
    (mode:s.basis 1619=decide (Shadow.far 46 15 past))
    (angle:s.basis 1620=(decide (Shadow.far 46 15 past) && afterFlags (decide (past.v<past.u)) ((Shadow7.physicalCells sourceIdx s).take 5)))
    (flipped:s.basis 1621=(decide (Shadow.far 46 15 past) && cross)) :
    let out:=run (lastWindow d) m s
    out.phase=s.phase ∧ (let v:=key 46 past cross (SkywalkTrace.trace 15 (encode pg ps past.u past.v)); select v<63145 ∧ Encodes v (select v) ∧ ArchivePortAction.Frame codePorts (code d) (select v) out) ∧
      ∀t,run (lastUnwind d) t out=s := by
  obtain ⟨ref,stage,read,history,swapSlot,empty,hosts⟩:=WideReference.terminal4207 d x raw domain
  exact selected_last d x hx0 hx raw ref s m read stage history swapSlot hosts z small G S input cut
    (empty_from_cut _ _ _ _ _ cut empty) past pg ps cross odd pm records mode angle flipped
end ECDSAAdd.Entrant.StairPacket.NativePack4207

end

section

namespace ECDSAAdd.Entrant.StairPacket.Ordinary420Terminal
open Arithmetic MappedCompressed NativePack4207 ArchivePortAction ArchiveBoundary4207 ParkEndpoint4207 CodecBitSliceVerify
set_option maxRecDepth 40000
set_option maxHeartbeats 3800000
attribute [local irreducible] run
def newBank := (List.range' 410 10).flatMap (fun r=>[OB5.sig 420 (base r), OB5.sig 420 (base (1028+r))])
def ordinary := (List.finRange 10).map history
def zeros:=(List.range 134).map (Shadow7.scratchX 420)++dst

theorem basis (d:Bool) (raw payload:State) (m n:List Bool)
    (row:Nat)
    (clear:∀q∈zeros,raw.basis (OB5.sig 420 q)=false)
    (frame:Frame codePorts (code d) row (run ((Shadow7.exitLoadP 420) d) n
      (run (program d) m (stash payload (pullState (OB5.sig 420) raw))))) :
    let out:=run ((Shadow7.exitLoadP 420) d) n (run (program d) m (stash payload (pullState (OB5.sig 420) raw)))
    let wide:=run (Rolling1588.encodeAt base d 405) [] raw
    ∀q∉newBank,out.basis q=wide.basis (OB5.sig 420 q) := by
  let inp:=stash payload (pullState (OB5.sig 420) raw)
  let mid:=run (program d) m inp
  let wide:=run (Rolling1588.encodeAt base d 405) [] raw
  let coords:=History5.historyMap base 405
  have geom:∀i:Fin 10,history i∉dst ∧ OB5.sig 420 (history i)=coords i ∧ history i∉rawPortsList := by dsimp only [coords];decide +kernel
  have agree (i:Fin 10):inp.basis (history i)=raw.basis (coords i):=by
    simp only [inp,stash,if_neg (geom i).1,pullState,(geom i).2.1]
  have injected:Function.Injective coords:=by dsimp only [coords];decide +kernel
  have keep (q:Wire) (no:q∉ordinary) : wide.basis (OB5.sig 420 q)=raw.basis (OB5.sig 420 q) := by
    have cover:wires (Rolling1588.encodeAt base d 405) ⊆ ((List.finRange 10).map coords).toFinset:=by dsimp only [coords];cases d <;> decide +kernel
    apply run_preserves_outside
    intro h
    obtain ⟨i,_,e⟩:=List.mem_map.mp (List.mem_toFinset.mp (cover h))
    have e':OB5.sig 420 (history i)=OB5.sig 420 q:=(geom i).2.1.trans e
    have unique:history i=q:=by simpa only [OB5.sig_invol 420 (by decide)] using congrArg (OB5.sig 420) e'
    exact no (List.mem_map.mpr ⟨i,List.mem_finRange i,unique⟩)
  dsimp only
  intro q outside
  by_cases normal:q∈ordinary
  · obtain ⟨i,_,rfl⟩:=List.mem_map.mp normal
    rw [run_preserves_outside ((Shadow7.exitLoadP 420) d) _ _ _ (fun h=>(geom i).2.2 (List.mem_toFinset.mp (load_cover d h))), (geom i).2.1]
    have encoded:=ArchiveOrdinaryFive.stock_relocated d history coords histInj injected inp raw m [] agree i
    rw [←(equals d).1] at encoded
    exact encoded
  rw [keep q normal]
  by_cases touched:q∈rawPortsList
  · have mask:∀q∈rawPortsList,q∈newBank ∨ (q∈zeros ∧ ∃i:Fin 157,16≤ i.val ∧ codePorts i=q) := by decide +kernel
    obtain ⟨blank,i,hi,slot⟩:=(mask q touched).resolve_left outside
    rw [clear q blank,←slot,frame,archive_blank _ _ hi,Nat.zero_testBit]
  · have no:q∉wires ((Shadow7.exitLoadP 420) d):=fun h=>touched (List.mem_toFinset.mp (load_cover d h))
    have mask:∀q∈dst,q∈rawPortsList:=by decide +kernel
    have notDst:q∉dst:=fun h=>touched (mask q h)
    rw [run_preserves_outside _ _ _ _ no]
    exact (NativePack4207.outside d q (fun i e=>normal (List.mem_map.mpr ⟨i,List.mem_finRange i,e.symm⟩)) _ _).trans
      (by simp only [stash,if_neg notDst,pullState])
end ECDSAAdd.Entrant.StairPacket.Ordinary420Terminal

end

section

namespace ECDSAAdd.Entrant.StairPacket.OrdinaryChainG
open Arithmetic IntegerPacket MappedCompressed Secp256k1 WideReference SkywalkRails NativePack4207 Partial ParkEndpoint4207 StockWindowTicket
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
attribute [local irreducible] run

/-- `Ordinary270Native.result` with the exit frame as a hypothesis (dadon took it from `step270`, which needs
`At270.saved225/240`; the generic hand-off `AtJ 13` has no saved keys). Proof otherwise dadon's. -/
theorem resultW420 (d:Bool) (x:Nat) (good:Bounds x p) (raw s:State) (g sg:Bool) (m:List Bool)
    (domain:Domain 420 x p raw) (input:InputAt 420 (signedAt 420 x p g sg) raw)
    (cut:PackedCut Portal420Flag7.loPairs Portal420Flag7.hiPairs 435 1618 1616 1617 (flagNeg 420 x p sg)
      (decide (farAt 39 420 x p)) (decide (farAt 39 420 x p ∧ 2^39≤(unsigned 420 x p).u))
      (pullState (OB5.sig 419) raw) (eraseSites ParkEndpoint4207.src s))
    (last:StockWindowW7.LastAt ArchiveBoundary4207.codePorts ⟨24,by decide⟩ d x p (run (lastWindow d) m s)) :
    ArchiveHistoryCompare.Except Ordinary420Terminal.newBank (run (lastWindow d) m s)
      (pullState (OB5.sig 420) (run (Rolling1588.encodeAt base d 405) [] (run EndTick4207.canonical [] raw))) := by
  obtain ⟨ref,stage,read,hist,spare,spaces,hosts⟩:=WideReference.terminal4207 d x raw domain
  let z:=unsigned 420 x p
  let v:=run EndTick4207.canonical [] raw
  let p1:=m.drop (measurementCount (Shadow7.parkP 420))
  let p2:=p1.drop (measurementCount (Shadow7.portalInvP 420))
  let p3:=p2.drop (measurementCount EndTick4207.physP)
  let p4:=p3.drop (measurementCount (program d))
  have lim:Shadow7.SmallIfFar 39 15 z:=(Shadow7.Envelope.inputs x p 420 (lt_trans good.small good.cap) good.cap (by decide)).1
  have mode:farAt 39 420 x p=(2*2^54≤z.u+z.v):=by
    apply propext;unfold farAt Shadow.far Shadow.high Shadow.limb;exact Nat.le_div_iff_mul_le (by positivity)
  have first:=parked_release z lim raw s m p1 g sg (readInput 420 x p raw g sg input)
    (by simpa only [mode] using cut) (empty_from_cut _ _ _ _ _ cut spaces)
  have tick:=EndTick4207.physical d x good.nonzero good.small raw ref s read stage hist spare p2
  let loaded:=run ((Shadow7.exitLoadP 420) d) p4 (run (program d) p3 (stash s (pullState (OB5.sig 420) v)))
  have actual:run (lastWindow d) m s=loaded := by
    simp only [lastWindow,endSlice,run_append,run_take]
    change run ((Shadow7.exitLoadP 420) d) p4 (run (program d) p3 (run EndTick4207.physP p2 (run (Shadow7.portalInvP 420) p1 (run (Shadow7.parkP 420) m s))))=_
    rw [first.1,tick.1]
  obtain ⟨row,_,_,frame⟩:=last
  rw [actual] at frame
  have zeros (q:Wire) (h:q∈Ordinary420Terminal.zeros) : v.basis (OB5.sig 420 q)=false:=by
    rcases List.mem_append.mp h with carryLane|tag
    · have table:∀q∈(List.range 134).map (Shadow7.scratchX 420),∃k:Fin 134,OB5.sig 420 q=Shadow7.scratchX 420 k.val:=by decide +kernel
      obtain ⟨k,eq⟩:=table _ carryLane
      rw [eq];exact (EndTick4207.after_cells d x good.nonzero good.small raw ref read stage hosts).2 k
    · have coords:∀q∈dst,OB5.sig 420 q=OB5.sig 419 q := by decide +kernel
      have nocell:=EndTick4207.spared q tag
      have cover:=W.compactSkywalkTick_support base 420 (by decide) base_pool_nodup
      have no:OB5.sig 420 q∉wires EndTick4207.canonical:=fun used=>nocell (List.mem_toFinset.mp (cover used))
      exact (run_preserves_outside _ _ _ _ no).trans (by rw [coords q tag];exact spaces q tag)
  rw [actual]
  exact Ordinary420Terminal.basis d v s p3 p4 row zeros frame

end ECDSAAdd.Entrant.StairPacket.OrdinaryChainG

end

-- ==== end window405 Main exit pieces ====

section
namespace ECDSAAdd.Entrant.StairPacket.OrdinaryChainG
open Arithmetic IntegerPacket MappedCompressed Secp256k1 WideReference SkywalkRails Partial StockWindowTicket StockWindowW7
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
attribute [local irreducible] run

/-- The generic hand-off at block 21 is the exit-405 cut (build-chain's (at 375) `exitBridge405`). -/
theorem exitCut420 (d:Bool) (x:Nat) (raw s:State) (g sg pg ps:Bool)
    (pre:AtJ ⟨25,by decide⟩ d x p raw s g sg pg ps) :
    PackedCut Portal420Flag7.loPairs Portal420Flag7.hiPairs 435 1618 1616 1617 (flagNeg 420 x p sg)
      (decide (farAt 39 420 x p)) (decide (farAt 39 420 x p ∧ 2^39≤(unsigned 420 x p).u))
      (pullState (OB5.sig 419) raw) (eraseSites ParkEndpoint4207.src s) := by
  obtain ⟨bl,bu,bg,bn,bf,bu',bp,-,-,-⟩:=StockWindowW7.exitBridge420
  have cut:=pre.cut
  rw [bl,bu,bg,bn,bf,bu',bp] at cut
  have e19:start (⟨25,by decide⟩:Fin 26)=420:=rfl
  have sb:Shadow7.sbP 420=39:=by decide
  have pl:EnterJ7.pull ⟨25,by decide⟩=OB5.sig 419:=rfl
  simp only [e19,sb,pl] at cut
  exact cut

/-- The exit frame at 420 from the generic hand-off (build-chain's (at 375) `exitStep420`, its `LastAt` part). -/
theorem exitLast420 (d:Bool) (x:Nat) (good:Bounds x p) (raw s:State) (g sg pg ps:Bool)
    (pre:AtJ ⟨25,by decide⟩ d x p raw s g sg pg ps) (m:List Bool) :
    LastAt ArchiveBoundary4207.codePorts ⟨24,by decide⟩ d x p (run (NativePack4207.lastWindow d) m s) := by
  have h:=StockWindowW7.exitStep420 d x good s m ⟨⟨25,by decide⟩,rfl,raw,g,sg,pg,ps,pre⟩
  have e420:start (⟨24,by decide⟩:Fin 26)+15=420:=rfl
  rw [e420,(StockWindowW7.exitProg420 d).1] at h
  exact h.2.1

end ECDSAAdd.Entrant.StairPacket.OrdinaryChainG
end

-- ===== Part 6: generic over the window's length (blocks 4..J, exit e = 120+15n) =====
section
namespace ECDSAAdd.Entrant.StairPacket.OrdinaryChainG
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial ArchivePortAction ArchiveStockRows
open StockWindowTicket WindowFold WindowChain Secp256k1 ArchiveHistoryCompare StockWindowW7
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
attribute [local irreducible] run measurementCount Shadow7.body

/-- build-chain's `EndpointSpec` for interior blocks `I..J` (`EndpointSpec = EndpointBetween 4 12`). -/
abbrev EndpointBetween (I J : Nat) : Prop :=
  ∀ (j k : Fin 26), k.val=j.val+1 → I≤j.val → j.val≤J → ∀ (d:Bool) (x p:Nat) (good:Bounds x p) (raw s:State)
    (m n:List Bool) (domain:Domain (start j) x p raw) (G S:Bool)
    (cut:PackedCut (EnterJ7.lowerPairs j) (EnterJ7.upperPairs j) (EnterJ7.gate j) (EnterJ7.flagN j) (EnterJ7.flagF j)
      (EnterJ7.flagU j) (PortalValues.negative S (unsigned (start j) x p).u)
      (decide (Shadow.far (Shadow7.sbP (start j)) 15 (unsigned (start j) x p)))
      (decide (Shadow.far (Shadow7.sbP (start j)) 15 (unsigned (start j) x p) ∧ 2^(Shadow7.sbP (start j))≤(unsigned (start j) x p).u))
      (pullState (EnterJ7.pull j) raw) (eraseSites (EnterJ7.pending j) s))
    (input:SkywalkIntegerInput (EnterJ7.lay j) (encode G S (unsigned (start j) x p).u (unsigned (start j) x p).v).a
      (encode G S (unsigned (start j) x p).u (unsigned (start j) x p).v).b G raw.basis)
    (scratch:ScratchAt j d m s) (pg ps cross:Bool)
    (prior:PastFacts (NativeJ7.prev j) (ArchiveJ7.rawPorts (NativeJ7.prev j)) (Shadow7.sbP (start (NativeJ7.prev j)))
      (unsigned (start (NativeJ7.prev j)) x p) pg ps cross s),
    PackedCut (EnterJ7.lowerPairs k) (EnterJ7.upperPairs k) (EnterJ7.gate k) (EnterJ7.flagN k) (EnterJ7.flagF k)
      (EnterJ7.flagU k)
      (PortalValues.negative (LeaveJ7.Admission.flags (unsigned (start j) x p) G S).2 (unsigned (start k) x p).u)
      (decide (Shadow.far (Shadow7.sbP (start k)) 15 (unsigned (start k) x p)))
      (decide (Shadow.far (Shadow7.sbP (start k)) 15 (unsigned (start k) x p) ∧ 2^(Shadow7.sbP (start k))≤(unsigned (start k) x p).u))
      (pullState (EnterJ7.pull k) (endRaw (start j) raw (run (NativeJ7.nextWindow j d) m s)))
      (eraseSites (EnterJ7.pending k) (run (Shadow7.leaveP j) n (run (NativeJ7.nextWindow j d) m s))) ∧
    PastFacts j (ArchiveJ7.rawPorts j) (Shadow7.sbP (start j)) (unsigned (start j) x p) G S
      (HighBankSum.crossBit (LeaveJ7.TrueMiddle.d j (unsigned (start j) x p)))
      (run (Shadow7.leaveP j) n (run (NativeJ7.nextWindow j d) m s))

/-- dadon's `pinned{s}` for block `k ≤ J`. -/
theorem pinnedG (I J:Nat) (hI2:1≤I) (hJ:J≤24) (L1:EndpointBetween I J) (L2:ScratchSpec) (k k1:Fin 26)
    (hk:k1.val=k.val+1) (hIk:I≤k.val) (hkJ:k.val≤J) (d:Bool) (x:Nat) (good:Bounds x p) (raw s:State) (g sg pg ps:Bool) (m:List Bool)
    (pre:AtJ k d x p raw s g sg pg ps) :
    ∃a b c e,AtJ k1 d x p (endRaw (start k) raw (run (NativeJ7.nextWindow k d) m s))
      (run (Shadow7.leaveP k) (m.drop (measurementCount (NativeJ7.nextWindow k d))) (run (NativeJ7.nextWindow k d) m s)) a b c e := by
  let v:=run (NativeJ7.nextWindow k d) m s
  let n:=m.drop (measurementCount (NativeJ7.nextWindow k d))
  have p1:NativeJ7.prev k1=k:=prev_of k k1 hk
  have s1:start k1=start k+15:=start_succ k k1 hk
  let flags:=LeaveJ7.Admission.flags (unsigned (start k) x p) g sg
  have h2 : 1≤k.val := by omega
  have h19 : k.val≤24 := by omega
  have curr:=readInput (start k) x p raw g sg pre.input
  have scr:=L2 k h2 h19 d x p good raw s g sg pg ps m pre
  have native:=NativeJ7.from_domain_matched k h2 h19 d x p good raw s m pre.domain g sg pre.cut curr scr pg ps _ pre.facts
  obtain ⟨cut,facts⟩:=L1 k k1 hk hIk hkJ d x p good raw s m n pre.domain g sg pre.cut curr scr pg ps _ pre.facts
  have hin:=native.1
  have carried:=stepInput_gen_shadow7 (start k) (Shadow7.sbP (start k)) x p (by simp only [StairPacket.start]; omega)
    (by simp only [StairPacket.start]; omega) good raw v g sg pre.domain pre.input hin.farSmall
  have canon:=unique_input pre.input (fixed_input _ _ _ (by simp only [StairPacket.start]; omega) good raw pre.domain)
  refine ⟨flags.1,flags.2,g,sg,⟨?_,?_,cut,?_,?_⟩⟩
  · rw [s1]; exact carried.1
  · rw [s1]; exact carried.2
  · rw [p1]; exact facts
  · rw [p1]; exact canon

/-- `OB5.sig s` and `OB5.sig (s+14)` move a B-side cell of the block's last ten ticks alike (any block). -/
theorem sigNat_same (s r : Nat) (hs : s≤405) (h1 : s≤r+8) (h2 : r+1≤s) :
    OB5.sigNat (s+14) (1028+r+16)=OB5.sigNat s (1028+r+16) := by
  unfold OB5.sigNat
  by_cases a : 1301≤1028+r+16
  · rw [if_pos (Or.inl ⟨a,by omega⟩),if_pos (Or.inl ⟨a,by omega⟩)]
  · rw [if_neg (by rintro (⟨x,_⟩|⟨x,_⟩) <;> omega),if_neg (by rintro (⟨x,_⟩|⟨x,_⟩) <;> omega)]

theorem hole_sig (k : Fin 26) (h18 : k.val≤24) (r : Nat) (h1 : start k≤r+8) (h2 : r+1≤start k) :
    OB5.sig (start k+14) (base (1028+r))=OB5.sig (start k) (base (1028+r)) := by
  have s0 : start k≤405 := by simp only [StairPacket.start]; omega
  exact sigNat_same (start k) r s0 h1 h2

theorem hole_four (k : Fin 26) (h1 : 1≤k.val) (h18 : k.val≤24) (r : Nat)
    (hr : r=start k-8 ∨ r=start k-6 ∨ r=start k-3 ∨ r=start k-1) :
    OB5.sig (start k) (base (1028+r))∈NativeJ7.fourHoles k := by
  rw [NativeJ7.fourHoles_eq k h1]
  have s0 : 45 ≤ start k := by simp only [StairPacket.start]; omega
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases hr with rfl|rfl|rfl|rfl
  · left; congr 1; simp only [base,Wire]; omega
  · right; left; congr 1; simp only [base,Wire]; omega
  · right; right; left; congr 1; simp only [base,Wire]; omega
  · right; right; right; congr 1; simp only [base,Wire]; omega

/-- dadon's `ordinary{s}` for block `k ≤ 19`. -/
theorem ordinaryG (f:Fin 26) (hfb:start f=firstBlock) (k:Fin 26) (hfk:f.val<k.val) (h18:k.val≤24) (d:Bool) (x:Nat) (good:Bounds x p) (raw s:State)
    (g sg pg ps:Bool) (m:List Bool) (pre:AtJ k d x p raw s g sg pg ps) :
    Except (OrdinaryJ.newBank k) (endRaw (start k) raw (run (NativeJ7.nextWindow k d) m s))
      (run (Rolling1588.encodeAt base d (start k-15)) [] (run (span (start k) 15) [] raw)) := by
  let z:=unsigned (start k) x p
  let T:=Shadow.reduced (Shadow7.sbP (start k)) 15 z
  have nums:=LeaveJ7.Admission.actualNumbers k (by omega) (by omega) x p good
  have hist:=pulled_history k rfl pre.domain
  have inp:=readInput (start k) x p raw g sg pre.input
  have ready:=EnterJ7.ready_pending_at k raw s z g sg m nums.farSmall pre.cut inp hist
  have odd:T.v%2=1:=shadow_odd_shadow7 (Shadow7.sbP (start k)) z nums.farSmall nums.odd
  have parity:((encode g sg T.u T.v).a+(encode g sg T.u T.v).b)%2=1:=encode_odd_sum g sg _ _ (by omega)
  have hne:=not_firstF f k hfb hfk
  have h:=OrdinaryJ.native k (by omega) (by omega) ⟨oldStart_interior hne,oldCount_interior hne⟩ d x p good raw s
    pre.domain m (m.drop (measurementCount (Shadow7.enterP k))) _ _ _ pre.cut _ parity ready.2.1
  simpa only [NativeJ7.nextWindow,NativeJ7.window,run_append,run_take] using h

/-- dadon's `holes{s}` for block `k ≤ 19` (the sig-moved holes of blocks ≥ 270 included). -/
theorem holesG (f:Fin 26) (hfb:start f=firstBlock) (L2:ScratchSpec) (k:Fin 26) (hfk:f.val<k.val) (h2:1≤k.val) (h18:k.val≤24) (d:Bool) (x:Nat) (good:Bounds x p)
    (raw s:State) (g sg pg ps:Bool) (m:List Bool) (pre:AtJ k d x p raw s g sg pg ps) (r:Nat)
    (hr : r=start k-8 ∨ r=start k-6 ∨ r=start k-3 ∨ r=start k-1) :
    (endRaw (start k) raw (run (NativeJ7.nextWindow k d) m s)).basis (base (1028+r))=false := by
  let z:=unsigned (start k) x p
  have nums:=LeaveJ7.Admission.actualNumbers k (by omega) (by omega) x p good
  have old:=LeaveJ7.Admission.actualNumbers (NativeJ7.prev k) (by simp only [NativeJ7.prev]; omega)
    (by simp only [NativeJ7.prev]; omega) x p good
  have hist:=pulled_history k rfl pre.domain
  have inp:=readInput (start k) x p raw g sg pre.input
  have scr:=L2 k (by omega) (by omega) d x p good raw s g sg pg ps m pre
  have clear:=NativeJ7.cleared_holes k (by omega) (by omega) d raw s m z g sg nums.odd nums.farSmall pre.cut inp hist scr
    _ pg ps _ old.odd old.farSmall pre.facts
  have hne:=not_firstF f k hfb hfk
  have s0 : 60 ≤ start k ∧ start k≤405 := by simp only [StairPacket.start]; omega
  have bound:start k+14≤511:=by omega
  have r0 : start k-8≤r ∧ r≤start k-1 := by rcases hr with rfl|rfl|rfl|rfl <;> omega
  have mem:base (1028+r)∈oldSites (start k):=by
    simp only [oldSites,oldStart_interior hne,oldCount_interior hne,List.mem_flatMap,List.mem_range'_1,
      List.mem_cons,List.not_mem_nil,or_false]
    exact ⟨r,⟨by omega,by omega⟩,Or.inr rfl⟩
  rw [endRaw_inside_gen _ bound _ _ _ mem,hole_sig k h18 r (by omega) (by omega)]
  exact clear _ (hole_four k (by omega) h18 r hr)

/-- dadon's `next240/next255` for any interior block `k` (`I ≤ k ≤ J`) of the window from block `f`. -/
theorem nextG (f:Fin 26) (hfb:start f=firstBlock) (I J:Nat) (hI2:1≤I) (hIf:f.val+1≤I) (hJ:J≤24)
    (L1:EndpointBetween I J) (L2:ScratchSpec) (d:Bool) (x:Nat) (good:Bounds x p)
    (initial s:State) (k k1:Fin 26) (hk:k1.val=k.val+1) (hIk:I≤k.val) (hkJ:k.val≤J) (m:List Bool)
    (h:RefW f k d x initial s) :
    RefW f k1 d x initial (run (NativeJ7.nextWindow k d++CRTBarrel.leave k) m s) := by
  obtain ⟨raw,g,sg,pg,ps,pre,old,zeros⟩:=h
  rw [run_append,run_take,sameAt L2 k (by omega) (by omega) d x p good raw s g sg pg ps m pre]
  obtain ⟨a,b,c,e,pre'⟩:=pinnedG I J hI2 hJ L1 L2 k k1 hk hIk hkJ d x good raw s g sg pg ps m pre
  have hfk:f.val<k.val:=by omega
  have hne:=not_firstF f k hfb hfk
  have sf : 45≤start f ∧ start f+15≤start k := by simp only [StairPacket.start]; omega
  have s0 : start k≤405 := by simp only [StairPacket.start]; omega
  have sk:start k=start f+15*(k.val-f.val):=by simp only [StairPacket.start]; omega
  refine ⟨_,a,b,c,e,pre',?_,?_⟩
  · have step:=ordinaryG f hfb k hfk (by omega) d x good raw s g sg pg ps m pre
    have step':Except (OrdinaryChainW.newBank (start f) (start f+15*(k.val-f.val)))
        (endRaw (start k) raw (run (NativeJ7.nextWindow k d) m s))
        (run (Rolling1588.encodeAt base d (OrdinaryChainW.group (start f) (k.val-f.val))) []
          (run (span (start f+15*(k.val-f.val)) 15) [] raw)):=by
      rw [←sk,OrdinaryChainW.newBank,if_neg (by omega),OrdinaryChainW.group,if_neg (by omega),
        show start f+15*(k.val-f.val)-15=start k-15 by omega]
      exact step
    have e1:k1.val-f.val=(k.val-f.val)+1:=by omega
    rw [e1]
    exact OrdinaryChainW.add (start f) (by omega) (k.val-f.val) (by omega) (by omega) d raw initial _ old step'
  · have e1:k1.val-f.val-1=(k.val-f.val-1)+1:=by omega
    rw [e1,holes_succ]
    intro q hq
    rcases List.mem_append.mp hq with h|h
    · apply OrdinaryChainW.carry (start k) (by omega) (StockWindowGeo.holes (start f) (k.val-f.val-1)) ?_ ?_ raw _ zeros q h
      · intro w hw hit
        obtain ⟨r,r1,r2,rfl⟩:=hole_cell (start f) (k.val-f.val-1) (by omega) w hw
        obtain ⟨r',a1,a2,e'⟩:=old_cell hit
        rw [oldStart_interior hne] at a1 a2
        rw [oldCount_interior hne] at a2
        rcases e' with e'|e' <;> simp only [base,Wire] at e' <;> omega
      · intro w hw
        obtain ⟨r,r1,r2,rfl⟩:=hole_cell (start f) (k.val-f.val-1) (by omega) w hw
        right; simp only [base,Wire]; omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      have g0:∀i,StockWindowGeo.gstart (start f) i=start f-5+5*i:=fun i=>by simp only [StockWindowGeo.gstart]
      rcases h with rfl|rfl|rfl|rfl
      · have := holesG f hfb L2 k hfk (by omega) (by omega) d x good raw s g sg pg ps m pre (start k-8) (Or.inl rfl)
        rw [show 1028+StockWindowGeo.gstart (start f) (2+3*(k.val-f.val-1))+2=1028+(start k-8) by rw [g0]; omega]; exact this
      · have := holesG f hfb L2 k hfk (by omega) (by omega) d x good raw s g sg pg ps m pre (start k-6) (Or.inr (Or.inl rfl))
        rw [show 1028+StockWindowGeo.gstart (start f) (2+3*(k.val-f.val-1))+4=1028+(start k-6) by rw [g0]; omega]; exact this
      · have := holesG f hfb L2 k hfk (by omega) (by omega) d x good raw s g sg pg ps m pre (start k-3) (Or.inr (Or.inr (Or.inl rfl)))
        rw [show 1028+StockWindowGeo.gstart (start f) (3+3*(k.val-f.val-1))+2=1028+(start k-3) by rw [g0]; omega]; exact this
      · have := holesG f hfb L2 k hfk (by omega) (by omega) d x good raw s g sg pg ps m pre (start k-1) (Or.inr (Or.inr (Or.inr rfl)))
        rw [show 1028+StockWindowGeo.gstart (start f) (3+3*(k.val-f.val-1))+4=1028+(start k-1) by rw [g0]; omega]; exact this

/-- The interior fold over blocks `I..J` of the window from block `f`. -/
theorem chainG (f:Fin 26) (hfb:start f=firstBlock) (I J:Nat) (hI2:1≤I) (hIf:f.val+1≤I) (hJ:J≤24)
    (L1:EndpointBetween I J) (L2:ScratchSpec) (d:Bool) (x:Nat) (good:Bounds x p) (initial:State) :
    ∀(i:Fin 26) (js:List (Fin 26)),Consec i js → (∀k∈js,I≤k.val ∧ k.val≤J) →
    ∀(j j':Fin 26),j.val=i.val+1 → j'.val=(lastBlock i js).val+1 → ∀s m,RefW f j d x initial s →
      RefW f j' d x initial (run (chainF CRTBarrel.params d i js).flatten m s)
  | i,[],_,_,j,j',hj,hj',s,m,h=>by
    have e:j'=j:=Fin.ext (by simp only [lastBlock] at hj'; omega)
    subst e
    rw [chainF,List.flatten_nil,run_nil_eq]
    exact h
  | i,k::js,⟨hk,rest⟩,hb,j,j',hj,hj',s,m,h=>by
    have e:j=k:=Fin.ext (by omega)
    subst e
    have bk:=hb j List.mem_cons_self
    rw [chainF,List.flatten_append,run_append,next_eq d i j hk]
    exact chainG f hfb I J hI2 hIf hJ L1 L2 d x good initial j js rest (fun k hk=>hb k (List.mem_cons_of_mem _ hk))
      ⟨j.val+1,by omega⟩ j' rfl (by simpa only [lastBlock] using hj') _ _
      (nextG f hfb I J hI2 hIf hJ L1 L2 d x good initial s j ⟨j.val+1,by omega⟩ rfl bk.1 bk.2 _ h)

/-- The exit's stock-frame bank: the cells of its last ten ticks in the exit frame. -/
def newBankE (e:Nat) : List Wire := (OrdinaryChainW.cells10 (e-10)).map (OB5.sig e)

/-- The window's exit at `e` (hand-off block `jx`): the exit pieces agree with the stock exit tick off the last
bank, and the last bank's four holes are zero (the exit archive's blank code slots). Ship: `exitShip`. -/
abbrev ExitSpec (e:Nat) (jx:Fin 26) : Prop :=
  ∀ (d:Bool) (x:Nat) (good:Bounds x p) (raw s:State) (g sg pg ps:Bool) (m:List Bool),
    AtJ jx d x p raw s g sg pg ps →
    Except (newBankE e) (run (exitF CRTBarrel.params d e).flatten m s)
      (pullState (OB5.sig e) (run (Rolling1588.encodeAt base d (e-15)) [] (run (span e 1) [] raw))) ∧
    ∀ r, (r=e-8 ∨ r=e-6 ∨ r=e-3 ∨ r=e-1) →
      (run (exitF CRTBarrel.params d e).flatten m s).basis (OB5.sig e (base (1028+r)))=false

theorem projectG (e:Nat) (he:e≤511) (raw out W:State) (direct:Except (newBankE e) out (pullState (OB5.sig e) W)) :
    Except (OrdinaryChainW.cells10 (e-10)) (pullState (OB5.sig e) out) W := by
  intro q absent
  have free:OB5.sig e q∉newBankE e:=by
    intro hit
    obtain ⟨w,hw,ew⟩:=List.mem_map.mp hit
    have := OB5.sig_injective e he ew
    exact absent (this ▸ hw)
  have := direct _ free
  simpa only [pullState,OB5.sig_invol e he] using this

theorem old_hole_G (e:Nat) (he:e+1≤512) (d:Bool) (raw out:State) (r:Nat) (r2:r+16≤e)
    (direct:Except (newBankE e) out
      (pullState (OB5.sig e) (run (Rolling1588.encodeAt base d (e-15)) [] (run (span e 1) [] raw))))
    (clear:raw.basis (base (1028+r))=false) :
    out.basis (OB5.sig e (base (1028+r)))=false := by
  have notNew:OB5.sig e (base (1028+r))∉newBankE e:=by
    intro hit
    obtain ⟨w,hw,ew⟩:=List.mem_map.mp hit
    have ew' := OB5.sig_injective e (by omega) ew
    subst ew'
    simp only [OrdinaryChainW.cells10,List.mem_flatMap,List.mem_range'_1,List.mem_cons,List.not_mem_nil,
      or_false] at hw
    obtain ⟨r',⟨a,b⟩,e1|e1⟩:=hw <;> simp only [base,Wire] at e1 <;> omega
  have eq:=direct _ notNew
  change out.basis _=(run (Rolling1588.encodeAt base d (e-15)) [] (run (span e 1) [] raw)).basis
    (OB5.sig e (OB5.sig e (base (1028+r)))) at eq
  rw [OB5.sig_invol e (by omega)] at eq
  have enc:base (1028+r)∉wires (Rolling1588.encodeAt base d (e-15)):=by
    intro used
    obtain ⟨r',a,b,e'|e'⟩:=OrdinaryChainW.encode_cells d (e-15) _ used <;> simp only [base,Wire] at e' <;> omega
  have tick:base (1028+r)∉wires (span e 1):=pastOffSpan e 1 _ he ⟨r,by omega,Or.inr rfl⟩
  rw [eq,run_preserves_outside _ _ _ _ enc,run_preserves_outside _ _ _ _ tick]
  exact clear

/-- dadon's `last270`/`terminal`, generic: window from block `f`, `n` banks, exit `start f+15n` (hand-off `jx`). -/
theorem lastG (f:Fin 26) (n:Nat) (hn:1≤n) (he:start f+15*n+1≤512) (jx:Fin 26) (hjx:jx.val=n+f.val)
    (X:ExitSpec (start f+15*n) jx)
    (d:Bool) (x:Nat) (good:Bounds x p) (initial s:State) (m:List Bool) (h:RefW f jx d x initial s) :
    ∀q∉StockWindowGeo.archives (start f) n,(run (exitF CRTBarrel.params d (start f+15*n)).flatten m s).basis q=
      (StockArchiveReferenceW.common (start f) n d initial).basis q := by
  obtain ⟨raw,g,sg,pg,ps,pre,old,zeros⟩:=h
  obtain ⟨direct,lastHoles⟩:=X d x good raw s g sg pg ps m pre
  have sf : 45≤start f := by simp only [StairPacket.start]; omega
  have e3:jx.val-f.val=n:=by omega
  have e4:jx.val-f.val-1=n-1:=by omega
  rw [e3] at old
  rw [e4] at zeros
  have all:=OrdinaryChainW.add_last (start f) (by omega) n hn he d raw initial _ old
    (projectG (start f+15*n) (by omega) raw _ _ direct)
  apply finishW (start f) n (by omega) hn (by omega) d _ initial all
  obtain ⟨n',rfl⟩:∃n',n=n'+1:=⟨n-1,by omega⟩
  intro w hw
  rw [holes_succ] at hw
  rcases List.mem_append.mp hw with h|h
  · obtain ⟨r,r1,r2,rfl⟩:=hole_cell (start f) n' (by omega) w h
    exact old_hole_G (start f+15*(n'+1)) he d raw _ r (by omega) direct
      (zeros _ (by simpa only [show n'+1-1=n' by omega] using h))
  · have g0:∀i,StockWindowGeo.gstart (start f) i=start f-5+5*i:=fun i=>by simp only [StockWindowGeo.gstart]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl
    · rw [show 1028+StockWindowGeo.gstart (start f) (2+3*n')+2=1028+(start f+15*(n'+1)-8) by rw [g0]; omega]
      exact lastHoles _ (Or.inl rfl)
    · rw [show 1028+StockWindowGeo.gstart (start f) (2+3*n')+4=1028+(start f+15*(n'+1)-6) by rw [g0]; omega]
      exact lastHoles _ (Or.inr (Or.inl rfl))
    · rw [show 1028+StockWindowGeo.gstart (start f) (3+3*n')+2=1028+(start f+15*(n'+1)-3) by rw [g0]; omega]
      exact lastHoles _ (Or.inr (Or.inr (Or.inl rfl)))
    · rw [show 1028+StockWindowGeo.gstart (start f) (3+3*n')+4=1028+(start f+15*(n'+1)-1) by rw [g0]; omega]
      exact lastHoles _ (Or.inr (Or.inr (Or.inr rfl)))

/-- dadon's `begin225` at the first block `f` (next block `k1`), from the first-form leaves only. -/
theorem beginG (f k1:Fin 26) (hf1:0≤f.val) (hf20:f.val≤24) (hk1:k1.val=f.val+1) (F:FirstSpecF f k1) (FO:FirstOrdinarySpecF f)
    (d:Bool) (x:Nat) (good:Bounds x p) (raw:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p (start f) raw.basis) :
    RefW f k1 d x raw (run ((Shadow7.portalP (start f)++NativeFirstJ7.enteredWindow f d)++
      CRTBarrel.leave f) m (pullState (OB5.sig (start f-1)) raw)) := by
  rw [run_append,run_take,firstSameF f k1 (by omega) hf20 hk1 F d x p good raw m _ stage]
  have sf : 45≤start f ∧ start f≤405 := by simp only [StairPacket.start]; omega
  let v:=run (Shadow7.portalP (start f)++NativeFirstJ7.enteredWindow f d) m (pullState (OB5.sig (start f-1)) raw)
  let n:=m.drop (measurementCount (Shadow7.portalP (start f)++NativeFirstJ7.enteredWindow f d))
  obtain ⟨g,sg,input,hin,cut,facts⟩:=F d x p good raw m n stage
  let flags:=LeaveJ7.Admission.flags (unsigned (start f) x p) g sg
  have dom:=initial (start f) x p (by omega) d raw stage
  have carried:=stepInput_gen_shadow7 (start f) (Shadow7.sbP (start f)) x p (by omega) (by omega) good raw v g sg dom input hin.farSmall
  have s1:start k1=start f+15:=by simp only [StairPacket.start]; omega
  have p1:NativeJ7.prev k1=f:=Fin.ext (by simp only [NativeJ7.prev]; omega)
  refine ⟨endRaw (start f) raw v,flags.1,flags.2,g,sg,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [s1]; exact carried.1
  · rw [s1]; exact carried.2
  · rw [s1]; exact cut
  · rw [p1]; exact facts
  · rw [p1]; exact unique_input input (fixed_input (start f) x p (by omega) good raw dom)
  · rw [show k1.val-f.val=1 by omega]
    have fo:=FO d x p good raw m stage
    simp only [OrdinaryChainW.mask,OrdinaryChainW.progW,OrdinaryChainW.newBank,OrdinaryChainW.group,
      Nat.mul_zero,Nat.add_zero,if_true,List.nil_append,Nat.mul_one]
    exact fo
  · rw [show k1.val-f.val-1=0 by omega]
    intro q hq
    simp [StockWindowGeo.holes,StockWindowGeo.packed] at hq

/-- `OrdinaryChain.wires` for any window over the fold: first block `f` (tick `start f`), interior blocks `I..J`,
`n` banks, exit `start f+15n`. Ship: f = 3, n = 10; 345: f = 3, n = 16; 90..345: f = 1, n = 18; 90..360: f = 1, n = 19. -/
theorem wiresFold (f k1:Fin 26) (hk1:k1.val=f.val+1) (hfb:start f=firstBlock)
    (I J:Nat) (hI2:1≤I) (hIf:f.val+1≤I) (hJ:J≤24)
    (L1:EndpointBetween I J) (L2:ScratchSpec) (F:FirstSpecF f k1) (FO:FirstOrdinarySpecF f)
    (js:List (Fin 26)) (consec:Consec f js) (hb:∀k∈js,I≤k.val ∧ k.val≤J)
    (n:Nat) (hn:1≤n) (he:start f+15*n+1≤512) (hl:(lastBlock f js).val+1=n+f.val)
    (jx:Fin 26) (hjx:jx.val=n+f.val) (X:ExitSpec (start f+15*n) jx)
    (d:Bool) (x:Nat) (good:Bounds x p) (raw:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p (start f) raw.basis) :
    ∀q∉StockWindowGeo.archives (start f) n,
      (run (forwardW CRTBarrel.params d f js) m (pullState (OB5.sig (start f-1)) raw)).basis q=
      (StockArchiveReferenceW.common (start f) n d raw).basis q := by
  have et:exitTick f js=start f+15*n:=by
    simp only [exitTick,lastStart_eq,StairPacket.start]; omega
  have sp:forwardW CRTBarrel.params d f js=
      (((CRTBarrel.params.portal (start f) :: firstF CRTBarrel.params d f).flatten++
        (chainF CRTBarrel.params d f js).flatten)++
        (exitF CRTBarrel.params d (start f+15*n)).flatten):=by
    rw [forwardW,forwardL,et]
    simp only [List.flatten_cons,List.flatten_append,List.append_assoc]
  have beg:∀k,RefW f k1 d x raw (run ((CRTBarrel.params.portal (start f) ::
      firstF CRTBarrel.params d f).flatten) k (pullState (OB5.sig (start f-1)) raw)):=by
    intro k
    rw [first_eqF d f]
    have first_index : f.val = 0 := by
      have e : 45 + 15*f.val = 45 + 15*WindowParams.first.val := hfb
      have first_val : WindowParams.first.val=0:=rfl
      omega
    exact beginG f k1 (by omega) (by omega) hk1 F FO d x good raw k stage
  rw [sp,run_append,run_append]
  exact lastG f n hn he jx hjx X d x good raw _ _
    (chainG f hfb I J hI2 hIf hJ L1 L2 d x good raw f js consec hb k1 jx hk1 (by omega) _ _ (beg _))

/-- Blocks of the 90..390 window (`WindowParams.rest = 2..21`, SA's `WindowCovered.rest_eq`). -/
theorem mem_rest21 {k : Fin 26} (h : k ∈ WindowParams.rest) : 2 ≤ k.val ∧ k.val ≤ 24 := by
  simp only [WindowParams.rest,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at h
  omega

/-- window390 (from build-chain's (at 360) main360): the exit at 405 (`resultW420` + the exit's blank holes), as `exitShip` at 270. -/
theorem exit420 : ExitSpec 420 ⟨25,by decide⟩ := by
  intro d x good raw s g sg pg ps m pre
  rw [(StockWindowW7.exitProg420 d).1]
  have lastF:=exitLast420 d x good raw s g sg pg ps pre m
  have direct:=resultW420 d x good raw s g sg m pre.domain pre.input (exitCut420 d x raw s g sg pg ps pre) lastF
  have nb:Ordinary420Terminal.newBank=newBankE 420:=by decide
  have one:span 420 1=EndTick4207.canonical:=by simp [span,EndTick4207.canonical]
  refine ⟨?_,?_⟩
  · rw [←nb,one,show 420-15=405 from rfl]; exact direct
  · obtain ⟨row,_,_,frame⟩:=lastF
    have cleared:=NativePack4207.cleared_holes d row _ frame
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl <;> exact cleared _ (by decide)
theorem wires405 (d:Bool) (x:Nat) (good:Bounds x p) (raw:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 45 raw.basis) :
    ∀q∉StockWindowGeo.archives 45 25,(run (CRTWindow.forwardCut d) m (pullState (OB5.sig 44) raw)).basis q=
      (StockArchiveReferenceW.common 45 25 d raw).basis q := by
  have h := wiresFold WindowParams.first ⟨1,by decide⟩ rfl rfl 1 24 (by decide) (by decide) (by decide) leaves22.endpoint
    leaves22.scratch (first_ship leaves22.first) (firstOrdinary_ship firstOrdinary)
    WindowParams7.rest7 WindowParams7.consec7 (fun k hk=>WindowParams7.mem_rest22 hk) 25 (by decide) (by decide)
    (by rw [WindowParams7.lastBlock_405]; rfl) ⟨25,by decide⟩ rfl exit420 d x good raw m stage
  -- restate the conclusion in the statement's syntax, so the kernel never unifies through the window program
  have e1 : start WindowParams.first = 45 := rfl
  have e2 : (45:Nat) - 1 = 44 := rfl
  rw [e1, e2, ← CRTWindow.run_cut] at h
  exact h

end ECDSAAdd.Entrant.StairPacket.OrdinaryChainG
end

section
namespace ECDSAAdd.Entrant.StairPacket.OrdinaryChainG
open Arithmetic MappedCompressed WideReference Secp256k1 StockWindowW7

/-- `OrdinaryChain.wires` of the ship (window 120..255, exit 270). -/
theorem wiresShip (d:Bool) (x:Nat) (good:Bounds x p) (raw:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 45 raw.basis) :
    ∀q∉StockWindowGeo.archives 45 25,(run (CRTWindow.forwardCut d) m (pullState (OB5.sig 44) raw)).basis q=
      (StockArchiveReferenceW.common 45 25 d raw).basis q :=
  wires405 d x good raw m stage

end ECDSAAdd.Entrant.StairPacket.OrdinaryChainG
end

-- ==== end build-main2 OrdW ====

-- ==== build-main2: the ship's stock comparison API (window 90..390, exit 405, 21 banks) ====
-- dadon's 3-bank names (StockArchiveReference.common, StockStrongChain.result, StockArchiveBanks.*,
-- StockRowVector.rows/binding, StockBaseline.comparison) re-opened as instances of the generic W sections.
section
namespace ECDSAAdd.Entrant.StairPacket.StockWindowChainP
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial ArchivePortAction ArchiveStockRows
open StockWindowTicket WindowFold WindowChain Secp256k1 StockCanonicalRow StockWindowW7 StockStrongChain
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
attribute [local irreducible] run measurementCount key select WideReference.canonical
/-- window390: the exit archive's code ports at 405 (first 16 = `cellsRestoreP 405`). -/
def ExitPorts420 : Ports := ArchiveBoundary4207.codePorts
/-- window390: the exit at 420 (its step to the last frame and the keys it keeps). -/
theorem exitLeaves420 : ExitLeaves ⟨24,by decide⟩ ExitPorts420 := StockWindowW7.exitLeaves420
/-- window390 (from build-chain's (at 360) main360): dadon's `finalBank` at 420 (the exit archive keeps block 21's key; `finalS` at 270). -/
theorem finalKey420 : ∀ (d:Bool) (x:Nat) (good:Bounds x p) (s:State) (m:List Bool), ReadyW d x p 420 s →
    SavedKey (value x p 405 (Shadow7.sbP 405) (StockRowVectorW.crossW ⟨24,by decide⟩)) ExitPorts420 d
      (run (exitF CRTBarrel.params d 420).flatten m s) := by
  intro d x good s m h
  obtain ⟨k,ek,raw,g,sg,pg,ps,pre⟩:=h
  have k19:k=⟨25,by decide⟩:=Fin.ext (by have := ek; simp only [StairPacket.start] at this; show k.val=25; omega)
  subst k19
  rw [(StockWindowW7.exitProg420 d).1]
  have cut:=OrdinaryChainG.exitCut420 d x raw s g sg pg ps pre
  obtain ⟨-,-,-,-,-,-,-,r20,r21,r22⟩:=StockWindowW7.exitBridge420
  let z:=unsigned 420 x p
  have short:Shadow7.SmallIfFar 39 15 z:=(Shadow7.Envelope.inputs x p 420 (lt_trans good.small good.cap) good.cap (by decide)).1
  have old:=LeaveJ7.Admission.actualNumbers ⟨24,by decide⟩ (by decide) (by decide) x p good
  have eq:farAt 39 420 x p=(2*2^54≤z.u+z.v):=by
    apply propext;unfold farAt Shadow.far Shadow.high Shadow.limb;exact Nat.le_div_iff_mul_le (by positivity)
  have facts:=pre.facts
  have mode:s.basis 1619=decide (Shadow.far 46 15 (unsigned 405 x p)):=by rw [←r20]; exact facts.far
  have side:s.basis 1620=(decide (Shadow.far 46 15 (unsigned 405 x p)) &&
      StairArchiveTrace.afterFlags (decide ((unsigned 405 x p).v<(unsigned 405 x p).u))
        ((Shadow7.physicalCells ArchiveBoundary4207.sourceIdx s).take 5)):=by rw [←r21]; simpa only [Shadow7.physicalCells_eq] using facts.suffix
  have cross:s.basis 1621=(decide (Shadow.far 46 15 (unsigned 405 x p)) &&
      HighBankSum.crossBit (LeaveJ7.TrueMiddle.d ⟨24,by decide⟩ (unsigned 405 x p))):=by rw [←r22]; exact facts.crossed
  have last:=NativePack4207.selected_from_domain d x good.nonzero good.small raw s m pre.domain z short g sg
    (readInput 420 x p raw g sg pre.input) (by simpa only [eq] using cut) (unsigned 405 x p) pg ps _
    old.odd old.farSmall (by simpa only [Shadow7.physicalCells_eq] using facts.records) mode side cross
  have canon:signedAt 405 x p pg ps=WideReference.canonical 405 x p:=pre.pastCanonical
  unfold signedAt at canon
  have cert:=last.2.1
  dsimp only at cert
  rw [canon] at cert
  have sbq:Shadow7.sbP 405=46:=by decide
  rw [sbq]
  exact ⟨cert.1,cert.2.1,kept_frame _ _ _ _ cert.2.2⟩

theorem mem21 {k : Fin 26} (h : k ∈ WindowParams.rest) : 2 ≤ k.val ∧ k.val ≤ (⟨21,by decide⟩:Fin 26).val := by
  simp only [WindowParams.rest,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at h
  show 2 ≤ k.val ∧ k.val ≤ 21
  omega
theorem exitT420 : exitTick WindowParams.first WindowParams7.rest7=start ⟨24,by decide⟩+15 := by
  rw [WindowParams7.rest7_eq]; rfl

/-- `StockWindowChain.result` of the 90..390 window (Final = FinalW 1 21 at 405), from build-chain's `checkedG`. -/
theorem result (d:Bool) (x:Nat) (good:Bounds x p) (raw:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 45 raw.basis) :
    let start:=pullState (OB5.sig 44) raw
    let out:=run (CRTWindow.forwardCut d) m start
    out.phase=raw.phase ∧ FinalW ⟨0,by decide⟩ ⟨24,by decide⟩ ExitPorts420 d x p out ∧
      ∀n,run (CRTWindow.reverseCut d) n out=start := by
  have law:=checkedG ⟨24,by decide⟩ (by decide) (by decide) ExitPorts420 WindowParams7.rest7 WindowParams7.consec7
    (fun k hk=>WindowParams7.mem_rest22 hk) exitT420 leaves22 exitLeaves420 d x good
  have law := law (pullState (OB5.sig 44) raw) m ⟨raw,stage,rfl⟩
  rw [←CRTWindow.run_cut,←CRTWindow.run_cut_rev] at law
  exact law

/-- Block `i`'s saved key (dadon's `SavedKey (value x p s b cross{s}) codePorts{s+15}`), for every block. -/
def KeyS (d:Bool) (x p:Nat) (i:Fin 26) (s:State) : Prop :=
  SavedKey (value x p (start i) (Shadow7.sbP (start i)) (StockRowVectorW.crossW i)) (ArchiveJ7.codePorts i) d s
def KeyLast (d:Bool) (x p:Nat) (s:State) : Prop :=
  SavedKey (value x p 405 (Shadow7.sbP 405) (StockRowVectorW.crossW ⟨24,by decide⟩)) ExitPorts420 d s
def LastS (d:Bool) (x p:Nat) (s:State) : Prop := LastAt ExitPorts420 ⟨24,by decide⟩ d x p s ∧ KeyLast d x p s

/-- dadon's `selected{s}` receipt for any interior block `k ≤ 22` (saves block `i = k-1`'s key). -/
theorem receiptS (d:Bool) (x p:Nat) (good:Bounds x p) (i k:Fin 26) (hk:k.val=i.val+1)
    (h2:1≤k.val) (h18:k.val≤24) :
    ∀ s m, ReadyW d x p (start k) s → KeyS d x p i (run (nextF CRTBarrel.params d i k).flatten m s) := by
  intro s m h
  obtain ⟨k1',e0,raw,g,sg,pg,ps,pre⟩:=h
  have same0:k1'=k:=Fin.ext (by have := e0; simp only [StairPacket.start] at this; omega)
  rw [same0] at pre
  have pk:=prev_of i k hk
  rw [next_eq d i k hk,←pk]
  simp only [run_append,run_take]
  have nums:=LeaveJ7.Admission.actualNumbers k (by omega) (by omega) x p good
  have old:=LeaveJ7.Admission.actualNumbers (NativeJ7.prev k) (by simp only [NativeJ7.prev]; omega)
    (by simp only [NativeJ7.prev]; omega) x p good
  have hist:=pulled_history k rfl pre.domain
  have curr:=readInput (start k) x p raw g sg pre.input
  have scr:=leaves22.scratch k (by omega) (by omega) d x p good raw s g sg pg ps m pre
  have cert:=NativeJ7.selected_receipt k (by omega) (by omega) d raw s m (unsigned (start k) x p) g sg nums.odd nums.farSmall
    pre.cut curr hist scr (unsigned (start (NativeJ7.prev k)) x p) pg ps _ old.odd old.farSmall pre.facts
  have canon:=pre.pastCanonical
  unfold signedAt at canon
  dsimp only at cert
  rw [canon] at cert
  exact ⟨cert.1,cert.2.1,ArchiveWindowPreserve.keep cert.2.2 (fun q hq=>leaves22.keepLeave k (by omega) h18 q hq _ _)⟩

theorem keyS_eq (x p b:Nat) (hb:0+b<26) :
    StockRowVectorW.keys ⟨0,by decide⟩ x p b=value x p (start ⟨0+b,hb⟩) (Shadow7.sbP (start ⟨0+b,hb⟩))
      (StockRowVectorW.crossW ⟨0+b,hb⟩) := by
  have e:start (⟨0,by decide⟩:Fin 26)+15*b=start ⟨0+b,hb⟩:=by simp only [StairPacket.start]; omega
  simp only [StockRowVectorW.keys,dif_pos hb]
  rw [e]

/-- The window's strong chain with the 22 saved keys (window_strong instance; dadon's `StockStrongChain.result`). -/
theorem strong (d:Bool) (x:Nat) (good:Bounds x p) (raw:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 45 raw.basis) :
    let start0:=pullState (OB5.sig 44) raw
    let out:=run (CRTWindow.forwardCut d) m start0
    out.phase=raw.phase ∧ StockRowVectorW.final ⟨0,by decide⟩ ⟨24,by decide⟩ ExitPorts420 d x p out ∧
      ∀n,run (CRTWindow.reverseCut d) n out=start0 := by
  have bl:blockOf (exitTick WindowParams.first WindowParams7.rest7)=25:=by rw [exitT420]; rfl
  have lastC:Checked (exitF CRTBarrel.params d (exitTick WindowParams.first WindowParams7.rest7)).flatten
      (exitR CRTBarrel.params d (exitTick WindowParams.first WindowParams7.rest7)).flatten
      (ReadyW d x p (exitTick WindowParams.first WindowParams7.rest7)) (LastS d x p):=by
    rw [exitT420]
    intro s n h
    have e:=exitLeaves420.step d x good s n h
    exact ⟨e.1,⟨e.2.1,finalKey420 d x good s n h⟩,e.2.2⟩
  have strong:=window_strong CRTBarrel.params d (ReadyW d x p) (KeyS d x p) (BeforeW d x p) (LastS d x p)
    WindowParams.first WindowParams7.rest7 WindowParams7.consec7 (firstStepG 24 leaves22 d x p good)
    (fun i k hm hk=>interiorG 24 (by decide) leaves22 d x p good i k hk (WindowParams7.mem_rest22 hm).1 (WindowParams7.mem_rest22 hm).2)
    (fun i k hm hk=>receiptS d x p good i k hk (by have h:1 ≤ k.val:=(WindowParams7.mem_rest22 hm).1; omega)
      (by have h:k.val ≤ 24:=(WindowParams7.mem_rest22 hm).2; omega))
    (fun i k hm hk s n _ i' h1 h2 key=>by
      obtain ⟨rr,c,kept⟩:=key
      have f3:WindowParams.first.val=0:=rfl
      exact ⟨rr,c,ArchiveWindowPreserve.keep kept (fun q hq=>leaves22.keepOlder i k i' hk (by omega) (by omega)
        (by have h:k.val ≤ 24:=(WindowParams7.mem_rest22 hm).2; exact h) d q hq s n)⟩)
    lastC
    (by
      intro s n _ i h1 h2 key
      rw [bl] at h2
      revert key
      rw [exitT420]
      intro key
      obtain ⟨r,c,kept⟩:=key
      exact ⟨r,c,ArchiveWindowPreserve.keep kept (fun q hq=>exitLeaves420.keep i h1 (by show i.val < 24; omega) d q hq s n)⟩)
  rw [CRTWindow.run_cut,CRTWindow.run_cut_rev]
  intro start0 out
  have hout:out=run (WindowFold.forwardW CRTBarrel.params d WindowParams.first WindowParams7.rest7) m start0:=
    rfl
  rw [hout]
  obtain ⟨ph,⟨⟨_,lastKey⟩,saved⟩,undo⟩:=strong start0 m ⟨raw,stage,rfl⟩
  refine ⟨ph,?_,undo⟩
  intro b hb
  change 0+b ≤ 24 at hb
  have lt:0+b<26:=by omega
  rw [keyS_eq x p b lt]
  unfold ArchiveStockRows.bankPorts
  by_cases h:(⟨0,by decide⟩:Fin 26).val+b<(⟨24,by decide⟩:Fin 26).val
  · rw [dif_pos h]
    change 0+b < 24 at h
    obtain ⟨bound,encoded,kept⟩ := saved ⟨0+b,lt⟩ (by show 0 ≤ 0+b; omega) (by rw [bl]; show 0+b+2 ≤ 25; omega)
    exact ⟨bound,encoded,ArchiveJ7.kept_stock _ _ _ _ kept⟩
  · rw [dif_neg h]
    change ¬(0+b < 24) at h
    have e:(⟨0+b,lt⟩:Fin 26)=⟨24,by decide⟩:=Fin.ext (by show 0+b=24; omega)
    rw [e]
    have s20:start (⟨24,by decide⟩:Fin 26)=405:=rfl
    rw [s20]
    exact lastKey
end ECDSAAdd.Entrant.StairPacket.StockWindowChainP
end


section
namespace ECDSAAdd.Entrant.StairPacket.StockArchiveBanks
open ECDSAAdd.Entrant.StairPacket.Partial
theorem exitCells : ∀j:Fin 16,StockWindowChainP.ExitPorts420 ⟨j.val,by omega⟩=
    (Partial.cellsRestoreP (start ⟨24, by decide⟩+15)).getD j 0 := by decide +kernel
end ECDSAAdd.Entrant.StairPacket.StockArchiveBanks
end


-- ==== begin Shadow7Wide20Trans150 ====
section

/-!
# Transition Block `s = 150 -> 165` (`Shadow7Wide20Trans150`)

Proves the complete semantics, frame preservation, exact roundtrip, and certified endpoint
handoff for the `s = 150 -> 165` transition leave (`leave150To20` / `leaveInv150To20`),
bridging 15-tick `NativeJ7` (`MixedWindow.j7`, tick `150`) directly into 20-tick `EnterJ20`
(`k0 = ⟨0, by decide⟩`, tick `165`) and `Archive150.rawPorts`.
-/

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

/-! ### Section 1: `swap1` / `swap2` Head Bridge (`s = 150`) -/

def swap1 (a b : Wire) (f : BasisState) : BasisState :=
  fun q => f (if q = a then b else if q = b then a else q)

def swap2 (f : BasisState) : BasisState :=
  swap1 364 984 (swap1 365 985 f)

def swapSt (a b : Wire) (s : State) : State :=
  ⟨s.phase, swap1 a b s.basis⟩

def swap2St (s : State) : State :=
  ⟨s.phase, swap2 s.basis⟩

theorem swap1_symm (a b : Wire) (f : BasisState) : swap1 a b (swap1 a b f) = f := by
  funext q; unfold swap1
  by_cases h1 : q = a
  · rw [h1]; by_cases h2 : b = a <;> simp [h2]
  · by_cases h2 : q = b
    · rw [h2]; simp [h1, Ne.symm (show b ≠ a from h2 ▸ h1)]
    · simp [h1, h2]

theorem swap1_other {a b q : Wire} (h1 : q ≠ a) (h2 : q ≠ b) (f : BasisState) :
    swap1 a b f q = f q := by
  simp [swap1, h1, h2]

theorem swap1_fst {a b : Wire} (f : BasisState) : swap1 a b f a = f b := by
  simp [swap1]

theorem swap1_snd {a b : Wire} (hne : a ≠ b) (f : BasisState) : swap1 a b f b = f a := by
  simp [swap1, Ne.symm hne]

theorem swap2_other {q : Wire} (h1 : q ≠ 364) (h2 : q ≠ 984) (h3 : q ≠ 365) (h4 : q ≠ 985) (f : BasisState) :
    swap2 f q = f q := by
  simp [swap2, swap1, h1, h2, h3, h4]

theorem writeBit_swap1 {a b x : Wire} (h1 : x ≠ a) (h2 : x ≠ b) (f : BasisState) (v : Bool) :
    writeBit (swap1 a b f) x v = swap1 a b (writeBit f x v) := by
  funext q; unfold writeBit swap1 Function.update
  by_cases hqa : q = a
  · rw [hqa]; simp [h1.symm, h2.symm]
  · by_cases hqb : q = b
    · rw [hqb]; by_cases hab : b = a <;> simp [hqa, hqb, hab, h1.symm, h2.symm]
    · simp [hqa, hqb]

theorem swap1_comm_gate (a b : Wire) (g : Gate) (ha : a ∉ g.wires) (hb : b ∉ g.wires)
    (s : State) (m : List Bool) :
    run [front g] m (swapSt a b s) = swapSt a b (run [front g] m s) := by
  cases g with
  | x t =>
    simp only [Gate.wires, List.mem_singleton] at ha hb
    simp only [front, run, swapSt, writeBit_swap1 (Ne.symm ha) (Ne.symm hb),
      swap1_other (Ne.symm ha) (Ne.symm hb)]
  | cx c t =>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb
    simp only [front, run, swapSt, writeBit_swap1 (Ne.symm ha.2) (Ne.symm hb.2),
      swap1_other (Ne.symm ha.1) (Ne.symm hb.1), swap1_other (Ne.symm ha.2) (Ne.symm hb.2)]
  | ccx c1 c2 t =>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb
    simp only [front, run, swapSt, writeBit_swap1 (Ne.symm ha.2.2) (Ne.symm hb.2.2),
      swap1_other (Ne.symm ha.1) (Ne.symm hb.1), swap1_other (Ne.symm ha.2.1) (Ne.symm hb.2.1),
      swap1_other (Ne.symm ha.2.2) (Ne.symm hb.2.2)]
  | make c1 c2 t =>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb
    simp only [front, run, swapSt, writeBit_swap1 (Ne.symm ha.2.2) (Ne.symm hb.2.2),
      swap1_other (Ne.symm ha.1) (Ne.symm hb.1), swap1_other (Ne.symm ha.2.1) (Ne.symm hb.2.1),
      swap1_other (Ne.symm ha.2.2) (Ne.symm hb.2.2)]
  | pop c1 c2 t =>
    simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb
    simp only [front, erase, run, measureAndCorrect, swapSt]
    rw [swap1_other (Ne.symm ha.2.2) (Ne.symm hb.2.2), writeBit_swap1 (Ne.symm ha.2.2) (Ne.symm hb.2.2)]
    cases hhd : m.headD false
    · simp [ECDSAAdd.correct]
    · simp only [↓reduceIte, ECDSAAdd.correct]
      rw [swap1_other (Ne.symm ha.1) (Ne.symm hb.1), swap1_other (Ne.symm ha.2.1) (Ne.symm hb.2.1)]

theorem prepared_append : ∀ (a b : List Gate) (s : State),
    Prepared s a → Prepared (run (GateMirror.forward a) [] s) b → Prepared s (a ++ b)
  | [], _, _, _, hb => hb
  | g :: gs, b, s, ⟨h1, h2⟩, hb => by
    refine ⟨h1, prepared_append gs b (transition g s) h2 ?_⟩
    change Prepared (run ([front g] ++ GateMirror.forward gs) [] s) b at hb
    simpa only [run_append, run_take, List.drop_nil] using hb

theorem swap1_comm_valid (a b : Wire) : ∀ (gs : List Gate) (s : State),
    (∀ g ∈ gs, a ∉ g.wires ∧ b ∉ g.wires) →
    (CRTBarrel.LeaveSplice.Valid s gs → CRTBarrel.LeaveSplice.Valid (swapSt a b s) gs) ∧
    (∀ m, run (GateMirror.forward gs) m (swapSt a b s) = swapSt a b (run (GateMirror.forward gs) m s))
  | [], s, _ => ⟨fun v => ⟨v.physical, trivial, trivial⟩, fun _ => rfl⟩
  | g :: gs, s, hall => by
    obtain ⟨ha, hb⟩ := hall g List.mem_cons_self
    have hrest : ∀ g' ∈ gs, a ∉ g'.wires ∧ b ∉ g'.wires := fun g' hg' => hall g' (List.mem_cons_of_mem _ hg')
    have htr : transition g (swapSt a b s) = swapSt a b (transition g s) :=
      swap1_comm_gate a b g ha hb s []
    have ih := swap1_comm_valid a b gs (transition g s) hrest
    constructor
    · intro v
      have hval : ValueOK (swapSt a b s) g := by
        have hv := v.prepared.1
        cases g with
        | pop c1 c2 t =>
          simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb
          simp only [ValueOK, swapSt, swap1_other (Ne.symm ha.1) (Ne.symm hb.1),
            swap1_other (Ne.symm ha.2.1) (Ne.symm hb.2.1),
            swap1_other (Ne.symm ha.2.2) (Ne.symm hb.2.2)] at hv ⊢
          exact hv
        | _ => trivial
      have hfr : Fresh (swapSt a b s) g := by
        have hf := v.ready.1
        cases g with
        | make c1 c2 t =>
          simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb
          simp only [Fresh, swapSt, swap1_other (Ne.symm ha.2.2) (Ne.symm hb.2.2)] at hf ⊢
          exact hf
        | _ => trivial
      have vtail := ih.1 ⟨fun x hx => v.physical x (List.mem_cons_of_mem _ hx), v.prepared.2, v.ready.2⟩
      exact ⟨v.physical, ⟨hval, htr ▸ vtail.prepared⟩, ⟨hfr, htr ▸ vtail.ready⟩⟩
    · intro m
      change run ([front g] ++ GateMirror.forward gs) m (swapSt a b s) =
        swapSt a b (run ([front g] ++ GateMirror.forward gs) m s)
      rw [run_append, run_take, swap1_comm_gate a b g ha hb s,
        (swap1_comm_valid a b gs (run [front g] m s) hrest).2,
        run_append, run_take]

theorem pairGM_swap (a s t : Wire) (has : a ≠ s) (hat : a ≠ t) (hst : s ≠ t) (u : State)
    (v : CRTBarrel.LeaveSplice.Valid u (pairGM false a s t)) :
    CRTBarrel.LeaveSplice.Valid u (pairGM true a s t) ∧
    (∀ m, run (GateMirror.forward (pairGM true a s t)) m u =
      swapSt s t (run (GateMirror.forward (pairGM false a s t)) [] u)) := by
  have hval : u.basis t = (u.basis a && (u.basis s ^^ u.basis t)) := by
    have hp := v.prepared.2.2.1
    simp only [pairGM, Bool.false_eq_true, ↓reduceIte, transition, front, run, ValueOK,
      writeBit, Function.update_of_ne has, Function.update_of_ne hat, Function.update_of_ne hst,
      Function.update_of_ne hst.symm, Function.update_self] at hp
    simpa [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Bool.xor_comm] using hp
  have hphys : ∀ g ∈ pairGM true a s t, proper g = true := by
    intro g hg; simp only [pairGM, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · simp [proper, hst.symm]
    · simp [proper, has, hat, hst]
  have hprep : Prepared u (pairGM true a s t) := by
    simp only [pairGM, ↓reduceIte, Prepared, ValueOK, transition, front, run, writeBit,
      Function.update_of_ne has, Function.update_of_ne hat, Function.update_of_ne hst,
      Function.update_of_ne hst.symm, Function.update_self, true_and, and_true]
    exact hval
  have hready : Ready u (pairGM true a s t) := by
    simp only [pairGM, ↓reduceIte, Ready, Fresh, true_and, and_true]
  have hvt : CRTBarrel.LeaveSplice.Valid u (pairGM true a s t) := ⟨hphys, hprep, hready⟩
  refine ⟨hvt, fun m => ?_⟩
  rw [hvt.default_run m]
  apply State.extensionality
  · simp [pairGM, GateMirror.forward, front, erase, run, measureAndCorrect, ECDSAAdd.correct, swapSt]
  · funext q
    simp only [pairGM, ↓reduceIte, Bool.false_eq_true, GateMirror.forward, List.map_cons, List.map_nil,
      front, erase, run, measureAndCorrect, ECDSAAdd.correct, swapSt, swap1, writeBit]
    by_cases hqs : q = s
    · rw [hqs]
      cases hba : u.basis a <;> cases hbs : u.basis s <;> cases hbt : u.basis t <;>
        simp [hba, hbs, hbt, Function.update_of_ne hst, Function.update_of_ne hst.symm,
          Function.update_of_ne has, Function.update_of_ne hat, Function.update_self] at hval ⊢
    · by_cases hqt : q = t
      · rw [hqt]
        cases hba : u.basis a <;> cases hbs : u.basis s <;> cases hbt : u.basis t <;>
          simp [hba, hbs, hbt, hst.symm, Function.update_of_ne hst, Function.update_of_ne hst.symm,
            Function.update_of_ne has, Function.update_of_ne hat, Function.update_self] at hval ⊢
      · simp [hqs, hqt, Function.update_of_ne hqs, Function.update_of_ne hqt]

theorem wordGM_flip_one (a : Wire) (r : HighBankJoin.Column) (rs : List HighBankJoin.Column)
    (hlow : r.low = false)
    (has : a ≠ r.shadow) (hat : a ≠ r.tube) (hst : r.shadow ≠ r.tube)
    (htog : ∀ g ∈ toggleG a r.hot, r.shadow ∉ g.wires ∧ r.tube ∉ g.wires)
    (hrest : ∀ g ∈ wordGM a rs, r.shadow ∉ g.wires ∧ r.tube ∉ g.wires)
    (u : State) (v : CRTBarrel.LeaveSplice.Valid u (wordGM a (r :: rs))) :
    let r' : HighBankJoin.Column := ⟨true, r.hot, r.shadow, r.tube⟩
    CRTBarrel.LeaveSplice.Valid u (wordGM a (r' :: rs)) ∧
    (∀ m, run (GateMirror.forward (wordGM a (r' :: rs))) m u =
      swapSt r.shadow r.tube (run (GateMirror.forward (wordGM a (r :: rs))) [] u)) := by
  intro r'
  have hw0 : wordGM a (r :: rs) = toggleG a r.hot ++ (pairGM false a r.shadow r.tube ++ (wordGM a rs ++ toggleG a r.hot)) := by
    change toggleG a r.hot ++ (pairGM r.low a r.shadow r.tube ++ (wordGM a rs ++ toggleG a r.hot)) = _
    rw [hlow]
  have hv0 : CRTBarrel.LeaveSplice.Valid u (toggleG a r.hot ++ (pairGM false a r.shadow r.tube ++ (wordGM a rs ++ toggleG a r.hot))) :=
    hw0 ▸ v
  obtain ⟨v1, v234⟩ := hv0.parts
  obtain ⟨v2, v34⟩ := v234.parts
  obtain ⟨v3, v4⟩ := v34.parts
  let u1 := run (GateMirror.forward (toggleG a r.hot)) [] u
  have hp := pairGM_swap a r.shadow r.tube has hat hst u1 v2
  have hc34 := swap1_comm_valid r.shadow r.tube (wordGM a rs ++ toggleG a r.hot)
    (run (GateMirror.forward (pairGM false a r.shadow r.tube)) [] u1)
    (fun g hg => (List.mem_append.mp hg).elim (hrest g) (htog g))
  have hv34' : CRTBarrel.LeaveSplice.Valid (run (GateMirror.forward (pairGM true a r.shadow r.tube)) [] u1)
      (wordGM a rs ++ toggleG a r.hot) := by
    rw [hp.2 []]; exact hc34.1 v34
  have hv234' : CRTBarrel.LeaveSplice.Valid u1 (pairGM true a r.shadow r.tube ++ (wordGM a rs ++ toggleG a r.hot)) :=
    ⟨proper_append hp.1.physical hv34'.physical,
     prepared_append _ _ _ hp.1.prepared hv34'.prepared,
     ready_append _ _ _ hp.1.ready hv34'.ready⟩
  have hv' : CRTBarrel.LeaveSplice.Valid u (wordGM a (r' :: rs)) := by
    change CRTBarrel.LeaveSplice.Valid u (toggleG a r.hot ++ (pairGM true a r.shadow r.tube ++ (wordGM a rs ++ toggleG a r.hot)))
    exact ⟨proper_append v1.physical hv234'.physical,
      prepared_append _ _ _ v1.prepared hv234'.prepared,
      ready_append _ _ _ v1.ready hv234'.ready⟩
  refine ⟨hv', fun m => ?_⟩
  rw [hv'.default_run m, hw0]
  change run (GateMirror.forward (toggleG a r.hot ++ (pairGM true a r.shadow r.tube ++ (wordGM a rs ++ toggleG a r.hot)))) [] u =
    swapSt r.shadow r.tube (run (GateMirror.forward (toggleG a r.hot ++ (pairGM false a r.shadow r.tube ++ (wordGM a rs ++ toggleG a r.hot)))) [] u)
  rw [forward_app (toggleG a r.hot), forward_app (toggleG a r.hot),
    forward_app (pairGM true a r.shadow r.tube), forward_app (pairGM false a r.shadow r.tube),
    run_append, run_take, List.drop_nil, run_append, run_take, List.drop_nil,
    run_append, run_take, List.drop_nil, run_append, run_take, List.drop_nil]
  change run (GateMirror.forward (wordGM a rs ++ toggleG a r.hot)) [] (run (GateMirror.forward (pairGM true a r.shadow r.tube)) [] u1) =
    swapSt r.shadow r.tube (run (GateMirror.forward (wordGM a rs ++ toggleG a r.hot)) [] (run (GateMirror.forward (pairGM false a r.shadow r.tube)) [] u1))
  rw [hp.2 [], hc34.2 []]

theorem wordGM_step_valid (a : Wire) (r : HighBankJoin.Column) (rs1 rs2 : List HighBankJoin.Column)
    (w1 w2 : Wire)
    (htog : ∀ g ∈ toggleG a r.hot, w1 ∉ g.wires ∧ w2 ∉ g.wires)
    (hpair : ∀ g ∈ pairGM r.low a r.shadow r.tube, w1 ∉ g.wires ∧ w2 ∉ g.wires)
    (hsub : ∀ st, CRTBarrel.LeaveSplice.Valid st (wordGM a rs1) →
      CRTBarrel.LeaveSplice.Valid st (wordGM a rs2) ∧
      ∀ m, run (GateMirror.forward (wordGM a rs2)) m st =
        swapSt w1 w2 (run (GateMirror.forward (wordGM a rs1)) [] st))
    (u : State) (v : CRTBarrel.LeaveSplice.Valid u (wordGM a (r :: rs1))) :
    CRTBarrel.LeaveSplice.Valid u (wordGM a (r :: rs2)) ∧
    (∀ m, run (GateMirror.forward (wordGM a (r :: rs2))) m u =
      swapSt w1 w2 (run (GateMirror.forward (wordGM a (r :: rs1))) [] u)) := by
  change CRTBarrel.LeaveSplice.Valid u (toggleG a r.hot ++ (pairGM r.low a r.shadow r.tube ++ (wordGM a rs1 ++ toggleG a r.hot))) at v
  obtain ⟨v1, v234⟩ := v.parts
  obtain ⟨v2, v34⟩ := v234.parts
  obtain ⟨v3, v4⟩ := v34.parts
  let u1 := run (GateMirror.forward (toggleG a r.hot)) [] u
  let u2 := run (GateMirror.forward (pairGM r.low a r.shadow r.tube)) [] u1
  obtain ⟨v3', hrun3⟩ := hsub u2 v3
  have hc4 := swap1_comm_valid w1 w2 (toggleG a r.hot) (run (GateMirror.forward (wordGM a rs1)) [] u2) htog
  have hv4' : CRTBarrel.LeaveSplice.Valid (run (GateMirror.forward (wordGM a rs2)) [] u2) (toggleG a r.hot) := by
    rw [hrun3 []]; exact hc4.1 v4
  have hv34' : CRTBarrel.LeaveSplice.Valid u2 (wordGM a rs2 ++ toggleG a r.hot) :=
    ⟨proper_append v3'.physical hv4'.physical, prepared_append _ _ _ v3'.prepared hv4'.prepared,
     ready_append _ _ _ v3'.ready hv4'.ready⟩
  have hv234' : CRTBarrel.LeaveSplice.Valid u1 (pairGM r.low a r.shadow r.tube ++ (wordGM a rs2 ++ toggleG a r.hot)) :=
    ⟨proper_append v2.physical hv34'.physical, prepared_append _ _ _ v2.prepared hv34'.prepared,
     ready_append _ _ _ v2.ready hv34'.ready⟩
  have hv' : CRTBarrel.LeaveSplice.Valid u (wordGM a (r :: rs2)) :=
    ⟨proper_append v1.physical hv234'.physical, prepared_append _ _ _ v1.prepared hv234'.prepared,
     ready_append _ _ _ v1.ready hv234'.ready⟩
  refine ⟨hv', fun m => ?_⟩
  rw [hv'.default_run m]
  change run (GateMirror.forward (toggleG a r.hot ++ (pairGM r.low a r.shadow r.tube ++ (wordGM a rs2 ++ toggleG a r.hot)))) [] u =
    swapSt w1 w2 (run (GateMirror.forward (toggleG a r.hot ++ (pairGM r.low a r.shadow r.tube ++ (wordGM a rs1 ++ toggleG a r.hot)))) [] u)
  simp only [forward_app, run_append, run_take, List.drop_nil]
  rw [hrun3 [], hc4.2 []]

def colsMid150 : List HighBankJoin.Column :=
  (List.range 17).map fun i =>
    ⟨decide (i < 11), if i < 16 then some (tagsP.getD i 0) else none,
      Shadow7.a0P 150 - 1 + i, Shadow7.bankW 150 i⟩

theorem wordGM_step_prefix (a w1 w2 : Wire) (pref rs1 rs2 : List HighBankJoin.Column)
    (hpref : ∀ r ∈ pref,
      (∀ g ∈ toggleG a r.hot, w1 ∉ g.wires ∧ w2 ∉ g.wires) ∧
      (∀ g ∈ pairGM r.low a r.shadow r.tube, w1 ∉ g.wires ∧ w2 ∉ g.wires))
    (hsub : ∀ st, CRTBarrel.LeaveSplice.Valid st (wordGM a rs1) →
      CRTBarrel.LeaveSplice.Valid st (wordGM a rs2) ∧
      ∀ m, run (GateMirror.forward (wordGM a rs2)) m st =
        swapSt w1 w2 (run (GateMirror.forward (wordGM a rs1)) [] st))
    (u : State) (v : CRTBarrel.LeaveSplice.Valid u (wordGM a (pref ++ rs1))) :
    CRTBarrel.LeaveSplice.Valid u (wordGM a (pref ++ rs2)) ∧
    (∀ m, run (GateMirror.forward (wordGM a (pref ++ rs2))) m u =
      swapSt w1 w2 (run (GateMirror.forward (wordGM a (pref ++ rs1))) [] u)) := by
  induction pref generalizing u with
  | nil => exact hsub u v
  | cons r ps ih =>
    have hr := hpref r List.mem_cons_self
    exact wordGM_step_valid a r (ps ++ rs1) (ps ++ rs2) w1 w2 hr.1 hr.2
      (fun st vst => ih (fun r' hr' => hpref r' (List.mem_cons_of_mem _ hr')) st vst) u v

theorem cols150_step1_eq :
    let p10 := (Shadow7.columnsP 150).take 10
    let c10 : HighBankJoin.Column := ⟨false, some (tagsP.getD 10 0), 364, 984⟩
    let c10' : HighBankJoin.Column := ⟨true, some (tagsP.getD 10 0), 364, 984⟩
    let t10 := (Shadow7.columnsP 150).drop 11
    Shadow7.columnsP 150 = p10 ++ c10 :: t10 ∧ colsMid150 = p10 ++ c10' :: t10 :=
  ⟨rfl, rfl⟩

theorem cols150_step1_away :
    let p10 := (Shadow7.columnsP 150).take 10
    let c10 : HighBankJoin.Column := ⟨false, some (tagsP.getD 10 0), 364, 984⟩
    let t10 := (Shadow7.columnsP 150).drop 11
    p10.all (fun r => (toggleG 1614 r.hot ++ pairGM r.low 1614 r.shadow r.tube).all
      (fun g => g.wires.all fun q => decide (q ≠ 364 ∧ q ≠ 984))) = true ∧
    (toggleG 1614 c10.hot ++ wordGM 1614 t10).all
      (fun g => g.wires.all fun q => decide (q ≠ 364 ∧ q ≠ 984)) = true := by
  decide +kernel

theorem cols150_step2_eq :
    let p11 := colsMid150.take 11
    let c11 : HighBankJoin.Column := ⟨false, some (tagsP.getD 11 0), 365, 985⟩
    let c11' : HighBankJoin.Column := ⟨true, some (tagsP.getD 11 0), 365, 985⟩
    let t11 := colsMid150.drop 12
    colsMid150 = p11 ++ c11 :: t11 ∧ columnsP150 = p11 ++ c11' :: t11 :=
  ⟨rfl, rfl⟩

theorem cols150_step2_away :
    let p11 := colsMid150.take 11
    let c11 : HighBankJoin.Column := ⟨false, some (tagsP.getD 11 0), 365, 985⟩
    let t11 := colsMid150.drop 12
    p11.all (fun r => (toggleG 1614 r.hot ++ pairGM r.low 1614 r.shadow r.tube).all
      (fun g => g.wires.all fun q => decide (q ≠ 365 ∧ q ≠ 985))) = true ∧
    (toggleG 1614 c11.hot ++ wordGM 1614 t11).all
      (fun g => g.wires.all fun q => decide (q ≠ 365 ∧ q ≠ 985)) = true := by
  decide +kernel

theorem wordGM_swap2 (u : State)
    (v : CRTBarrel.LeaveSplice.Valid u (wordGM 1614 (Shadow7.columnsP 150))) :
    CRTBarrel.LeaveSplice.Valid u (wordGM 1614 columnsP150) ∧
    (∀ m, run (GateMirror.forward (wordGM 1614 columnsP150)) m u =
      swap2St (run (GateMirror.forward (wordGM 1614 (Shadow7.columnsP 150))) [] u)) := by
  obtain ⟨e1a, e1b⟩ := cols150_step1_eq
  obtain ⟨hp1, hr1⟩ := cols150_step1_away
  obtain ⟨e2a, e2b⟩ := cols150_step2_eq
  obtain ⟨hp2, hr2⟩ := cols150_step2_away
  have mkNot : ∀ (w1 w2 : Wire) (gs : List Gate),
      gs.all (fun g => g.wires.all fun q => decide (q ≠ w1 ∧ q ≠ w2)) = true →
      ∀ g ∈ gs, w1 ∉ g.wires ∧ w2 ∉ g.wires := fun w1 w2 gs h g hg =>
    ⟨fun hm => (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h g hg) w1 hm)).1 rfl,
     fun hm => (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h g hg) w2 hm)).2 rfl⟩
  have h1 : CRTBarrel.LeaveSplice.Valid u (wordGM 1614 colsMid150) ∧
      ∀ m, run (GateMirror.forward (wordGM 1614 colsMid150)) m u =
        swapSt 364 984 (run (GateMirror.forward (wordGM 1614 (Shadow7.columnsP 150))) [] u) := by
    rw [e1a] at v ⊢; rw [e1b]
    refine wordGM_step_prefix 1614 364 984 _ _ _ (fun r hr => ?_) (fun st vst => ?_) u v
    · have h := mkNot 364 984 _ (List.all_eq_true.mp hp1 r hr)
      exact ⟨fun g hg => h g (List.mem_append_left _ hg), fun g hg => h g (List.mem_append_right _ hg)⟩
    · have h := mkNot 364 984 _ hr1
      exact wordGM_flip_one 1614 ⟨false, some (tagsP.getD 10 0), 364, 984⟩ _ rfl
        (by decide) (by decide) (by decide)
        (fun g hg => h g (List.mem_append_left _ hg))
        (fun g hg => h g (List.mem_append_right _ hg)) st vst
  have h2 : CRTBarrel.LeaveSplice.Valid u (wordGM 1614 columnsP150) ∧
      ∀ m, run (GateMirror.forward (wordGM 1614 columnsP150)) m u =
        swapSt 365 985 (run (GateMirror.forward (wordGM 1614 colsMid150)) [] u) := by
    rw [e2a] at h1 ⊢; rw [e2b]
    refine wordGM_step_prefix 1614 365 985 _ _ _ (fun r hr => ?_) (fun st vst => ?_) u h1.1
    · have h := mkNot 365 985 _ (List.all_eq_true.mp hp2 r hr)
      exact ⟨fun g hg => h g (List.mem_append_left _ hg), fun g hg => h g (List.mem_append_right _ hg)⟩
    · have h := mkNot 365 985 _ hr2
      exact wordGM_flip_one 1614 ⟨false, some (tagsP.getD 11 0), 365, 985⟩ _ rfl
        (by decide) (by decide) (by decide)
        (fun g hg => h g (List.mem_append_left _ hg))
        (fun g hg => h g (List.mem_append_right _ hg)) st vst
  refine ⟨h2.1, fun m => ?_⟩
  rw [h2.2 m, h1.2 []]
  apply State.extensionality
  · rfl
  · funext q; unfold swap2St swapSt swap2 swap1
    by_cases h1 : q = 364 <;> by_cases h2 : q = 984 <;> by_cases h3 : q = 365 <;> by_cases h4 : q = 985 <;>
      simp [h1, h2, h3, h4]

def afterHead150 : List Gate :=
  Shadow7.fix8P 150 (Shadow7.sbP 150) ++ Shadow7.glueG3 150 ++ leaveJoinMove150 ++ Shadow7.fix10P 150 (Shadow7.sbP 150) ++
  leaveFix11 150 (Shadow7.sbP 150) ++ leaveFix12 150 (Shadow7.sbP 150) ++ Shadow7.lowSign 150

def afterHeadStock150 : List Gate :=
  Shadow7.fix8P 150 (Shadow7.sbP 150) ++ Shadow7.glueG3 150 ++ Shadow7.leaveJoinMove 150 ++
  Shadow7.fix10P 150 (Shadow7.sbP 150) ++ leaveFix11 150 (Shadow7.sbP 150) ++ leaveFix12 150 (Shadow7.sbP 150) ++
  Shadow7.lowSign 150

def fixTail150 : List Gate :=
  Shadow7.fix10P 150 (Shadow7.sbP 150) ++ leaveFix11 150 (Shadow7.sbP 150) ++
  leaveFix12 150 (Shadow7.sbP 150) ++ Shadow7.lowSign 150

theorem fixTail150_away :
    fixTail150.all (fun g => g.wires.all fun q =>
      decide (q ≠ 364 ∧ q ≠ 984 ∧ q ≠ 365 ∧ q ≠ 985)) = true := by
  decide +kernel

theorem hsp_move150 : Shadow7.leaveMoveOps 150 =
    (CRTBarrel.beforeReference 150 ++ Shadow7.leaveBarrel 150) ++ (afterHeadStock150 ++
      (Shadow7.lowRest 150 ++ Shadow7.leaveStoreMapped 150 ++ Shadow7.leaveLowClose 150 ++ Shadow7.leaveClose 150)) := by
  simp only [Shadow7.leaveMoveOps, CRTBarrel.beforeReference, afterHeadStock150, Shadow7.leaveLowStore,
    Shadow7.lowSign, Shadow7.lowRest, List.append_assoc]

theorem haS_150 : afterHeadStock150 =
    (Shadow7.fix8P 150 (Shadow7.sbP 150) ++ Shadow7.glueG3 150 ++
      keptG (tagsP.getD · 0) (fun i => Shadow7.a0P 150 - 1 + i) 1613 0 8) ++
    (wordGM 1614 (Shadow7.columnsP 150) ++ fixTail150) := by
  simp only [afterHeadStock150, Shadow7.leaveJoinMove, fixTail150, List.append_assoc]

theorem ha150_eq : afterHead150 =
    (Shadow7.fix8P 150 (Shadow7.sbP 150) ++ Shadow7.glueG3 150 ++ KeptParity.placed 150) ++
    (wordGM 1614 columnsP150 ++ fixTail150) := by
  simp only [afterHead150, leaveJoinMove150, fixTail150, List.append_assoc]

theorem hC_shape_150 : (CRTBarrel.beforeReference 150 ++ Shadow7.leaveBarrel 150) ++ afterHeadStock150 =
    Shadow7.moveA 150 ++ (rowGates (Shadow7.e0P 150 + 6) (Shadow7.moveRows 150) ++
      (Shadow7.moveB 150 ++ (Shadow7.moveKept 150 ++ (wordGM 1614 (Shadow7.columnsP 150) ++ fixTail150)))) := by
  simp only [CRTBarrel.beforeReference, afterHeadStock150, Shadow7.moveA, Shadow7.moveB, Shadow7.moveKept,
    Shadow7.leaveJoinMove, Shadow7.leaveFix5Move, fixTail150, List.append_assoc]

theorem hO_shape_150 : Shadow7.leaveHeadOps 150 =
    Shadow7.moveA 150 ++ (Shadow7.moveMux 150 ++ (Shadow7.moveB 150 ++
      (Shadow7.moveDig 150 ++ (wordGM 1614 (Shadow7.columnsP 150) ++ fixTail150)))) := by
  have e : Shadow7.fix5P 150 (Shadow7.sbP 150) = (Shadow7.fix5P 150 (Shadow7.sbP 150)).take 27 ++
      (((Shadow7.fix5P 150 (Shadow7.sbP 150)).drop 27).take 16 ++ (Shadow7.fix5P 150 (Shadow7.sbP 150)).drop 43) := rfl
  unfold Shadow7.leaveHeadOps Shadow7.moveA Shadow7.moveMux Shadow7.moveB Shadow7.moveDig Shadow7.leaveJoin fixTail150
  conv_lhs => rw [e]
  simp only [List.append_assoc]

theorem hK_shape_150 : Shadow7.moveA 150 ++
    (GateMirror.rowGates (Shadow7.e0P 150 + 6) (Shadow7.moveRows 150) ++ Shadow7.moveB 150) =
      (CRTBarrel.beforeReference 150 ++ Shadow7.leaveBarrel 150) ++
        (Shadow7.fix8P 150 (Shadow7.sbP 150) ++ Shadow7.glueG3 150) := by
  simp only [CRTBarrel.beforeReference, Shadow7.leaveFix5Move, Shadow7.moveA, Shadow7.moveB, List.append_assoc]

attribute [local irreducible] run in
theorem before5_150 (s : State) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : LeaveJ7.Admission.Inputs MixedWindow.j7 s z g0 s0) :
    DeadJoin.RawValid s (DeadJoin.before5 150) ∧
    run (GateMirror.forward (DeadJoin.before5 150)) [] s =
      run (GateMirror.forward (CRTBarrel.beforeReference 150)) [] s := by
  have hi : MixedWindow.j7.val ≤ 24 := by decide
  have original : CRTBarrel.LeaveSplice.Valid s (DeadJoin.referenceOps (start MixedWindow.j7)) := by
    change CRTBarrel.LeaveSplice.Valid s (Shadow7.leaveMoveOps (start MixedWindow.j7))
    exact CRTBarrel.LeaveSplice.moved_valid (by decide) hi h
  have raw : DeadJoin.RawValid s (DeadJoin.referenceOps (start MixedWindow.j7)) :=
    ⟨original.physical, original.prepared, original.ready⟩
  have rel : FlagLeave.Rel (Shadow7.e0P (start MixedWindow.j7) + 3) (Shadow7.e0P (start MixedWindow.j7) + 4)
      (Shadow7.e0P (start MixedWindow.j7) + 6) false s := by
    simp only [FlagLeave.Rel, Bool.false_and, Bool.xor_false]
    rw [h.far, h.side]
    cases decide (Shadow.far (Shadow7.sbP (start MixedWindow.j7)) 15 z) <;>
      cases decide (2 ^ Shadow7.sbP (start MixedWindow.j7) ≤ z.u) <;> rfl
  have zero6 : s.basis (Shadow7.e0P (start MixedWindow.j7) + 6) = false := h.zero _ (by simp [LeaveJ7.watched])
  obtain ⟨v0, _, beforeEq⟩ := DeadJoin.raw_all_valid MixedWindow.j7 hi s raw
    (DeadJoin.pair_zero MixedWindow.j7 hi s (DeadJoin.entry_top_zero hi h)) (DeadJoin.admitted_scan_eq hi h) rel
  have shape0 : DeadJoin.allOps (start MixedWindow.j7) =
      DeadJoin.beforePre5Cut (start MixedWindow.j7) ++ (DeadJoin.row0Old (start MixedWindow.j7) ++
        (DeadJoin.beforePost5 (start MixedWindow.j7) ++ (Shadow7.leaveBarrel (start MixedWindow.j7) ++
          DeadJoin.afterAll (start MixedWindow.j7)))) := by
    rw [DeadJoin.all_split MixedWindow.j7 hi, DeadJoin.beforeAll_split5 MixedWindow.j7 hi]
    simp only [List.append_assoc]
  rw [shape0] at v0
  have hy6 : (run (GateMirror.forward (DeadJoin.beforePre5Cut (start MixedWindow.j7))) [] s).basis
      (Shadow7.e0P (start MixedWindow.j7) + 6) = false :=
    (DeadJoin.keeps_of_targets57 _ _ (fun g hg => of_decide_eq_true
      (List.all_eq_true.mp (DeadJoin.pre5Cut_targets MixedWindow.j7 hi) g hg)) [] s).trans zero6
  obtain ⟨hxy, htx, hty⟩ := DeadJoin.row0_distinct57 MixedWindow.j7 hi
  have eqRow0 : run (GateMirror.forward (DeadJoin.row0New (start MixedWindow.j7))) []
        (run (GateMirror.forward (DeadJoin.beforePre5Cut (start MixedWindow.j7))) [] s) =
      run (GateMirror.forward (DeadJoin.row0Old (start MixedWindow.j7))) []
        (run (GateMirror.forward (DeadJoin.beforePre5Cut (start MixedWindow.j7))) [] s) :=
    DeadJoin.swap_make57 _ _ _ _ hxy htx hty hy6
  have vRow0 : DeadJoin.RawValid (run (GateMirror.forward (DeadJoin.beforePre5Cut (start MixedWindow.j7))) [] s)
      (DeadJoin.row0New (start MixedWindow.j7)) :=
    ⟨fun x hx => List.all_eq_true.mp (DeadJoin.row0New_proper MixedWindow.j7 hi) x hx, ⟨trivial, trivial, trivial⟩,
      ⟨hy6, trivial, trivial⟩⟩
  obtain ⟨v5, _⟩ := DeadJoin.raw_swap_mid v0 vRow0 eqRow0
  have before5Eq : run (GateMirror.forward (DeadJoin.before5 (start MixedWindow.j7))) [] s =
      run (GateMirror.forward (DeadJoin.beforeAll (start MixedWindow.j7))) [] s := by
    rw [DeadJoin.before5, DeadJoin.beforeAll_split5 MixedWindow.j7 hi]
    simp only [forward_app, run_append, run_take, List.drop_nil, eqRow0]
  have v5' : DeadJoin.RawValid s (DeadJoin.before5 (start MixedWindow.j7) ++
      (Shadow7.leaveBarrel (start MixedWindow.j7) ++ DeadJoin.afterAll (start MixedWindow.j7))) := by
    simpa only [DeadJoin.before5, List.append_assoc] using v5
  have det5 : ∀ m', run (GateMirror.forward (DeadJoin.before5 (start MixedWindow.j7))) m' s =
      run (GateMirror.forward (DeadJoin.before5 (start MixedWindow.j7))) [] s := fun m' => v5'.parts.1.default_run m'
  exact ⟨v5'.parts.1, before5Eq.trans beforeEq⟩

attribute [local irreducible] run in
theorem before150_pair (s : State) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : LeaveJ7.Admission.Inputs MixedWindow.j7 s z g0 s0) :
    (∀ m, run (GateMirror.forward (CRTBarrel.before 150)) m s =
      run (GateMirror.forward (CRTBarrel.beforeReference 150)) [] s) ∧
    (∀ n, run (inverse (CRTBarrel.before 150)) n
      (run (GateMirror.forward (CRTBarrel.before 150)) [] s) = s) := by
  let j := MixedWindow.j7
  have hi : j.val ≤ 24 := by decide
  let b := Shadow7.sbP 150
  let scanHead := ScanRowGordo.firstRows 150 b
  let oldCell := ScanRowGordo.cell 150 b
  let shortCell := ScanRowGordo.shortCell 150 b
  let scanTail := Clean1556.rawTailClean 150
  let oldCore := Shadow7.leaveAdjustCore 150
  let newCore := CRTBarrel.leaveAdjustCoreTrim 150
  let oldStart := scanHead ++ (oldCell ++ scanTail)
  let reduced := scanHead ++ (shortCell ++ scanTail)
  let u := run (GateMirror.forward oldStart) [] s
  let t := run (GateMirror.forward (CRTBarrel.LeaveAdjustTrim.rawPrefix 150)) [] s
  have hs7 : start j = 150 := rfl
  have split : Clean1556.before5Clean 150 = oldStart ++ oldCore :=
    Clean1556.before5Clean_split 150
  obtain ⟨old, oldEq⟩ := before5_150 s z g0 s0 h
  obtain ⟨v, same⟩ := Clean1556.clean_prefix j hi s (hs7.symm ▸ old)
    (h.scratch 1556 (by decide)) (h.scratch 1571 (by decide))
  rw [hs7] at v same
  have baseEq := same.trans oldEq
  rw [split] at v baseEq
  obtain ⟨originalPrefix, originalCore⟩ := v.parts
  have original := CRTBarrel.LeaveSplice.moved_valid (j := j) (by decide) hi h
  change CRTBarrel.LeaveSplice.Valid s (DeadJoin.referenceOps (start j)) at original
  have raw : DeadJoin.RawValid s (DeadJoin.referenceOps (start j)) :=
    ⟨original.physical, original.prepared, original.ready⟩
  rw [show start j = 150 from rfl, CRTBarrel.LeaveAdjustTrim.rawReference] at raw
  have vr := raw.parts.1
  have refSplit := CRTBarrel.LeaveAdjustTrim.splitRaw 150
  rw [refSplit] at vr
  have coreEq : run (GateMirror.forward oldCore) [] u = run (GateMirror.forward oldCore) [] t := by
    rw [refSplit] at baseEq
    simpa only [CRTBarrel.LeaveAdjustTrim.run_append_nil, oldCore, u, t] using baseEq
  have preEq : u = t :=
    (originalCore.undo_run [] []).symm.trans
      ((congrArg (run (inverse oldCore) []) coreEq).trans (vr.parts.2.undo_run [] []))
  have facts := (CRTBarrel.LeaveCut.input_ext (Nat.zero_le _) hi h).2
  have premises := CRTBarrel.LeaveCut.shortPremises hi h h.tightRoom facts
  have conditions (chosen : CRTBarrel.trimAdjust (start j) = true) :
      (∀ q ∈ LeaveJ7.carries j, u.basis q = false) ∧
      regValue (LeaveJ7.ys j) u.basis + 1 < 2 ^ (Shadow7.wpP (start j) - 1) ∧
      (u.basis (Shadow7.e0P (start j) + 3) = true → 1 ≤ regValue (LeaveJ7.ys j) u.basis) := by
    rw [preEq]
    exact premises chosen
  obtain ⟨adjF, adjR⟩ := CRTBarrel.LeaveAdjustTrim.adjust_pair j hi u originalCore.physical
    originalCore.default_run (fun n => originalCore.undo_run [] n) conditions
  have coreF (m : List Bool) : run (GateMirror.forward newCore) m u =
      run (GateMirror.forward oldCore) [] u := adjF m
  have coreR (n : List Bool) : run (inverse newCore) n
      (run (GateMirror.forward oldCore) [] u) = u := adjR n
  have hsmall := (LeaveShadowRails.inputRow14 (Shadow7.sbP (start j)) z h.farSmall).1
  obtain ⟨scanF, scanR⟩ := ScanRowGordo.cell_pair j hi s _ _ _ _ h.ready h.fresh hsmall
  have cellF (m : List Bool) : run (GateMirror.forward shortCell) m (run (GateMirror.forward scanHead) [] s) =
      run (GateMirror.forward oldCell) [] (run (GateMirror.forward scanHead) [] s) := scanF m
  have cellR (n : List Bool) : run (inverse shortCell) n
      (run (GateMirror.forward oldCell) [] (run (GateMirror.forward scanHead) [] s)) =
    run (GateMirror.forward scanHead) [] s := scanR n
  obtain ⟨vFirst, vRest⟩ := originalPrefix.parts
  have vTail := vRest.parts.2
  have pF (m : List Bool) : run (GateMirror.forward reduced) m s = u := by
    simp only [reduced, u, oldStart, forward_app, run_append, run_take, List.take_nil,
      List.drop_nil, vFirst.default_run, cellF, vTail.default_run]
  have pR (n : List Bool) : run (inverse reduced) n u = s := by
    simp only [reduced, u, oldStart, DeadJoin.inverse_append, forward_app, run_append, run_take,
      List.take_nil, List.drop_nil]
    rw [vTail.undo_run [] _, cellR _, vFirst.undo_run [] _]
  have oldResult : run (GateMirror.forward oldCore) [] u =
      run (GateMirror.forward (CRTBarrel.beforeReference 150)) [] s := by
    rw [refSplit, CRTBarrel.LeaveAdjustTrim.run_append_nil]
    exact coreEq
  have shape : CRTBarrel.before 150 = reduced ++ newCore := rfl
  constructor
  · intro m
    rw [shape, forward_app, run_append, run_take, pF, coreF, oldResult]
  · intro n
    rw [shape, forward_app, DeadJoin.inverse_append]
    simp only [run_append, run_take, List.take_nil, List.drop_nil]
    rw [pF, coreF, coreR, pR]

attribute [local irreducible] run in
theorem before150_state (s : State) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : LeaveJ7.Admission.Inputs MixedWindow.j7 s z g0 s0) (m : List Bool) :
    run (GateMirror.forward (CRTBarrel.before 150)) m s =
      run (GateMirror.forward (CRTBarrel.beforeReference 150)) [] s := (before150_pair s z g0 s0 h).1 m

attribute [local irreducible] run in
theorem before150_undo (s : State) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : LeaveJ7.Admission.Inputs MixedWindow.j7 s z g0 s0) (n : List Bool) :
    run (inverse (CRTBarrel.before 150)) n (run (GateMirror.forward (CRTBarrel.before 150)) [] s) = s := (before150_pair s z g0 s0 h).2 n

attribute [local irreducible] run CRTBarrel.barrel in
theorem leaveMove150_head_eq (s : State) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : LeaveJ7.Admission.Inputs MixedWindow.j7 s z g0 s0) :
    CRTBarrel.LeaveSplice.Valid (run (GateMirror.forward (CRTBarrel.before 150 ++ Shadow7.leaveBarrel 150)) [] s) afterHead150 ∧
    (∀ m, run (GateMirror.forward (CRTBarrel.before 150) ++ CRTBarrel.barrel 150 false ++ GateMirror.forward afterHead150) m s =
      swap2St (run (GateMirror.forward (Shadow7.leaveHeadOps 150)) [] s)) := by
  have hb := before150_state s z g0 s0 h
  have hpreEq : run (GateMirror.forward (CRTBarrel.before 150 ++ Shadow7.leaveBarrel 150)) [] s =
      run (GateMirror.forward (CRTBarrel.beforeReference 150 ++ Shadow7.leaveBarrel 150)) [] s := by
    simp only [forward_app, run_append, run_take, List.drop_nil, hb []]
  rw [hpreEq]
  have v := CRTBarrel.LeaveSplice.moved_valid (j := MixedWindow.j7) (by decide) (by decide) h
  rw [show start MixedWindow.j7 = 150 from rfl, hsp_move150] at v
  obtain ⟨vPre, vRest⟩ := v.parts
  obtain ⟨vHeadS, _⟩ := vRest.parts
  rw [haS_150] at vHeadS
  obtain ⟨vFK, vWT⟩ := vHeadS.parts
  obtain ⟨vW, vT⟩ := vWT.parts
  let uPreB := run (GateMirror.forward (CRTBarrel.beforeReference 150 ++ Shadow7.leaveBarrel 150)) [] s
  let uFK := run (GateMirror.forward (Shadow7.fix8P 150 (Shadow7.sbP 150) ++ Shadow7.glueG3 150 ++
    keptG (tagsP.getD · 0) (fun i => Shadow7.a0P 150 - 1 + i) 1613 0 8)) [] uPreB
  obtain ⟨vW', hrunW⟩ := wordGM_swap2 uFK vW
  have hFT1 : ∀ g ∈ fixTail150, (364 : Wire) ∉ g.wires ∧ (984 : Wire) ∉ g.wires := fun g hg =>
    ⟨fun hm => (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp fixTail150_away g hg) 364 hm)).1 rfl,
     fun hm => (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp fixTail150_away g hg) 984 hm)).2.1 rfl⟩
  have hFT2 : ∀ g ∈ fixTail150, (365 : Wire) ∉ g.wires ∧ (985 : Wire) ∉ g.wires := fun g hg =>
    ⟨fun hm => (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp fixTail150_away g hg) 365 hm)).2.2.1 rfl,
     fun hm => (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp fixTail150_away g hg) 985 hm)).2.2.2 rfl⟩
  have hc1 := swap1_comm_valid 365 985 fixTail150 (run (GateMirror.forward (wordGM 1614 (Shadow7.columnsP 150))) [] uFK) hFT2
  have hc2 := swap1_comm_valid 364 984 fixTail150 (swapSt 365 985 (run (GateMirror.forward (wordGM 1614 (Shadow7.columnsP 150))) [] uFK)) hFT1
  have hvT' : CRTBarrel.LeaveSplice.Valid (run (GateMirror.forward (wordGM 1614 columnsP150)) [] uFK) fixTail150 := by
    rw [hrunW []]; exact hc2.1 (hc1.1 vT)
  have hvWT' : CRTBarrel.LeaveSplice.Valid uFK (wordGM 1614 columnsP150 ++ fixTail150) :=
    ⟨proper_append vW'.physical hvT'.physical, prepared_append _ _ _ vW'.prepared hvT'.prepared,
     ready_append _ _ _ vW'.ready hvT'.ready⟩
  have hkp150_rel := h.movedRelation (by decide) (by decide)
  rw [show start MixedWindow.j7 = 150 from rfl, hK_shape_150] at hkp150_rel
  have hkp150_pair := KeptParity.placed_pair MixedWindow.j7 (by decide) _ hkp150_rel
  rw [show start MixedWindow.j7 = 150 from rfl] at hkp150_pair
  have hmc8 : measurementCount (GateMirror.forward (Shadow7.fix8P 150 (Shadow7.sbP 150) ++ Shadow7.glueG3 150)) = 0 := rfl
  have hkpState : run (GateMirror.forward ((CRTBarrel.beforeReference 150 ++ Shadow7.leaveBarrel 150) ++
      (Shadow7.fix8P 150 (Shadow7.sbP 150) ++ Shadow7.glueG3 150))) [] s =
      run (GateMirror.forward (Shadow7.fix8P 150 (Shadow7.sbP 150) ++ Shadow7.glueG3 150)) [] uPreB := by
    simp only [uPreB, forward_app, run_append, run_take, List.drop_nil, List.take_nil]
  rw [hkpState] at hkp150_pair
  have hfk_eq : ∀ m', run (GateMirror.forward (Shadow7.fix8P 150 (Shadow7.sbP 150) ++ Shadow7.glueG3 150 ++
      KeptParity.placed 150)) m' uPreB = uFK := by
    intro m'
    rw [forward_app, run_append, hmc8, List.take_zero, List.drop_zero, hkp150_pair.1]
    simp only [uFK, Shadow7.moveKept, forward_app, run_append, hmc8, List.take_zero, List.drop_zero, List.take_nil,
      List.drop_nil]
  have hvFK_kp : CRTBarrel.LeaveSplice.Valid uPreB (Shadow7.fix8P 150 (Shadow7.sbP 150) ++ Shadow7.glueG3 150 ++
      KeptParity.placed 150) := by
    have hkp_p : Proper (KeptParity.placed 150) :=
      fun g hg => List.all_eq_true.mp (by decide +kernel : (KeptParity.placed 150).all proper = true) g hg
    have hkp_pl : (KeptParity.placed 150).all plainGate = true := by decide +kernel
    have hv8 := vFK.parts.1
    refine ⟨proper_append hv8.physical hkp_p, prepared_append _ _ _ hv8.prepared (by repeat' constructor),
      ready_append _ _ _ hv8.ready (ready_plain _ hkp_pl _)⟩
  have hvHead150 : CRTBarrel.LeaveSplice.Valid uPreB afterHead150 := by
    rw [ha150_eq]
    refine ⟨proper_append hvFK_kp.physical hvWT'.physical,
      prepared_append _ _ _ hvFK_kp.prepared (by rw [hfk_eq []]; exact hvWT'.prepared),
      ready_append _ _ _ hvFK_kp.ready (by rw [hfk_eq []]; exact hvWT'.ready)⟩
  have hstock_eq : run (GateMirror.forward ((CRTBarrel.beforeReference 150 ++ Shadow7.leaveBarrel 150) ++ afterHeadStock150)) [] s =
      run (GateMirror.forward (Shadow7.leaveHeadOps 150)) [] s := by
    have hhot := h.hot (by decide) (by decide) []
    have hdead := h.dead (by decide) (by decide) []
    rw [show start MixedWindow.j7 = 150 from rfl] at hhot hdead
    rw [hC_shape_150, hO_shape_150]
    have h16 : run (GateMirror.forward (Shadow7.moveA 150 ++ (rowGates (Shadow7.e0P 150 + 6) (Shadow7.moveRows 150) ++
        (Shadow7.moveB 150 ++ (Shadow7.moveKept16 150 ++ (wordGM 1614 (Shadow7.columnsP 150) ++ fixTail150)))))) [] s =
        run (GateMirror.forward (Shadow7.moveA 150 ++ (Shadow7.moveMux 150 ++ (Shadow7.moveB 150 ++
          (Shadow7.moveDig 150 ++ (wordGM 1614 (Shadow7.columnsP 150) ++ fixTail150)))))) [] s := by
      simp only [forward_app]
      rw [rowGates_forward, Shadow7.mux_forward, Shadow7.dig_forward]
      exact MoveChain.splice (Shadow7.e0P 150 + 6) (Shadow7.moveRows 150)
        (GateMirror.forward (Shadow7.moveA 150)) (GateMirror.forward (Shadow7.moveB 150))
        (GateMirror.forward (wordGM 1614 (Shadow7.columnsP 150) ++ fixTail150))
        (GateMirror.forward (Shadow7.moveKept16 150)) s [] _
        (Shadow7.apart_move (by decide) (by decide)) (Shadow7.lone_move 150)
        (Shadow7.stillB (by decide) (by decide)) (Shadow7.woven_move (by decide) (by decide)) hhot.1 hhot.2
    rw [← h16, Shadow7.moveKept16_split]
    simp only [forward_app, rowGates_forward, List.append_assoc, run_append, run_take, List.drop_nil]
    have hpre : run (GateMirror.forward (Shadow7.moveB 150)) []
        (run (MoveChain.rows (Shadow7.e0P 150 + 6) (Shadow7.moveRows 150)) []
          (run (GateMirror.forward (Shadow7.moveA 150)) [] s)) =
        MoveChain.clrAll (Shadow7.e0P 150 + 6) (Shadow7.moveRows 150)
          (run (GateMirror.forward (Shadow7.moveA 150 ++ (Shadow7.moveMux 150 ++ Shadow7.moveB 150))) [] s) := by
      have hp := Shadow7.prefix_rows (by decide) (by decide) s [] _ hhot.1 hhot.2
      simp only [forward_app, run_append, run_take, List.drop_nil] at hp
      have hr : run (GateMirror.forward (Shadow7.moveA 150 ++ (Shadow7.moveMux 150 ++ Shadow7.moveB 150))) [] s =
          run (GateMirror.forward (Shadow7.moveB 150)) []
            (run (GateMirror.forward (Shadow7.moveMux 150)) [] (run (GateMirror.forward (Shadow7.moveA 150)) [] s)) := by
        simp only [forward_app, run_append, run_take, List.drop_nil]
      rw [hr]; exact hp
    rw [hpre]
    have hti := Shadow7.tail_idle (s := 150) (by decide) (by decide)
      (run (GateMirror.forward (Shadow7.moveA 150 ++ (Shadow7.moveMux 150 ++ Shadow7.moveB 150))) [] s)
      [] [] hdead
    rw [hti]
  obtain ⟨sameB, _⟩ := CRTBarrel.LeaveCut.barrel_pair MixedWindow.j7 (by decide) (by decide)
    _ (CRTBarrel.LeaveCut.input (by decide) (by decide) h)
  rw [show start MixedWindow.j7 = 150 from rfl] at sameB
  refine ⟨hvHead150, fun m => ?_⟩
  simp only [run_append, run_take]
  rw [hb, sameB]
  have hpreRun : run (GateMirror.forward (Shadow7.leaveBarrel 150)) []
      (run (GateMirror.forward (CRTBarrel.beforeReference 150)) [] s) = uPreB := by
    simp only [uPreB, forward_app, run_append, run_take, List.drop_nil]
  rw [hpreRun, hvHead150.default_run, ha150_eq]
  rw [forward_app (Shadow7.fix8P 150 (Shadow7.sbP 150) ++ Shadow7.glueG3 150 ++ KeptParity.placed 150),
    run_append, run_take, List.drop_nil, hfk_eq [],
    forward_app (wordGM 1614 columnsP150), run_append, run_take, List.drop_nil]
  change run (GateMirror.forward fixTail150) [] (run (GateMirror.forward (wordGM 1614 columnsP150)) [] uFK) = _
  rw [hrunW []]
  change run (GateMirror.forward fixTail150) []
      (swapSt 364 984 (swapSt 365 985 (run (GateMirror.forward (wordGM 1614 (Shadow7.columnsP 150))) [] uFK))) = _
  rw [hc2.2 [], hc1.2 [], ← hstock_eq, haS_150]
  simp only [uFK, uPreB, forward_app, run_append, run_take, List.drop_nil]
  rfl

/-! ### Section 2: Tail Forward Semantics (`s = 150 -> 165`) -/

def smallA150 : List Wire := (List.range (lows150 - 1)).map (Shadow7.a0P 150 + ·)
def smallM150 : List Wire := (List.range (lows150 - 1)).map (Shadow7.b0P 150 + ·)
def smallC150 : List Wire := (List.range (lows150 - 1 - 1)).map (1559 + ·)

def borrowG4_150 : Program :=
  [.CX (Shadow7.a0P 150 - 1) 1557, .X 1557, .CCX (Shadow7.b0P 150 - 1) 1557 1558]

def releaseMaskP150 : Program :=
  GateMirror.forward [.pop (Shadow7.b0P 150 - 1) 1557 1558, .cx (Shadow7.a0P 150 - 1) 1557, .x 1557]

def lowRest150 : List Gate :=
  let L := lows150 - 1
  let bs := (List.range L).map (Shadow7.b0P 150 + ·)
  [.cx (Shadow7.a0P 150 - 1) 1557, .x 1557, .make (Shadow7.b0P 150 - 1) 1557 1558] ++
  ((List.range L).map fun i => .make 1556 (Shadow7.a0P 150 + i) (Shadow7.b0P 150 + i)) ++ xsG bs ++
  addG bs ((List.range (L - 1)).map (1559 + ·)) 1558 ++ xsG bs ++
  [.pop (Shadow7.b0P 150 - 1) 1557 1558, .cx (Shadow7.a0P 150 - 1) 1557, .x 1557]

def pendingPairs150 : List (Wire × Wire) :=
  let L := lows150
  let H := Shadow7.liveW 150 - L
  (List.range (H + 1)).map fun k =>
    (if k = 0 then Shadow7.a0P 150 + L - 2 else Shadow7.bankW 150 (L + k - 1), Shadow7.storeW 150 (k + 1))

def clearFlagPairs150 : List (Wire × Wire) :=
  (List.range lows150).map fun k => (Shadow7.b0P 150 - 1 + k, 1559 + k)

def low150 : List (Wire × Wire) :=
  (List.range lows150).map fun i => (Shadow7.a0P 150 - 1 + i, Shadow7.b0P 150 - 1 + i)

def head150Prog : Program :=
  GateMirror.forward (CRTBarrel.before 150) ++ CRTBarrel.barrel 150 false ++ GateMirror.forward afterHead150

def full150Prog : Program :=
  head150Prog ++ (borrowG4_150 ++ Companion.restore smallA150 smallM150 smallC150 1556 1558)

def beforeStore150Prog : Program :=
  full150Prog ++ (releaseMaskP150 ++ GateMirror.forward leaveStoreMapped150)

def storeMapped150Prog : Program :=
  beforeStore150Prog ++ GateMirror.forward leaveLowClose150

theorem lowStore150_parts :
    GateMirror.forward leaveLowStore150 =
      GateMirror.forward (Shadow7.lowSign 150) ++
      (borrowG4_150 ++ (Companion.restore smallA150 smallM150 smallC150 1556 1558 ++ releaseMaskP150)) := by
  have hc : GateMirror.forward ((List.range (lows150 - 1)).map
      fun i => Gate.make 1556 (Shadow7.a0P 150 + i) (Shadow7.b0P 150 + i)) =
      copyRegister (some 1556) smallA150 smallM150 := by
    rw [smallA150, smallM150, LeaveJ7.copy_map]; simp only [GateMirror.forward, List.map_map]; rfl
  simp only [leaveLowStore150, Shadow7.lowSign, forward_app, forward_addG, LeaveJ7.forward_xsG', hc,
    Companion.restore, HighBankUnit.sub, mappedSub, smallM150, smallC150, releaseMaskP150, borrowG4_150,
    List.append_assoc]
  rfl

theorem pending150_fst :
    pendingPairs150.map Prod.fst =
      (Shadow7.a0P 150 + lows150 - 2) ::
        (List.range (Shadow7.liveW 150 - lows150)).map (fun i => Shadow7.bankW 150 (lows150 + i)) := by
  simp only [pendingPairs150, List.map_map, Function.comp]
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Function.comp, if_pos, Nat.succ_ne_zero, if_false]
  congr 1

def shortFlagPairs150 : List (Wire × Wire) :=
  clearFlagPairs150.take smallM150.length

theorem clearFlag150_fst :
    shortFlagPairs150.map Prod.fst = (List.range (lows150 - 1)).map (Shadow7.b0P 150 - 1 + ·) := by
  rfl

theorem storeMapped150_parts :
    GateMirror.forward leaveStoreMapped150 =
      latch true none 1557 1558 pendingPairs150 ++
        ([.CCX 1556 1557 1558] ++ latch true none 1556 1558 shortFlagPairs150) := by
  have ch1 : GateMirror.forward (chainG (Shadow7.storeW 150)
      (fun i => if i = 0 then Shadow7.a0P 150 + lows150 - 2 else Shadow7.bankW 150 (lows150 + i - 1))
      [.cx (Shadow7.storeW 150 (Shadow7.liveW 150 - lows150 + 1)) 1557, .x 1557]
      0 (Shadow7.liveW 150 - lows150 + 1)) =
      PortalAnd.chain true none 1557 1558 pendingPairs150 := by
    rw [LeaveJ7.forward_chainG0, LeaveJ7.storeW_zero7]; rfl
  have ch2 : GateMirror.forward (chainG (fun i => (1558 + i : Wire)) (fun i => Shadow7.b0P 150 - 1 + i)
      [.cx (1558 + (lows150 - 1)) 1556, .x 1556] 0 (lows150 - 1)) =
      PortalAnd.chain true none 1556 1558 shortFlagPairs150 := by
    have h := LeaveJ7.forward_chainG0 (fun i => (1558 + i : Wire)) (fun i => Shadow7.b0P 150 - 1 + i) 1556 (lows150 - 1)
    have e : (List.range (lows150 - 1)).map (fun k => (Shadow7.b0P 150 - 1 + k, (1558 + (k + 1) : Wire))) =
        shortFlagPairs150 := by decide +kernel
    rw [← e]; exact h
  have fc (g : Gate) (gs : List Gate) : GateMirror.forward (g :: gs) = front g :: GateMirror.forward gs := rfl
  have fn : GateMirror.forward [] = [] := rfl
  simp only [leaveStoreMapped150, forward_app, LeaveJ7.forward_xsG', ch1, ch2, PortalAnd.latch, PortalAnd.digits,
    pending150_fst, clearFlag150_fst, fc, fn, front, GateMirror.erase, notRegister, List.map_cons, List.map_nil,
    List.map_append, List.reverse_cons, List.append_assoc, List.cons_append, List.singleton_append, List.nil_append,
    if_true, ↓reduceIte]

theorem lowClose150_parts :
    GateMirror.forward leaveLowClose150 =
      notRegister (LeaveJ7.history MixedWindow.j7) ++ RailPair.store 180 (Shadow7.e0P 150 + 5) low150 [] := by
  have e1 : GateMirror.forward ((List.range lows150).map
      fun i => Gate.cx (Shadow7.e0P 150 + 5) (Shadow7.b0P 150 - 1 + i)) =
      signComplement (Shadow7.e0P 150 + 5) (low150.map Prod.snd) := by
    simp only [GateMirror.forward, signComplement, low150, List.map_map]; rfl
  have e2 : GateMirror.forward ((List.range lows150).flatMap
      fun i => cswapG (150 + 30) (Shadow7.b0P 150 - 1 + i) (Shadow7.a0P 150 - 1 + i)) =
      exchange 180 low150 := by
    simp only [GateMirror.forward, exchange, low150, List.map_flatMap, List.flatMap_map]; rfl
  simp only [leaveLowClose150, forward_app, LeaveJ7.forward_xsG', e1, e2, RailPair.store, RailPair.transfer,
    List.flatMap_nil, List.nil_append, List.append_assoc, LeaveJ7.history]
  rfl

theorem close150_parts :
    GateMirror.forward leaveClose150To20 =
      GateMirror.forward (Shadow7.closeFlag 150) ++
        LeaveRelocation.program movesP150To20 := by
  unfold leaveClose150To20
  rw [forward_app]
  have hsw : ∀ ps : List (Wire × Wire), GateMirror.forward (swapsG ps) = LeaveRelocation.program ps := by
    intro ps; induction ps with
    | nil => rfl
    | cons p ps ih =>
      show GateMirror.forward ([.cx p.1 p.2, .cx p.2 p.1, .cx p.1 p.2] ++ swapsG ps) = _
      rw [forward_app, ih]; rfl
  rw [hsw]

theorem leave150To20_split :
    leave150To20 = storeMapped150Prog ++ GateMirror.forward leaveClose150To20 := by
  unfold leave150To20 storeMapped150Prog beforeStore150Prog full150Prog head150Prog
    leaveAfter150To20 afterHead150
  simp only [forward_app, List.append_assoc]
  rw [lowStore150_parts]
  simp only [List.append_assoc]

theorem small150_geom : Companion.Geometry smallA150 smallM150 smallC150 1556 1558 := by
  constructor <;> decide +kernel

theorem low150_geom : StoreGeometry 180 (Shadow7.e0P 150 + 5) low150 [] := by
  constructor <;> decide +kernel

theorem pending150_layout :
    (1557 :: (1558 : Wire) :: PortalAnd.sites pendingPairs150).Nodup := by
  have hg : Shadow7.sbP 150 = 173 ∧ Shadow7.a0P 150 = 355 ∧ Shadow7.b0P 150 = 960 ∧
      Shadow7.wpP 150 = 70 ∧ Shadow7.e0P 150 = 1747 ∧ Shadow7.liveW 150 = 84 ∧
      bTopP 150 = 1043 ∧ lows150 = 12 := by decide
  have hperm : (1557 :: (1558 : Wire) :: PortalAnd.sites pendingPairs150).Perm
      (1557 :: (1558 : Wire) :: (pendingPairs150.map Prod.fst ++ pendingPairs150.map Prod.snd)) :=
    List.Perm.cons _ (List.Perm.cons _ (LeaveJ7.sites_perm _))
  rw [hperm.nodup_iff]
  have hfst_nd : (pendingPairs150.map Prod.fst).Nodup := by
    rw [pending150_fst, List.nodup_cons]
    refine ⟨?_, List.Nodup.map_on (fun a ha b hb e => ?_) List.nodup_range⟩
    · intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
      have hbc := Shadow7.bank_cases (s := 150) (i := lows150 + i) (by decide) (by decide) (by omega)
      rcases hbc with ⟨_, eb⟩ | ⟨_, _, eb, _, _⟩ | ⟨_, eb, _⟩ <;> (unfold Wire at *; omega)
    · rw [List.mem_range] at ha hb
      have := Shadow7.bank_inj (s := 150) (by decide) (by decide) (by omega) (by omega) e
      omega
  have hsnd_nd : (pendingPairs150.map Prod.snd).Nodup := by
    simp only [pendingPairs150, List.map_map, Function.comp]
    refine List.Nodup.map_on (fun a ha b hb e => ?_) List.nodup_range
    simp only [Function.comp_apply] at e
    have h1 := Shadow7.storeW_cases (s := 150) (by decide) (by decide) (a + 1)
    have h2 := Shadow7.storeW_cases (s := 150) (by decide) (by decide) (b + 1)
    unfold Wire at *; omega
  have hfst_r : ∀ q ∈ pendingPairs150.map Prod.fst, (q : Nat) ≤ 1043 ∨ (1598 ≤ (q : Nat) ∧ (q : Nat) ≤ 1612) := by
    intro q hq; rw [pending150_fst, List.mem_cons] at hq
    rcases hq with rfl | hm
    · left; decide
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
      have hbc := Shadow7.bank_cases (s := 150) (i := lows150 + i) (by decide) (by decide) (by omega)
      rcases hbc with ⟨_, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _⟩
      · omega
      · left; unfold Wire at *; omega
      · right; unfold Wire at *; omega
  have hsnd_r : ∀ q ∈ pendingPairs150.map Prod.snd, (1559 ≤ (q : Nat) ∧ (q : Nat) ≤ 1597) ∨ 1613 ≤ (q : Nat) := by
    intro q hq; simp only [pendingPairs150, List.map_map, Function.comp, List.mem_map, List.mem_range] at hq
    obtain ⟨k, _, rfl⟩ := hq
    have hs := Shadow7.storeW_cases (s := 150) (by decide) (by decide) (k + 1)
    unfold Wire at *; omega
  have hdisj : ∀ a ∈ pendingPairs150.map Prod.fst, ∀ b ∈ pendingPairs150.map Prod.snd, a ≠ b := by
    intro a ha b hb eq; subst eq
    rcases hfst_r a ha with x | x <;> rcases hsnd_r a hb with y | y <;> unfold Wire at * <;> omega
  rw [List.nodup_cons, List.nodup_cons]
  refine ⟨?_, ?_, List.nodup_append.mpr ⟨hfst_nd, hsnd_nd, hdisj⟩⟩
  · intro hm; simp only [List.mem_cons, List.mem_append] at hm
    rcases hm with h | h | h
    · exact (by decide : (1557 : Wire) ≠ 1558) h
    · rcases hfst_r 1557 h with a | a <;> unfold Wire at * <;> omega
    · rcases hsnd_r 1557 h with a | a <;> unfold Wire at * <;> omega
  · intro hm; simp only [List.mem_append] at hm
    rcases hm with h | h
    · rcases hfst_r 1558 h with a | a <;> unfold Wire at * <;> omega
    · rcases hsnd_r 1558 h with a | a <;> unfold Wire at * <;> omega

def bankW150Lit (i : Nat) : Wire :=
  if i < 70 then 974 + i else 1598 + (i - 70)

theorem bankW150_lit (i : Nat) (h10 : 10 ≤ i) (hlt : i < 85) :
    Shadow7.bankW 150 i = bankW150Lit i := by
  have hg : Shadow7.sbP 150 = 173 ∧ Shadow7.b0P 150 = 960 ∧ Shadow7.wpP 150 = 70 ∧
      Shadow7.lowsP 150 = 10 ∧ Shadow7.liveW 150 = 84 ∧ bTopP 150 = 1043 := by decide
  have hbc := Shadow7.bank_cases (s := 150) (i := i) (by decide) (by decide) (by omega)
  unfold bankW150Lit
  rcases hbc with ⟨h1, _⟩ | ⟨h1, h2, eb, _, _⟩ | ⟨h1, eb, _⟩
  · omega
  · rw [if_pos (by omega)]; unfold Wire at *; omega
  · rw [if_neg (by omega)]; unfold Wire at *; omega

def bankPair150 (i : Nat) : Wire × Wire :=
  (if i < 58 then (986 + i : Wire) else (1598 + (i - 58) : Wire), (971 + i : Wire))

def flagPairs150 : List (Wire × Wire) :=
  [(1557, 1745), (1558, 1746), (1752, 1747), (1750, 1748), (1754, 1749), (1753, 1750)]

def movesP150Lit : List (Wire × Wire) :=
  (List.range 73).map bankPair150 ++ flagPairs150

theorem movesP150_eq : movesP150To20 = movesP150Lit := by
  have hg : wpP20 165 - 2 = 73 ∧ bTopP 165 = 1043 ∧ wpP20 165 = 75 ∧ lows150 = 12 ∧
      e0P20 165 = 1742 ∧ Shadow7.e0P 150 = 1747 := by decide
  unfold movesP150To20 movesP150Lit flagPairs150
  rw [hg.1]
  apply congrArg₂ List.append
  · refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [hg.2.2.2.1, bankW150_lit (12 + i) (by omega) (by omega)]
    unfold bankW150Lit bankPair150
    refine Prod.ext ?_ (by rw [hg.2.1, hg.2.2.1]; unfold Wire; omega)
    by_cases h57 : i < 58
    · rw [if_pos (by omega), if_pos h57]; unfold Wire; omega
    · rw [if_neg (by omega), if_neg h57]; unfold Wire; omega
  · rw [hg.2.2.2.2.1, hg.2.2.2.2.2]

theorem geom150_check :
    Companion.Geometry smallA150 smallM150 smallC150 1556 1558 ∧
    (1557 :: (1558 : Wire) :: PortalAnd.sites pendingPairs150).Nodup ∧
    (1556 :: (1558 : Wire) :: PortalAnd.sites clearFlagPairs150).Nodup ∧
    StoreGeometry 180 (Shadow7.e0P 150 + 5) low150 [] ∧
    (∀ p ∈ movesP150To20, p.1 ≠ p.2) ∧
    (∀ p ∈ pendingPairs150, (1559 ≤ (p.2 : Nat) ∧ (p.2 : Nat) ≤ 1597) ∨
      (1613 ≤ (p.2 : Nat) ∧ (p.2 : Nat) + 2 < Shadow7.e0P 150)) ∧
    (∀ p ∈ clearFlagPairs150, 1559 ≤ (p.2 : Nat) ∧ (p.2 : Nat) ≤ 1597) := by
  refine ⟨small150_geom, pending150_layout, by decide +kernel, low150_geom, ?_, ?_, by decide +kernel⟩
  · rw [movesP150_eq]; intro p hp; rw [movesP150Lit, List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hk
      unfold bankPair150; split_ifs <;> (unfold Wire; omega)
    · simp only [flagPairs150, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro p hp
    simp only [pendingPairs150, List.mem_map, List.mem_range] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    have hs := Shadow7.storeW_cases (s := 150) (by decide) (by decide) (k + 1)
    have hlt : k + 1 ≤ 73 := by
      have : Shadow7.liveW 150 = 84 ∧ lows150 = 12 := by decide
      omega
    have he : Shadow7.e0P 150 = 1747 := by decide
    rcases hs with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, _, e⟩
    · left; dsimp only; unfold Wire at *; omega
    · right; dsimp only; unfold Wire at *; omega
    · omega

theorem src150_bank_out (q : Wire)
    (hq : (q : Nat) < 971 ∨ (1043 < (q : Nat) ∧ (q : Nat) < 1598) ∨ 1612 < (q : Nat)) :
    LeaveRelocation.source ((List.range 73).map bankPair150) q = q := by
  apply LeaveRelocation.outside; intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hk
  unfold bankPair150; split_ifs <;> rcases hq with h | ⟨h1, h2⟩ | h <;> exact ⟨by unfold Wire at *; omega, by unfold Wire at *; omega⟩

theorem src150_flags_out (q : Wire) (hq : (q : Nat) < 1557) :
    LeaveRelocation.source flagPairs150 q = q := by
  apply LeaveRelocation.outside; intro p hp
  simp only [flagPairs150, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by unfold Wire at *; omega, by unfold Wire at *; omega⟩

theorem src150_bank_at (i : Nat) (hi : i < 73) :
    LeaveRelocation.source ((List.range 73).map bankPair150) (971 + i) = bankW150Lit (12 + i) := by
  have hsplit : List.range 73 = List.range i ++ (i :: (List.range (73 - (i + 1))).map (i + 1 + ·)) := by
    have h1 : 73 = i + (1 + (73 - (i + 1))) := by omega
    conv_lhs => rw [h1, List.range_add, List.range_add]
    simp [List.range_one, Nat.add_assoc]
  rw [hsplit, List.map_append, List.map_cons, LeaveRelocation.append]
  have hafter : LeaveRelocation.source ((List.map (i + 1 + ·) (List.range (73 - (i + 1)))).map bankPair150) (971 + i) = 971 + i := by
    apply LeaveRelocation.outside; intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hk; rw [List.mem_range] at hr
    unfold bankPair150; split_ifs <;> exact ⟨by unfold Wire; omega, by unfold Wire; omega⟩
  have hcons : LeaveRelocation.source (bankPair150 i :: (List.map (i + 1 + ·) (List.range (73 - (i + 1)))).map bankPair150) (971 + i) =
      bankW150Lit (12 + i) := by
    change LeaveRelocation.flip (bankPair150 i).1 (bankPair150 i).2
      (LeaveRelocation.source ((List.map (i + 1 + ·) (List.range (73 - (i + 1)))).map bankPair150) (971 + i)) = _
    rw [hafter]
    unfold LeaveRelocation.flip bankPair150 bankW150Lit
    dsimp only
    split_ifs <;> (unfold Wire at *; omega)
  rw [hcons]
  apply LeaveRelocation.outside; intro p hp
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hk
  unfold bankPair150 bankW150Lit
  by_cases hi57 : i < 58 <;> by_cases hk57 : k < 58
  · rw [if_pos (by omega), if_pos hk57]; exact ⟨by unfold Wire; omega, by unfold Wire; omega⟩
  · omega
  · rw [if_neg (by omega), if_pos hk57]; exact ⟨by unfold Wire; omega, by unfold Wire; omega⟩
  · rw [if_neg (by omega), if_neg hk57]; exact ⟨by unfold Wire; omega, by unfold Wire; omega⟩

theorem reloc150_lit :
    LeaveRelocation.source movesP150Lit 1745 = 1557 ∧
    LeaveRelocation.source movesP150Lit 1746 = 1558 ∧
    LeaveRelocation.source movesP150Lit 1747 = 1752 ∧
    LeaveRelocation.source movesP150Lit 1748 = 1750 ∧
    LeaveRelocation.source movesP150Lit 1749 = 1754 ∧
    LeaveRelocation.source movesP150Lit 1750 = 1753 ∧
    (∀ i : Fin 15, LeaveRelocation.source movesP150Lit (166 + i.val) = 166 + i.val) ∧
    (∀ i : Fin 12, LeaveRelocation.source movesP150Lit (354 + i.val) = 354 + i.val ∧
      LeaveRelocation.source movesP150Lit (959 + i.val) = 959 + i.val) ∧
    (∀ i : Fin 73,
      LeaveRelocation.source movesP150Lit (971 + i.val) = bankW150Lit (12 + i.val) ∧
      LeaveRelocation.source movesP150Lit (367 + i.val) = 367 + i.val) := by
  have hfl : LeaveRelocation.source flagPairs150 1745 = 1557 ∧
      LeaveRelocation.source flagPairs150 1746 = 1558 ∧
      LeaveRelocation.source flagPairs150 1747 = 1752 ∧
      LeaveRelocation.source flagPairs150 1748 = 1750 ∧
      LeaveRelocation.source flagPairs150 1749 = 1754 ∧
      LeaveRelocation.source flagPairs150 1750 = 1753 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [movesP150Lit, LeaveRelocation.append, hfl.1, src150_bank_out _ (by decide)]
  · rw [movesP150Lit, LeaveRelocation.append, hfl.2.1, src150_bank_out _ (by decide)]
  · rw [movesP150Lit, LeaveRelocation.append, hfl.2.2.1, src150_bank_out _ (by decide)]
  · rw [movesP150Lit, LeaveRelocation.append, hfl.2.2.2.1, src150_bank_out _ (by decide)]
  · rw [movesP150Lit, LeaveRelocation.append, hfl.2.2.2.2.1, src150_bank_out _ (by decide)]
  · rw [movesP150Lit, LeaveRelocation.append, hfl.2.2.2.2.2, src150_bank_out _ (by decide)]
  · intro i; rw [movesP150Lit, LeaveRelocation.append, src150_flags_out _ (by have := i.isLt; unfold Wire; omega),
      src150_bank_out _ (Or.inl (by have := i.isLt; unfold Wire; omega))]
  · intro i; constructor
    · rw [movesP150Lit, LeaveRelocation.append, src150_flags_out _ (by have := i.isLt; unfold Wire; omega),
        src150_bank_out _ (Or.inl (by have := i.isLt; unfold Wire; omega))]
    · rw [movesP150Lit, LeaveRelocation.append, src150_flags_out _ (by have := i.isLt; unfold Wire; omega),
        src150_bank_out _ (Or.inl (by have := i.isLt; unfold Wire; omega))]
  · intro i; constructor
    · rw [movesP150Lit, LeaveRelocation.append, src150_flags_out _ (by have := i.isLt; unfold Wire; omega)]
      exact src150_bank_at i.val i.isLt
    · rw [movesP150Lit, LeaveRelocation.append, src150_flags_out _ (by have := i.isLt; unfold Wire; omega),
        src150_bank_out _ (Or.inl (by have := i.isLt; unfold Wire; omega))]

theorem reloc150_check :
    LeaveRelocation.source movesP150To20 (e0P20 165 + 3) = 1557 ∧
    LeaveRelocation.source movesP150To20 (e0P20 165 + 4) = 1558 ∧
    LeaveRelocation.source movesP150To20 (e0P20 165 + 5) = Shadow7.e0P 150 + 5 ∧
    LeaveRelocation.source movesP150To20 (e0P20 165 + 6) = Shadow7.e0P 150 + 3 ∧
    LeaveRelocation.source movesP150To20 (e0P20 165 + 7) = Shadow7.e0P 150 + 7 ∧
    LeaveRelocation.source movesP150To20 (e0P20 165 + 8) = Shadow7.e0P 150 + 6 ∧
    (∀ i : Fin 15, LeaveRelocation.source movesP150To20 (166 + i.val) = 166 + i.val) ∧
    (∀ i : Fin 12, LeaveRelocation.source movesP150To20 (Shadow7.a0P 150 - 1 + i.val) = Shadow7.a0P 150 - 1 + i.val ∧
      LeaveRelocation.source movesP150To20 (Shadow7.b0P 150 - 1 + i.val) = Shadow7.b0P 150 - 1 + i.val) ∧
    (∀ i : Fin (wpP20 165 - 2),
      LeaveRelocation.source movesP150To20 (Shadow7.b0P 150 + lows150 - 1 + i.val) = Shadow7.bankW 150 (lows150 + i.val) ∧
      LeaveRelocation.source movesP150To20 (Shadow7.a0P 150 + lows150 + i.val) = Shadow7.a0P 150 + lows150 + i.val) := by
  rw [movesP150_eq]
  have hr := reloc150_lit
  refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
    hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, fun i => ?_⟩
  have h1 := hr.2.2.2.2.2.2.2.2 ⟨i.val, i.isLt⟩
  have hwp : wpP20 165 - 2 = 73 := by decide
  refine ⟨?_, h1.2⟩
  rw [show lows150 = 12 from rfl, bankW150_lit (12 + i.val) (by omega) (by have := i.isLt; omega)]
  exact h1.1

theorem nextFlag150_orientation (a : SkywalkNat.State) (sign : Nat) (bit : sign ≤ 1)
    (small : Shadow7.SmallIfFar 163 20 a) (hfar : Shadow.far 163 20 a) :
    (2 ^ 173 ≤ a.u - sign) ↔ (2 ^ 163 ≤ a.u) := by
  have hsm := small hfar
  have lower := (Nat.le_div_iff_mul_le (by unfold Shadow.limb; positivity : 0 < Shadow.limb 163 20)).mp hfar
  unfold Shadow.limb at lower
  have p2 : (2 : Nat) ^ (163 + 20) = 2 ^ 20 * 2 ^ 163 := by rw [← Nat.pow_add, Nat.add_comm]
  have p1 : (2 : Nat) ^ 173 = 1024 * 2 ^ 163 := by
    rw [show (173 : Nat) = 163 + 10 by decide, Nat.pow_add, Nat.mul_comm]
  rw [p2] at lower; rw [p1]
  generalize (2 : Nat) ^ 163 = P at *
  constructor <;> intro h <;> omega

theorem nextFlag150_boundShort (a : SkywalkNat.State) (sign : Nat)
    (near : ¬ far 163 20 a) :
    a.u - sign < (2 * 2 ^ 173) * 2 ^ (smallM150.length - 1) := by
  have limit := (Nat.div_lt_iff_lt_mul (by unfold limb; positivity : 0 < limb 163 20)).mp
    (Nat.lt_of_not_ge near)
  have size : (2 * 2 ^ 173) * 2 ^ (smallM150.length - 1) = 2 * limb 163 20 := by
    rw [show smallM150.length - 1 = 10 from rfl, Nat.mul_assoc, ← Nat.pow_add]
    rfl
  rw [size]
  omega

theorem bankW150_ne_swap :
    ∀ k : Fin (Shadow7.wpP 150 + 15), 12 ≤ k.val →
      (Shadow7.bankW 150 k.val : Wire) ≠ 364 ∧ (Shadow7.bankW 150 k.val : Wire) ≠ 984 ∧
      (Shadow7.bankW 150 k.val : Wire) ≠ 365 ∧ (Shadow7.bankW 150 k.val : Wire) ≠ 985 := by
  intro k h12
  rw [bankW150_lit k.val (by omega) k.isLt]
  unfold bankW150Lit; split_ifs <;> refine ⟨by unfold Wire; omega, by unfold Wire; omega, by unfold Wire; omega, by unfold Wire; omega⟩

theorem bankW150_ne_store :
    ∀ r : Fin 72, (Shadow7.bankW 150 (12 + r.val) : Wire) ≠ 1557 ∧
      (Shadow7.bankW 150 (12 + r.val) : Wire) ≠ 1558 ∧
      Shadow7.bankW 150 (12 + r.val) ∉ smallM150 := by
  intro r
  rw [bankW150_lit (12 + r.val) (by omega) (by omega)]
  unfold bankW150Lit
  have hnotM (q : Wire) (hq : 986 ≤ (q : Nat)) : q ∉ smallM150 := by
    intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
    have hb : Shadow7.b0P 150 = 960 ∧ lows150 = 12 := by decide
    unfold Wire at *; omega
  split_ifs <;> refine ⟨by unfold Wire; omega, by unfold Wire; omega, hnotM _ (by unfold Wire; omega)⟩

theorem events150_away :
    ∀ w ∈ [Shadow7.e0P 150 + 3, Shadow7.e0P 150 + 4, Shadow7.e0P 150 + 6, Shadow7.e0P 150 + 7] ++
      (LeaveJ7.Close.events MixedWindow.j7).flatMap (fun p => [p.1, p.2]),
      w ≠ 364 ∧ w ≠ 984 ∧ w ≠ 365 ∧ w ≠ 985 ∧ w ∉ RailPair.sites low150 ∧
      w ∉ LeaveJ7.history MixedWindow.j7 ∧ w ∉ smallM150 ∧ w ≠ 1557 ∧ w ≠ 1558 ∧
      w ∉ RailPair.sites (LeaveJ7.Close.low MixedWindow.j7) ∧ w ∉ LeaveJ7.smallM MixedWindow.j7 := by
  decide +kernel

theorem bankW150_away :
    ∀ k : Fin (wpP20 165 - 2),
      (Shadow7.bankW 150 (lows150 + k.val) : Wire) ≠ Shadow7.e0P 150 + 4 ∧
      Shadow7.bankW 150 (lows150 + k.val) ∉ RailPair.sites low150 ∧
      Shadow7.bankW 150 (lows150 + k.val) ∉ LeaveJ7.history MixedWindow.j7 ∧
      (Shadow7.bankW 150 (lows150 + k.val) : Wire) ≠ 1556 ∧
      (Shadow7.bankW 150 (lows150 + k.val) : Wire) ≠ 1557 ∧
      (Shadow7.bankW 150 (lows150 + k.val) : Wire) ≠ 1558 ∧
      Shadow7.bankW 150 (lows150 + k.val) ∉ smallM150 := by
  intro k
  have hg : wpP20 165 - 2 = 73 ∧ lows150 = 12 ∧ Shadow7.e0P 150 = 1747 ∧
      Shadow7.a0P 150 = 355 ∧ Shadow7.b0P 150 = 960 := by decide
  rw [hg.2.1, bankW150_lit (12 + k.val) (by omega) (by omega)]
  have hr : 986 ≤ (bankW150Lit (12 + k.val) : Nat) ∧ (bankW150Lit (12 + k.val) : Nat) ≤ 1043 ∨
      (1598 ≤ (bankW150Lit (12 + k.val) : Nat) ∧ (bankW150Lit (12 + k.val) : Nat) ≤ 1612) := by
    unfold bankW150Lit; split_ifs <;> [left; right] <;> (unfold Wire; omega)
  have hnotL : bankW150Lit (12 + k.val) ∉ RailPair.sites low150 := by
    intro hm; obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hm
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hq with hq | hq <;> (unfold Wire at *; omega)
  have hnotH : bankW150Lit (12 + k.val) ∉ LeaveJ7.history MixedWindow.j7 := by
    intro hm; unfold LeaveJ7.history at hm; rw [show start MixedWindow.j7 = 150 from rfl] at hm
    obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
    rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> (unfold Wire at *; omega)
  have hnotM : bankW150Lit (12 + k.val) ∉ smallM150 := by
    intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
    rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> (unfold Wire at *; omega)
  refine ⟨by rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> (unfold Wire at *; omega), hnotL, hnotH,
    by rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> (unfold Wire at *; omega),
    by rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> (unfold Wire at *; omega),
    by rcases hr with ⟨_, _⟩ | ⟨_, _⟩ <;> (unfold Wire at *; omega), hnotM⟩

theorem not_mem_smallM150 (q : Wire) (hq : (q : Nat) < 960 ∨ 972 ≤ (q : Nat)) :
    q ∉ smallM150 := by
  intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
  have hg : Shadow7.b0P 150 = 960 ∧ lows150 = 12 := by decide
  unfold Wire at *; omega

theorem swap2St_other (q : Nat) (h1 : q ≠ 364) (h2 : q ≠ 984)
    (h3 : q ≠ 365) (h4 : q ≠ 985) (u : State) :
    (swap2St u).basis q = u.basis q :=
  swap2_other h1 h2 h3 h4 u.basis

theorem releaseMaskP150_eq :
    releaseMaskP150 = [.measureX 1558 [] [.CZ (Shadow7.b0P 150 - 1) 1557],
      .CX (Shadow7.a0P 150 - 1) 1557, .X 1557] := rfl

theorem borrowG4_150_phase (t : State) : (run borrowG4_150 [] t).phase = t.phase := by
  simp [borrowG4_150, run]

theorem borrowG4_150_keep (t : State) (q : Wire) (n7 : q ≠ 1557) (n8 : q ≠ 1558) :
    (run borrowG4_150 [] t).basis q = t.basis q := by
  simp [borrowG4_150, run, writeBit, Function.update_apply, n7, n8]

theorem borrowG4_150_57 (t : State) (h57 : t.basis 1557 = false) :
    (run borrowG4_150 [] t).basis 1557 = !t.basis (Shadow7.a0P 150 - 1) := by
  have na : (Shadow7.a0P 150 - 1 : Wire) ≠ 1557 := by decide
  simp [borrowG4_150, run, writeBit, Function.update_apply, na, na.symm, h57]

theorem borrowG4_150_58 (t : State) (h57 : t.basis 1557 = false) (h58 : t.basis 1558 = false) :
    (run borrowG4_150 [] t).basis 1558 = (t.basis (Shadow7.b0P 150 - 1) && !t.basis (Shadow7.a0P 150 - 1)) := by
  have na : (Shadow7.a0P 150 - 1 : Wire) ≠ 1557 ∧ (Shadow7.a0P 150 - 1 : Wire) ≠ 1558 := by decide
  have nb : (Shadow7.b0P 150 - 1 : Wire) ≠ 1557 ∧ (Shadow7.b0P 150 - 1 : Wire) ≠ 1558 := by decide
  simp [borrowG4_150, run, writeBit, Function.update_apply, na.1, na.2, nb.1, nb.2, na.1.symm, na.2.symm,
    nb.1.symm, nb.2.symm, h57, h58]

theorem F150_eq (z : SkywalkNat.State) :
    LeaveJ7.TrueMiddle.F MixedWindow.j7 z = ((step^[15] z).u + (step^[15] z).v) / 2 ^ 173 := by
  unfold LeaveJ7.TrueMiddle.F HighBankSum.total
  rw [show Shadow7.sbP (start MixedWindow.j7) = 173 by decide]

theorem scan150_sites_lt :
    ∀ q ∈ RailPair.sites (LeaveJ7.scanPairs MixedWindow.j7), q < 976 := by
  decide +kernel

section Forward150

attribute [local irreducible] run SkywalkNat.step Shadow.far CRTBarrel.barrel GateMirror.forward
  head150Prog full150Prog beforeStore150Prog storeMapped150Prog leave150To20
  Shadow7.leaveHeadOps Shadow7.fix0P leaveFix1
  leaveStoreMapped150 leaveLowClose150 leaveClose150To20 afterHead150 lowRest150
  Companion.restore releaseMaskP150 PortalAnd.latch RailPair.store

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

theorem beforeStore150_result (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : LeaveJ7.Admission.Inputs MixedWindow.j7 s z g0 s0)
    (nextSmall20 : Shadow7.SmallIfFar 163 20 (step^[15] z)) :
    let a := step^[15] z
    let u := LeaveJ7.Admission.flags z g0 s0
    let sign := PortalValues.negative u.2 a.u
    let mag := a.u - sign.toNat
    let next := decide (Shadow.far 163 20 a)
    let bs := run beforeStore150Prog m s
    bs.phase = s.phase ∧
    bs.basis 1556 = false ∧
    bs.basis 1557 = next ∧
    bs.basis 1558 = (next && decide (2 ^ 163 ≤ a.u)) ∧
    bs.basis (Shadow7.e0P 150 + 5) = sign ∧
    (∀ q ∈ LeaveJ7.history MixedWindow.j7, bs.basis q = !s.basis q) ∧
    (∀ i : Fin 12,
      bs.basis (Shadow7.a0P 150 - 1 + i.val) = (a.u + a.v).testBit (173 + i.val) ∧
      bs.basis (Shadow7.b0P 150 - 1 + i.val) = mag.testBit (173 + i.val)) ∧
    (∀ i : Fin (wpP20 165 - 2),
      (run head150Prog m s).basis (Shadow7.bankW 150 (lows150 + i.val)) =
        (LeaveJ7.TrueMiddle.F MixedWindow.j7 z).testBit (lows150 + i.val)) ∧
    (∀ q : Nat, q ≠ 1556 → q ≠ 1557 → q ≠ 1558 → q ∉ smallM150 →
      bs.basis q = (run head150Prog m s).basis q) ∧
    (∀ q : Nat, q ≠ 364 → q ≠ 984 → q ≠ 365 → q ≠ 985 →
      (run head150Prog m s).basis q = (run (GateMirror.forward (Shadow7.leaveHeadOps 150)) [] s).basis q) := by
  let a := step^[15] z
  let u := LeaveJ7.Admission.flags z g0 s0
  let sign := PortalValues.negative u.2 a.u
  let mag := a.u - sign.toNat
  have hi : MixedWindow.j7.val ≤ 24 := by decide
  have par := LeaveJ7.RecordedParity.result MixedWindow.j7 (by decide) hi s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have mode : LeaveSelector.actualMode (Shadow7.sbP (start MixedWindow.j7)) z =
      LeaveSelector.farMode (s.basis (Shadow7.e0P (start MixedWindow.j7) + 3))
        (s.basis (Shadow7.e0P (start MixedWindow.j7) + 4)) z.u := by
    rw [h.far, h.side]; exact LeaveTraceHistory.flags _ _
  have ev := LeaveJ7.RecordedEvents.result MixedWindow.j7 (by decide) hi s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have gflag := LeaveJ7.RecordedEvents.glueFlag MixedWindow.j7 (by decide) hi s z g0 s0 ⟨h.farSmall, h.endSmall⟩
    h.odd h.record h.far h.side
  have hfront := LeaveJ7.entry_core MixedWindow.j7 (by decide) hi s [] z u.1 u.2 ⟨h.farSmall, h.endSmall⟩
    h.ready h.fresh h.scratch h.temp
    (Shadow.far (Shadow7.sbP (start MixedWindow.j7)) 15 z ∧
      LeaveShadowRails.farKey (Shadow7.sbP (start MixedWindow.j7)) z = 0)
    (LeaveJ7.glueBound MixedWindow.j7 z u.2 ⟨h.farSmall, h.endSmall⟩) gflag
  have hrouted := LeaveJ7.full_routed MixedWindow.j7 (by decide) hi s [] z u.1 u.2 ⟨h.farSmall, h.endSmall⟩
    h.ready h.fresh h.scratch h.temp h.odd h.room h.clean h.padding h.bank h.zero par mode ev.2 gflag
  have hbm1 := LeaveJ7.full_bm1 MixedWindow.j7 (by decide) hi s [] z u.1 u.2 ⟨h.farSmall, h.endSmall⟩
    h.ready h.fresh h.scratch h.temp h.odd h.room h.clean h.padding h.bank h.zero par mode ev.2 gflag
  have hpar0 := LeaveJ7.entry_parity MixedWindow.j7 (by decide) hi s []
  have hck := LeaveJ7.CoreCheckpoint.result MixedWindow.j7 (by decide) hi s [] z u.1 u.2 ⟨h.farSmall, h.endSmall⟩
    h.ready h.fresh h.scratch h.temp h.odd h.room h.clean h.padding h.bank h.zero par mode ev.2 gflag
  have hck_prog : LeaveJ7.CoreCheckpoint.program MixedWindow.j7 = GateMirror.forward (Shadow7.leaveHeadOps 150) := rfl
  dsimp only at hck
  rw [hck_prog] at hck
  dsimp only at hfront hrouted
  rw [List.drop_nil] at hrouted hbm1
  rw [show start MixedWindow.j7 = 150 from rfl] at hfront hrouted hbm1 hpar0
  have hsb : Shadow7.sbP 150 = 173 := by decide
  have ha0 : Shadow7.a0P 150 = 355 := by decide
  have hb0 : Shadow7.b0P 150 = 960 := by decide
  have hwp : Shadow7.wpP 150 = 70 := by decide
  have he0 : Shadow7.e0P 150 = 1747 := by decide
  have hlows : Shadow7.lowsP 150 = 10 := by decide
  have hwp20 : wpP20 165 = 75 := by decide
  have hlow12 : lows150 = 12 := by decide
  rw [hsb] at hfront hrouted hbm1
  -- the stock head state and the transition head state
  let E := run (GateMirror.forward (LeaveJ7.entryOps 150)) [] s
  let U := run (GateMirror.forward (LeaveJ7.bodyOps MixedWindow.j7)) [] E
  have hst_eq : run (GateMirror.forward (Shadow7.leaveHeadOps 150)) [] s = U := by
    rw [show Shadow7.leaveHeadOps 150 = LeaveJ7.entryOps 150 ++ LeaveJ7.bodyOps MixedWindow.j7 from
        (LeaveJ7.head_eq MixedWindow.j7).symm, forward_app, run_append, run_take, List.drop_nil]
  let hst := run head150Prog m s
  have hhst_eq : hst = swap2St U := by
    show run head150Prog m s = _; unfold head150Prog; rw [← hst_eq]; exact (leaveMove150_head_eq s z g0 s0 h).2 m
  have hst_ph : hst.phase = s.phase := by rw [hhst_eq]; exact hrouted.1.trans hfront.1
  have hst_basis (q : Nat) (h1 : q ≠ 364) (h2 : q ≠ 984) (h3 : q ≠ 365) (h4 : q ≠ 985) :
      hst.basis q = U.basis q := by
    rw [hhst_eq]; exact swap2St_other q h1 h2 h3 h4 _
  have keepE (q : Nat) (hm : ¬ LeaveJ7.midT MixedWindow.j7 q) : U.basis q = E.basis q :=
    LeaveReadoutFrame.preserved _ _ _ _ (fun hit => hm (LeaveJ7.body_dest MixedWindow.j7 (by decide) hi q hit))
  have hF_low : ∀ (i : Nat), i < 12 →
      hst.basis (Shadow7.a0P 150 - 1 + i) = (LeaveJ7.TrueMiddle.F MixedWindow.j7 z).testBit i := by
    intro i hi'
    by_cases h10 : i < 10
    · rw [hst_basis (Shadow7.a0P 150 - 1 + i) (by rw [ha0]; omega) (by rw [ha0]; omega)
          (by rw [ha0]; omega) (by rw [ha0]; omega)]
      have hr := hrouted.2.1 i (by rw [hwp]; omega)
      unfold LeaveJ7.live at hr
      rw [show start MixedWindow.j7 = 150 from rfl, if_pos (by rw [hlows]; omega)] at hr
      exact hr
    · have hi'' : i = 10 ∨ i = 11 := by omega
      rcases hi'' with rfl | rfl
      · have hr := hrouted.2.1 10 (by rw [hwp]; decide)
        unfold LeaveJ7.live at hr
        rw [show start MixedWindow.j7 = 150 from rfl, if_neg (by rw [hlows]; decide)] at hr
        have hb10 : Shadow7.bankW 150 10 = 984 := by decide
        have ha10 : (Shadow7.a0P 150 - 1 + 10 : Wire) = 364 := by decide
        rw [hb10] at hr
        rw [hhst_eq, ha10, show (swap2St U).basis 364 = U.basis 984 by simp [swap2St, swap2, swap1]]
        exact hr
      · have hr := hrouted.2.1 11 (by rw [hwp]; decide)
        unfold LeaveJ7.live at hr
        rw [show start MixedWindow.j7 = 150 from rfl, if_neg (by rw [hlows]; decide)] at hr
        have hb11 : Shadow7.bankW 150 11 = 985 := by decide
        have ha11 : (Shadow7.a0P 150 - 1 + 11 : Wire) = 365 := by decide
        rw [hb11] at hr
        rw [hhst_eq, ha11, show (swap2St U).basis 365 = U.basis 985 by simp [swap2St, swap2, swap1]]
        exact hr
  have hF_hi : ∀ i, 12 ≤ i → i < Shadow7.wpP 150 + 15 →
      hst.basis (Shadow7.bankW 150 i) = (LeaveJ7.TrueMiddle.F MixedWindow.j7 z).testBit i := by
    intro i h12 hlt
    have hne := bankW150_ne_swap ⟨i, hlt⟩ h12
    rw [hst_basis _ hne.1 hne.2.1 hne.2.2.1 hne.2.2.2]
    have hr := hrouted.2.1 i hlt
    unfold LeaveJ7.live at hr
    rw [show start MixedWindow.j7 = 150 from rfl, if_neg (by rw [hlows]; omega)] at hr
    exact hr
  have h56E : E.basis 1556 = decide (2 ^ 173 ≤ mag) := by
    have ch := LeaveRestoreTruth.truth_shadow7 173 z h.farSmall u.2
    dsimp only at ch
    show E.basis 1556 = decide (2 ^ 173 ≤ (step^[15] z).u - (PortalValues.negative u.2 (step^[15] z).u).toNat)
    rw [hfront.2.2.2.1, ch.1, ← ch.2.1]; simp
  have h56 : hst.basis 1556 = decide (2 ^ 173 ≤ mag) := by
    rw [hst_basis 1556 (by decide) (by decide) (by decide) (by decide),
      keepE 1556 (by unfold LeaveJ7.midT LeaveJ7.workT; decide)]
    exact h56E
  have h57 : hst.basis 1557 = false := by
    rw [hst_basis 1557 (by decide) (by decide) (by decide) (by decide),
      keepE 1557 (by unfold LeaveJ7.midT LeaveJ7.workT; decide)]
    exact hfront.2.2.2.2.1.1
  have h58 : hst.basis 1558 = false := by
    rw [hst_basis 1558 (by decide) (by decide) (by decide) (by decide),
      keepE 1558 (by unfold LeaveJ7.midT LeaveJ7.workT; decide)]
    exact hfront.2.2.2.2.1.2
  have hbB : hst.basis (Shadow7.b0P 150 - 1) = (mag / 2 ^ 173).testBit 0 := by
    rw [hst_basis _ (by rw [hb0]; decide) (by rw [hb0]; decide) (by rw [hb0]; decide) (by rw [hb0]; decide)]
    exact hbm1
  have hbA : hst.basis (Shadow7.a0P 150 - 1) = ((a.u + a.v) / 2 ^ 173).testBit 0 := by
    have e0 := hF_low 0 (by decide); rw [Nat.add_zero] at e0; rw [e0, F150_eq]
  have hret : ∀ i : Fin 39, hst.basis (1559 + i.val) = false := by
    intro i
    rw [hst_basis _ (by omega) (by omega) (by omega) (by omega)]
    exact hrouted.2.2.2.1 i
  have hM0 : regValue smallM150 hst.basis = 0 := by
    rw [regValue_zero]; intro q hq
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hq; rw [List.mem_range, hlow12] at hi'
    rw [hst_basis _ (by rw [hb0]; omega) (by rw [hb0]; omega) (by rw [hb0]; omega) (by rw [hb0]; omega),
      keepE _ (by unfold LeaveJ7.midT LeaveJ7.workT; rw [show start MixedWindow.j7 = 150 from rfl, ha0, hb0, he0]; omega)]
    exact (regValue_zero _ _).mp hfront.2.1 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
  have hhst_def : run head150Prog m s = hst := rfl
  clear_value hst
  -- borrow G4 and the eleven-bit restore
  let m1 := m.drop (measurementCount head150Prog)
  have hmcG : measurementCount borrowG4_150 = 0 := rfl
  let g := run borrowG4_150 [] hst
  have hg_run : run borrowG4_150 m1 hst = g := by
    rw [← run_take, hmcG, List.take_zero]
  have na : (Shadow7.a0P 150 - 1 : Wire) ≠ 1557 ∧ (Shadow7.a0P 150 - 1 : Wire) ≠ 1558 := by decide
  have nb : (Shadow7.b0P 150 - 1 : Wire) ≠ 1557 ∧ (Shadow7.b0P 150 - 1 : Wire) ≠ 1558 := by decide
  have gph : g.phase = hst.phase := borrowG4_150_phase hst
  have gq (q : Nat) (n7 : q ≠ 1557) (n8 : q ≠ 1558) : g.basis q = hst.basis q := borrowG4_150_keep hst q n7 n8
  have g57 : g.basis 1557 = !hst.basis (Shadow7.a0P 150 - 1) := borrowG4_150_57 hst h57
  have g58 : g.basis 1558 = (hst.basis (Shadow7.b0P 150 - 1) && !hst.basis (Shadow7.a0P 150 - 1)) :=
    borrowG4_150_58 hst h57 h58
  have gClean : ∀ q ∈ smallC150, g.basis q = false := by
    intro q hq; obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hq; rw [List.mem_range, hlow12] at hi'
    rw [gq (1559 + i) (by omega) (by omega)]; exact hret ⟨i, by omega⟩
  have gM0 : regValue smallM150 g.basis = 0 := by
    rw [← hM0]; apply (regValue_eq_iff _ _ _).mpr; intro q hq
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hq; rw [List.mem_range, hlow12] at hi'
    exact gq _ (by rw [hb0]; omega) (by rw [hb0]; omega)
  let m2 := m1.drop (measurementCount borrowG4_150)
  have hrest := Companion.write smallA150 smallM150 smallC150 1556 1558 geom150_check.1 g m2 gClean gM0
  have hfull_eq : run full150Prog m s = run (Companion.restore smallA150 smallM150 smallC150 1556 1558) m2 g := by
    rw [show full150Prog = head150Prog ++ (borrowG4_150 ++ Companion.restore smallA150 smallM150 smallC150 1556 1558)
      by unfold full150Prog; rfl, run_append, run_take, run_append, run_take, hhst_def]
    show run (Companion.restore smallA150 smallM150 smallC150 1556 1558) m2 (run borrowG4_150 m1 hst) = _
    rw [hg_run]
  have hmag_smallM : regValue smallM150 (run full150Prog m s).basis = (mag / 2 ^ 174) % 2 ^ 11 := by
    have gLatch : g.basis 1556 = decide (2 ^ 173 ≤ mag) := by rw [gq 1556 (by decide) (by decide)]; exact h56
    have gBorrow : (g.basis 1558).toNat = LeaveCompanion.upperBorrow (2 ^ 173) a.u a.v sign.toNat := by
      rw [g58, hbB, hbA, LeaveShadowRails.borrow_bits _ _ _ _ (Nat.two_pow_pos _), Nat.testBit_zero, Nat.testBit_zero]
      show (decide ((((step^[15] z).u - (PortalValues.negative u.2 (step^[15] z).u).toNat) / 2 ^ 173) % 2 = 1) &&
          !decide ((((step^[15] z).u + (step^[15] z).v) / 2 ^ 173) % 2 = 1)).toNat =
        if (((step^[15] z).u - (PortalValues.negative u.2 (step^[15] z).u).toNat) / 2 ^ 173) % 2 = 1 ∧
          (((step^[15] z).u + (step^[15] z).v) / 2 ^ 173) % 2 = 0 then 1 else 0
      generalize (((step^[15] z).u - (PortalValues.negative u.2 (step^[15] z).u).toNat) / 2 ^ 173) = X
      generalize (((step^[15] z).u + (step^[15] z).v) / 2 ^ 173) = S
      rcases Nat.mod_two_eq_zero_or_one X with p1 | p1 <;> rcases Nat.mod_two_eq_zero_or_one S with p2 | p2 <;>
        simp [p1, p2]
    have gReg : regValue smallA150 g.basis = ((a.u + a.v) / 2 ^ 174) % 2 ^ 11 := by
      have hv := EnterProof.value_of_bits smallA150 g.basis (LeaveJ7.TrueMiddle.F MixedWindow.j7 z / 2) (by
        intro i hi'
        have hlen : smallA150.length = 11 := rfl
        rw [hlen] at hi'
        have hg' : smallA150.getD i 0 = Shadow7.a0P 150 - 1 + (i + 1) := by
          simp only [smallA150, lows150, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range (show i < 12 - 1 by omega), Option.map_some, Option.getD_some]
          show (Shadow7.a0P 150 + i : Nat) = Shadow7.a0P 150 - 1 + (i + 1)
          rw [ha0]; omega
        rw [hg', gq (Shadow7.a0P 150 - 1 + (i + 1)) (by rw [ha0]; omega) (by rw [ha0]; omega),
          hF_low (i + 1) (by omega), Nat.testBit_div_two])
      have hlen : smallA150.length = 11 := rfl
      rw [hlen] at hv
      rw [hv, F150_eq, Nat.div_div_eq_div_mul, ← pow_succ]
    rw [hfull_eq, hrest.2.2, show smallM150.length = 11 from rfl, gReg, gBorrow]
    simp only [copyValue, gLatch, decide_eq_true_eq]
    have hrt := LeaveRestoreTruth.restored_shadow7 173 11 z h.endSmall u.2
    dsimp only at hrt
    exact hrt
  have hfull_keep (q : Nat) (n7 : q ≠ 1557) (n8 : q ≠ 1558) (hM : q ∉ smallM150) :
      (run full150Prog m s).basis q = hst.basis q := by
    rw [hfull_eq, hrest.2.1 q hM, gq q n7 n8]
  have hnotA : (Shadow7.a0P 150 - 1 : Wire) ∉ smallM150 := by decide
  have hnotB : (Shadow7.b0P 150 - 1 : Wire) ∉ smallM150 := by decide
  have hfull_1557 : (run full150Prog m s).basis 1557 = !(run full150Prog m s).basis (Shadow7.a0P 150 - 1) := by
    rw [hfull_eq, hrest.2.1 _ (by decide), hrest.2.1 _ hnotA, g57, gq _ na.1 na.2]
  have hfull_1558 : (run full150Prog m s).basis 1558 =
      ((run full150Prog m s).basis (Shadow7.b0P 150 - 1) && (run full150Prog m s).basis 1557) := by
    rw [hfull_1557, hfull_eq, hrest.2.1 _ (by decide), hrest.2.1 _ hnotB, hrest.2.1 _ hnotA, g58,
      gq _ nb.1 nb.2, gq _ na.1 na.2]
  have hfull_ph : (run full150Prog m s).phase = s.phase := by
    rw [hfull_eq, hrest.1, gph, hst_ph]
  -- release the mask
  let nRel := m.drop (measurementCount full150Prog)
  let uRel := run releaseMaskP150 nRel (run full150Prog m s)
  have huRel : uRel = ⟨(run full150Prog m s).phase,
      writeBit (writeBit (run full150Prog m s).basis 1557 false) 1558 false⟩ := by
    dsimp only [uRel]; rw [releaseMaskP150_eq]
    exact LeaveJ7.release_ok MixedWindow.j7 (by decide) hi (run full150Prog m s) nRel hfull_1557 hfull_1558
  have hrel_keep (q : Nat) (h7 : q ≠ 1557) (h8 : q ≠ 1558) : uRel.basis q = (run full150Prog m s).basis q := by
    rw [huRel]; simp [writeBit, h7, h8]
  let nSM := nRel.drop (measurementCount releaseMaskP150)
  have hclean_pen : ∀ p ∈ pendingPairs150, uRel.basis p.2 = false := by
    clear hmag_smallM hrest
    rintro ⟨pa, q⟩ hp
    have hr := geom150_check.2.2.2.2.2.1 (pa, q) hp
    dsimp only at hr ⊢
    unfold Wire at *
    have hq_r : (1559 ≤ q ∧ q ≤ 1597) ∨ (1613 ≤ q ∧ q + 2 < 1747) := by
      rcases hr with ⟨lo, hi'⟩ | ⟨lo, hi'⟩
      · exact Or.inl ⟨lo, hi'⟩
      · rw [he0] at hi'; exact Or.inr ⟨lo, hi'⟩
    have hq7 : q ≠ 1557 ∧ q ≠ 1558 ∧ 972 ≤ q := by rcases hq_r with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hnotM : q ∉ smallM150 := not_mem_smallM150 q (Or.inr hq7.2.2)
    rw [hrel_keep q hq7.1 hq7.2.1, hfull_keep q hq7.1 hq7.2.1 hnotM]
    rcases hq_r with ⟨lo, hi'⟩ | ⟨lo, hi'⟩
    · rw [show q = 1559 + (q - 1559) by omega]
      exact hret ⟨q - 1559, by omega⟩
    · have e1 : q ∉ (1556 : Wire) :: (1557 : Wire) :: (1558 : Wire) :: LeaveJ7.fullM MixedWindow.j7 := by
        simp only [List.mem_cons, not_or]
        refine ⟨by omega, by omega, by omega, ?_⟩
        intro hm; obtain ⟨i, hi2, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi2
        rw [show start MixedWindow.j7 = 150 from rfl, hb0] at e; omega
      have e2 : q < 150 + 16 ∨ 150 + 30 < q := Or.inr (by omega)
      have e3 : q ≠ Shadow7.e0P 150 + 5 := by rw [he0]; omega
      have hq976 : ¬ (q < 976) := by omega
      have e4 : q ∉ RailPair.sites (LeaveJ7.scanPairs MixedWindow.j7) := fun hm => hq976 (scan150_sites_lt q hm)
      have n1 : q ≠ 364 ∧ q ≠ 984 ∧ q ≠ 365 ∧ q ≠ 985 ∧ 1556 ≤ q := by omega
      have hraw : q ∈ LeaveJ7.CoreCheckpoint.rawSites MixedWindow.j7 := by
        simp only [LeaveJ7.CoreCheckpoint.rawSites, List.mem_append, List.mem_range'_1]
        left; left; exact ⟨lo, by rw [show start MixedWindow.j7 = 150 from rfl, he0]; omega⟩
      rw [hst_basis q n1.1 n1.2.1 n1.2.2.1 n1.2.2.2.1, ← hst_eq, hck.2.2.1 q hraw]
      exact LeaveJ7.native_carryJ_lt MixedWindow.j7 (by decide) hi _ s h.ready q n1.2.2.2.2
        (by rw [show start MixedWindow.j7 = 150 from rfl, he0]; exact hi')
  have hclean_clr : ∀ p ∈ clearFlagPairs150, uRel.basis p.2 = false := by
    clear hmag_smallM hrest
    intro p hp
    have hr := geom150_check.2.2.2.2.2.2 p hp
    let q : Nat := p.2
    have hq_r : 1559 ≤ q ∧ q ≤ 1597 := hr
    have hnotM : p.2 ∉ smallM150 := not_mem_smallM150 p.2 (Or.inr (by change 972 ≤ q; omega))
    change uRel.basis q = false
    rw [hrel_keep q (by omega) (by omega), hfull_keep q (by omega) (by omega) hnotM]
    rw [show q = 1559 + (q - 1559) by omega]
    exact hret ⟨q - 1559, by omega⟩
  have hpen_any : (PortalAnd.digits 1558 pendingPairs150).any uRel.basis = decide (Shadow.far 163 20 a) := by
    clear hrest
    change (uRel.basis 1558 || (pendingPairs150.map Prod.fst).any uRel.basis) = _
    rw [show uRel.basis 1558 = false by rw [huRel]; simp [writeBit], Bool.false_or]
    have hscan_eq : regValue (pendingPairs150.map Prod.fst) uRel.basis = (a.u + a.v) / 2 ^ 184 := by
      have hfit : LeaveJ7.TrueMiddle.F MixedWindow.j7 z < 2 ^ 84 := h.fit
      apply Nat.eq_of_testBit_eq; intro i
      have hlen : (pendingPairs150.map Prod.fst).length = 73 := by
        rw [pending150_fst]; simp only [List.length_cons, List.length_map, List.length_range]; decide
      by_cases hi' : i < 73
      · rw [← HighBankAdjust.bit_read (pendingPairs150.map Prod.fst) i uRel.basis (by rw [hlen]; exact hi')]
        rw [Nat.testBit_div_two_pow]
        cases i with
        | zero =>
          have hg0 : (pendingPairs150.map Prod.fst).getD 0 0 = Shadow7.a0P 150 - 1 + 11 := by
            rw [pending150_fst]; show Shadow7.a0P 150 + lows150 - 2 = Shadow7.a0P 150 - 1 + 11; rw [ha0, hlow12]
          rw [hg0, hrel_keep _ (by rw [ha0]; decide) (by rw [ha0]; decide),
            hfull_keep _ (by rw [ha0]; decide) (by rw [ha0]; decide) (by rw [ha0]; decide), hF_low 11 (by decide), F150_eq,
            Nat.testBit_div_two_pow]
        | succ k =>
          have hlw : Shadow7.liveW 150 = 84 := by decide
          have hgk : (pendingPairs150.map Prod.fst).getD (k + 1) 0 = Shadow7.bankW 150 (12 + k) := by
            rw [pending150_fst, List.getD_cons_succ, List.getD_eq_getElem?_getD,
              List.getElem?_map, List.getElem?_range (by rw [hlw, hlow12]; omega)]; rw [hlow12]; rfl
          have hnot78 := bankW150_ne_store ⟨k, by omega⟩
          rw [hgk, hrel_keep _ hnot78.1 hnot78.2.1, hfull_keep _ hnot78.1 hnot78.2.1 hnot78.2.2,
            hF_hi (12 + k) (by omega) (by rw [hwp]; omega), F150_eq, Nat.testBit_div_two_pow,
            show 12 + k + 173 = k + 1 + 184 by omega]
      · rw [Nat.testBit_lt_two_pow ((regValue_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) (by rw [hlen]; omega)))]
        have hlt : (a.u + a.v) / 2 ^ 184 < 2 ^ 73 := by
          rw [F150_eq] at hfit
          have e : (a.u + a.v) / 2 ^ 184 = (a.u + a.v) / 2 ^ 173 / 2 ^ 11 := by
            rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
          rw [e]
          exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hfit)
        rw [Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
    rw [LeaveCompanion.any_positive, hscan_eq]
    have hiff : 0 < (a.u + a.v) / 2 ^ 184 ↔ Shadow.far 163 20 a := by
      unfold Shadow.far Shadow.high Shadow.limb
      rw [Nat.pos_iff_ne_zero, ne_eq, Nat.div_eq_zero_iff, not_or]
      have hdiv : 2 ≤ (a.u + a.v) / 2 ^ (163 + 20) ↔ 2 * 2 ^ (163 + 20) ≤ a.u + a.v :=
        Nat.le_div_iff_mul_le (by positivity)
      rw [hdiv, show (2 : Nat) * 2 ^ (163 + 20) = 2 ^ 184 by rw [← Nat.pow_succ']]
      constructor <;> intro hh
      · exact Nat.le_of_not_lt hh.2
      · exact ⟨by positivity, Nat.not_lt.mpr hh⟩
    exact decide_eq_decide.mpr hiff
  have hsm_run : run (GateMirror.forward leaveStoreMapped150) nSM uRel =
      ⟨uRel.phase, writeBit (writeBit (writeBit uRel.basis 1557 (decide (Shadow.far 163 20 a)))
        1558 (decide (Shadow.far 163 20 a) && decide (2 ^ 163 ≤ a.u))) 1556 false⟩ := by
    let f20 := decide (Shadow.far 163 20 a)
    let u20 := f20 && decide (2 ^ 163 ≤ a.u)
    have h56R : uRel.basis 1556 = decide (2 ^ 173 ≤ mag) := by
      rw [hrel_keep 1556 (by decide) (by decide), hfull_keep 1556 (by decide) (by decide) (by decide), h56]
    have hside : (uRel.basis 1556 && f20) = u20 := by
      rw [h56R]
      by_cases hf : Shadow.far 163 20 a
      · simp only [f20, u20, hf, decide_true, Bool.and_true, Bool.true_and]
        exact decide_eq_decide.mpr (nextFlag150_orientation a sign.toNat (by cases sign <;> decide) nextSmall20 hf)
      · simp [f20, u20, hf]
    have h1 := PortalAnd.run_latch true none 1557 1558 pendingPairs150 geom150_check.2.1 (by simp) uRel nSM hclean_pen
    simp only [PortalAnd.active, Option.elim_none, Bool.true_and] at h1
    rw [hpen_any, show uRel.basis 1557 = false by rw [huRel]; simp [writeBit], Bool.false_xor] at h1
    let st1 : State := ⟨uRel.phase, writeBit uRel.basis 1557 f20⟩
    have h2 : run ([.CCX 1556 1557 1558] : Program) (nSM.drop (measurementCount (latch true none 1557 1558 pendingPairs150))) st1 =
        ⟨uRel.phase, writeBit st1.basis 1558 u20⟩ := by
      rw [LeaveJ7.nextU_run st1 _ (by simp [st1, writeBit, huRel])]
      simp [st1, writeBit, hside]
    let st2 : State := ⟨uRel.phase, writeBit st1.basis 1558 u20⟩
    have h3 : run (latch true none 1556 1558 shortFlagPairs150)
        ((nSM.drop (measurementCount (latch true none 1557 1558 pendingPairs150))).drop (measurementCount [.CCX 1556 1557 1558])) st2 =
        ⟨uRel.phase, writeBit st2.basis 1556 false⟩ := by
      have hst2_keep : ∀ q : Wire, q ≠ 1557 → q ≠ 1558 → st2.basis q = uRel.basis q := fun q h7 h8 => by
        simp [st2, st1, writeBit, h7, h8]
      have hlow_b0 : st2.basis (Shadow7.b0P 150 - 1) = decide (2 ^ 173 ≤ mag % (2 * 2 ^ 173)) := by
        rw [hst2_keep _ (by decide) (by decide), hrel_keep _ (by decide) (by decide),
          hfull_keep _ nb.1 nb.2 hnotB, hbB, LeaveCompanion.thresholdBit _ _ (Nat.two_pow_pos _)]
      have hup_sm : regValue smallM150 st2.basis = (mag / (2 * 2 ^ 173)) % 2 ^ smallM150.length := by
        rw [(regValue_eq_iff _ _ _).mpr (fun q hq => by
          have hne : q ≠ 1557 ∧ q ≠ 1558 := by
            obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi'
            exact ⟨by rw [hb0]; unfold Wire; omega, by rw [hb0]; unfold Wire; omega⟩
          rw [hst2_keep q hne.1 hne.2, hrel_keep q hne.1 hne.2]), hmag_smallM]
        rw [show (2 : Nat) * 2 ^ 173 = 2 ^ 174 by rw [← Nat.pow_succ']]; rfl
      have h56_st2 : st2.basis 1556 = decide (2 ^ 173 ≤ mag) := by
        rw [hst2_keep 1556 (by decide) (by decide), h56R]
      have h58_st2 : st2.basis 1558 = (st2.basis 1556 && st2.basis 1557) := by
        rw [show st2.basis 1558 = u20 by simp [st2, writeBit],
          show st2.basis 1557 = f20 by simp [st2, st1, writeBit],
          hst2_keep 1556 (by decide) (by decide), hside]
      have hnear_st2 : st2.basis 1557 = false → mag < (2 * 2 ^ 173) * 2 ^ (smallM150.length - 1) := fun hf =>
        nextFlag150_boundShort a sign.toNat (of_decide_eq_false (by simpa [st2, st1, writeBit, f20] using hf))
      have fresh : ∀ p ∈ clearFlagPairs150, st2.basis p.2 = false :=
        (fun p hp => by
          have hr' := geom150_check.2.2.2.2.2.2 p hp
          simp only [st2, st1, writeBit, Function.update_of_ne (show p.2 ≠ 1558 by unfold Wire at *; omega),
            Function.update_of_ne (show p.2 ≠ 1557 by unfold Wire at *; omega)]
          exact hclean_clr p hp)
      exact shorten_narrow_flag_latch 1556 1558 1557 (Shadow7.b0P 150 - 1) smallM150 clearFlagPairs150
        st2 _ (2 ^ 173) mag (Nat.two_pow_pos _) (by decide) geom150_check.2.2.1 (by decide)
        fresh hnear_st2 h56_st2 h58_st2 hlow_b0 hup_sm
    rw [storeMapped150_parts, run_append, run_take, h1, run_append, run_take, h2, h3]
  have hbs_eq : run beforeStore150Prog m s = run (GateMirror.forward leaveStoreMapped150) nSM uRel := by
    simp only [beforeStore150Prog, run_append, run_take, nRel, uRel, nSM]
  have hbs_ph : (run beforeStore150Prog m s).phase = s.phase := by
    rw [hbs_eq, hsm_run]; show uRel.phase = _; rw [huRel]; exact hfull_ph
  have hbs_frame (q : Nat) (h6 : q ≠ 1556) (h7 : q ≠ 1557) (h8 : q ≠ 1558) (hM : q ∉ smallM150) :
      (run beforeStore150Prog m s).basis q = hst.basis q := by
    rw [hbs_eq, hsm_run]; simp only [writeBit, Function.update_of_ne h6, Function.update_of_ne h8, Function.update_of_ne h7]
    rw [hrel_keep q h7 h8, hfull_keep q h7 h8 hM]
  have hswap_frame (q : Nat) (h1 : q ≠ 364) (h2 : q ≠ 984) (h3 : q ≠ 365) (h4 : q ≠ 985) :
      hst.basis q = (run (GateMirror.forward (Shadow7.leaveHeadOps 150)) [] s).basis q := by
    rw [hst_eq]; exact hst_basis q h1 h2 h3 h4
  rw [hhst_def]
  refine ⟨hbs_ph, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbs_frame, hswap_frame⟩
  · rw [hbs_eq, hsm_run]; simp only [writeBit, Function.update_self]
  · rw [hbs_eq, hsm_run]; simp only [writeBit, Function.update_of_ne (by decide : (1557 : Wire) ≠ 1556),
      Function.update_of_ne (by decide : (1557 : Wire) ≠ 1558), Function.update_self]; rfl
  · rw [hbs_eq, hsm_run]; simp only [writeBit, Function.update_of_ne (by decide : (1558 : Wire) ≠ 1556), Function.update_self]; rfl
  · rw [hbs_frame _ (by decide) (by decide) (by decide) (by decide),
      hst_basis _ (by decide) (by decide) (by decide) (by decide),
      keepE _ (by unfold LeaveJ7.midT LeaveJ7.workT; decide)]
    exact hfront.2.2.1.trans (LeaveRestoreTruth.truth_shadow7 173 z h.farSmall u.2).1.symm
  · intro q hq
    unfold LeaveJ7.history at hq; rw [show start MixedWindow.j7 = 150 from rfl] at hq
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi'
    rw [hbs_frame (150 + 16 + i) (by omega) (by omega) (by omega)
        (not_mem_smallM150 _ (Or.inl (by change (150 : Nat) + 16 + i < 960; omega))),
      hst_basis (150 + 16 + i) (by omega) (by omega) (by omega) (by omega),
      keepE (150 + 16 + i) (by unfold LeaveJ7.midT LeaveJ7.workT; rw [show start MixedWindow.j7 = 150 from rfl, ha0, hb0, he0]; omega)]
    unfold LeaveSelector.parityBits LeaveJ7.oddRead at hpar0
    exact (List.map_inj_left.mp hpar0) i (List.mem_range.mpr hi')
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [Nat.add_zero]
      constructor
      · rw [hbs_frame _ (by decide) (by decide) (by decide) hnotA, hbA, Nat.testBit_div_two_pow, Nat.zero_add]
      · rw [hbs_frame _ (by decide) (by decide) (by decide) hnotB, hbB, Nat.testBit_div_two_pow, Nat.zero_add]
    | succ k =>
      have hka : Shadow7.a0P 150 - 1 + (k + 1) = Shadow7.a0P 150 + k := by rw [ha0]; omega
      have hkb : Shadow7.b0P 150 - 1 + (k + 1) = Shadow7.b0P 150 + k := by rw [hb0]; omega
      constructor
      · rw [hka, hbs_frame (Shadow7.a0P 150 + k) (by rw [ha0]; omega) (by rw [ha0]; omega) (by rw [ha0]; omega)
            (not_mem_smallM150 _ (Or.inl (by change Shadow7.a0P 150 + k < 960; rw [ha0]; omega))),
          ← hka, hF_low (k + 1) (by omega), F150_eq, Nat.testBit_div_two_pow, show k + 1 + 173 = 173 + (k + 1) by omega]
      · rw [hkb, hbs_eq, hsm_run]
        simp only [writeBit,
          Function.update_of_ne (show (Shadow7.b0P 150 + k : Wire) ≠ 1556 by rw [hb0]; omega),
          Function.update_of_ne (show (Shadow7.b0P 150 + k : Wire) ≠ 1558 by rw [hb0]; omega),
          Function.update_of_ne (show (Shadow7.b0P 150 + k : Wire) ≠ 1557 by rw [hb0]; omega)]
        rw [hrel_keep (Shadow7.b0P 150 + k) (by rw [hb0]; omega) (by rw [hb0]; omega)]
        have hlenM : smallM150.length = 11 := rfl
        have hbit := HighBankAdjust.bit_read smallM150 k (run full150Prog m s).basis (by rw [hlenM]; omega)
        have hg : smallM150.getD k 0 = Shadow7.b0P 150 + k := by
          simp only [smallM150, lows150, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_range (show k < 12 - 1 by omega), Option.map_some, Option.getD_some]
        rw [hg, hmag_smallM, Nat.testBit_mod_two_pow, decide_eq_true (show k < 11 by omega), Bool.true_and,
          Nat.testBit_div_two_pow, show k + 174 = 173 + (k + 1) by omega] at hbit
        exact hbit
  · intro i
    have hi' : i.val < 73 := Nat.lt_of_lt_of_eq i.isLt (by rw [hwp20])
    exact hF_hi (lows150 + i.val) (by rw [hlow12]; omega) (by rw [hwp, hlow12]; omega)

theorem lowClose150_result (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : LeaveJ7.Admission.Inputs MixedWindow.j7 s z g0 s0)
    (nextSmall20 : Shadow7.SmallIfFar 163 20 (step^[15] z)) :
    let a := step^[15] z
    let u := LeaveJ7.Admission.flags z g0 s0
    let sign := PortalValues.negative u.2 a.u
    let mag := a.u - sign.toNat
    let mid := run storeMapped150Prog m s
    mid.phase = s.phase ∧
    (∀ q ∈ LeaveJ7.history MixedWindow.j7, mid.basis q = s.basis q) ∧
    (∀ i : Fin 12,
      let pos := (a.u + a.v).testBit (173 + i.val)
      let neg := mag.testBit (173 + i.val) ^^ sign
      mid.basis (Shadow7.a0P 150 - 1 + i.val) = (if u.1 then neg else pos) ∧
      mid.basis (Shadow7.b0P 150 - 1 + i.val) = (if u.1 then pos else neg)) ∧
    (∀ q, q ∉ RailPair.sites low150 → q ∉ LeaveJ7.history MixedWindow.j7 →
      mid.basis q = (run beforeStore150Prog m s).basis q) := by
  let a := step^[15] z
  let u := LeaveJ7.Admission.flags z g0 s0
  let sign := PortalValues.negative u.2 a.u
  let mag := a.u - sign.toNat
  obtain ⟨hbs_ph, _, _, _, hlc_sign, hlc_hist, hlc_words, _, _, _⟩ :=
    beforeStore150_result s m z g0 s0 h nextSmall20
  have hlc_prev : s.basis 180 = u.1 := by
    have hr := h.ready.2.2.1
    change s.basis (start MixedWindow.j7 + 30) = u.1
    rw [(LeaveJ7.scan_ports MixedWindow.j7 (by decide) (by decide)).2.2.2.2.1]
    cases h1 : u.1 <;> simpa only [u, h1] using hr
  let nLC := m.drop (measurementCount beforeStore150Prog)
  have hndH : (LeaveJ7.history MixedWindow.j7).Nodup := by decide
  have hw := RailPair.store_run 180 (Shadow7.e0P 150 + 5) low150 [] geom150_check.2.2.2.1
    ⟨(run beforeStore150Prog m s).phase, fun q => if q ∈ LeaveJ7.history MixedWindow.j7 then !(run beforeStore150Prog m s).basis q else (run beforeStore150Prog m s).basis q⟩
    (nLC.drop (measurementCount (notRegister (LeaveJ7.history MixedWindow.j7)))) (by simp)
  have hsep : ∀ q ∈ LeaveJ7.history MixedWindow.j7, q ∉ RailPair.sites low150 := by decide
  have h180_mem : (180 : Wire) ∈ LeaveJ7.history MixedWindow.j7 := by decide
  have hnot_hist_e5 : (Shadow7.e0P 150 + 5 : Wire) ∉ LeaveJ7.history MixedWindow.j7 := by decide
  have hsm_split : run storeMapped150Prog m s =
      run (RailPair.store 180 (Shadow7.e0P 150 + 5) low150 [])
        (nLC.drop (measurementCount (notRegister (LeaveJ7.history MixedWindow.j7))))
        ⟨(run beforeStore150Prog m s).phase, fun q => if q ∈ LeaveJ7.history MixedWindow.j7 then !(run beforeStore150Prog m s).basis q else (run beforeStore150Prog m s).basis q⟩ := by
    simp only [storeMapped150Prog, run_append, run_take, lowClose150_parts, nLC]
    rw [notRegister_correct _ hndH]
  dsimp only; rw [hsm_split]
  refine ⟨hw.1.trans hbs_ph, ?_, ?_, ?_⟩
  · intro q hq; rw [hw.2.1 q (hsep q hq) (by simp [RailPair.sites])]; dsimp only; rw [if_pos hq, hlc_hist q hq, Bool.not_not]
  · intro i
    have hmem : (Shadow7.a0P 150 - 1 + i.val, Shadow7.b0P 150 - 1 + i.val) ∈ low150 :=
      List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    have hl := hw.2.2.2 _ hmem
    have hnh1 : (Shadow7.a0P 150 - 1 + i.val : Wire) ∉ LeaveJ7.history MixedWindow.j7 := by
      have : ∀ k : Fin 12, (Shadow7.a0P 150 - 1 + k.val : Wire) ∉ LeaveJ7.history MixedWindow.j7 := by decide
      exact this i
    have hnh2 : (Shadow7.b0P 150 - 1 + i.val : Wire) ∉ LeaveJ7.history MixedWindow.j7 := by
      have : ∀ k : Fin 12, (Shadow7.b0P 150 - 1 + k.val : Wire) ∉ LeaveJ7.history MixedWindow.j7 := by decide
      exact this i
    simp only [if_pos h180_mem, hlc_hist 180 h180_mem, Bool.not_not, hlc_prev,
      if_neg hnot_hist_e5, hlc_sign, if_neg hnh1, if_neg hnh2, (hlc_words i).1, (hlc_words i).2] at hl
    exact hl
  · intro q hnl hnh; rw [hw.2.1 q hnl (by simp [RailPair.sites])]; dsimp only; rw [if_neg hnh]

theorem mid150_eq_stock (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : LeaveJ7.Admission.Inputs MixedWindow.j7 s z g0 s0)
    (nextSmall20 : Shadow7.SmallIfFar 163 20 (step^[15] z)) (q : Wire)
    (hq : q = Shadow7.e0P 150 + 3 ∨ q = Shadow7.e0P 150 + 4 ∨ q = Shadow7.e0P 150 + 6 ∨
      q = Shadow7.e0P 150 + 7 ∨ (∃ p ∈ LeaveJ7.Close.events MixedWindow.j7, q = p.1 ∨ q = p.2)) :
    (run storeMapped150Prog m s).basis q = (run (LeaveJ7.StoreMapped.program MixedWindow.j7) [] s).basis q := by
  let u := LeaveJ7.Admission.flags z g0 s0
  obtain ⟨_, hbs_1556, _, _, _, _, _, _, hbs_frame, hst_basis⟩ :=
    beforeStore150_result s m z g0 s0 h nextSmall20
  have hlc_frame := (lowClose150_result s m z g0 s0 h nextSmall20).2.2.2
  have par := LeaveJ7.RecordedParity.result MixedWindow.j7 (by decide) (by decide) s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have mode : LeaveSelector.actualMode (Shadow7.sbP 150) z =
      LeaveSelector.farMode (s.basis (Shadow7.e0P 150 + 3)) (s.basis (Shadow7.e0P 150 + 4)) z.u := by
    have hf := h.far; have hs := h.side
    rw [show start MixedWindow.j7 = 150 from rfl] at hf hs
    rw [hf, hs]; exact LeaveTraceHistory.flags _ _
  have ev := LeaveJ7.RecordedEvents.result MixedWindow.j7 (by decide) (by decide) s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have hbsStock := LeaveJ7.BeforeStore.result MixedWindow.j7 (by decide) (by decide) s [] z u.1 u.2 ⟨h.farSmall, h.endSmall⟩
    h.ready h.fresh h.scratch h.temp h.odd h.room h.clean h.padding h.bank h.zero par mode ev.2
    ⟨h.nextFarSmall, h.endSmall⟩ h.fit
    (LeaveJ7.RecordedEvents.glueFlag MixedWindow.j7 (by decide) (by decide) s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
      h.far h.side)
  have hsm_st := (LeaveJ7.StoreMapped.result MixedWindow.j7 (by decide) (by decide) s [] z u.1 u.2 ⟨h.farSmall, h.endSmall⟩
    h.ready h.fresh h.scratch h.temp h.odd h.room h.clean h.padding h.bank h.zero par mode ev.2
    ⟨h.nextFarSmall, h.endSmall⟩ h.fit
    (LeaveJ7.RecordedEvents.glueFlag MixedWindow.j7 (by decide) (by decide) s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
      h.far h.side)).2.2.2
  have haway : q ≠ 364 ∧ q ≠ 984 ∧ q ≠ 365 ∧ q ≠ 985 ∧ q ∉ RailPair.sites low150 ∧
      q ∉ LeaveJ7.history MixedWindow.j7 ∧ q ∉ smallM150 ∧ q ≠ 1557 ∧ q ≠ 1558 ∧
      q ∉ RailPair.sites (LeaveJ7.Close.low MixedWindow.j7) ∧ q ∉ LeaveJ7.smallM MixedWindow.j7 := by
    have hlist : q ∈ [Shadow7.e0P 150 + 3, Shadow7.e0P 150 + 4, Shadow7.e0P 150 + 6, Shadow7.e0P 150 + 7] ++
        (LeaveJ7.Close.events MixedWindow.j7).flatMap (fun p => [p.1, p.2]) := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap]
      rcases hq with rfl | rfl | rfl | rfl | ⟨p, hp, rfl | rfl⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr ⟨p, hp, Or.inl rfl⟩
      · exact Or.inr ⟨p, hp, Or.inr rfl⟩
    exact events150_away q hlist
  rw [hlc_frame q haway.2.2.2.2.1 haway.2.2.2.2.2.1,
    hsm_st q haway.2.2.2.2.2.2.2.2.2.1 haway.2.2.2.2.2.1]
  by_cases h56 : q = 1556
  · subst h56; rw [hbs_1556, hbsStock.2.1]
  · rw [hbs_frame q h56 haway.2.2.2.2.2.2.2.1 haway.2.2.2.2.2.2.2.2.1 haway.2.2.2.2.2.2.1,
      hst_basis q haway.1 haway.2.1 haway.2.2.1 haway.2.2.2.1,
      hbsStock.2.2.2.2.2.2 q h56 haway.2.2.2.2.2.2.2.1 haway.2.2.2.2.2.2.2.2.1]
    exact (stock_full_eq_head150 s z g0 s0 h q haway.2.2.2.2.2.2.2.2.2.2 haway.2.2.2.2.2.2.2.1
      haway.2.2.2.2.2.2.2.2.1).symm

theorem whole150_result (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : LeaveJ7.Admission.Inputs MixedWindow.j7 s z g0 s0)
    (nextSmall20 : Shadow7.SmallIfFar 163 20 (step^[15] z)) :
    let a := step^[15] z
    let u := LeaveJ7.Admission.flags z g0 s0
    let sign := PortalValues.negative u.2 a.u
    let mag := a.u - sign.toNat
    let f15 := decide (Shadow.far (Shadow7.sbP 150) 15 z)
    let next := decide (Shadow.far 163 20 a)
    let xs := SkywalkTrace.trace 15 (SkywalkRails.encode g0 s0 z.u z.v)
    let out := run leave150To20 m s
    let mid := run storeMapped150Prog m s
    out.phase = s.phase ∧
    out.basis (e0P20 165 + 3) = next ∧
    out.basis (e0P20 165 + 4) = (next && decide (2 ^ 163 ≤ a.u)) ∧
    out.basis (e0P20 165 + 5) = sign ∧
    out.basis (e0P20 165 + 6) = f15 ∧
    out.basis (e0P20 165 + 7) = (f15 && StairArchiveTrace.afterFlags (decide (2 ^ (Shadow7.sbP 150) ≤ z.u)) (xs.take 5)) ∧
    out.basis (e0P20 165 + 8) = (f15 && HighBankSum.crossBit (LeaveJ7.TrueMiddle.d MixedWindow.j7 z)) ∧
    (∀ q ∈ LeaveJ7.Close.history MixedWindow.j7, out.basis q = s.basis q) ∧
    (∀ i : Fin 12,
      let pos := (a.u + a.v).testBit (173 + i.val)
      let neg := mag.testBit (173 + i.val) ^^ sign
      out.basis (Shadow7.a0P 150 - 1 + i.val) = (if u.1 then neg else pos) ∧
      out.basis (Shadow7.b0P 150 - 1 + i.val) = (if u.1 then pos else neg)) ∧
    (∀ i : Fin (wpP20 165 - 2),
      out.basis (Shadow7.b0P 150 + lows150 - 1 + i.val) = (a.u + a.v).testBit (173 + lows150 + i.val)) ∧
    (∀ q, out.basis q = writeBit mid.basis (Shadow7.e0P 150 + 4) false (LeaveRelocation.source movesP150To20 q)) ∧
    (run beforeStore150Prog m s).basis 1556 = false ∧
    (∀ q : Nat, q ≠ 1556 → q ≠ 1557 → q ≠ 1558 → q ∉ smallM150 →
      (run beforeStore150Prog m s).basis q = (run head150Prog m s).basis q) ∧
    (∀ q, q ∉ RailPair.sites low150 → q ∉ LeaveJ7.history MixedWindow.j7 →
      mid.basis q = (run beforeStore150Prog m s).basis q) := by
  let a := step^[15] z
  let u := LeaveJ7.Admission.flags z g0 s0
  let sign := PortalValues.negative u.2 a.u
  let mag := a.u - sign.toNat
  let xs := SkywalkTrace.trace 15 (SkywalkRails.encode g0 s0 z.u z.v)
  have hsb : Shadow7.sbP 150 = 173 := by decide
  obtain ⟨_, hbs_1556, hbs_1557, hbs_1558, hlc_sign, _, _, hF_hi, hbs_frame, _⟩ :=
    beforeStore150_result s m z g0 s0 h nextSmall20
  have hlc_run := lowClose150_result s m z g0 s0 h nextSmall20
  have hmid_eq_stock := mid150_eq_stock s m z g0 s0 h nextSmall20
  have par := LeaveJ7.RecordedParity.result MixedWindow.j7 (by decide) (by decide) s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have mode : LeaveSelector.actualMode (Shadow7.sbP 150) z =
      LeaveSelector.farMode (s.basis (Shadow7.e0P 150 + 3)) (s.basis (Shadow7.e0P 150 + 4)) z.u := by
    have hf := h.far; have hs := h.side
    rw [show start MixedWindow.j7 = 150 from rfl] at hf hs
    rw [hf, hs]; exact LeaveTraceHistory.flags _ _
  have ev := LeaveJ7.RecordedEvents.result MixedWindow.j7 (by decide) (by decide) s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have hpostStock := LeaveJ7.PostReady.result MixedWindow.j7 (by decide) (by decide) s [] z u.1 u.2 ⟨h.farSmall, h.endSmall⟩
    h.ready h.fresh h.scratch h.temp h.odd h.room h.clean h.padding h.bank h.zero par mode ev.2
    ⟨h.nextFarSmall, h.endSmall⟩ h.fit
    (LeaveJ7.RecordedEvents.glueFlag MixedWindow.j7 (by decide) (by decide) s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
      h.far h.side)
  have hp3 : (run (LeaveJ7.StoreMapped.program MixedWindow.j7) [] s).basis (Shadow7.e0P 150 + 3) = s.basis (Shadow7.e0P 150 + 3) :=
    hpostStock.1
  have hp4 : (run (LeaveJ7.StoreMapped.program MixedWindow.j7) [] s).basis (Shadow7.e0P 150 + 4) = s.basis (Shadow7.e0P 150 + 4) :=
    hpostStock.2.1
  have hp7 : (run (LeaveJ7.StoreMapped.program MixedWindow.j7) [] s).basis (Shadow7.e0P 150 + 7) =
      LeaveSelector.nearby (LeaveSelector.actualMode (Shadow7.sbP 150) z) :=
    hpostStock.2.2.1
  have hp6 : (run (LeaveJ7.StoreMapped.program MixedWindow.j7) [] s).basis (Shadow7.e0P 150 + 6) =
      (decide (Shadow.far (Shadow7.sbP 150) 15 z) && HighBankSum.crossBit (LeaveJ7.TrueMiddle.d MixedWindow.j7 z)) :=
    hpostStock.2.2.2.1
  have hpEv := hpostStock.2.2.2.2
  let mid := run storeMapped150Prog m s
  let nCl := m.drop (measurementCount storeMapped150Prog)
  have hcl_run : run (GateMirror.forward leaveClose150To20) nCl mid =
      ⟨mid.phase, fun q => (writeBit mid.basis (Shadow7.e0P 150 + 4) false) (LeaveRelocation.source movesP150To20 q)⟩ := by
    have hcold : ∀ p ∈ LeaveJ7.Close.events MixedWindow.j7, mid.basis p.2 = false := fun p hp =>
      (hmid_eq_stock p.2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, Or.inr rfl⟩))))).trans (hpEv p hp).2
    have hreads : (LeaveJ7.Close.events MixedWindow.j7).map (fun p => mid.basis p.1) = (xs.take 5).map Prod.snd :=
      (List.map_congr_left fun p hp =>
        (hmid_eq_stock p.1 (Or.inr (Or.inr (Or.inr (Or.inr ⟨p, hp, Or.inl rfl⟩))))).trans (hpEv p hp).1).trans ev.1
    have hvp := LeavePendingHistory.pending (decide (Shadow.far (Shadow7.sbP 150) 15 z))
      (decide (2 ^ (Shadow7.sbP 150) ≤ z.u)) xs
      ⟨IntegerHigh.wait 15 z.u, by have hw := IntegerHigh.wait_le 15 z.u; omega⟩
      (SkywalkTrace.trace_length _ _)
      (fun hf => LeaveJ7.Far.certifiedChain _ _ _ _ ⟨h.farSmall, h.endSmall⟩ h.odd (of_decide_eq_true hf))
      (fun hf hu => LeaveJ7.Far.firstSwap _ _ _ _ ⟨h.farSmall, h.endSmall⟩ h.odd (of_decide_eq_true hf) hu)
    have hev_all : (LeaveJ7.Close.events MixedWindow.j7).all (fun p => !mid.basis p.1) = !(xs.take 5).any Prod.snd := by
      have hm : (LeaveJ7.Close.events MixedWindow.j7).any (fun p => mid.basis p.1) = (xs.take 5).any Prod.snd := by
        simpa only [List.any_map, Function.comp_def, id_eq] using congrArg (List.any · id) hreads
      rw [← hm]; simp only [List.all_eq_not_any_not, Bool.not_not]
    have hclr : (mid.basis (Shadow7.e0P 150 + 4) ^^ (mid.basis (Shadow7.e0P 150 + 7) &&
        (LeaveJ7.Close.events MixedWindow.j7).all (fun p => !mid.basis p.1))) = false := by
      rw [hmid_eq_stock _ (Or.inr (Or.inl rfl)), hmid_eq_stock _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        hp4, hp7, show s.basis (Shadow7.e0P 150 + 4) = _ from h.side, hev_all]
      exact hvp.2
    have hrecs150_map :
        ([OB5.sig 164 1194, OB5.sig 164 1195, OB5.sig 164 1196, OB5.sig 164 1197, OB5.sig 164 1198] : List Wire).map mid.basis =
          (xs.take 5).map Prod.snd := hreads
    have hval150 : mid.basis (Shadow7.e0P 150 + 4) =
        (mid.basis (Shadow7.e0P 150 + 7) && !HighBankControl.parity mid.basis
          [OB5.sig 164 1194, OB5.sig 164 1195, OB5.sig 164 1196, OB5.sig 164 1197, OB5.sig 164 1198]) := by
      by_cases hf : Shadow.far (Shadow7.sbP 150) 15 z
      · have hcp := Shadow7.chain_parity 5 _ xs (LeaveJ7.Far.certifiedChain _ _ _ _ ⟨h.farSmall, h.endSmall⟩ h.odd hf)
        have hpar : HighBankControl.parity mid.basis [OB5.sig 164 1194, OB5.sig 164 1195, OB5.sig 164 1196, OB5.sig 164 1197, OB5.sig 164 1198] =
            (xs.take 5).any Prod.snd := by rw [Shadow7.parity_bits, hrecs150_map, hcp]
        rw [hpar, hmid_eq_stock _ (Or.inr (Or.inl rfl)), hmid_eq_stock _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
          hp4, hp7, show s.basis (Shadow7.e0P 150 + 4) = _ from h.side]
        have hxor : ∀ a b : Bool, (a ^^ b) = false → a = b := by decide
        exact hxor _ _ hvp.2
      · rw [hmid_eq_stock _ (Or.inr (Or.inl rfl)), hmid_eq_stock _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
          hp4, hp7, show s.basis (Shadow7.e0P 150 + 4) = _ from h.side, show start MixedWindow.j7 = 150 from rfl, decide_eq_false hf]
        have hn0 : LeaveSelector.nearby (LeaveSelector.actualMode (Shadow7.sbP 150) z) = false := by
          unfold LeaveSelector.actualMode; rw [decide_eq_false hf]; rfl
        rw [hn0]; rfl
    have hc56 : mid.basis 1556 = false := hcold (OB5.sig 164 1194, 1556) (by decide)
    rw [close150_parts, run_append, run_take, Shadow7.closeFlag,
      Shadow7.parity_run _ _ _ _ mid _ (by decide) (by decide) (by decide) (by decide) (by decide) hc56 hval150,
      LeaveRelocation.actual _ geom150_check.2.2.2.2.1]
  have hout_eq : run leave150To20 m s = run (GateMirror.forward leaveClose150To20) nCl mid := by
    simp only [leave150To20_split, run_append, run_take, mid, nCl]
  have hrc := reloc150_check
  have hvp := LeavePendingHistory.pending (decide (Shadow.far (Shadow7.sbP 150) 15 z))
    (decide (2 ^ (Shadow7.sbP 150) ≤ z.u)) xs
    ⟨IntegerHigh.wait 15 z.u, by have hw := IntegerHigh.wait_le 15 z.u; omega⟩
    (SkywalkTrace.trace_length _ _)
    (fun hf => LeaveJ7.Far.certifiedChain _ _ _ _ ⟨h.farSmall, h.endSmall⟩ h.odd (of_decide_eq_true hf))
    (fun hf hu => LeaveJ7.Far.firstSwap _ _ _ _ ⟨h.farSmall, h.endSmall⟩ h.odd (of_decide_eq_true hf) hu)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbs_1556, hbs_frame, hlc_run.2.2.2⟩
  · rw [hout_eq, hcl_run]; exact hlc_run.1
  · rw [hout_eq, hcl_run]; dsimp only; rw [hrc.1]
    simp only [writeBit, Function.update_of_ne (by decide : (1557 : Wire) ≠ Shadow7.e0P 150 + 4)]
    rw [hlc_run.2.2.2 1557 (by decide) (by decide)]; exact hbs_1557
  · rw [hout_eq, hcl_run]; dsimp only; rw [hrc.2.1]
    simp only [writeBit, Function.update_of_ne (by decide : (1558 : Wire) ≠ Shadow7.e0P 150 + 4)]
    rw [hlc_run.2.2.2 1558 (by decide) (by decide)]; exact hbs_1558
  · rw [hout_eq, hcl_run]; dsimp only; rw [hrc.2.2.1]
    simp only [writeBit, Function.update_of_ne (by decide : Shadow7.e0P 150 + 5 ≠ Shadow7.e0P 150 + 4)]
    rw [hlc_run.2.2.2 _ (by decide) (by decide)]; exact hlc_sign
  · rw [hout_eq, hcl_run]; dsimp only; rw [hrc.2.2.2.1]
    simp only [writeBit, Function.update_of_ne (by decide : Shadow7.e0P 150 + 3 ≠ Shadow7.e0P 150 + 4)]
    rw [hmid_eq_stock _ (Or.inl rfl), hp3]; exact h.far
  · rw [hout_eq, hcl_run]; dsimp only; rw [hrc.2.2.2.2.1]
    simp only [writeBit, Function.update_of_ne (by decide : Shadow7.e0P 150 + 7 ≠ Shadow7.e0P 150 + 4)]
    rw [hmid_eq_stock _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hp7]
    exact hvp.1
  · rw [hout_eq, hcl_run]; dsimp only; rw [hrc.2.2.2.2.2.1]
    simp only [writeBit, Function.update_of_ne (by decide : Shadow7.e0P 150 + 6 ≠ Shadow7.e0P 150 + 4)]
    rw [hmid_eq_stock _ (Or.inr (Or.inr (Or.inl rfl))), hp6]
  · intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rw [hout_eq, hcl_run]; dsimp only
    rw [show start MixedWindow.j7 + 16 + i = 166 + i from rfl, hrc.2.2.2.2.2.2.1 ⟨i, hi⟩]
    simp only [writeBit, Function.update_of_ne (show (166 + i : Wire) ≠ Shadow7.e0P 150 + 4 by unfold Shadow7.e0P Shadow7.sbP Wire; omega)]
    exact hlc_run.2.1 _ hq
  · intro i
    rw [hout_eq, hcl_run]; dsimp only
    rw [(hrc.2.2.2.2.2.2.2.1 i).1, (hrc.2.2.2.2.2.2.2.1 i).2]
    have h1 : (Shadow7.a0P 150 - 1 + i.val : Wire) ≠ Shadow7.e0P 150 + 4 := by have := i.isLt; unfold Shadow7.a0P Shadow7.e0P Shadow7.sbP Wire; omega
    have h2 : (Shadow7.b0P 150 - 1 + i.val : Wire) ≠ Shadow7.e0P 150 + 4 := by have := i.isLt; unfold Shadow7.b0P Shadow7.e0P Shadow7.sbP Wire; omega
    simp only [writeBit, Function.update_of_ne h1, Function.update_of_ne h2]
    exact hlc_run.2.2.1 i
  · intro i
    rw [hout_eq, hcl_run]; dsimp only
    rw [(hrc.2.2.2.2.2.2.2.2 i).1]
    have haway := bankW150_away i
    simp only [writeBit, Function.update_of_ne haway.1]
    rw [hlc_run.2.2.2 _ haway.2.1 haway.2.2.1, hbs_frame _ haway.2.2.2.1 haway.2.2.2.2.1 haway.2.2.2.2.2.1 haway.2.2.2.2.2.2, hF_hi i]
    unfold LeaveJ7.TrueMiddle.F HighBankSum.total
    rw [show start MixedWindow.j7 = 150 from rfl, hsb, Nat.testBit_div_two_pow,
      show lows150 + i.val + 173 = 173 + lows150 + i.val by omega]
  · intro q; rw [hout_eq, hcl_run]

end Forward150

/-! ### Section 3: Frame Preservation (`leave150To20_keeps`) & Exact Roundtrip (`leave150To20_roundtrip`) -/

theorem leaveAfter150_box2 :
    leaveAfter150To20.all (fun g => g.wires.all fun q =>
      decide ((166 ≤ (q : Nat) ∧ (q : Nat) ≤ 180) ∨
        (Shadow7.a0P 150 - 1 ≤ (q : Nat) ∧ (q : Nat) ≤ Shadow7.a0P 150 + 15) ∨
        (Shadow7.b0P 150 - 1 ≤ (q : Nat) ∧ (q : Nat) ≤ bTopP 150) ∨
        (1194 ≤ (q : Nat) ∧ (q : Nat) ≤ 1208) ∨
        (1556 ≤ (q : Nat) ∧ (q : Nat) ≤ 1812))) = true ∧
    leaveAfter150To20.all (fun g => g.wires.all fun q => decide ((q : Nat) + 150 ≤ 2069)) = true := by
  decide +kernel

theorem box2_150_consts :
    Shadow7.a0P 150 = 355 ∧ Shadow7.b0P 150 = 960 ∧ bTopP 150 = 1043 ∧
    railP 150 = 258 ∧ railP 164 = 258 ∧ Shadow7.wpP 150 = 70 := by
  decide

theorem before150_box2 (q : Wire) (h : q ∈ wires (GateMirror.forward (CRTBarrel.before 150))) :
    Shadow7.leaveBox2 150 q := by
  have hi : MixedWindow.j7.val ≤ 24 := by decide
  have pieces := Shadow7.allW_leaveMove (start MixedWindow.j7)
    (Shadow7.leaveOps_box2 MixedWindow.j7 (Nat.zero_le _) hi)
  rw [CRTWindow.split_ops, allW_append_iff, allW_append_iff] at pieces
  have preAll : AllW (Shadow7.leaveBox2 (start MixedWindow.j7)) (DeadJoin.beforeAll (start MixedWindow.j7)) :=
    FlagLeave.cut_allW (Shadow7.e0P (start MixedWindow.j7) + 3) (Shadow7.e0P (start MixedWindow.j7) + 4) 1559 2
      (DeadJoin.beforeScan (start MixedWindow.j7)) (DeadJoin.before_scan_allW _ pieces.1)
  exact (allW_programs (P := Shadow7.leaveBox2 (start MixedWindow.j7)) (ops := CRTBarrel.before (start MixedWindow.j7))
    (Clean1556.before5RowClean_allW MixedWindow.j7 hi (CRTBarrel.LeaveAdjustTrim.row_allW MixedWindow.j7 hi (DeadJoin.before5_allW MixedWindow.j7 hi preAll)))).1 q h

attribute [local irreducible] run CRTBarrel.barrel GateMirror.forward leave150To20 leaveAfter150To20 in
theorem leave150To20_keeps (q : Wire) (hq : ¬ Shadow7.leaveBox2 150 q) (m : List Bool) (s : State) :
    (run leave150To20 m s).basis q = s.basis q := by
  obtain ⟨ha0, hb0, hbt, hr0, hr14, hwp⟩ := box2_150_consts
  refine run_preserves_outside leave150To20 m s q (fun hm => hq ?_)
  unfold leave150To20 at hm; simp only [wires_append, Finset.mem_union] at hm
  rcases hm with (h | h) | h
  · exact before150_box2 q h
  · exact CRTWindow.barrel_box2 MixedWindow.j7 (by decide) (by decide) false q h
  · have hall : AllW (fun w => Shadow7.leaveBox2 150 w) leaveAfter150To20 := fun g hg w hw => by
      have h' := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp leaveAfter150_box2.1 g hg) w hw)
      unfold Shadow7.leaveBox2; rw [show 150 + 14 = 164 from rfl, hr14, hr0, ha0, hb0, hwp]
      rw [ha0, hb0, hbt] at h'
      unfold Wire at *; omega
    exact (allW_programs hall).1 q h

attribute [local irreducible] run CRTBarrel.barrel GateMirror.forward leave150To20 leaveAfter150To20 in
theorem leave150To20_keeps_mirror (q : Wire) (lo : 2070 ≤ (q : Nat) + 150) (m : List Bool) (s : State) :
    (run leave150To20 m s).basis q = s.basis q := by
  obtain ⟨ha0, hb0, hbt, hr0, hr14, hwp⟩ := box2_150_consts
  refine run_preserves_outside leave150To20 m s q (fun hm => ?_)
  have hle : (q : Nat) + 150 ≤ 2069 := by
    unfold leave150To20 at hm; simp only [wires_append, Finset.mem_union] at hm
    rcases hm with (h | h) | h
    · have hbox := before150_box2 q h
      unfold Shadow7.leaveBox2 at hbox
      rw [show 150 + 14 = 164 from rfl, hr14, hr0] at hbox
      unfold Wire at *; omega
    · have hbox := CRTWindow.barrel_box2 MixedWindow.j7 (by decide) (by decide) false q h
      unfold Shadow7.leaveBox2 at hbox; rw [show start MixedWindow.j7 = 150 from rfl] at hbox
      rw [show 150 + 14 = 164 from rfl, hr14, hr0] at hbox
      unfold Wire at *; omega
    · have hall : AllW (fun w => (w : Nat) + 150 ≤ 2069) leaveAfter150To20 := fun g hg w hw =>
        of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp leaveAfter150_box2.2 g hg) w hw)
      exact (allW_programs hall).1 q h
  unfold Wire at *; omega

def maskSubset150 (a b : Nat) : Bool := (a ||| b) == b

def checkMask150 (gs : List Gate) (post allow : Nat) : Bool :=
  match bitCheck gs post with
  | some pre => maskSubset150 pre allow
  | none => false

theorem masked_of_subset150 {s : State} {a b : Nat} (hsub : maskSubset150 a b = true)
    (hb : Masked s b) : Masked s a := by
  intro q hq
  have heq : a ||| b = b := of_decide_eq_true hsub
  have htb : (a ||| b).testBit q = b.testBit q := congrArg (fun n : Nat => n.testBit q) heq
  rw [Nat.testBit_or, hq, Bool.true_or] at htb
  exact hb q htb.symm

theorem ready_of_checkMask150 (gs : List Gate) (s : State) (post allow : Nat)
    (hc : checkMask150 gs post allow = true) (hallow : Masked s allow) :
    Ready s gs ∧ Masked (run (GateMirror.forward gs) [] s) post := by
  unfold checkMask150 at hc
  cases hx : bitCheck gs post with
  | none => simp [hx] at hc
  | some pre =>
    simp only [hx] at hc
    have hs := bit_sound gs s pre post hx (masked_of_subset150 hc hallow)
    exact ⟨hs.2.1, hs.2.2⟩

def storePart1Mid150 : List Gate :=
  let L := lows150
  let top := Shadow7.a0P 150 + L - 2
  let H := Shadow7.liveW 150 - L
  let hi := (List.range H).map fun i => Shadow7.bankW 150 (L + i)
  let seq := fun i => if i = 0 then top else Shadow7.bankW 150 (L + i - 1)
  [.x top] ++ xsG hi ++
  chainG (Shadow7.storeW 150) seq [.cx (Shadow7.storeW 150 (H + 1)) 1557, .x 1557] 0 (H + 1) ++
  xsG hi.reverse ++ [.x top]

def storePart1_150 : List Gate := [.x 1558] ++ storePart1Mid150 ++ [.x 1558]

def storePart2_150 : List Gate :=
  let L := lows150
  let seq2 := (List.range (L - 1)).map (Shadow7.b0P 150 - 1 + ·)
  [.x 1558] ++ xsG seq2 ++
  chainG (1558 + ·) (Shadow7.b0P 150 - 1 + ·) [.cx (1558 + (L - 1)) 1556, .x 1556] 0 (L - 1) ++
  xsG seq2.reverse ++ [.x 1558]

def storeAllow1_150 : Nat :=
  GateMirror.interval 1559 39 ||| GateMirror.interval 1613 (Shadow7.e0P 150 - 1615)

theorem tail150_checks :
    checkMask150 lowRest150 (1 <<< 1558)
      (GateMirror.interval (Shadow7.b0P 150) lows150 ||| GateMirror.interval 1559 39 ||| (1 <<< 1558)) = true ∧
    checkMask150 storePart1_150 (GateMirror.interval 1559 39) storeAllow1_150 = true ∧
    storePart1Mid150.all (fun g => decide (GateMirror.target g ≠ 1558)) = true ∧
    checkMask150 storePart2_150 0 (GateMirror.interval 1559 39) = true ∧
    leaveAfter150To20.all proper = true := by
  decide +kernel

theorem testBit_one_shl150 (a q : Nat) : (1 <<< a).testBit q = decide (a = q) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a ≤ q
  · by_cases he : a = q
    · subst he; simp
    · have hdiv : 1 / 2 ^ (q - a) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
      rw [decide_eq_true h, Bool.true_and, decide_eq_false he, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
  · rw [decide_eq_false h, Bool.false_and]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Bool.false_eq_true, false_iff]; omega)

theorem testBit_interval150 (lo w q : Nat) :
    (GateMirror.interval lo w).testBit q = decide (lo ≤ q ∧ q < lo + w) := by
  unfold GateMirror.interval; rw [Nat.testBit_shiftLeft]
  by_cases h1 : lo ≤ q
  · simp only [decide_eq_true h1, Bool.true_and, Nat.testBit_two_pow_sub_one, ge_iff_le]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)
  · simp only [decide_eq_false h1, Bool.false_and]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Bool.false_eq_true, false_iff, not_and]; omega)

theorem close150_ev_away :
    ∀ p ∈ ([(OB5.sig 164 (150 + 1044), (1556 : Wire)), (OB5.sig 164 (150 + 1045), 1559),
      (OB5.sig 164 (150 + 1046), 1560), (OB5.sig 164 (150 + 1047), 1561), (OB5.sig 164 (150 + 1048), 1562)]),
    ¬ (p.1 = 1556 ∨ (1559 ≤ (p.1 : Nat) ∧ (p.1 : Nat) ≤ 1562)) ∧
      (p.2 = 1556 ∨ (1559 ≤ (p.2 : Nat) ∧ (p.2 : Nat) ≤ 1562)) := by
  decide +kernel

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

theorem storePart1_150_fwd :
    GateMirror.forward storePart1_150 = [.X 1558] ++ GateMirror.forward storePart1Mid150 ++ [.X 1558] := by
  simp only [storePart1_150, forward_app]; rfl

theorem run_x150 (a : Wire) (t : List Bool) (s : State) :
    run [.X a] t s = ⟨s.phase, writeBit s.basis a (!s.basis a)⟩ := rfl

theorem fwd_make150 (a b c : Wire) : GateMirror.forward [.make a b c] = [.CCX a b c] := rfl

theorem run_ccx150 (a b c : Wire) (t : List Bool) (s : State) :
    run [.CCX a b c] t s = ⟨s.phase, writeBit s.basis c (s.basis c ^^ (s.basis a && s.basis b))⟩ := rfl

attribute [local irreducible] run SkywalkNat.step Shadow.far CRTBarrel.barrel GateMirror.forward inverse
  leave150To20 leaveInv150To20 leaveAfter150To20 afterHead150 lowRest150 leaveStoreMapped150
  storePart1_150 storePart1Mid150 storePart2_150 leaveLowClose150 leaveClose150To20
  head150Prog full150Prog beforeStore150Prog storeMapped150Prog in
theorem leaveAfter150_valid (s : State) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : LeaveJ7.Admission.Inputs MixedWindow.j7 s z g0 s0)
    (nextSmall20 : Shadow7.SmallIfFar 163 20 (step^[15] z)) :
    CRTBarrel.LeaveSplice.Valid
      (run (GateMirror.forward (CRTBarrel.before 150 ++ Shadow7.leaveBarrel 150)) [] s) leaveAfter150To20 ∧
    (run (GateMirror.forward (afterHead150 ++ (lowRest150 ++ leaveStoreMapped150))) []
      (run (GateMirror.forward (CRTBarrel.before 150 ++ Shadow7.leaveBarrel 150)) [] s)).basis 1556 = false := by
  have vMov := CRTBarrel.LeaveSplice.moved_valid (j := MixedWindow.j7) (by decide) (by decide) h
  rw [show start MixedWindow.j7 = 150 from rfl, CRTWindow.split_ops] at vMov
  obtain ⟨va, vbc⟩ := vMov.parts
  have hb := before150_state s z g0 s0 h
  obtain ⟨sameB, backB⟩ := CRTBarrel.LeaveCut.barrel_pair MixedWindow.j7 (by decide) (by decide)
    _ (CRTBarrel.LeaveCut.input (by decide) (by decide) h)
  rw [show start MixedWindow.j7 = 150 from rfl] at sameB backB
  obtain ⟨vHead150, hhead_eq⟩ := leaveMove150_head_eq s z g0 s0 h
  have hhead_prog : ∀ m', run head150Prog m' s = swap2St (run (GateMirror.forward (Shadow7.leaveHeadOps 150)) [] s) := by
    intro m'; unfold head150Prog; exact hhead_eq m'
  let uA := run (GateMirror.forward (CRTBarrel.before 150)) [] s
  have huA : uA = run (GateMirror.forward (CRTBarrel.beforeReference 150)) [] s := hb []
  let uB := run (GateMirror.forward (Shadow7.leaveBarrel 150)) [] uA
  have huB_eq : uB = run (GateMirror.forward (CRTBarrel.before 150 ++ Shadow7.leaveBarrel 150)) [] s := by
    simp only [uB, uA, forward_app, run_append, run_take, List.drop_nil]
  have hspAfter : leaveAfter150To20 = afterHead150 ++ (lowRest150 ++ (leaveStoreMapped150 ++ (leaveLowClose150 ++ leaveClose150To20))) := by
    simp only [leaveAfter150To20, afterHead150, lowRest150, leaveLowStore150, Shadow7.lowSign, List.append_assoc]
  let uH := run (GateMirror.forward afterHead150) [] uB
  have huH_eq : uH = run head150Prog [] s := by
    simp only [uH, uB, uA, head150Prog, run_append, run_take, List.drop_nil]
    rw [hb [], sameB]
  have gflag := LeaveJ7.RecordedEvents.glueFlag MixedWindow.j7 (by decide) (by decide) s z g0 s0 ⟨h.farSmall, h.endSmall⟩
    h.odd h.record h.far h.side
  have hfront := LeaveJ7.entry_core MixedWindow.j7 (by decide) (by decide) s [] z
    (LeaveJ7.Admission.flags z g0 s0).1 (LeaveJ7.Admission.flags z g0 s0).2 ⟨h.farSmall, h.endSmall⟩
    h.ready h.fresh h.scratch h.temp
    (Shadow.far (Shadow7.sbP (start MixedWindow.j7)) 15 z ∧
      LeaveShadowRails.farKey (Shadow7.sbP (start MixedWindow.j7)) z = 0)
    (LeaveJ7.glueBound MixedWindow.j7 z (LeaveJ7.Admission.flags z g0 s0).2 ⟨h.farSmall, h.endSmall⟩) gflag
  dsimp only at hfront
  rw [show start MixedWindow.j7 = 150 from rfl] at hfront
  have h1558H : (run (GateMirror.forward (Shadow7.leaveHeadOps 150)) [] s).basis 1558 = false := by
    rw [show Shadow7.leaveHeadOps 150 = LeaveJ7.entryOps 150 ++ LeaveJ7.bodyOps MixedWindow.j7 from
        (LeaveJ7.head_eq MixedWindow.j7).symm, forward_app, run_append, run_take, List.drop_nil,
      LeaveReadoutFrame.preserved _ _ _ 1558 (fun hit => absurd (LeaveJ7.body_dest MixedWindow.j7 (by decide) (by decide) 1558 hit)
        (by unfold LeaveJ7.midT LeaveJ7.workT; decide))]
    exact hfront.2.2.2.2.1.2
  have hck := LeaveJ7.CoreCheckpoint.result MixedWindow.j7 (by decide) (by decide) s [] z
    (LeaveJ7.Admission.flags z g0 s0).1 (LeaveJ7.Admission.flags z g0 s0).2 ⟨h.farSmall, h.endSmall⟩
    h.ready h.fresh h.scratch h.temp h.odd h.room h.clean h.padding h.bank h.zero
    (LeaveJ7.RecordedParity.result MixedWindow.j7 (by decide) (by decide) s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record)
    (by rw [h.far, h.side]; exact LeaveTraceHistory.flags _ _)
    (LeaveJ7.RecordedEvents.result MixedWindow.j7 (by decide) (by decide) s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record).2
    gflag
  have hck_prog : LeaveJ7.CoreCheckpoint.program MixedWindow.j7 = GateMirror.forward (Shadow7.leaveHeadOps 150) := rfl
  rw [hck_prog] at hck
  have hgeo : Shadow7.sbP 150 = 173 ∧ Shadow7.b0P 150 = 960 ∧ Shadow7.e0P 150 = 1747 ∧ lows150 = 12 := by decide
  obtain ⟨hsb, hb0, he0, hlow12⟩ := hgeo
  have hmaskLR : Masked uH (GateMirror.interval (Shadow7.b0P 150) lows150 ||| GateMirror.interval 1559 39 ||| (1 <<< 1558)) := by
    intro q hq
    rw [Nat.testBit_or, Nat.testBit_or, testBit_interval150, testBit_interval150, testBit_one_shl150,
      Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at hq
    rw [huH_eq, hhead_prog]
    rcases hq with (⟨h1, h2⟩ | ⟨h1, h2⟩) | h3
    · rw [hb0] at h1 h2; rw [hlow12] at h2
      rw [swap2St_other q (by omega) (by omega) (by omega) (by omega)]
      exact hck.2.2.2 _ (List.mem_map.mpr ⟨q - 960, List.mem_range.mpr (by omega),
        by change Shadow7.b0P (start MixedWindow.j7) + (q - 960) = q
           rw [show start MixedWindow.j7 = 150 from rfl, hb0]; omega⟩)
    · rw [swap2St_other q (by omega) (by omega) (by omega) (by omega)]
      rw [show q = 1559 + (q - 1559) by omega]
      exact hck.1 ⟨q - 1559, by omega⟩
    · subst h3; rw [swap2St_other 1558 (by decide) (by decide) (by decide) (by decide)]; exact h1558H
  have hlr := ready_of_checkMask150 lowRest150 uH (1 <<< 1558) _ tail150_checks.1 hmaskLR
  let uLR := run (GateMirror.forward lowRest150) [] uH
  have hlr_prog : GateMirror.forward lowRest150 =
      borrowG4_150 ++ (Companion.restore smallA150 smallM150 smallC150 1556 1558 ++ releaseMaskP150) := by
    have h1 := lowStore150_parts
    have h2 : GateMirror.forward leaveLowStore150 =
        GateMirror.forward (Shadow7.lowSign 150) ++ GateMirror.forward lowRest150 := by
      unfold leaveLowStore150 Shadow7.lowSign lowRest150; simp only [forward_app, List.append_assoc]
    rw [h2] at h1; exact List.append_cancel_left h1
  have huLR_keep : ∀ q : Wire, q ≠ 1557 → q ≠ 1558 → q ∉ smallM150 → uLR.basis q = uH.basis q := by
    intro q h7 h8 hM
    change (run (GateMirror.forward lowRest150) [] uH).basis q = uH.basis q
    rw [hlr_prog, run_append, run_take, List.drop_nil, run_append, run_take, List.drop_nil]
    have hnr : q ∉ releaseMaskP150.map LeaveReadoutFrame.destination := by
      intro hm; simp only [releaseMaskP150, GateMirror.forward, front, erase, List.map_cons, List.map_nil,
        List.mem_cons, List.not_mem_nil, or_false, LeaveReadoutFrame.destination] at hm
      rcases hm with rfl | rfl | rfl <;> contradiction
    rw [LeaveReadoutFrame.preserved _ _ _ q hnr]
    have hrest := Companion.write smallA150 smallM150 smallC150 1556 1558 geom150_check.1 (run borrowG4_150 [] uH) []
      (fun w hw => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw; rw [List.mem_range] at hi
        have hl : lows150 = 12 := rfl
        rw [hl] at hi
        rw [borrowG4_150_keep uH (1559 + i) (by unfold Wire; omega) (by unfold Wire; omega)]
        exact hmaskLR (1559 + i) (by
          rw [Nat.testBit_or, Nat.testBit_or, testBit_interval150, testBit_interval150]
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          left; right; omega))
      (by
        rw [regValue_zero]; intro w hw
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw; rw [List.mem_range] at hi
        have hl : lows150 = 12 := rfl
        rw [hl] at hi
        rw [borrowG4_150_keep uH (Shadow7.b0P 150 + i) (by rw [hb0]; unfold Wire; omega) (by rw [hb0]; unfold Wire; omega)]
        exact hmaskLR (Shadow7.b0P 150 + i) (by
          rw [Nat.testBit_or, Nat.testBit_or, testBit_interval150]
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          left; left; rw [hlow12]; omega))
    rw [hrest.2.1 q hM, borrowG4_150_keep uH q h7 h8]
  have hmaskSM1 : Masked uLR storeAllow1_150 := by
    intro q hq
    unfold storeAllow1_150 at hq
    rw [Nat.testBit_or, testBit_interval150, testBit_interval150, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hq
    have hnotM : (q : Wire) ∉ smallM150 := by
      intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
      rcases hq with ⟨_, _⟩ | ⟨_, _⟩ <;> (unfold Wire at *; omega)
    rw [huLR_keep q (by rcases hq with ⟨_, _⟩ | ⟨_, _⟩ <;> (unfold Wire; omega))
        (by rcases hq with ⟨_, _⟩ | ⟨_, _⟩ <;> (unfold Wire; omega)) hnotM,
      huH_eq, hhead_prog]
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [swap2St_other q (by omega) (by omega) (by omega) (by omega)]
      rw [show q = 1559 + (q - 1559) by omega]
      exact hck.1 ⟨q - 1559, by omega⟩
    · rw [swap2St_other q (by omega) (by omega) (by omega) (by omega)]
      have hraw : (q : Wire) ∈ LeaveJ7.CoreCheckpoint.rawSites MixedWindow.j7 := by
        simp only [LeaveJ7.CoreCheckpoint.rawSites, List.mem_append, List.mem_range'_1]
        left; left; exact ⟨h1, by rw [show start MixedWindow.j7 = 150 from rfl]; omega⟩
      rw [hck.2.2.1 q hraw]
      exact LeaveJ7.native_carryJ_lt MixedWindow.j7 (by decide) (by decide) _ s h.ready q
        (by change 1556 ≤ q; omega)
        (by change q + 2 < Shadow7.e0P (start MixedWindow.j7); rw [show start MixedWindow.j7 = 150 from rfl, he0]; rw [he0] at h2; omega)
  have hsm1 := ready_of_checkMask150 storePart1_150 uLR (GateMirror.interval 1559 39) storeAllow1_150 tail150_checks.2.1 hmaskSM1
  let uSM1 := run (GateMirror.forward storePart1_150) [] uLR
  have h1558_uLR : uLR.basis 1558 = false := hlr.2 1558 (by rw [testBit_one_shl150]; decide)
  have h1558_uSM1 : uSM1.basis 1558 = false := by
    have hnot58 : (1558 : Wire) ∉ (GateMirror.forward storePart1Mid150).map LeaveReadoutFrame.destination := by
      rw [forward_map_dest]; intro hm; obtain ⟨g, hg, e⟩ := List.mem_map.mp hm
      exact of_decide_eq_true (List.all_eq_true.mp tail150_checks.2.2.1 g hg) e
    show (run (GateMirror.forward storePart1_150) [] uLR).basis 1558 = false
    rw [storePart1_150_fwd, run_append, run_take, List.drop_nil, run_append, run_take, List.drop_nil, run_x150]
    simp only [writeBit, Function.update_self]
    rw [LeaveReadoutFrame.preserved _ _ _ 1558 hnot58, run_x150]
    simp only [writeBit, Function.update_self, h1558_uLR]; rfl
  have hmake : Ready uSM1 [.make 1556 1557 1558] := ⟨h1558_uSM1, trivial⟩
  let uMk := run (GateMirror.forward [.make 1556 1557 1558]) [] uSM1
  have hmaskSM2 : Masked uMk (GateMirror.interval 1559 39) := by
    intro q hq
    rw [testBit_interval150, decide_eq_true_eq] at hq
    have hne58 : (q : Wire) ≠ 1558 := by omega
    dsimp only [uMk]; rw [fwd_make150, run_ccx150]
    simp only [writeBit, Function.update_of_ne hne58]
    exact hsm1.2 q (by rw [testBit_interval150, decide_eq_true_eq]; exact hq)
  have hsm2 := ready_of_checkMask150 storePart2_150 uMk 0 (GateMirror.interval 1559 39) tail150_checks.2.2.2.1 hmaskSM2
  have hsm_split : leaveStoreMapped150 = storePart1_150 ++ ([.make 1556 1557 1558] ++ storePart2_150) := by
    simp only [leaveStoreMapped150, storePart1_150, storePart1Mid150, storePart2_150, List.append_assoc, List.cons_append, List.nil_append]
  have hsm_ready : Ready uLR leaveStoreMapped150 := by
    rw [hsm_split]; exact ready_append _ _ _ hsm1.1 (ready_append _ _ _ hmake hsm2.1)
  have hw := whole150_result s [] z g0 s0 h nextSmall20
  have huBS_eq : run (GateMirror.forward leaveStoreMapped150) [] uLR = run beforeStore150Prog [] s := by
    have hfull : uLR = run (full150Prog ++ releaseMaskP150) [] s := by
      simp only [uLR, huH_eq, full150Prog, hlr_prog, run_append, run_take, List.drop_nil]
    rw [hfull]; simp only [beforeStore150Prog, run_append, run_take, List.drop_nil]
  have hclean_lc : ∀ q, (q = 1556 ∨ (1559 ≤ q ∧ q ≤ 1562)) → (run (GateMirror.forward leaveStoreMapped150) [] uLR).basis q = false := by
    intro q hq; rw [huBS_eq]
    rcases hq with rfl | ⟨h1, h2⟩
    · exact hw.2.2.2.2.2.2.2.2.2.2.2.1
    · have hnotM : (q : Wire) ∉ smallM150 := by
        intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
        unfold Wire at *; omega
      rw [hw.2.2.2.2.2.2.2.2.2.2.2.2.1 q (by unfold Wire at *; omega) (by unfold Wire at *; omega)
          (by unfold Wire at *; omega) hnotM, hhead_prog,
        swap2St_other q (by unfold Wire at *; omega) (by unfold Wire at *; omega)
          (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
      rw [show (q : Nat) = 1559 + ((q : Nat) - 1559) by unfold Wire at *; omega]
      exact hck.1 ⟨(q : Nat) - 1559, by unfold Wire at *; omega⟩
  have hlc_ready := (lowClose150_safe _ hclean_lc).1
  have hAfter_ready : Ready uB leaveAfter150To20 := by
    rw [hspAfter]
    exact ready_append _ _ _ (huB_eq ▸ vHead150.ready)
      (ready_append _ _ _ hlr.1 (ready_append _ _ _ hsm_ready hlc_ready))
  have hAfter_phys : ∀ g ∈ leaveAfter150To20, proper g = true := fun g hg =>
    List.all_eq_true.mp tail150_checks.2.2.2.2 g hg
  have hAfter_phase : ∀ t, (run (GateMirror.forward leaveAfter150To20) t uB).phase = uB.phase := by
    intro t
    have hpre_ph : uB.phase = s.phase := by
      rw [huB_eq]; exact GateMirror.no_phase _ s
    have hlen : (List.replicate (measurementCount (GateMirror.forward (CRTBarrel.before 150) ++ CRTBarrel.barrel 150 false)) false).length =
        measurementCount (GateMirror.forward (CRTBarrel.before 150) ++ CRTBarrel.barrel 150 false) := List.length_replicate
    let t0 := List.replicate (measurementCount (GateMirror.forward (CRTBarrel.before 150) ++ CRTBarrel.barrel 150 false)) false
    have hw_ph := (whole150_result s (t0 ++ t) z g0 s0 h nextSmall20).1
    unfold leave150To20 at hw_ph
    rw [run_append, run_take, show (t0 ++ t).drop (measurementCount (GateMirror.forward (CRTBarrel.before 150) ++ CRTBarrel.barrel 150 false)) = t by
      rw [← hlen, List.drop_left]] at hw_ph
    have hrun_uB : run (GateMirror.forward (CRTBarrel.before 150) ++ CRTBarrel.barrel 150 false) (t0 ++ t) s = uB := by
      rw [run_append, run_take, hb, sameB]
      show _ = run (GateMirror.forward (Shadow7.leaveBarrel 150)) [] uA
      rw [huA]
    rw [hrun_uB] at hw_ph
    exact hw_ph.trans hpre_ph.symm
  have hclean56 : (run (GateMirror.forward (afterHead150 ++ (lowRest150 ++ leaveStoreMapped150))) [] uB).basis 1556 = false := by
    have e := hclean_lc 1556 (Or.inl rfl)
    have hr : run (GateMirror.forward (afterHead150 ++ (lowRest150 ++ leaveStoreMapped150))) [] uB =
        run (GateMirror.forward leaveStoreMapped150) [] uLR := by
      simp only [uLR, uH, forward_app, run_append, run_take, List.drop_nil]
    rw [hr]; exact e
  rw [← huB_eq]
  exact ⟨⟨hAfter_phys, all_prepared _ uB hAfter_phys hAfter_phase, hAfter_ready⟩, hclean56⟩

attribute [local irreducible] run SkywalkNat.step Shadow.far CRTBarrel.barrel GateMirror.forward inverse
  leave150To20 leaveInv150To20 leaveAfter150To20 in
theorem leave150To20_roundtrip (s : State) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : LeaveJ7.Admission.Inputs MixedWindow.j7 s z g0 s0)
    (nextSmall20 : Shadow7.SmallIfFar 163 20 (step^[15] z)) (m n : List Bool) :
    run leaveInv150To20 n (run leave150To20 m s) = s := by
  obtain ⟨sameB, backB⟩ := CRTBarrel.LeaveCut.barrel_pair MixedWindow.j7 (by decide) (by decide)
    _ (CRTBarrel.LeaveCut.input (by decide) (by decide) h)
  rw [show start MixedWindow.j7 = 150 from rfl] at sameB backB
  have hb := before150_state s z g0 s0 h
  have hAfter_valid : CRTBarrel.LeaveSplice.Valid
      (run (GateMirror.forward (Shadow7.leaveBarrel 150)) [] (run (GateMirror.forward (CRTBarrel.beforeReference 150)) [] s))
      leaveAfter150To20 := by
    have v := (leaveAfter150_valid s z g0 s0 h nextSmall20).1
    rw [forward_app, run_append, run_take, List.drop_nil, hb []] at v
    exact v
  unfold leave150To20 leaveInv150To20
  simp only [run_append, run_take]
  rw [hb, sameB, hAfter_valid.undo_run, backB, ← hb []]
  exact before150_undo s z g0 s0 h _


/-! ### Section 4 (Stage 6B3): `leave150To20Red_pair`, `leave150To20Red_keeps`, `leave150To20Red_keeps_mirror` -/

section LeaveRed150Proofs

open CRTBarrel.LeaveSplice CRTBarrel.FlagCut CRTBarrel.FlagCut4 CRTBarrel.FlagCut6

theorem columnsP150_snoc :
    columnsP150 = colsC150 ++ [⟨false, none, Shadow7.a0P 150 - 1 + 16, Shadow7.bankW 150 16⟩] := rfl

theorem leaveAfter150_split4 :
    let top := Shadow7.a0P 150 + lows150 - 2
    leaveAfter150To20 = tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
      (tailD1_150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
        ([.make 1558 top 1559] ++ (chainMid150 ++ ([.pop 1558 top 1559] ++ tailE1_150))))))) := by
  have hw : wordGM 1614 columnsP150 = CRTBarrel.wordPre 1614 colsC150 ++
      (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++ CRTBarrel.wordPost 1614 colsC150) := by
    rw [columnsP150_snoc]
    exact CRTWindow.wordGM_snoc 1614 ⟨false, none, Shadow7.a0P 150 - 1 + 16, Shadow7.bankW 150 16⟩ rfl colsC150
  have hsw0 : Shadow7.storeW 150 0 = 1558 := by decide
  have hsw1 : Shadow7.storeW 150 1 = 1559 := by decide
  have hch : chainG (Shadow7.storeW 150)
      (fun i => if i = 0 then Shadow7.a0P 150 + lows150 - 2 else Shadow7.bankW 150 (lows150 + i - 1))
      [.cx (Shadow7.storeW 150 (Shadow7.liveW 150 - lows150 + 1)) 1557, .x 1557] 0 (Shadow7.liveW 150 - lows150 + 1) =
      [.make 1558 (Shadow7.a0P 150 + lows150 - 2) 1559] ++
        (chainMid150 ++ [.pop 1558 (Shadow7.a0P 150 + lows150 - 2) 1559]) := by
    simp only [chainG, chainMid150, hsw0, hsw1, Nat.zero_add, ↓reduceIte, List.append_assoc, List.cons_append,
      List.nil_append]
  unfold leaveAfter150To20 leaveJoinMove150 leaveLowStore150 leaveStoreMapped150
    tailD0_150 tailD1_150 tailE0_150 lowRest150_pub storeHead150 tailE1_150
  dsimp only
  rw [hw, hch]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- `CRTBarrel.beforeReference` around its flag make (`leaveFix3`'s first gate). -/
theorem ref150_split_flag :
    CRTBarrel.beforeReference 150 = LeaveJ7.entryOps 150 ++
      ([.make (Shadow7.sbP 150 + 1577) (Shadow7.sbP 150 + 1578) 1559] ++
        (([.cx (Shadow7.sbP 150 + 1577) 1560, .cx 1559 1560] ++ leaveFix4 150 (Shadow7.sbP 150) ++
          Shadow7.leaveFix5Move 150 (Shadow7.sbP 150)) ++ Shadow7.leaveAdjust 150)) := by
  unfold CRTBarrel.beforeReference LeaveJ7.entryOps leaveFix3
  simp only [List.append_assoc, List.cons_append, List.nil_append]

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

theorem lowRest150_1558 (t : State) :
    (run (GateMirror.forward lowRest150_pub) [] t).basis 1558 = false := by
  obtain ⟨X, hX⟩ : ∃ X, lowRest150_pub =
      X ++ [.pop (Shadow7.b0P 150 - 1) 1557 1558, .cx (Shadow7.a0P 150 - 1) 1557, .x 1557] := ⟨_, rfl⟩
  rw [hX, run_nil_append]
  generalize run (GateMirror.forward X) [] t = u
  obtain ⟨ph, f⟩ := u
  simp [GateMirror.forward, front, GateMirror.erase, run, measureAndCorrect, ECDSAAdd.correct, writeBit,
    Function.update_apply]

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

theorem red150_1558_make (t : State) :
    (run (GateMirror.forward tailE0_150) [] t).basis 1558 = true := by
  have hrt := red150_targets
  have he : storeHead150 = [.x 1558] ++ storeHead150.drop 1 := rfl
  rw [tailE0_150, run_nil_append, he, run_nil_append,
      keeps_of_targets _ _ (fun g hg => of_decide_eq_true (List.all_eq_true.mp hrt.2.2.2.1 g hg))]
  have hz := lowRest150_1558 t
  generalize run (GateMirror.forward lowRest150_pub) [] t = w at hz ⊢
  obtain ⟨ph, f⟩ := w; simp only at hz
  simp [GateMirror.forward, front, run, writeBit, Function.update_apply, hz]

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

theorem red150_run_nil_any (t : List Bool) (u : State) : run [] t u = u := rfl

/-- The after part of the 150 -> 20 leave up to the innermost store-chain link, and after it. -/
def linkPre150 : List Gate :=
  tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
    (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
      ([.make 1558 (Shadow7.a0P 150 + lows150 - 2) 1559] ++ chainHead150)))))

def linkPost150 : List Gate :=
  chainTail150 ++ ([.pop 1558 (Shadow7.a0P 150 + lows150 - 2) 1559] ++ tailE1_150)

theorem link150_checked :
    DI7Affine.pull linkPre150 (false, [1557]) = some (false, [1557]) ∧
    DI7Affine.pull (CRTBarrel.beforeReference 150) (false, [1557]) = some (false, []) ∧
    (List.range (Shadow7.wpP 150 + 15)).all (fun i => decide (Shadow7.bankW 150 i ≠ 1557)) = true := by
  decide +kernel

/-- The after part of the 150 -> 20 leave up to the selector pop. -/
def selPre150 : List Gate :=
  tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++ selHead150)

def selExpr150 : DI7Affine.Expr := (false, 1565 :: selSources150)

abbrev barrelSafe150 (q : Wire) : Prop := q < 1556 ∨ (1566 ≤ q ∧ q ≠ Shadow7.e0P 150 + 7)

theorem sel150_checked :
    DI7Affine.pull selPre150 selExpr150 = some selExpr150 ∧
    DI7Affine.pull (CRTBarrel.beforeReference 150) selExpr150 = some (false, [Shadow7.e0P 150 + 7]) ∧
    selExpr150.2.all (fun q => decide (1556 ≤ q ∧ q < 1566 ∨ q = Shadow7.e0P 150 + 7)) = true ∧
    (List.range (Shadow7.wpP 150 + 15)).all (fun i => decide (barrelSafe150 (Shadow7.bankW 150 i))) = true ∧
    selSources150.all (fun q => decide (q ≠ 1565)) = true := by
  unfold barrelSafe150
  decide +kernel

theorem barrel150_safe : AllAT (fun _ => True) barrelSafe150 (Shadow7.leaveBarrel 150) := by
  obtain ⟨_, _, _, bank, _⟩ := sel150_checked
  have bankT (i : Nat) (h : i < Shadow7.wpP 150 + 15) : barrelSafe150 (Shadow7.bankW 150 i) :=
    of_decide_eq_true (List.all_eq_true.mp bank i (List.mem_range.mpr h))
  have stage (xs : List Wire) (d n : Nat) (bound : n + d ≤ Shadow7.wpP 150 + 15) :
      AllAT (fun _ => True) barrelSafe150 (stageG 1613 (Shadow7.bankW 150) xs d n) :=
    allAT_stageG _ _ _ _ _ ⟨trivial, by unfold barrelSafe150; decide⟩ (fun _ _ => trivial)
      (fun i used => ⟨⟨trivial, bankT i (by omega)⟩, ⟨trivial, bankT (i + d) (by omega)⟩⟩)
  unfold Shadow7.leaveBarrel
  exact allAT_append (allAT_append (allAT_append (stage _ _ _ (by decide))
    (stage _ _ _ (by decide))) (stage _ _ _ (by decide))) (stage _ _ _ (by decide))

/-- The selector relation in front of the 150 -> 20 selector pop. -/
theorem sel150_rel (s : State) (zero7 : s.basis (Shadow7.e0P 150 + 7) = false) :
    DI7Affine.eval selExpr150 (run (GateMirror.forward selPre150) [] (run (GateMirror.forward (Shadow7.leaveBarrel 150)) []
      (run (GateMirror.forward (CRTBarrel.beforeReference 150)) [] s))).basis = false := by
  obtain ⟨pA, pB, wires, _, _⟩ := sel150_checked
  have e1 := DI7Affine.pull_sound _ _ _ pA (run (GateMirror.forward (Shadow7.leaveBarrel 150)) []
    (run (GateMirror.forward (CRTBarrel.beforeReference 150)) [] s))
  have e2 := DI7Affine.pull_sound _ _ _ pB s
  have bar : DI7Affine.eval selExpr150 (run (GateMirror.forward (Shadow7.leaveBarrel 150)) []
      (run (GateMirror.forward (CRTBarrel.beforeReference 150)) [] s)).basis =
      DI7Affine.eval selExpr150 (run (GateMirror.forward (CRTBarrel.beforeReference 150)) [] s).basis := by
    unfold DI7Affine.eval
    refine congrArg (selExpr150.1 ^^ ·) (DI7Affine.parity_congr _ _ _ fun q hq => ?_)
    have hq' := of_decide_eq_true (List.all_eq_true.mp wires q hq)
    apply keeps_of_targets (Shadow7.leaveBarrel 150) q _ []
    intro g hg eq
    have := (barrel150_safe g hg).2
    rw [eq] at this
    unfold barrelSafe150 at this
    have e0v : Shadow7.e0P 150 = 1747 := by decide
    unfold Wire at *
    omega
  rw [← e1, bar, ← e2]
  show (false ^^ (s.basis (Shadow7.e0P 150 + 7) ^^ false)) = false
  rw [zero7]; rfl

theorem link150_zero (s : State) :
    (run (GateMirror.forward linkPre150) [] (run (GateMirror.forward (Shadow7.leaveBarrel 150)) []
      (run (GateMirror.forward (CRTBarrel.beforeReference 150)) [] s))).basis 1557 = false := by
  obtain ⟨pA, pB, bank⟩ := link150_checked
  have bankT (i : Nat) (h : i < Shadow7.wpP 150 + 15) : Shadow7.bankW 150 i ≠ 1557 :=
    of_decide_eq_true (List.all_eq_true.mp bank i (List.mem_range.mpr h))
  have barrelSafe : AllAT (fun _ => True) (· ≠ 1557) (Shadow7.leaveBarrel 150) := by
    have stage (xs : List Wire) (d n : Nat) (bound : n + d ≤ Shadow7.wpP 150 + 15) :
        AllAT (fun _ => True) (· ≠ 1557) (stageG 1613 (Shadow7.bankW 150) xs d n) :=
      allAT_stageG _ _ _ _ _ ⟨trivial, by decide⟩ (fun _ _ => trivial)
        (fun i used => ⟨⟨trivial, bankT i (by omega)⟩, ⟨trivial, bankT (i + d) (by omega)⟩⟩)
    unfold Shadow7.leaveBarrel
    exact allAT_append (allAT_append (allAT_append (stage _ _ _ (by decide))
      (stage _ _ _ (by decide))) (stage _ _ _ (by decide))) (stage _ _ _ (by decide))
  have e1 := DI7Affine.pull_sound _ _ _ pA (run (GateMirror.forward (Shadow7.leaveBarrel 150)) []
    (run (GateMirror.forward (CRTBarrel.beforeReference 150)) [] s))
  have e2 := DI7Affine.pull_sound _ _ _ pB s
  simp only [DI7Affine.eval, DI7Affine.parity, List.foldr_cons, List.foldr_nil, Bool.xor_false,
    Bool.false_xor] at e1 e2
  rw [← e1, keeps_of_targets (Shadow7.leaveBarrel 150) 1557 (fun g hg => (barrelSafe g hg).2), ← e2]

attribute [local irreducible] run SkywalkNat.step Shadow.far CRTBarrel.barrel CRTBarrel.before
  CRTBarrel.beforeReference LeaveJ7.entryOps leaveFix4 Shadow7.leaveFix5Move Shadow7.leaveAdjust
  Shadow7.leaveBarrel leaveAfter150To20 afterRow150 tailD0_150 tailD1_150 tailE0_150 chainMid150 tailE1_150 tailE1_150S pairGM in
theorem leave150To20Red_pair (s : State) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : LeaveJ7.Admission.Inputs MixedWindow.j7 s z g0 s0)
    (nextSmall20 : Shadow7.SmallIfFar 163 20 (step^[15] z)) :
    (∀ m, run leave150To20Red m s = run leave150To20 m s) ∧
    (∀ m n, run leaveInv150To20Red n (run leave150To20Red m s) = s) := by
  have vMov := CRTBarrel.LeaveSplice.moved_valid (j := MixedWindow.j7) (by decide) (by decide) h
  rw [show start MixedWindow.j7 = 150 from rfl, CRTBarrel.LeaveCut.move_shape] at vMov
  obtain ⟨vRef, _⟩ := vMov.parts
  obtain ⟨sameB, backB⟩ := CRTBarrel.LeaveCut.barrel_pair MixedWindow.j7 (by decide) (by decide)
    _ (CRTBarrel.LeaveCut.input (by decide) (by decide) h)
  rw [show start MixedWindow.j7 = 150 from rfl] at sameB backB
  have hrt := red150_targets
  -- the shared before part: the reduced `CRTBarrel.before 150` runs as the reference on admitted inputs
  let uA := run (GateMirror.forward (CRTBarrel.beforeReference 150)) [] s
  have hbef (m : List Bool) : run (GateMirror.forward (CRTBarrel.before 150)) m s = uA :=
    before150_state s z g0 s0 h m
  let uB := run (GateMirror.forward (Shadow7.leaveBarrel 150)) [] uA
  have huB_eq : uB = run (GateMirror.forward (CRTBarrel.before 150 ++ Shadow7.leaveBarrel 150)) [] s := by
    simp only [uB, forward_app, run_append, run_take, List.drop_nil, hbef]
  have vAft : Valid uB leaveAfter150To20 := huB_eq ▸ (leaveAfter150_valid s z g0 s0 h nextSmall20).1
  let top : Wire := Shadow7.a0P 150 + lows150 - 2
  -- 1. the high column (16) of the join word is idle: its shadow is clear after the entry
  have huB_a16 : (run (GateMirror.forward tailD0_150) [] uB).basis (Shadow7.a0P 150 - 1 + 16) = false := by
    have e0 := DeadJoin.entry_top_zero (j := MixedWindow.j7) (by decide) h
    rw [show start MixedWindow.j7 = 150 from rfl] at e0
    have kR : ∀ g ∈ [Gate.make (Shadow7.sbP 150 + 1577) (Shadow7.sbP 150 + 1578) 1559,
        Gate.cx (Shadow7.sbP 150 + 1577) 1560, Gate.cx 1559 1560] ++ leaveFix4 150 (Shadow7.sbP 150) ++
        Shadow7.leaveFix5Move 150 (Shadow7.sbP 150) ++ Shadow7.leaveAdjust 150 ++ Shadow7.leaveBarrel 150 ++
        tailD0_150, GateMirror.target g ≠ Shadow7.a0P 150 - 1 + 16 :=
      fun g hg => of_decide_eq_true (List.all_eq_true.mp hrt.1 g hg)
    have hsplit : CRTBarrel.beforeReference 150 ++ (Shadow7.leaveBarrel 150 ++ tailD0_150) =
        LeaveJ7.entryOps 150 ++ (([Gate.make (Shadow7.sbP 150 + 1577) (Shadow7.sbP 150 + 1578) 1559,
          Gate.cx (Shadow7.sbP 150 + 1577) 1560, Gate.cx 1559 1560] ++ leaveFix4 150 (Shadow7.sbP 150) ++
          Shadow7.leaveFix5Move 150 (Shadow7.sbP 150) ++ Shadow7.leaveAdjust 150 ++ Shadow7.leaveBarrel 150 ++
          tailD0_150)) := by
      rw [ref150_split_flag]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    have hrun : run (GateMirror.forward tailD0_150) [] uB =
        run (GateMirror.forward (CRTBarrel.beforeReference 150 ++ (Shadow7.leaveBarrel 150 ++ tailD0_150))) [] s := by
      simp only [uB, uA, forward_app, run_append, run_take, List.drop_nil]
    rw [hrun, hsplit, run_nil_append, keeps_of_targets _ _ kR]
    exact e0
  -- 2. the flag 1559 equals the side flag `e0P + 4` before the after-part pop
  have hv1559 :
      let uMid := run (GateMirror.forward (tailD0_150 ++
        (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++ tailD1_150))) [] uB
      uMid.basis 1559 = uMid.basis (Shadow7.e0P 150 + 4) := by
    have vFl : Valid s (LeaveJ7.entryOps 150 ++
        ([.make (Shadow7.sbP 150 + 1577) (Shadow7.sbP 150 + 1578) 1559] ++
          (([.cx (Shadow7.sbP 150 + 1577) 1560, .cx 1559 1560] ++ leaveFix4 150 (Shadow7.sbP 150) ++
            Shadow7.leaveFix5Move 150 (Shadow7.sbP 150)) ++ Shadow7.leaveAdjust 150))) := ref150_split_flag ▸ vRef
    have imp0 : s.basis (Shadow7.sbP 150 + 1578) = true → s.basis (Shadow7.sbP 150 + 1577) = true := by
      have hf := h.far; have hs := h.side
      rw [show start MixedWindow.j7 = 150 from rfl] at hf hs
      rw [hrt.2.2.2.2.2.1, hrt.2.2.2.2.2.2, hs, hf]
      intro h'; exact ((Bool.and_eq_true _ _).mp h').1
    have imp1 : (run (GateMirror.forward (LeaveJ7.entryOps 150)) [] s).basis (Shadow7.sbP 150 + 1578) = true →
        (run (GateMirror.forward (LeaveJ7.entryOps 150)) [] s).basis (Shadow7.sbP 150 + 1577) = true := by
      rw [keeps_of_targets _ _ (fun g hg => (of_decide_eq_true (List.all_eq_true.mp hrt.2.1 g hg)).2),
          keeps_of_targets _ _ (fun g hg => (of_decide_eq_true (List.all_eq_true.mp hrt.2.1 g hg)).1)]
      exact imp0
    have hmk := make_flag (Shadow7.sbP 150 + 1577) (Shadow7.sbP 150 + 1578) 1559 _
      vFl.parts.2.parts.1.ready.1 (by decide) imp1
    have hkeep (q : Wire) (hq : q = 1559 ∨ q = Shadow7.e0P 150 + 4) :
        (run (GateMirror.forward (tailD0_150 ++
          (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++ tailD1_150))) [] uB).basis q =
        (run (GateMirror.forward [.make (Shadow7.sbP 150 + 1577) (Shadow7.sbP 150 + 1578) 1559]) []
          (run (GateMirror.forward (LeaveJ7.entryOps 150)) [] s)).basis q := by
      have kA : ∀ g ∈ [Gate.cx (Shadow7.sbP 150 + 1577) 1560, Gate.cx 1559 1560] ++ leaveFix4 150 (Shadow7.sbP 150) ++
          Shadow7.leaveFix5Move 150 (Shadow7.sbP 150) ++ Shadow7.leaveAdjust 150 ++ Shadow7.leaveBarrel 150 ++
          tailD0_150 ++ pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++ tailD1_150,
          GateMirror.target g ≠ q := fun g hg => by
        have ht := of_decide_eq_true (List.all_eq_true.mp hrt.2.2.1 g hg)
        rcases hq with rfl | rfl; exact ht.1; exact ht.2
      have hrun : run (GateMirror.forward (tailD0_150 ++
          (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++ tailD1_150))) [] uB =
          run (GateMirror.forward ([Gate.cx (Shadow7.sbP 150 + 1577) 1560, Gate.cx 1559 1560] ++
            leaveFix4 150 (Shadow7.sbP 150) ++ Shadow7.leaveFix5Move 150 (Shadow7.sbP 150) ++ Shadow7.leaveAdjust 150 ++
            Shadow7.leaveBarrel 150 ++ tailD0_150 ++
            pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++ tailD1_150)) []
            (run (GateMirror.forward [.make (Shadow7.sbP 150 + 1577) (Shadow7.sbP 150 + 1578) 1559]) []
              (run (GateMirror.forward (LeaveJ7.entryOps 150)) [] s)) := by
        simp only [uB, uA, ref150_split_flag, forward_app, run_append, run_take, List.drop_nil, List.append_assoc]
      rw [hrun, keeps_of_targets _ q kA]
    dsimp only
    rw [hkeep 1559 (Or.inl rfl), hkeep (Shadow7.e0P 150 + 4) (Or.inr rfl), ← hrt.2.2.2.2.2.1]
    exact hmk
  -- 3. the chain head 1558 is set at the store's make and pop
  have vAft4 : Valid uB (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
      (tailD1_150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
        ([.make 1558 top 1559] ++ (chainMid150 ++ ([.pop 1558 top 1559] ++ tailE1_150)))))))) :=
    leaveAfter150_split4 ▸ vAft
  have h1558_M : (run (GateMirror.forward (tailD0_150 ++
      (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
      (tailD1_150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ tailE0_150))))) [] uB).basis 1558 = true := by
    simp only [run_nil_append]; exact red150_1558_make _
  have h1558_P : (run (GateMirror.forward (tailD0_150 ++
      (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
      (tailD1_150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
        ([.make 1558 top 1559] ++ chainMid150))))))) [] uB).basis 1558 = true := by
    simp only [run_nil_append]
    rw [keeps_of_targets _ _ (fun g hg => of_decide_eq_true (List.all_eq_true.mp hrt.2.2.2.2.1 g hg)),
        keeps_of_targets [.make 1558 top 1559] 1558 (fun g hg => by simp at hg; subst hg; simp [GateMirror.target])]
    exact red150_1558_make _
  have hvPop59 :
      let uP := run (GateMirror.forward (tailD0_150 ++
        (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1_150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ chainMid150))))))) [] uB
      uP.basis 1559 = uP.basis top := by
    have vP : Valid uB ((tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1_150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ chainMid150)))))) ++ ([.pop 1558 top 1559] ++ tailE1_150)) := by
      simpa only [List.append_assoc] using vAft4
    have val := vP.parts.2.parts.1.prepared.1
    simp only [GateMirror.ValueOK] at val
    dsimp only; rw [val, h1558_P, Bool.true_and]
  -- 3a. selector receiver (spariev 59c20890, as on the 15-tick leaves): the pop of 1565 becomes its XOR receiver
  have zero7 : s.basis (Shadow7.e0P 150 + 7) = false :=
    h.zero _ (by simp [LeaveJ7.watched, show start MixedWindow.j7 = 150 from rfl])
  have assoc3 (X Y : List Gate) : tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
      (X ++ Y)) = (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++ X)) ++ Y := by
    simp only [List.append_assoc]
  -- the prefix through `tailD1`: old pop vs receiver
  have prefO : tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++ tailD1_150) =
      selPre150 ++ (selPop150 :: selTail150) := by
    rw [tailD1_150_split]; simp only [selPre150, List.append_assoc]
  have prefN : tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++ tailD1S150) =
      selPre150 ++ (DI7Affine.clear false selSources150 1565 ++ selTail150) := by
    rw [tailD1S150_split]; simp only [selPre150, List.append_assoc]
  have away : ∀ q ∈ selSources150, q ≠ 1565 := fun q hq =>
    of_decide_eq_true (List.all_eq_true.mp sel150_checked.2.2.2.2 q hq)
  have rel : DI7Affine.eval (false, 1565 :: selSources150) (run (GateMirror.forward selPre150) [] uB).basis = false :=
    sel150_rel s zero7
  have vPre : Valid uB ((tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++ tailD1_150)) ++
      ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
        ([.make 1558 top 1559] ++ (chainMid150 ++ ([.pop 1558 top 1559] ++ tailE1_150)))))) := by
    rw [← assoc3]; exact vAft4
  have rawP : DeadJoin.RawValid uB (selPre150 ++ (Gate.pop 1560 (OB5.sig (150 + 14) (150 + 1048)) 1565 ::
      selTail150)) := by
    have v := vPre.parts.1
    rw [prefO] at v
    exact ⟨v.physical, v.prepared, v.ready⟩
  obtain ⟨vPS, samePS⟩ := DI7Affine.raw_replace_pop _ _ _ _ _ false selSources150 uB rawP away rel
  have eqD1 : run (GateMirror.forward (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
      tailD1S150))) [] uB = run (GateMirror.forward (tailD0_150 ++
        (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++ tailD1_150))) [] uB := by
    rw [prefN, prefO]; exact samePS []
  have vRest : Valid (run (GateMirror.forward (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
      tailD1S150))) [] uB) ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
        ([.make 1558 top 1559] ++ (chainMid150 ++ ([.pop 1558 top 1559] ++ tailE1_150))))) := by
    rw [eqD1]; exact vPre.parts.2
  have vPN : DeadJoin.RawValid uB (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
      tailD1S150)) := by rw [prefN]; exact vPS
  have vAllN := DeadJoin.raw_append vPN ⟨vRest.physical, vRest.prepared, vRest.ready⟩
  have selEq : run (GateMirror.forward (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
      (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
        ([.make 1558 top 1559] ++ (chainMid150 ++ ([.pop 1558 top 1559] ++ tailE1_150))))))))) [] uB =
      run (GateMirror.forward leaveAfter150To20) [] uB := by
    rw [assoc3, run_nil_append, eqD1, ← run_nil_append, ← assoc3, ← leaveAfter150_split4]
  -- transport the old facts to the new prefix
  have hv1559o := hv1559
  have h1558_Mo := h1558_M
  have hvPop59o := hvPop59
  have vAft4 : Valid uB (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
      (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
        ([.make 1558 top 1559] ++ (chainMid150 ++ ([.pop 1558 top 1559] ++ tailE1_150)))))))) := by
    rw [assoc3]; exact ⟨vAllN.physical, vAllN.prepared, vAllN.ready⟩
  have hv1559 :
      let uMid := run (GateMirror.forward (tailD0_150 ++
        (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++ tailD1S150))) [] uB
      uMid.basis 1559 = uMid.basis (Shadow7.e0P 150 + 4) := by
    dsimp only; rw [eqD1]; exact hv1559o
  have h1558_M : (run (GateMirror.forward (tailD0_150 ++
      (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
      (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ tailE0_150))))) [] uB).basis 1558 = true := by
    rw [assoc3, run_nil_append, eqD1, ← run_nil_append, ← assoc3]; exact h1558_Mo
  have hvPop59 :
      let uP := run (GateMirror.forward (tailD0_150 ++
        (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ chainMid150))))))) [] uB
      uP.basis 1559 = uP.basis top := by
    have old := hvPop59o
    dsimp only at old ⊢
    rw [assoc3, run_nil_append, eqD1, ← run_nil_append, ← assoc3]; exact old
  -- 3b. chain top: the innermost store-chain link computes straight into the clean wire 1557
  have shapeO : tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
      (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
        ([.make 1558 top 1559] ++ (chainMid150 ++ ([.pop 1558 top 1559] ++ tailE1_150))))))) =
      linkPre150 ++ (linkOld150 ++ linkPost150) := by
    rw [chain150_split]; simp only [linkPre150, linkPost150, top, List.append_assoc]
  have shapeN : tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
      (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
        ([.make 1558 top 1559] ++ (chainMid150S ++ ([.pop 1558 top 1559] ++ tailE1_150))))))) =
      linkPre150 ++ (linkNew150 ++ linkPost150) := by
    simp only [chainMid150S, linkPre150, linkPost150, top, List.append_assoc]
  have rawO : DeadJoin.RawValid uB (linkPre150 ++
      ([.make (Shadow7.storeW 150 chainH150) (chainSeq150 chainH150) (Shadow7.storeW 150 (chainH150 + 1)),
        .cx (Shadow7.storeW 150 (chainH150 + 1)) 1557, .x 1557,
        .pop (Shadow7.storeW 150 chainH150) (chainSeq150 chainH150) (Shadow7.storeW 150 (chainH150 + 1))] ++
        linkPost150)) := by
    have v := vAft4
    rw [shapeO] at v
    exact ⟨v.physical, v.prepared, v.ready⟩
  obtain ⟨vN, eqN⟩ := DI7Affine.rawReplaceLink linkPre150 linkPost150 _ _ _ 1557 uB rawO
    (link150_zero s) (by decide) (by decide) (by decide)
  have vAft4S : Valid uB (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
      (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
        ([.make 1558 top 1559] ++ (chainMid150S ++ ([.pop 1558 top 1559] ++ tailE1_150)))))))) := by
    rw [shapeN]; exact ⟨vN.physical, vN.prepared, vN.ready⟩
  have eqMid : run (GateMirror.forward (linkPre150 ++ linkNew150)) [] uB =
      run (GateMirror.forward (linkPre150 ++ linkOld150)) [] uB := by
    rw [run_nil_append, run_nil_append]; exact eqN
  have pS : tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
      (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
        ([.make 1558 top 1559] ++ chainMid150S))))) = (linkPre150 ++ linkNew150) ++ chainTail150 := by
    simp only [chainMid150S, linkPre150, top, List.append_assoc]
  have pO : tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
      (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
        ([.make 1558 top 1559] ++ chainMid150))))) = (linkPre150 ++ linkOld150) ++ chainTail150 := by
    rw [chain150_split]; simp only [linkPre150, top, List.append_assoc]
  have hvPop59S :
      let uP := run (GateMirror.forward (tailD0_150 ++
        (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ chainMid150S))))))) [] uB
      uP.basis 1559 = uP.basis top := by
    have old := hvPop59
    dsimp only at old ⊢
    rw [pO, run_nil_append] at old
    rw [pS, run_nil_append, eqMid]
    exact old
  have endEq : run (GateMirror.forward (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
      (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
        ([.make 1558 top 1559] ++ (chainMid150S ++ ([.pop 1558 top 1559] ++ tailE1_150))))))))) [] uB =
      run (GateMirror.forward leaveAfter150To20) [] uB := by
    rw [← selEq, shapeN, shapeO, ← List.append_assoc, ← List.append_assoc, run_nil_append,
      run_nil_append (linkPre150 ++ linkOld150), eqMid]
  -- 3c. low chain top: `1556` is clean right after the innermost low link, which becomes `x; pop` on `1556`
  have hc56 : (run (GateMirror.forward (afterHead150 ++ (lowRest150 ++ leaveStoreMapped150))) [] uB).basis 1556 = false := by
    have e := (leaveAfter150_valid s z g0 s0 h nextSmall20).2
    rw [← huB_eq] at e; exact e
  have innerEq : run (GateMirror.forward (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ chainMid150S))))))) [] uB =
      run (GateMirror.forward (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1_150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ chainMid150))))))) [] uB := by
    rw [pS, run_nil_append (linkPre150 ++ linkNew150), eqMid, ← run_nil_append (linkPre150 ++ linkOld150), ← pO,
      assoc3 tailD1S150, run_nil_append (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++ tailD1S150)), eqD1,
      ← run_nil_append (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++ tailD1_150)), ← assoc3 tailD1_150]
  have prefEq : run (GateMirror.forward (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ (chainMid150S ++ [.pop 1558 top 1559])))))))) [] uB =
      run (GateMirror.forward (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1_150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ (chainMid150 ++ [.pop 1558 top 1559])))))))) [] uB := by
    rw [show (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ (chainMid150S ++ [.pop 1558 top 1559]))))))) = (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ chainMid150S)))))) ++ [.pop 1558 top 1559] by simp only [List.append_assoc],
      show (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1_150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ (chainMid150 ++ [.pop 1558 top 1559]))))))) = (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1_150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ chainMid150)))))) ++ [.pop 1558 top 1559] by simp only [List.append_assoc],
      run_nil_append _ [.pop 1558 top 1559], run_nil_append _ [.pop 1558 top 1559], innerEq]
  have hQ : afterHead150 ++ (lowRest150 ++ leaveStoreMapped150) =
      (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1_150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ (chainMid150 ++ [.pop 1558 top 1559]))))))) ++ (lowPre150 ++ (lowOld150 ++ lowPost150)) := by
    have d1 : leaveAfter150To20 = afterHead150 ++ (lowRest150 ++ (leaveStoreMapped150 ++ (leaveLowClose150 ++ leaveClose150To20))) := by
      simp only [leaveAfter150To20, afterHead150, lowRest150, leaveLowStore150, Shadow7.lowSign, List.append_assoc]
    have e : (afterHead150 ++ (lowRest150 ++ leaveStoreMapped150)) ++ (leaveLowClose150 ++ leaveClose150To20) =
        ((tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1_150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ (chainMid150 ++ [.pop 1558 top 1559]))))))) ++ (lowPre150 ++ (lowOld150 ++ lowPost150))) ++ (leaveLowClose150 ++ leaveClose150To20) := by
      have e2 : ((tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1_150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ (chainMid150 ++ [.pop 1558 top 1559]))))))) ++ (lowPre150 ++ (lowOld150 ++ lowPost150))) ++ (leaveLowClose150 ++ leaveClose150To20) = leaveAfter150To20 := by
        rw [leaveAfter150_split4, tailE1_150_low_split]; simp only [top, List.append_assoc, List.cons_append, List.nil_append]
      rw [e2, d1]; simp only [List.append_assoc]
    exact List.append_cancel_right e
  have vLow : Valid uB ((tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ (chainMid150S ++ [.pop 1558 top 1559]))))))) ++ (lowPre150 ++ (lowOld150 ++ (lowPost150 ++ (leaveLowClose150 ++ leaveClose150To20))))) := by
    have v := vAft4S
    rw [tailE1_150_low_split] at v
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using v
  obtain ⟨vLowN, eqLow⟩ := lowLinkSplice (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ (chainMid150S ++ [.pop 1558 top 1559]))))))) (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1_150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ (chainMid150 ++ [.pop 1558 top 1559]))))))) lowPre150 lowPost150 (leaveLowClose150 ++ leaveClose150To20)
    (afterHead150 ++ (lowRest150 ++ leaveStoreMapped150)) (1558 + (lows150 - 2)) (Shadow7.b0P 150 - 1 + (lows150 - 2)) (1558 + (lows150 - 1)) 1556 uB vLow prefEq hQ hc56 lowPost150_keeps
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hS : tailE1_150S = lowPre150 ++ ([.x 1556, .pop (1558 + (lows150 - 2)) (Shadow7.b0P 150 - 1 + (lows150 - 2)) 1556] ++ (lowPost150 ++ (leaveLowClose150 ++ leaveClose150To20))) := by
    simp only [tailE1_150S, lowNew150]
  have hO : tailE1_150 = lowPre150 ++ ([.make (1558 + (lows150 - 2)) (Shadow7.b0P 150 - 1 + (lows150 - 2)) (1558 + (lows150 - 1)), .cx (1558 + (lows150 - 1)) 1556, .x 1556, .pop (1558 + (lows150 - 2)) (Shadow7.b0P 150 - 1 + (lows150 - 2)) (1558 + (lows150 - 1))] ++ (lowPost150 ++ (leaveLowClose150 ++ leaveClose150To20))) := by
    rw [tailE1_150_low_split]; simp only [lowOld150]
  have vAft4T : Valid uB (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
      (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
        ([.make 1558 top 1559] ++ (chainMid150S ++ ([.pop 1558 top 1559] ++ tailE1_150S)))))))) := by
    rw [hS]; simpa only [List.append_assoc, List.cons_append, List.nil_append] using vLowN
  have endEqL : run (GateMirror.forward (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
      (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
        ([.make 1558 top 1559] ++ (chainMid150S ++ ([.pop 1558 top 1559] ++ tailE1_150S))))))))) [] uB =
      run (GateMirror.forward leaveAfter150To20) [] uB := by
    rw [← endEq, hS, hO]
    have eN : tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ (chainMid150S ++ ([.pop 1558 top 1559] ++
            (lowPre150 ++ ([.x 1556, .pop (1558 + (lows150 - 2)) (Shadow7.b0P 150 - 1 + (lows150 - 2)) 1556] ++ (lowPost150 ++ (leaveLowClose150 ++ leaveClose150To20))))))))))) =
        (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ (chainMid150S ++ [.pop 1558 top 1559]))))))) ++ (lowPre150 ++ ([.x 1556, .pop (1558 + (lows150 - 2)) (Shadow7.b0P 150 - 1 + (lows150 - 2)) 1556] ++ (lowPost150 ++ (leaveLowClose150 ++ leaveClose150To20)))) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have eO : tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ (chainMid150S ++ ([.pop 1558 top 1559] ++
            (lowPre150 ++ ([.make (1558 + (lows150 - 2)) (Shadow7.b0P 150 - 1 + (lows150 - 2)) (1558 + (lows150 - 1)), .cx (1558 + (lows150 - 1)) 1556, .x 1556, .pop (1558 + (lows150 - 2)) (Shadow7.b0P 150 - 1 + (lows150 - 2)) (1558 + (lows150 - 1))] ++ (lowPost150 ++ (leaveLowClose150 ++ leaveClose150To20))))))))))) =
        (tailD0_150 ++ (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16) ++
        (tailD1S150 ++ ([.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559] ++ (tailE0_150 ++
          ([.make 1558 top 1559] ++ (chainMid150S ++ [.pop 1558 top 1559]))))))) ++ (lowPre150 ++ ([.make (1558 + (lows150 - 2)) (Shadow7.b0P 150 - 1 + (lows150 - 2)) (1558 + (lows150 - 1)), .cx (1558 + (lows150 - 1)) 1556, .x 1556, .pop (1558 + (lows150 - 2)) (Shadow7.b0P 150 - 1 + (lows150 - 2)) (1558 + (lows150 - 1))] ++ (lowPost150 ++ (leaveLowClose150 ++ leaveClose150To20)))) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [eN, eO]; exact eqLow
  -- 4. the four after-part cuts
  have haft_rep := replace4
    tailD0_150 (pairGM false 1614 (Shadow7.a0P 150 - 1 + 16) (Shadow7.bankW 150 16))
    tailD1S150 [.pop (Shadow7.e0P 150 + 3) (Shadow7.e0P 150 + 4) 1559]
    tailE0_150 [.make 1558 top 1559]
    chainMid150S [.pop 1558 top 1559]
    tailE1_150S
    [] []
    [.CX (Shadow7.e0P 150 + 4) 1559] [.CX (Shadow7.e0P 150 + 4) 1559]
    [.CX top 1559] [.CX top 1559]
    [.CX top 1559] [.CX top 1559]
    uB vAft4T
    (fun t => (red150_run_nil_any t _).trans (pair_high_id 1614 _ _ _ (by decide) huB_a16).symm)
    (fun t => (red150_run_nil_any t _).trans (pair_high_id 1614 _ _ _ (by decide) huB_a16))
    (fun t => erase_cx _ _ _ _ hv1559 t)
    (fun t => erase_cx_back _ _ _ _ (by decide) hv1559 t)
    (fun t => ccx_cx 1558 top 1559 _ (fun _ => h1558_M) t)
    (fun t => ccx_cx_back 1558 top 1559 _ (by decide) (fun _ => h1558_M) t)
    (fun t => erase_cx 1558 top 1559 _ hvPop59S t)
    (fun t => erase_cx_back 1558 top 1559 _ (by decide) hvPop59S t)
  have haft_fwd (m : List Bool) : run (GateMirror.forward afterRow150) m uB =
      run (GateMirror.forward leaveAfter150To20) [] uB := by
    rw [red150_aft_fprog, haft_rep.1 m, vAft4T.default_run m]; exact endEqL
  have haft_rev (n : List Bool) :
      run (inverse afterRow150) n (run (GateMirror.forward leaveAfter150To20) [] uB) = uB := by
    rw [← haft_fwd [], red150_aft_rprog, red150_aft_fprog]; exact haft_rep.2 [] n
  -- 5. compose the shared before, the barrel and the two after parts
  have hred_eq (m : List Bool) : run leave150To20Red m s = run (GateMirror.forward leaveAfter150To20) [] uB := by
    unfold leave150To20Red; simp only [run_append, run_take]
    rw [hbef, sameB, haft_fwd]
  have hold_eq (m : List Bool) : run leave150To20 m s = run (GateMirror.forward leaveAfter150To20) [] uB := by
    unfold leave150To20; simp only [run_append, run_take]
    rw [hbef, sameB, vAft.default_run]
  refine ⟨fun m => (hred_eq m).trans (hold_eq m).symm, fun m n => ?_⟩
  rw [hred_eq m]
  unfold leaveInv150To20Red; simp only [run_append, run_take]
  rw [haft_rev, backB]
  rw [show run (GateMirror.forward (CRTBarrel.beforeReference 150)) [] s =
      run (GateMirror.forward (CRTBarrel.before 150)) [] s from (hbef []).symm]
  exact before150_undo s z g0 s0 h _

attribute [local irreducible] run CRTBarrel.barrel in
theorem leave150To20Red_keeps (q : Wire) (hq : ¬ Shadow7.leaveBox2 150 q) (m : List Bool) (s : State) :
    (run leave150To20Red m s).basis q = s.basis q := by
  obtain ⟨ha0, hb0, hbt, hr0, hr14, hwp⟩ := box2_150_consts
  have hb := red150_box2
  refine run_preserves_outside leave150To20Red m s q (fun hm => hq ?_)
  unfold leave150To20Red at hm; simp only [wires_append, Finset.mem_union] at hm
  rcases hm with (h | h) | h
  · have hall : AllW (fun w => Shadow7.leaveBox2 150 w) (CRTBarrel.before 150) := fun g hg w hw => by
      have h' := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hb.1 g hg) w hw)
      unfold Shadow7.leaveBox2; rw [show 150 + 14 = 164 from rfl, hr14, hr0, ha0, hb0, hwp]
      rw [ha0, hb0, hbt] at h'; unfold Wire at *; omega
    exact (allW_programs hall).1 q h
  · exact CRTWindow.barrel_box2 MixedWindow.j7 (by decide) (by decide) false q h
  · have hall : AllW (fun w => Shadow7.leaveBox2 150 w) afterRow150 := fun g hg w hw => by
      have h' := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hb.2.2.1 g hg) w hw)
      unfold Shadow7.leaveBox2; rw [show 150 + 14 = 164 from rfl, hr14, hr0, ha0, hb0, hwp]
      rw [ha0, hb0, hbt] at h'; unfold Wire at *; omega
    exact (allW_programs hall).1 q h

attribute [local irreducible] run CRTBarrel.barrel in
theorem leave150To20Red_keeps_mirror (q : Wire) (lo : 2070 ≤ (q : Nat) + 150) (m : List Bool) (s : State) :
    (run leave150To20Red m s).basis q = s.basis q := by
  obtain ⟨ha0, hb0, hbt, hr0, hr14, hwp⟩ := box2_150_consts
  have hb := red150_box2
  refine run_preserves_outside leave150To20Red m s q (fun hm => ?_)
  have hle : (q : Nat) + 150 ≤ 2069 := by
    unfold leave150To20Red at hm; simp only [wires_append, Finset.mem_union] at hm
    rcases hm with (h | h) | h
    · have hall : AllW (fun w => (w : Nat) + 150 ≤ 2069) (CRTBarrel.before 150) := fun g hg w hw =>
        of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hb.2.1 g hg) w hw)
      exact (allW_programs hall).1 q h
    · have hbox := CRTWindow.barrel_box2 MixedWindow.j7 (by decide) (by decide) false q h
      unfold Shadow7.leaveBox2 at hbox
      rw [show start MixedWindow.j7 = 150 from rfl, show 150 + 14 = 164 from rfl, hr14, hr0] at hbox
      unfold Wire at *; omega
    · have hall : AllW (fun w => (w : Nat) + 150 ≤ 2069) afterRow150 := fun g hg w hw =>
        of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hb.2.2.2 g hg) w hw)
      exact (allW_programs hall).1 q h
  unfold Wire at *; omega

end LeaveRed150Proofs

end ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
end
-- ==== end Shadow7Wide20Trans150 ====

-- ==== begin Shadow7Wide20End150 ====
section

/-!
# Transition Block `s = 150 -> 165` Endpoint & Mixed Window Slot Bounds (`Shadow7Wide20End150`)
-/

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

/-! ### Section 4: `endpoint150To20` -/

theorem swaps150_entry_no_target :
    (LeaveJ7.entryOps 150).all (fun g => decide (¬ (1194 ≤ (GateMirror.target g : Nat) ∧ (GateMirror.target g : Nat) ≤ 1208))) = true := by
  decide +kernel

theorem swaps150_away :
    ∀ i : Fin 15,
      (1194 + i.val : Wire) ≠ Shadow7.e0P 150 + 4 ∧
      (1194 + i.val : Wire) ∉ RailPair.sites low150 ∧
      (1194 + i.val : Wire) ∉ LeaveJ7.history MixedWindow.j7 ∧
      (1194 + i.val : Wire) ∉ smallM150 := by
  decide +kernel

attribute [local irreducible] run SkywalkNat.step Shadow.far GateMirror.forward leave150To20 beforeStore150Prog storeMapped150Prog head150Prog in
theorem swaps150_kept (s : State) (m : List Bool) (z : SkywalkNat.State) (G S : Bool)
    (h : LeaveJ7.Admission.Inputs MixedWindow.j7 s z G S)
    (nextSmall20 : Shadow7.SmallIfFar 163 20 (step^[15] z)) (i : Fin 15) :
    (run leave150To20 m s).basis (1194 + i.val) = s.basis (1194 + i.val) := by
  have hi := i.isLt
  have w := whole150_result s m z G S h nextSmall20
  have hhead := (leaveMove150_head_eq s z G S h).2 m
  have hhst_eq : run head150Prog m s = swap2St (run (GateMirror.forward (Shadow7.leaveHeadOps 150)) [] s) := by
    unfold head150Prog; exact hhead
  have hsrc : LeaveRelocation.source movesP150Lit (1194 + i.val) = 1194 + i.val := by
    unfold movesP150Lit
    rw [LeaveRelocation.append, src150_flags_out _ (by unfold Wire; omega),
      src150_bank_out _ (Or.inr (Or.inl ⟨by unfold Wire; omega, by unfold Wire; omega⟩))]
  have haw := swaps150_away i
  rw [w.2.2.2.2.2.2.2.2.2.2.1 _, movesP150_eq, hsrc]
  simp only [writeBit, Function.update_of_ne haw.1]
  rw [w.2.2.2.2.2.2.2.2.2.2.2.2.2 _ haw.2.1 haw.2.2.1,
    w.2.2.2.2.2.2.2.2.2.2.2.2.1 (1194 + i.val) (by omega) (by omega) (by omega) haw.2.2.2,
    hhst_eq, swap2St_other (1194 + i.val) (by omega) (by omega) (by omega) (by omega)]
  have hst_eq : run (GateMirror.forward (Shadow7.leaveHeadOps 150)) [] s =
      run (GateMirror.forward (LeaveJ7.bodyOps MixedWindow.j7)) []
        (run (GateMirror.forward (LeaveJ7.entryOps 150)) [] s) := by
    rw [show Shadow7.leaveHeadOps 150 = LeaveJ7.entryOps 150 ++ LeaveJ7.bodyOps MixedWindow.j7 from
        (LeaveJ7.head_eq MixedWindow.j7).symm, forward_app, run_append, run_take, List.drop_nil]
  rw [hst_eq]
  have hnm : ¬ LeaveJ7.midT MixedWindow.j7 (1194 + i.val) := by
    unfold LeaveJ7.midT LeaveJ7.workT
    rw [show start MixedWindow.j7 = 150 from rfl, show Shadow7.a0P 150 = 355 by decide,
      show Shadow7.b0P 150 = 960 by decide, show Shadow7.e0P 150 = 1747 by decide]
    omega
  rw [LeaveReadoutFrame.preserved _ _ _ _ (fun hit => hnm (LeaveJ7.body_dest MixedWindow.j7 (by decide) (by decide) _ hit))]
  refine LeaveReadoutFrame.preserved _ _ _ _ (fun hit => ?_)
  rw [forward_map_dest] at hit; obtain ⟨g, hg, e⟩ := List.mem_map.mp hit
  have ht := of_decide_eq_true (List.all_eq_true.mp swaps150_entry_no_target g hg)
  rw [e] at ht; unfold Wire at ht; omega

theorem readCells_congr (sh : IntegerPacket.Shape) (b1 b2 : BasisState) :
    ∀ a n, (∀ k, a ≤ k → k < a + n → IntegerPacket.cell sh k b1 = IntegerPacket.cell sh k b2) →
      IntegerPacket.readCells sh a n b1 = IntegerPacket.readCells sh a n b2
  | _, 0, _ => rfl
  | a, n + 1, h => by
    simp only [IntegerPacket.readCells, h a (Nat.le_refl _) (by omega),
      readCells_congr sh b1 b2 (a + 1) n (fun k h1 h2 => h k (by omega) (by omega))]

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

theorem archiveCut150To20 (s : State) (m : List Bool) (z : SkywalkNat.State) (G S : Bool)
    (h : LeaveJ7.Admission.Inputs MixedWindow.j7 s z G S)
    (nextSmall20 : Shadow7.SmallIfFar 163 20 (step^[15] z)) :
    PastFacts MixedWindow.j7 Archive150.rawPorts (Shadow7.sbP 150) z G S
      (HighBankSum.crossBit (LeaveJ7.TrueMiddle.d MixedWindow.j7 z)) (run leave150To20 m s) := by
  have w := whole150_result s m z G S h nextSmall20
  have hkept : Shadow7.physicalCells MixedWindow.j7 (run leave150To20 m s) =
      Shadow7.physicalCells MixedWindow.j7 s :=
    physicalCells150_eq s (run leave150To20 m s)
      (fun i => w.2.2.2.2.2.2.2.1 (166 + i.val) (List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩))
      (fun i => swaps150_kept s m z G S h nextSmall20 i)
  have hrec : Shadow7.physicalCells MixedWindow.j7 (run leave150To20 m s) =
      SkywalkTrace.trace 15 (SkywalkRails.encode G S z.u z.v) := hkept.trans h.record
  have hfp := archive150_flag_ports
  refine ⟨hrec, ?_, ?_, ?_⟩
  · rw [hfp.1]; exact w.2.2.2.2.1
  · rw [hfp.2.1, ← Shadow7.physicalCells_eq, hrec, w.2.2.2.2.2.1]
    by_cases active : Shadow.far (Shadow7.sbP 150) 15 z
    · rw [LeaveJ7.Far.orient (Shadow7.sbP 150) z ⟨h.farSmall, h.endSmall⟩ active]
    · simp [active]
  · rw [hfp.2.2]; exact w.2.2.2.2.2.2.1

def zeros150 : List Nat :=
  List.range' 1556 (e0P20 165 + 3 - 1556) ++
  List.range' (e0P20 165 + 9) (1813 - (e0P20 165 + 9))

theorem src150_flags_out_gen (q : Nat)
    (h57 : q ≠ 1557) (h58 : q ≠ 1558) (hfl : q < 1745 ∨ 1754 < q) :
    LeaveRelocation.source flagPairs150 q = q := by
  apply LeaveRelocation.outside; intro p hp
  simp only [flagPairs150, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by unfold Wire at *; omega, by unfold Wire at *; omega⟩

theorem zeros150_active_class :
    ∀ q ∈ ([1556, 1557, 1558, 1751, 1752, 1753, 1754] ++ List.range' 1598 15 : List Nat),
      let r := LeaveRelocation.source movesP150Lit q
      r = Shadow7.e0P 150 + 4 ∨
      (r ≠ Shadow7.e0P 150 + 4 ∧ r ∉ RailPair.sites low150 ∧ r ∉ LeaveJ7.history MixedWindow.j7 ∧
        (r = 1556 ∨
         (r ≠ 1556 ∧ r ≠ 1557 ∧ r ≠ 1558 ∧ r ∉ smallM150 ∧
          ((r = 984 ∨ r = 985) ∨
           (r ≠ 364 ∧ r ≠ 984 ∧ r ≠ 365 ∧ r ≠ 985 ∧
            ((1559 ≤ r ∧ r < 1598) ∨ (1613 ≤ r ∧ r < Shadow7.e0P 150 + 3) ∨
             (Shadow7.e0P 150 + 8 ≤ r ∧ r < 1813) ∨
             (Shadow7.b0P 150 + 11 ≤ r ∧ r < Shadow7.b0P 150 + 24))))))) := by
  decide +kernel

theorem zeros150_src_class :
    ∀ q ∈ zeros150,
      let r := LeaveRelocation.source movesP150Lit q
      r = Shadow7.e0P 150 + 4 ∨
      (r ≠ Shadow7.e0P 150 + 4 ∧ r ∉ RailPair.sites low150 ∧ r ∉ LeaveJ7.history MixedWindow.j7 ∧
        (r = 1556 ∨
         (r ≠ 1556 ∧ r ≠ 1557 ∧ r ≠ 1558 ∧ r ∉ smallM150 ∧
          ((r = 984 ∨ r = 985) ∨
           (r ≠ 364 ∧ r ≠ 984 ∧ r ≠ 365 ∧ r ≠ 985 ∧
            ((1559 ≤ r ∧ r < 1598) ∨ (1613 ≤ r ∧ r < Shadow7.e0P 150 + 3) ∨
             (Shadow7.e0P 150 + 8 ≤ r ∧ r < 1813) ∨
             (Shadow7.b0P 150 + 11 ≤ r ∧ r < Shadow7.b0P 150 + 24))))))) := by
  intro q hq
  by_cases hact : q ∈ ([1556, 1557, 1558, 1751, 1752, 1753, 1754] ++ List.range' 1598 15 : List Nat)
  · exact zeros150_active_class q hact
  · simp only [zeros150, show e0P20 165 = 1742 by decide, List.mem_append, List.mem_range'_1] at hq
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1, not_or, not_and] at hact
    have hsrc : LeaveRelocation.source movesP150Lit q = q := by
      unfold movesP150Lit
      rw [LeaveRelocation.append,
        src150_flags_out_gen q (by omega) (by omega) (by omega),
        src150_bank_out q (by change q < 971 ∨ (1043 < q ∧ q < 1598) ∨ 1612 < q; omega)]
    rw [hsrc]
    have hnotL : (q : Wire) ∉ RailPair.sites low150 := by
      intro hm; obtain ⟨p, hp, hqp⟩ := List.mem_flatMap.mp hm; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      rw [List.mem_range] at hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hqp
      have hg : Shadow7.a0P 150 = 355 ∧ Shadow7.b0P 150 = 960 ∧ lows150 = 12 := by decide
      rcases hqp with e | e <;> (unfold Wire at *; omega)
    have hnotH : (q : Wire) ∉ LeaveJ7.history MixedWindow.j7 := by
      intro hm; unfold LeaveJ7.history at hm; rw [show start MixedWindow.j7 = 150 from rfl] at hm
      obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi; unfold Wire at *; omega
    have hnotM : (q : Wire) ∉ smallM150 := not_mem_smallM150 q (Or.inr (by change 972 ≤ q; omega))
    have he0 : Shadow7.e0P 150 = 1747 := by decide
    have hb0 : Shadow7.b0P 150 = 960 := by decide
    refine Or.inr ⟨by change q ≠ Shadow7.e0P 150 + 4; rw [he0]; omega, hnotL, hnotH,
      Or.inr ⟨by change q ≠ 1556; omega, by change q ≠ 1557; omega, by change q ≠ 1558; omega, hnotM,
        Or.inr ⟨by change q ≠ 364; omega, by change q ≠ 984; omega, by change q ≠ 365; omega, by change q ≠ 985; omega, ?_⟩⟩⟩
    rw [he0, hb0]; unfold Wire; omega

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

theorem upperA150_src :
    ∀ i : Fin 5,
      LeaveRelocation.source movesP150Lit (Shadow7.a0P 150 + 11 + i.val) = Shadow7.a0P 150 + 11 + i.val ∧
      (Shadow7.a0P 150 + 11 + i.val : Wire) ≠ Shadow7.e0P 150 + 4 ∧
      Shadow7.a0P 150 + 11 + i.val ∉ RailPair.sites low150 ∧
      Shadow7.a0P 150 + 11 + i.val ∉ LeaveJ7.history MixedWindow.j7 ∧
      (Shadow7.a0P 150 + 11 + i.val : Wire) ≠ 1556 ∧
      (Shadow7.a0P 150 + 11 + i.val : Wire) ≠ 1557 ∧
      (Shadow7.a0P 150 + 11 + i.val : Wire) ≠ 1558 ∧
      Shadow7.a0P 150 + 11 + i.val ∉ smallM150 ∧
      (Shadow7.a0P 150 + 11 + i.val : Wire) ≠ 364 ∧
      (Shadow7.a0P 150 + 11 + i.val : Wire) ≠ 984 ∧
      (Shadow7.a0P 150 + 11 + i.val : Wire) ≠ 365 ∧
      (Shadow7.a0P 150 + 11 + i.val : Wire) ≠ 985 := by
  intro i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (revert i; decide +kernel)

section Endpoint150

attribute [local irreducible] run SkywalkNat.step Shadow.far GateMirror.forward CRTBarrel.barrel
  Shadow7.leaveHeadOps leave150To20 leaveAfter150To20 beforeStore150Prog storeMapped150Prog head150Prog
  movesP150Lit movesP150To20 NativeJ7.nextWindow Shadow7.enterP Shadow7.body

theorem boundaryClean150To20 (s : State) (m : List Bool) (z : SkywalkNat.State) (G S : Bool)
    (h : LeaveJ7.Admission.Inputs MixedWindow.j7 s z G S)
    (nextSmall20 : Shadow7.SmallIfFar 163 20 (step^[15] z))
    (quiet : ∀ q ∈ LeaveJ7.CoreCheckpoint.rawSites MixedWindow.j7, s.basis q = false) :
    ∀ q ∈ zeros150, (run leave150To20 m s).basis q = false := by
  let u := LeaveJ7.Admission.flags z G S
  have w := whole150_result s m z G S h nextSmall20
  have par := LeaveJ7.RecordedParity.result MixedWindow.j7 (by decide) (by decide) s z G S ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have mode : LeaveSelector.actualMode (Shadow7.sbP 150) z =
      LeaveSelector.farMode (s.basis (Shadow7.e0P 150 + 3)) (s.basis (Shadow7.e0P 150 + 4)) z.u := by
    have hf := h.far; have hs := h.side
    rw [show start MixedWindow.j7 = 150 from rfl] at hf hs
    rw [hf, hs]; exact LeaveTraceHistory.flags _ _
  have ev := LeaveJ7.RecordedEvents.result MixedWindow.j7 (by decide) (by decide) s z G S ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have hck := LeaveJ7.CoreCheckpoint.result MixedWindow.j7 (by decide) (by decide) s [] z u.1 u.2 ⟨h.farSmall, h.endSmall⟩
    h.ready h.fresh h.scratch h.temp h.odd h.room h.clean h.padding h.bank h.zero par mode ev.2
    (LeaveJ7.RecordedEvents.glueFlag MixedWindow.j7 (by decide) (by decide) s z G S ⟨h.farSmall, h.endSmall⟩
      h.odd h.record h.far h.side)
  have hhead := (leaveMove150_head_eq s z G S h).2 m
  have hhst_eq : run head150Prog m s = swap2St (run (GateMirror.forward (Shadow7.leaveHeadOps 150)) [] s) := by
    unfold head150Prog; exact hhead
  have hck_prog : LeaveJ7.CoreCheckpoint.program MixedWindow.j7 = GateMirror.forward (Shadow7.leaveHeadOps 150) := rfl
  rw [hck_prog] at hck
  intro q hq
  rw [w.2.2.2.2.2.2.2.2.2.2.1 q, movesP150_eq]
  rcases zeros150_src_class q hq with heq | ⟨hne4, hnl, hnh, hsrc⟩
  · rw [heq]; simp [writeBit]
  · simp only [writeBit, Function.update_of_ne hne4]
    rw [w.2.2.2.2.2.2.2.2.2.2.2.2.2 _ hnl hnh]
    rcases hsrc with h56 | ⟨hn56, hn57, hn58, hnM, h98 | ⟨h1, h2, h3, h4, hr⟩⟩
    · rw [h56]; exact w.2.2.2.2.2.2.2.2.2.2.2.1
    · rw [w.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hn56 hn57 hn58 hnM, hhst_eq]
      rcases h98 with hA10 | hA11
      · rw [hA10, show (swap2St _).basis 984 = (run (GateMirror.forward (Shadow7.leaveHeadOps 150)) [] s).basis 364 by
          simp [swap2St, swap2, swap1]]
        rw [← row150_free_vals.1]; exact hck.2.1 ⟨10, by decide⟩
      · rw [hA11, show (swap2St _).basis 985 = (run (GateMirror.forward (Shadow7.leaveHeadOps 150)) [] s).basis 365 by
          simp [swap2St, swap2, swap1]]
        rw [← row150_free_vals.2.1]; exact hck.2.1 ⟨11, by decide⟩
    · rw [w.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hn56 hn57 hn58 hnM, hhst_eq, swap2St_other _ h1 h2 h3 h4]
      have hmem : LeaveRelocation.source movesP150Lit q ∈ LeaveJ7.CoreCheckpoint.targets MixedWindow.j7 :=
        LeaveJ7.BoundaryClean.mem_targets MixedWindow.j7 (by decide) (by decide) _ (by
          rw [show start MixedWindow.j7 = 150 from rfl, show Shadow7.lowsP 150 = 10 by decide]
          rcases hr with h | h | h | h
          · left; exact h
          · right; left; exact h
          · right; right; left; exact ⟨h.1, by simp only [Wire] at h ⊢; omega⟩
          · right; right; right; have hb960 : Shadow7.b0P 150 = 960 := by decide
            simp only [Wire] at h ⊢; omega)
      simp only [LeaveJ7.CoreCheckpoint.targets, List.mem_append, List.mem_range'_1, List.mem_map, List.mem_finRange, true_and] at hmem
      rcases hmem with ((⟨lo, hi⟩ | ⟨r, hrf⟩) | hraw) | hmag
      · rw [← Nat.add_sub_of_le lo]
        exact hck.1 ⟨_, Nat.sub_lt_left_of_lt_add lo hi⟩
      · rw [← hrf]; exact hck.2.1 r
      · exact (hck.2.2.1 _ hraw).trans (quiet _ hraw)
      · exact hck.2.2.2 _ hmag

theorem boundaryRails150To20 (s : State) (m : List Bool) (z : SkywalkNat.State) (G S : Bool)
    (h : LeaveJ7.Admission.Inputs MixedWindow.j7 s z G S)
    (nextSmall20 : Shadow7.SmallIfFar 163 20 (step^[15] z))
    (highZero : ∀ q : Nat, Shadow7.a0P 150 + 16 ≤ q → q ≤ 180 + railP 165 → s.basis q = false)
    (raw : State)
    (input : let a := step^[15] z
      let u := LeaveJ7.Admission.flags z G S
      SkywalkIntegerInput (LeaveJ7.WideWords.L MixedWindow.j7)
        (SkywalkRails.encode u.1 u.2 a.u a.v).a (SkywalkRails.encode u.1 u.2 a.u a.v).b u.1 raw.basis) :
    let o := pullState (OB5.sig 164) raw
    let out := run leave150To20 m s
    (∀ i : Fin (sbP20 165 + 22),
      out.basis (165 + 16 + i.val) = o.basis (165 + 16 + i.val) ∧
      out.basis (786 + i.val) = o.basis (786 + i.val)) ∧
    (∀ i : Fin (wpP20 165 - 2),
      out.basis (Shadow7.a0P 150 - 1 + lows150 + i.val) = false ∧
      out.basis (Shadow7.b0P 150 - 1 + lows150 + i.val) =
        (if o.basis 180 then o.basis (Shadow7.b0P 150 - 1 + lows150 + i.val)
         else o.basis (Shadow7.a0P 150 - 1 + lows150 + i.val))) := by
  let a := step^[15] z
  let u := LeaveJ7.Admission.flags z G S
  let o := pullState (OB5.sig 164) raw
  have w := whole150_result s m z G S h nextSmall20
  have hsb : Shadow7.sbP 150 = 173 := by decide
  have ha0 : Shadow7.a0P 150 = 355 := by decide
  have hb0 : Shadow7.b0P 150 = 960 := by decide
  have hr165 : railP 165 = 258 := by decide
  have hlow12 : lows150 = 12 := by decide
  have hsb20 : sbP20 165 = 163 := by decide
  have hwp20 : wpP20 165 = 75 := by decide
  have orient : o.basis 180 = u.1 := by
    have geo : (LeaveJ7.WideWords.L MixedWindow.j7).previous = OB5.sig 164 180 := by decide
    change raw.basis (OB5.sig 164 180) = u.1
    rw [← geo]; exact input.2.2.1
  have law := LeaveShadowRails.retainedLow_shadow7 173 z h.farSmall u.2
  have par := LeaveJ7.RecordedParity.result MixedWindow.j7 (by decide) (by decide) s z G S ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have mode : LeaveSelector.actualMode (Shadow7.sbP 150) z =
      LeaveSelector.farMode (s.basis (Shadow7.e0P 150 + 3)) (s.basis (Shadow7.e0P 150 + 4)) z.u := by
    have hf := h.far; have hs := h.side
    rw [show start MixedWindow.j7 = 150 from rfl] at hf hs
    rw [hf, hs]; exact LeaveTraceHistory.flags _ _
  have ev := LeaveJ7.RecordedEvents.result MixedWindow.j7 (by decide) (by decide) s z G S ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have hck := LeaveJ7.CoreCheckpoint.result MixedWindow.j7 (by decide) (by decide) s [] z u.1 u.2 ⟨h.farSmall, h.endSmall⟩
    h.ready h.fresh h.scratch h.temp h.odd h.room h.clean h.padding h.bank h.zero par mode ev.2
    (LeaveJ7.RecordedEvents.glueFlag MixedWindow.j7 (by decide) (by decide) s z G S ⟨h.farSmall, h.endSmall⟩
      h.odd h.record h.far h.side)
  have hhead := (leaveMove150_head_eq s z G S h).2 m
  have hhst_eq : run head150Prog m s = swap2St (run (GateMirror.forward (Shadow7.leaveHeadOps 150)) [] s) := by
    unfold head150Prog; exact hhead
  have hck_prog : LeaveJ7.CoreCheckpoint.program MixedWindow.j7 = GateMirror.forward (Shadow7.leaveHeadOps 150) := rfl
  rw [hck_prog] at hck
  constructor
  · intro i
    have hi : i.val < 185 := by have := i.isLt; omega
    have ref := LeaveJ7.WideWords.wide MixedWindow.j7 (by decide) (by decide) a u.1 u.2 raw input ⟨i.val, by rw [show start MixedWindow.j7 = 150 from rfl, hr165]; omega⟩
    dsimp only at ref
    rw [show start MixedWindow.j7 = 150 from rfl] at ref
    by_cases low : i.val < 173
    · have hw := LeaveJ7.WideWords.short MixedWindow.j7 (by decide) (by decide)
        (step^[15] (Shadow.reduced (Shadow7.sbP 150) 15 z)) u.1 u.2 s h.ready ⟨i.val, by rw [show start MixedWindow.j7 = 150 from rfl, hsb]; exact low⟩
      dsimp only at hw; rw [show start MixedWindow.j7 = 150 from rfl] at hw
      have hna : ¬ Shadow7.leaveBox2 150 (165 + 16 + i.val) := by
        unfold Shadow7.leaveBox2
        rw [show 150 + 14 = 164 from rfl, show railP 164 = 258 by decide, show railP 150 = 258 by decide, ha0, hb0, show Shadow7.wpP 150 = 70 by decide]
        omega
      have hnb : ¬ Shadow7.leaveBox2 150 (786 + i.val) := by
        unfold Shadow7.leaveBox2
        rw [show 150 + 14 = 164 from rfl, show railP 164 = 258 by decide, show railP 150 = 258 by decide, ha0, hb0, show Shadow7.wpP 150 = 70 by decide]
        omega
      have ua := leave150To20_keeps _ hna m s
      have ub := leave150To20_keeps _ hnb m s
      have spos := LeaveJ7.BoundaryRails.sharedDigitLow _ _ 173 i.val law.2.1 low
      have smag := LeaveJ7.BoundaryRails.sharedDigitLow _ _ 173 i.val law.2.2 low
      rw [law.1, spos, smag] at ref
      rw [hsb] at hw
      exact ⟨ua.trans (hw.1.trans ref.1.symm), ub.trans (hw.2.trans ref.2.symm)⟩
    · have hk : i.val - 173 < 12 := by omega
      have vals := w.2.2.2.2.2.2.2.2.1 ⟨i.val - 173, hk⟩
      dsimp only at vals
      rw [show 173 + (i.val - 173) = i.val by omega,
        show Shadow7.a0P 150 - 1 + (i.val - 173) = 165 + 16 + i.val by rw [ha0]; omega,
        show Shadow7.b0P 150 - 1 + (i.val - 173) = 786 + i.val by rw [hb0]; omega] at vals
      exact ⟨vals.1.trans ref.1.symm, vals.2.trans ref.2.symm⟩
  · intro i
    have hi : i.val < 73 := by have := i.isLt; omega
    have ref := LeaveJ7.WideWords.wide MixedWindow.j7 (by decide) (by decide) a u.1 u.2 raw input ⟨185 + i.val, by rw [show start MixedWindow.j7 = 150 from rfl, hr165]; omega⟩
    dsimp only at ref; rw [show start MixedWindow.j7 = 150 from rfl] at ref
    rw [show 150 + 31 + (185 + i.val) = Shadow7.a0P 150 - 1 + lows150 + i.val by rw [ha0, hlow12]; omega,
      show 786 + (185 + i.val) = Shadow7.b0P 150 - 1 + lows150 + i.val by rw [hb0, hlow12]; omega] at ref
    constructor
    · by_cases h5 : i.val < 5
      · have ua := upperA150_src ⟨i.val, h5⟩
        have hloc : Shadow7.a0P 150 - 1 + lows150 + i.val = Shadow7.a0P 150 + 11 + i.val := by
          have := ha0; have := hlow12; omega
        rw [hloc, w.2.2.2.2.2.2.2.2.2.2.1 _, movesP150_eq, ua.1]
        simp only [writeBit, Function.update_of_ne ua.2.1]
        rw [w.2.2.2.2.2.2.2.2.2.2.2.2.2 _ ua.2.2.1 ua.2.2.2.1,
          w.2.2.2.2.2.2.2.2.2.2.2.2.1 _ ua.2.2.2.2.1 ua.2.2.2.2.2.1 ua.2.2.2.2.2.2.1 ua.2.2.2.2.2.2.2.1,
          hhst_eq, swap2St_other _ ua.2.2.2.2.2.2.2.2.1 ua.2.2.2.2.2.2.2.2.2.1 ua.2.2.2.2.2.2.2.2.2.2.1 ua.2.2.2.2.2.2.2.2.2.2.2]
        rw [← row150_free_vals.2.2 ⟨i.val, h5⟩]
        exact hck.2.1 ⟨12 + i.val, by omega⟩
      · have hna : ¬ Shadow7.leaveBox2 150 (Shadow7.a0P 150 - 1 + lows150 + i.val) := by
          unfold Shadow7.leaveBox2
          rw [show 150 + 14 = 164 from rfl, show railP 164 = 258 by decide, show railP 150 = 258 by decide, ha0, hb0, show Shadow7.wpP 150 = 70 by decide, hlow12]
          omega
        rw [leave150To20_keeps _ hna m s]
        exact highZero _ (by rw [ha0, hlow12]; omega) (by rw [ha0, hlow12, hr165]; omega)
    · have hb := w.2.2.2.2.2.2.2.2.2.1 i
      rw [show Shadow7.b0P 150 + lows150 - 1 + i.val = Shadow7.b0P 150 - 1 + lows150 + i.val by
          have := hb0; omega,
        show 173 + lows150 + i.val = 185 + i.val by simp [hlow12]] at hb
      rw [orient, hb]
      cases h1 : u.1 <;> simp only [h1, Bool.false_eq_true, ite_false, ite_true] at ref ⊢
      · exact ref.1.symm
      · exact ref.2.symm

theorem assembleCut150To20 (s o : State) (neg far long : Bool)
    (phase : s.phase = o.phase)
    (sign : s.basis (EnterJ20.flagN ⟨0, by decide⟩) = neg)
    (mode : s.basis (EnterJ20.flagF ⟨0, by decide⟩) = far)
    (side : s.basis (EnterJ20.flagU ⟨0, by decide⟩) = long)
    (low : ∀ i : Fin (sbP20 165 + 22),
      s.basis (165 + 16 + i.val) = o.basis (165 + 16 + i.val) ∧
      s.basis (786 + i.val) = o.basis (786 + i.val))
    (high : ∀ i : Fin (wpP20 165 - 2),
      s.basis (165 + EnterJ20.h20 ⟨0, by decide⟩ + 33 + i.val) = false ∧
      s.basis (EnterJ20.h20 ⟨0, by decide⟩ + 803 + i.val) =
        (if o.basis (EnterJ20.gate ⟨0, by decide⟩) then o.basis (EnterJ20.h20 ⟨0, by decide⟩ + 803 + i.val)
         else o.basis (165 + EnterJ20.h20 ⟨0, by decide⟩ + 33 + i.val)))
    (ext : ∀ q : Wire, ¬ WideReference.Box 150 q → ¬ LeaveJ7.AssembleCut.leftovers MixedWindow.j7 q →
      ¬ (2070 ≤ (q : Nat) + 150 ∧ (q : Nat) ≤ 1812) → s.basis q = o.basis q)
    (mirror : ∀ q : Nat, 2070 ≤ q + 150 → q ≤ 1812 → s.basis q = o.basis q)
    (left : ∀ q, LeaveJ7.AssembleCut.leftovers MixedWindow.j7 q → s.basis q = o.basis q)
    (clear : ∀ q ∈ zeros150, s.basis q = false)
    (carry : ∀ q : Nat, 1556 ≤ q → q + 150 ≤ 2054 → q ≤ 1812 → o.basis q = false) :
    PackedCut (EnterJ20.lowerPairs ⟨0, by decide⟩) (EnterJ20.upperPairs ⟨0, by decide⟩)
      (EnterJ20.gate ⟨0, by decide⟩) (EnterJ20.flagN ⟨0, by decide⟩) (EnterJ20.flagF ⟨0, by decide⟩)
      (EnterJ20.flagU ⟨0, by decide⟩) neg far long o (eraseSites (EnterJ20.pending ⟨0, by decide⟩) s) := by
  let k0 : Fin 9 := ⟨0, by decide⟩
  have hk0 : EnterJ20.flagN k0 = 1747 ∧ EnterJ20.flagF k0 = 1745 ∧ EnterJ20.flagU k0 = 1746 ∧
      EnterJ20.pending k0 = [1748, 1749, 1750] ∧ EnterJ20.h20 k0 = 168 ∧
      EnterJ20.lowerPairs k0 = [(364, 969), (365, 970)] ∧
      EnterJ20.upperPairs k0 = (List.range 73).map (fun i => (366 + i, 971 + i)) := by
    decide +kernel
  have away (q : Wire) (hq : (q : Nat) < 1556) : (eraseSites (EnterJ20.pending k0) s).basis q = s.basis q := by
    have no : q ∉ EnterJ20.pending k0 := by rw [hk0.2.2.2.1]; simp only [List.mem_cons, List.not_mem_nil, or_false]; unfold Wire at *; omega
    simp [eraseSites, no]
  have flagOff (q : Wire) (hq : q = 1747 ∨ q = 1745 ∨ q = 1746) : (eraseSites (EnterJ20.pending k0) s).basis q = s.basis q := by
    have no : q ∉ EnterJ20.pending k0 := by rw [hk0.2.2.2.1]; simp only [List.mem_cons, List.not_mem_nil, or_false]; rcases hq with rfl | rfl | rfl <;> decide
    simp [eraseSites, no]
  refine ⟨phase, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [flagOff _ (Or.inl hk0.1)]; exact sign
  · rw [flagOff _ (Or.inr (Or.inl hk0.2.1))]; exact mode
  · rw [flagOff _ (Or.inr (Or.inr hk0.2.2.1))]; exact side
  · intro pair mem
    rw [hk0.2.2.2.2.2.1] at mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> dsimp only <;>
    · rw [away _ (by decide), away _ (by decide)]
      first
      | exact low ⟨183, by decide⟩
      | exact low ⟨184, by decide⟩
  · intro pair mem
    rw [hk0.2.2.2.2.2.2] at mem; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem; rw [List.mem_range] at hi; dsimp only
    rw [away _ (by unfold Wire; omega), away _ (by unfold Wire; omega)]
    have h' := high ⟨i, by rw [show wpP20 165 = 75 by decide]; omega⟩
    dsimp only at h'
    rw [hk0.2.2.2.2.1] at h'
    exact h'
  · intro q notN notF notU notLo notHi
    have hsb20 : sbP20 165 = 163 := by decide
    change (eraseSites (EnterJ20.pending k0) s).basis q = o.basis q
    by_cases pend : q ∈ EnterJ20.pending k0
    · have r : 1556 ≤ (q : Nat) ∧ (q : Nat) + 150 ≤ 2054 ∧ (q : Nat) ≤ 1812 := by
        rw [hk0.2.2.2.1] at pend; simp only [List.mem_cons, List.not_mem_nil, or_false] at pend
        rcases pend with rfl | rfl | rfl <;> decide
      simp [eraseSites, pend, carry q r.1 r.2.1 r.2.2]
    simp only [eraseSites, if_neg pend]
    by_cases lf : LeaveJ7.AssembleCut.leftovers MixedWindow.j7 q
    · exact left q lf
    have lf' := lf; unfold LeaveJ7.AssembleCut.leftovers LeaveJ7.ReleasedOrigin.releasedSite at lf'
    rw [show start MixedWindow.j7 = 150 from rfl] at lf'; simp only [not_or, not_and] at lf'
    by_cases inBox : WideReference.Box 150 q
    · have inBox' := inBox; unfold WideReference.Box at inBox'
      rw [LeaveJ7.AssembleCut.route_rail 150 (by decide), LeaveJ7.AssembleCut.route_rail 164 (by decide),
        show railP 150 = 258 by decide, show railP 164 = 258 by decide] at inBox'
      by_cases hc : 1556 ≤ (q : Nat)
      · have top : (q : Nat) + 150 ≤ 2054 ∧ (q : Nat) ≤ 1812 := by
          unfold Wire at *; rcases inBox' with h | h | h | h <;> omega
        rw [carry q hc top.1 top.2]
        apply clear q
        simp only [zeros150, List.mem_append, List.mem_range'_1, show e0P20 165 = 1742 by decide]
        rw [hk0.1] at notN; rw [hk0.2.1] at notF; rw [hk0.2.2.1] at notU; rw [hk0.2.2.2.1] at pend
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at pend
        unfold Wire at hc top notN notF notU pend
        rcases Nat.lt_or_ge q 1745 with hlt | hlt
        · left; omega
        · right; omega
      · have hrails : (181 ≤ (q : Nat) ∧ (q : Nat) < 439) ∨ (786 ≤ (q : Nat) ∧ (q : Nat) < 1044) := by
          unfold Wire at *; rcases inBox' with h | h | h | h <;> omega
        rcases hrails with ⟨a1, a2⟩ | ⟨b1, b2⟩
        · by_cases lo : (q : Nat) < 366
          · have l := (low ⟨q - 181, by rw [hsb20]; unfold Wire at *; omega⟩).1; dsimp only at l
            rwa [show 165 + 16 + ((q : Nat) - 181) = q by unfold Wire at *; omega] at l
          · exfalso; apply notHi
            rw [hk0.2.2.2.2.2.2]
            simp only [RailPair.sites, List.mem_flatMap, List.mem_map, List.mem_range]
            exact ⟨_, ⟨q - 366, by unfold Wire at *; omega, rfl⟩, by simp only [List.mem_cons]; left; unfold Wire at *; omega⟩
        · by_cases lo : (q : Nat) < 971
          · have l := (low ⟨q - 786, by rw [hsb20]; unfold Wire at *; omega⟩).2; dsimp only at l
            rwa [show 786 + ((q : Nat) - 786) = q by unfold Wire at *; omega] at l
          · exfalso; apply notHi
            rw [hk0.2.2.2.2.2.2]
            simp only [RailPair.sites, List.mem_flatMap, List.mem_map, List.mem_range]
            exact ⟨_, ⟨q - 971, by unfold Wire at *; omega, rfl⟩, by simp only [List.mem_cons, List.mem_singleton]; right; unfold Wire at *; omega⟩
    · by_cases mi : 2070 ≤ (q : Nat) + 150 ∧ (q : Nat) ≤ 1812
      · exact mirror q mi.1 mi.2
      · exact ext q inBox lf mi

theorem frameHistory150To20 (x p : Nat) (good : Bounds x p) (raw s : State) (m : List Bool) (G S : Bool)
    (domain : Domain 150 x p raw)
    (input : InputAt 150 (SkywalkRails.encode G S (unsigned 150 x p).u (unsigned 150 x p).v) raw)
    (record : Shadow7.physicalCells MixedWindow.j7 s = SkywalkTrace.trace 15 (SkywalkRails.encode G S (unsigned 150 x p).u (unsigned 150 x p).v))
    (kept : Shadow7.physicalCells MixedWindow.j7 (run leave150To20 m s) = Shadow7.physicalCells MixedWindow.j7 s) :
    ∀ q, LeaveJ7.AssembleCut.leftovers MixedWindow.j7 q →
      (run leave150To20 m s).basis q = (WideReference.origin 150 raw s).basis q := by
  let out := run leave150To20 m s
  let o := WideReference.origin 150 raw s
  have hgeo : ∀ i : Fin 15, windowNet MixedWindow.j7 (IntegerPacket.ports (Shadow7.shape MixedWindow.j7) i.val).a0 = 166 + i.val ∧
      windowNet MixedWindow.j7 (IntegerPacket.ports (Shadow7.shape MixedWindow.j7) i.val).history = LeaveJ7.swaps MixedWindow.j7 i.val := by
    intro i; have hi := i.isLt
    constructor
    · show OB5.sig 164 (150 + i.val + 16) = 166 + i.val
      unfold OB5.sig; rw [if_neg (by unfold Wire; omega)]; unfold Wire; omega
    · show OB5.sig 164 (150 + i.val + 16 + 1028) = OB5.sig 164 (150 + 1044 + i.val)
      congr 1; unfold Wire; omega
  have agree (i : Fin 15) : out.basis (166 + i.val) = o.basis (166 + i.val) ∧
      out.basis (LeaveJ7.swaps MixedWindow.j7 i.val) = o.basis (LeaveJ7.swaps MixedWindow.j7 i.val) := by
    have old := WideReference.recorded_equal 150 MixedWindow.j7 x p (by decide) (WideReference.places MixedWindow.j7) good raw s domain G S input record i
    have now := congrArg (fun a => StairArchiveRaw.read a i.val) kept
    change StairArchiveRaw.read (readCells (Shadow7.shape MixedWindow.j7) 0 15 (mappedBasis MixedWindow.j7 out.basis)) i.val =
      StairArchiveRaw.read (readCells (Shadow7.shape MixedWindow.j7) 0 15 (mappedBasis MixedWindow.j7 s.basis)) i.val at now
    rw [StairPacket.read_cells _ _ _ _ _ i.isLt, StairPacket.read_cells _ _ _ _ _ i.isLt, Nat.zero_add] at now
    have eq := now.trans old
    change (out.basis (windowNet MixedWindow.j7 (IntegerPacket.ports (Shadow7.shape MixedWindow.j7) i.val).a0),
        out.basis (windowNet MixedWindow.j7 (IntegerPacket.ports (Shadow7.shape MixedWindow.j7) i.val).history)) =
      (o.basis (windowNet MixedWindow.j7 (IntegerPacket.ports (Shadow7.shape MixedWindow.j7) i.val).a0),
        o.basis (windowNet MixedWindow.j7 (IntegerPacket.ports (Shadow7.shape MixedWindow.j7) i.val).history)) at eq
    rw [(hgeo i).1, (hgeo i).2] at eq
    exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩
  have inSites : (165 : Wire) ∈ WideReference.sites 150 := by
    apply (WideReference.mem_sites (i := 150) (by decide) 165).mpr
    rw [show OB5.sig 164 165 = 165 by decide]
    unfold WideReference.oldSites
    refine List.mem_flatMap.mpr ⟨149, List.mem_range'_1.mpr (by decide), ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, MappedCompressed.base]; decide
  have previous : out.basis 165 = o.basis 165 := by
    rw [show o.basis 165 = s.basis 165 from WideReference.inside 150 raw s 165 inSites]
    exact leave150To20_keeps 165 (by unfold Shadow7.leaveBox2; decide) m s
  have noRel : ∀ q : Wire, ¬ LeaveJ7.ReleasedOrigin.releasedSite MixedWindow.j7 q := by
    intro q hr; unfold LeaveJ7.ReleasedOrigin.releasedSite at hr
    rw [show start MixedWindow.j7 = 150 from rfl, show railP 150 = 258 by decide, show railP 165 = 258 by decide] at hr
    omega
  intro q residual
  unfold LeaveJ7.AssembleCut.leftovers at residual
  rw [show start MixedWindow.j7 = 150 from rfl] at residual
  rcases residual with ⟨lo, hi⟩ | ⟨lo, hi⟩ | rel | ⟨lo, hi, top⟩
  · by_cases e : (q : Nat) = 165
    · rw [show q = 165 from e]; exact previous
    · have a := (agree ⟨(q : Nat) - 166, by unfold Wire at *; omega⟩).1; dsimp only at a
      rwa [show 166 + ((q : Nat) - 166) = q by unfold Wire at *; omega] at a
  · have a := (agree ⟨(q : Nat) - 1194, by unfold Wire at *; omega⟩).2; dsimp only at a
    rwa [show LeaveJ7.swaps MixedWindow.j7 ((q : Nat) - 1194) = q by
      unfold LeaveJ7.swaps OB5.sig; rw [show start MixedWindow.j7 = 150 from rfl, if_neg (by unfold Wire at *; omega)]
      unfold Wire at *; omega] at a
  · exact absurd rel (noRel q)
  · unfold Wire at *; omega

theorem endpoint150To20 (d : Bool) (x p : Nat) (good : Bounds x p) (raw s : State) (m n : List Bool)
    (domain : Domain 150 x p raw) (G S : Bool)
    (cut : PackedCut (EnterJ7.lowerPairs MixedWindow.j7) (EnterJ7.upperPairs MixedWindow.j7)
      (EnterJ7.gate MixedWindow.j7) (EnterJ7.flagN MixedWindow.j7) (EnterJ7.flagF MixedWindow.j7)
      (EnterJ7.flagU MixedWindow.j7) (PortalValues.negative S (unsigned 150 x p).u)
      (decide (Shadow.far (Shadow7.sbP 150) 15 (unsigned 150 x p)))
      (decide (Shadow.far (Shadow7.sbP 150) 15 (unsigned 150 x p) ∧ 2 ^ Shadow7.sbP 150 ≤ (unsigned 150 x p).u))
      (pullState (EnterJ7.pull MixedWindow.j7) raw) (eraseSites (EnterJ7.pending MixedWindow.j7) s))
    (input : SkywalkIntegerInput (EnterJ7.lay MixedWindow.j7)
      (SkywalkRails.encode G S (unsigned 150 x p).u (unsigned 150 x p).v).a
      (SkywalkRails.encode G S (unsigned 150 x p).u (unsigned 150 x p).v).b G raw.basis)
    (scratch : ∀ k : Fin 157, 23 ≤ k.val →
      let pre := run (Shadow7.enterP MixedWindow.j7) m s
      let tape := m.drop (measurementCount (Shadow7.enterP MixedWindow.j7))
      (run (NativeJ7.program MixedWindow.j7 d) (tape.drop (measurementCount (Shadow7.routed MixedWindow.j7 0 1)))
        (run (Shadow7.routed MixedWindow.j7 0 1) tape pre)).basis
        (ArchiveJ7.rawPorts (NativeJ7.prev MixedWindow.j7) k) = false)
    (pg ps cross : Bool)
    (prior : PastFacts (NativeJ7.prev MixedWindow.j7) (ArchiveJ7.rawPorts (NativeJ7.prev MixedWindow.j7))
      (Shadow7.sbP (start (NativeJ7.prev MixedWindow.j7))) (unsigned (start (NativeJ7.prev MixedWindow.j7)) x p) pg ps cross s) :
    let v := run (NativeJ7.nextWindow MixedWindow.j7 d) m s
    let out := run leave150To20 n v
    PackedCut (EnterJ20.lowerPairs ⟨0, by decide⟩) (EnterJ20.upperPairs ⟨0, by decide⟩)
      (EnterJ20.gate ⟨0, by decide⟩) (EnterJ20.flagN ⟨0, by decide⟩) (EnterJ20.flagF ⟨0, by decide⟩)
      (EnterJ20.flagU ⟨0, by decide⟩)
      (PortalValues.negative (LeaveJ7.Admission.flags (unsigned 150 x p) G S).2 (unsigned 165 x p).u)
      (decide (Shadow.far (sbP20 165) 20 (unsigned 165 x p)))
      (decide (Shadow.far (sbP20 165) 20 (unsigned 165 x p) ∧ 2 ^ sbP20 165 ≤ (unsigned 165 x p).u))
      (pullState (EnterJ20.pull ⟨0, by decide⟩) (WideReference.endRaw 150 raw v))
      (eraseSites (EnterJ20.pending ⟨0, by decide⟩) out) ∧
    PastFacts MixedWindow.j7 Archive150.rawPorts (Shadow7.sbP 150) (unsigned 150 x p) G S
      (HighBankSum.crossBit (LeaveJ7.TrueMiddle.d MixedWindow.j7 (unsigned 150 x p))) out ∧
    (∀ r, run leaveInv150To20 r out = v) := by
  have numbers := LeaveJ7.Admission.actualNumbers MixedWindow.j7 (by decide) (by decide) x p good
  have old := LeaveJ7.Admission.actualNumbers (NativeJ7.prev MixedWindow.j7) (by decide) (by decide) x p good
  have next20 := actualNumbers20 ⟨0, by decide⟩ x p good
  have hist := WideReference.pulled_history MixedWindow.j7 rfl domain
  have native := NativeJ7.from_domain MixedWindow.j7 (by decide) (by decide) d x p good raw s m domain G S cut input scratch pg ps cross prior
  obtain ⟨_, _, _, _, tags⟩ := NativeJ7.real_receipt MixedWindow.j7 (by decide) (by decide) d raw s m (unsigned 150 x p) G S
    numbers.odd numbers.farSmall cut input hist scratch (unsigned (start (NativeJ7.prev MixedWindow.j7)) x p) pg ps cross old.odd old.farSmall prior
  let pre := run (Shadow7.enterP MixedWindow.j7) m s
  let tape := m.drop (measurementCount (Shadow7.enterP MixedWindow.j7))
  let T := Shadow.reduced (Shadow7.sbP 150) 15 (unsigned 150 x p)
  let Z := SkywalkRails.encode G S T.u T.v
  have to' : T.v % 2 = 1 := shadow_odd_shadow7 (Shadow7.sbP 150) (unsigned 150 x p) numbers.farSmall numbers.odd
  have parity : (Z.a + Z.b) % 2 = 1 := SkywalkRails.encode_odd_sum G S _ _ (by omega)
  have ready := EnterJ7.ready_pending_at MixedWindow.j7 raw s (unsigned 150 x p) G S m numbers.farSmall cut input hist
  obtain ⟨_, row, limit, frame⟩ := NativeJ7.admits MixedWindow.j7 (by decide) (by decide) d s m tape
    (tape.drop (measurementCount (Shadow7.routed MixedWindow.j7 0 1))) Z parity ready.2.1 scratch
    (unsigned (start (NativeJ7.prev MixedWindow.j7)) x p) pg ps cross old.odd old.farSmall prior
  have final := NativeJ7.archive_result MixedWindow.j7 (by decide) (by decide) d row limit _ _ frame
  have tail := NativeJ7.tail_clean MixedWindow.j7 (by decide) (by decide) d x p raw s domain m tape _ _ _ cut row final
  let v := run (NativeJ7.nextWindow MixedWindow.j7 d) m s
  have runEq : v = run (Shadow7.body MixedWindow.j7 (NativeJ7.withArchive MixedWindow.j7 d)) tape pre := by
    simp only [v, NativeJ7.nextWindow, NativeJ7.window, run_append, run_take, pre, tape]
  have gg : ∀ (g sg : Bool) (u v : Int), (SkywalkRails.encode g sg u v).g = g := fun g _ _ _ => by cases g <;> rfl
  have origIn : InputAt 150 (SkywalkRails.encode G S (unsigned 150 x p).u (unsigned 150 x p).v) raw := by
    unfold InputAt; rw [gg]; exact input
  have hAdm := native.1
  have hPh := native.2.1
  have endpointState : step^[15] (unsigned 150 x p) = unsigned 165 x p := by
    show step^[15] (step^[150] (init x p)) = step^[165] (init x p)
    rw [show (165 : Nat) = 150 + 15 by decide, Nat.add_comm, Function.iterate_add_apply]
  have nextSmall20 : Shadow7.SmallIfFar 163 20 (step^[15] (unsigned 150 x p)) := by
    rw [endpointState]; exact next20.small.1
  have harch := archiveCut150To20 v n (unsigned 150 x p) G S hAdm nextSmall20
  have hrt := fun r => leave150To20_roundtrip v (unsigned 150 x p) G S hAdm nextSmall20 n r
  refine ⟨?_, harch, hrt⟩
  have bit : v.basis (Shadow7.e0P 150 + 8) = false := by
    have t2 := tags ⟨2, by decide⟩
    have e : Shadow7.e0P 150 + 8 = Shadow7.sbP 150 + 1580 + (⟨2, by decide⟩ : Fin 3).val := by decide
    rw [e]; exact t2
  have quiet : ∀ q ∈ LeaveJ7.CoreCheckpoint.rawSites MixedWindow.j7, v.basis q = false := by
    intro q hq
    simp only [LeaveJ7.CoreCheckpoint.rawSites, List.mem_append, List.mem_range'_1, List.mem_singleton] at hq
    rcases hq with (⟨lo, hi⟩ | ⟨lo, hi⟩) | p17
    rotate_right
    · rw [p17]; exact hAdm.parked
    · exact LeaveJ7.native_carryJ MixedWindow.j7 (by decide) (by decide) _ v hAdm.ready hAdm.top hAdm.top2 q
        (by unfold Wire at *; omega) (by unfold Wire at *; omega)
    · by_cases e8 : (q : Nat) = Shadow7.e0P 150 + 8
      · rw [show q = Shadow7.e0P 150 + 8 from e8]; exact bit
      · rw [runEq]; exact tail q (by
          simp only [NativeJ7.tailTemps, List.mem_range'_1, show start MixedWindow.j7 = 150 from rfl,
            show Shadow7.e0P 150 = 1747 by decide] at lo hi e8 ⊢
          unfold Wire at *; omega)
  have hclear := boundaryClean150To20 v n (unsigned 150 x p) G S hAdm nextSmall20 quiet
  have hup : ∀ q : Nat, Shadow7.a0P 150 + 16 ≤ q → q ≤ 180 + railP 165 → v.basis q = false := by
    intro q lo hi; rw [runEq]
    exact NativeJ7.upper_clear MixedWindow.j7 (by decide) (by decide) d raw s x p domain m tape _ _ _ cut q
      (by unfold Shadow7.a0P at lo; rw [show start MixedWindow.j7 = 150 from rfl]; omega)
      (by rw [show start MixedWindow.j7 = 150 from rfl, show (150 : Nat) + 14 = 164 from rfl,
          show railP 164 = 258 by decide]; rw [show railP 165 = 258 by decide] at hi; omega)
  have carried := StockWindowTicket.stepInput_gen_shadow7 150 (Shadow7.sbP 150) x p (by decide) (by decide) good raw v
    G S domain origIn hAdm.farSmall
  have nextInput : let a := step^[15] (unsigned 150 x p)
      let u := LeaveJ7.Admission.flags (unsigned 150 x p) G S
      SkywalkIntegerInput (LeaveJ7.WideWords.L MixedWindow.j7)
        (SkywalkRails.encode u.1 u.2 a.u a.v).a (SkywalkRails.encode u.1 u.2 a.u a.v).b u.1
        (WideReference.endRaw 150 raw v).basis := by
    have c2 := carried.2; unfold InputAt StockWindowTicket.signedAt at c2; rw [gg] at c2
    rw [endpointState]; exact c2
  have hrails := boundaryRails150To20 v n (unsigned 150 x p) G S hAdm nextSmall20 hup (WideReference.endRaw 150 raw v) nextInput
  have eo : pullState (OB5.sig 164) (WideReference.endRaw 150 raw v) = WideReference.origin 150 raw v :=
    WideReference.endpoint 150 (by decide) raw v
  dsimp only at hrails; rw [eo] at hrails
  have hkept : Shadow7.physicalCells MixedWindow.j7 (run leave150To20 n v) = Shadow7.physicalCells MixedWindow.j7 v :=
    harch.records.trans hAdm.record.symm
  have hleft := frameHistory150To20 x p good raw v n G S domain origIn hAdm.record hkept
  have w := whole150_result v n (unsigned 150 x p) G S hAdm nextSmall20
  have pk : pullState (EnterJ20.pull ⟨0, by decide⟩) (WideReference.endRaw 150 raw v) = WideReference.origin 150 raw v := eo
  have hboth : ∀ P Q : Prop, [Decidable P] → [Decidable Q] → (decide P && decide Q) = decide (P ∧ Q) := fun P Q _ _ => by
    by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq]
  have hfl0 : EnterJ20.flagN ⟨0, by decide⟩ = e0P20 165 + 5 ∧
      EnterJ20.flagF ⟨0, by decide⟩ = e0P20 165 + 3 ∧
      EnterJ20.flagU ⟨0, by decide⟩ = e0P20 165 + 4 := by decide
  rw [pk]
  refine assembleCut150To20 (run leave150To20 n v) (WideReference.origin 150 raw v) _ _ _
    (w.1.trans (hPh.trans (cut.phase.trans (WideReference.origin_phase 150 x p (by decide) good raw v domain).symm)))
    ?_ ?_ ?_ hrails.1 ?_ ?_ ?_ hleft hclear ?_
  · rw [hfl0.1, ← endpointState]; exact w.2.2.2.1
  · rw [hfl0.2.1, ← endpointState]; exact w.2.1
  · rw [hfl0.2.2, ← endpointState]; exact w.2.2.1.trans (hboth _ _)
  · intro i
    have r := hrails.2 i
    have e1 : 165 + EnterJ20.h20 ⟨0, by decide⟩ + 33 + i.val = Shadow7.a0P 150 - 1 + lows150 + i.val := by
      have : 165 + EnterJ20.h20 ⟨0, by decide⟩ + 33 = Shadow7.a0P 150 - 1 + lows150 := by decide
      omega
    have e2 : EnterJ20.h20 ⟨0, by decide⟩ + 803 + i.val = Shadow7.b0P 150 - 1 + lows150 + i.val := by
      have : EnterJ20.h20 ⟨0, by decide⟩ + 803 = Shadow7.b0P 150 - 1 + lows150 := by decide
      omega
    have e3 : EnterJ20.gate ⟨0, by decide⟩ = 180 := by decide
    rw [e1, e2, e3]; exact r
  · intro q nb nl nm
    rw [leave150To20_keeps q (fun hb => nb (LeaveJ7.AssembleCut.box_of_box2 MixedWindow.j7 (by decide) (by decide) q hb)) n v, runEq]
    unfold LeaveJ7.AssembleCut.leftovers LeaveJ7.ReleasedOrigin.releasedSite at nl
    rw [show start MixedWindow.j7 = 150 from rfl] at nl; simp only [not_or, not_and] at nl
    exact NativeJ7.agree_origin MixedWindow.j7 (by decide) (by decide) (by decide) d raw s m tape _ _ _ cut q nb
      (by rw [show start MixedWindow.j7 = 150 from rfl]; unfold Wire at *; omega)
      (by rw [show start MixedWindow.j7 = 150 from rfl]; unfold Wire at *; omega)
      (by rw [show start MixedWindow.j7 = 150 from rfl]; unfold Wire at *; omega)
  · intro q lo hi
    rw [leave150To20_keeps_mirror q lo n v, runEq]
    exact NativeJ7.mirror_origin MixedWindow.j7 (by decide) (by decide) (by decide) d raw s m tape _ _ _ cut q lo hi
  · intro q lo hs hi
    exact WideReference.carry_origin (i := 150) (upper := 1812) (by decide) (by decide) good raw v domain
      (fun q' l u' => sig_fixed (by intro h; unfold Wire at *; omega) (by intro h; unfold Wire at *; omega))
      q lo hi

end Endpoint150

end ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
end
-- ==== end Shadow7Wide20End150 ====


-- ==== begin Shadow7Wide20ReentryEnd ====
section

/-!
# Re-entry Block `j20` (`s = 345`) Endpoint, Selected Receipt & Ordinary Step (`Shadow7Wide20ReentryEnd`)

Bridges the 20-tick block `k8` (`s = 325..344`) back into the standard 15-tick suffix
(`j21..j24`, exit `420`) by:
1. Packing ticks `325..329` into `rawPack325 d raw := run (Rolling1588.encodeAt base d 325) [] raw`,
   proving `Domain 345`, `InputAt 345`, and `WideReference.origin 345 (rawPack325 d raw) out = WideReference20.origin 345 20 15 raw out`.
2. Proving `admitted345`, `mirror_origin345`, `band_clean345`, `upper_clear345`, and `endpoint345`
   (reusing `LeaveJ7.CertifiedCut.result j20 j21`, `LeaveJ7.ArchiveCut.result j20`, and `CRTBarrel.leave j20` verbatim!).
3. Defining `value20` (canonical 20-tick archive key) and proving `value20_chronology`,
   `selected_receipt345`, `cleared_holes345`, and `ordinary345`.
-/

namespace ECDSAAdd.Entrant.StairPacket.Shadow20.Reentry345

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.ArchivePortAction
open ECDSAAdd.Entrant.StairArchiveRaw
open ECDSAAdd.Entrant.StairArchiveTrace
open ECDSAAdd.Entrant.StairPacket.EnterProof
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.StockCanonicalRow
open ECDSAAdd.Entrant.StairPacket.StockStrongChain
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.WideReference20
open ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
open SkywalkRails

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### Section 1: Reference Packing `rawPack325` & `origin` Equivalence -/

def rawPack325 (d : Bool) (raw : State) : State :=
  run (Rolling1588.encodeAt base d 325) [] raw

def plain325 : Fin 10 → Wire := History5.historyMap base 325
def plain330 : Fin 10 → Wire := History5.historyMap base 330

theorem plain325_inj : Function.Injective plain325 :=
  History5.historyMap_injective base base_pool_nodup 325 (by decide)

theorem plain330_inj : Function.Injective plain330 :=
  History5.historyMap_injective base base_pool_nodup 330 (by decide)

theorem hist345_geom :
    Function.Injective histA345 ∧ Function.Injective histB345 ∧
    (∀ i : Fin 10,
      OB5.sig 344 (histA345 i) = plain325 i ∧
      OB5.sig 359 (histA345 i) = plain325 i ∧
      OB5.sig 344 (histB345 i) = plain330 i ∧
      OB5.sig 359 (histB345 i) = plain330 i ∧
      oldRange 346 (windowNet j20 (histA345 i)) ∧
      oldRange 346 (windowNet j20 (histB345 i)) ∧
      histA345 i ∉ EnterJ7.pending j20 ∧ histB345 i ∉ EnterJ7.pending j20 ∧
      histA345 i ≠ EnterJ7.flagN j20 ∧ histA345 i ≠ EnterJ7.flagF j20 ∧ histA345 i ≠ EnterJ7.flagU j20 ∧
      histB345 i ≠ EnterJ7.flagN j20 ∧ histB345 i ≠ EnterJ7.flagF j20 ∧ histB345 i ≠ EnterJ7.flagU j20 ∧
      histA345 i ∉ RailPair.sites (EnterJ7.upperPairs j20) ∧
      histB345 i ∉ RailPair.sites (EnterJ7.upperPairs j20) ∧
      histA345 i ∉ ArchiveJ20.rawPortsList k8 ∧
      histB345 i ∉ ArchiveJ20.rawPortsList k8) ∧
    (∀ i j : Fin 10, histA345 i ≠ histB345 j) := by
  decide +kernel

theorem encode325_off_lay :
    ∀ r : Fin 5,
      base (325 + r.val) ∉ (W.compactSkywalkTickLayout base 345).a ∧
      base (325 + r.val) ∉ (W.compactSkywalkTickLayout base 345).b ∧
      base (325 + r.val) ≠ (W.compactSkywalkTickLayout base 345).previous ∧
      base (325 + r.val) ≠ (W.compactSkywalkTickLayout base 345).ext ∧
      base (325 + r.val) ≠ (W.compactSkywalkTickLayout base 345).history ∧
      base (325 + r.val) ∉ (W.compactSkywalkTickLayout base 345).carry ∧
      base (1028 + (325 + r.val)) ∉ (W.compactSkywalkTickLayout base 345).a ∧
      base (1028 + (325 + r.val)) ∉ (W.compactSkywalkTickLayout base 345).b ∧
      base (1028 + (325 + r.val)) ≠ (W.compactSkywalkTickLayout base 345).previous ∧
      base (1028 + (325 + r.val)) ≠ (W.compactSkywalkTickLayout base 345).ext ∧
      base (1028 + (325 + r.val)) ≠ (W.compactSkywalkTickLayout base 345).history ∧
      base (1028 + (325 + r.val)) ∉ (W.compactSkywalkTickLayout base 345).carry := by
  decide +kernel

theorem encode325_off_hist :
    ∀ (r : Fin 5) (k : Fin 15),
      base (325 + r.val) ≠ EnterJ7.pull j20 (windowNet j20 (IntegerPacket.ports (Shadow7.shape j20) k).history) ∧
      base (1028 + (325 + r.val)) ≠ EnterJ7.pull j20 (windowNet j20 (IntegerPacket.ports (Shadow7.shape j20) k).history) := by
  decide +kernel

theorem moves_wires_local (ps : List (Wire × Wire)) :
    ∀ q ∈ wires (moves ps), ∃ p ∈ ps, q = p.1 ∨ q = p.2 := by
  induction ps with
  | nil => intro q h; simp [moves, wires] at h
  | cons p ps ih =>
    intro q h; obtain ⟨a, b⟩ := p
    simp only [moves, List.flatMap_cons, wires_append, Finset.mem_union] at h
    rcases h with h | h
    · refine ⟨(a, b), List.mem_cons_self, ?_⟩
      simp [swapBits, wires, Instr.wires] at h ⊢; tauto
    · obtain ⟨p', hp', e⟩ := ih q (by simpa [moves] using h)
      exact ⟨p', List.mem_cons_of_mem _ hp', e⟩

theorem load_cover_k8_pub (d : Bool) :
    wires (archiveLoadP20 k8 d) ⊆ (ArchiveJ20.rawPortsList k8).toFinset := by
  rw [ArchiveJ20.load_program, wires_append, Finset.union_subset_iff]
  constructor
  · rw [StairArchiveIntegerHook.placed, renameProgram_support]
    intro q hq; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
    have small : w < 155 := by cases d; exact Partial.load1_ports w hw; exact Partial.load0_ports w hw
    rw [ArchiveJ20.load_map k8 ⟨w, small⟩, List.mem_toFinset, ArchiveJ20.rawPorts,
      List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [ArchiveJ20.rawLength]; omega), Option.getD_some]
    exact List.getElem_mem _
  · intro q hq; obtain ⟨p, hp, e⟩ := moves_wires_local _ q hq
    have hm : ∀ r ∈ ArchiveJ20.loadMoves k8, r.1 ∈ ArchiveJ20.rawHead k8 ∧ r.2 ∈ ArchiveJ20.rawHead k8 := by
      decide +kernel
    obtain ⟨h1, h2⟩ := hm p hp
    rw [List.mem_toFinset, ArchiveJ20.raw_split]
    rcases e with rfl | rfl
    · exact List.mem_append_left _ h1
    · exact List.mem_append_left _ h2

theorem rawPack325_outside (d : Bool) (raw : State) (q : Wire)
    (hq : ∀ r : Nat, 325 ≤ r → r ≤ 329 → q ≠ base r ∧ q ≠ base (1028 + r)) :
    (rawPack325 d raw).basis q = raw.basis q := by
  apply run_preserves_outside
  intro used
  obtain ⟨r, r1, r2, e | e⟩ := OrdinaryChainW.encode_cells d 325 q used
  · exact (hq r r1 r2).1 e
  · exact (hq r r1 r2).2 e

theorem rawPack325_phase (d : Bool) (raw : State) : (rawPack325 d raw).phase = raw.phase :=
  Rolling1588.codeEncodeAt_zero_phase d plain325 plain325_inj raw

theorem rawPack325_domain (d : Bool) (x p : Nat) (raw : State) (dom : Domain 345 x p raw) :
    Domain 345 x p (rawPack325 d raw) := by
  obtain ⟨ref, coh, st⟩ := dom
  refine ⟨ref, ⟨(rawPack325_phase d raw).trans coh.1, fun q hq => ?_⟩, st⟩
  refine (rawPack325_outside d raw q fun r r1 r2 => ?_).trans (coh.2 q hq)
  exact ⟨fun e => hq ⟨r, by omega, Or.inl e⟩, fun e => hq ⟨r, by omega, Or.inr e⟩⟩

theorem rawPack325_input (d : Bool) (raw : State) (Z : SkywalkRails.State)
    (inp : InputAt 345 Z raw) : InputAt 345 Z (rawPack325 d raw) := by
  let L := W.compactSkywalkTickLayout base 345
  have agree : ∀ q, (q ∈ L.a ∨ q ∈ L.b ∨ q = L.previous ∨ q = L.ext ∨ q = L.history ∨ q ∈ L.carry) →
      (rawPack325 d raw).basis q = raw.basis q := by
    intro q hq
    apply rawPack325_outside d raw q
    intro r r1 r2
    have h := encode325_off_lay ⟨r - 325, by omega⟩
    rw [show 325 + (r - 325) = r by omega] at h
    rcases hq with hq | hq | rfl | rfl | rfl | hq
    · exact ⟨fun e => h.1 (e ▸ hq), fun e => h.2.2.2.2.2.2.1 (e ▸ hq)⟩
    · exact ⟨fun e => h.2.1 (e ▸ hq), fun e => h.2.2.2.2.2.2.2.1 (e ▸ hq)⟩
    · exact ⟨h.2.2.1.symm, h.2.2.2.2.2.2.2.2.1.symm⟩
    · exact ⟨h.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.1.symm⟩
    · exact ⟨h.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2.2.2.1.symm⟩
    · exact ⟨fun e => h.2.2.2.2.2.1 (e ▸ hq), fun e => h.2.2.2.2.2.2.2.2.2.2.2 (e ▸ hq)⟩
  have hreg : ∀ (xs : List Wire), (∀ q ∈ xs, (rawPack325 d raw).basis q = raw.basis q) →
      signedRegValue xs (rawPack325 d raw).basis = signedRegValue xs raw.basis := by
    intro xs hxs
    unfold signedRegValue
    rw [regValue_congr xs (rawPack325 d raw).basis raw.basis hxs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hreg L.a (fun q hq => agree q (Or.inl hq))]; exact inp.1
  · rw [hreg L.b (fun q hq => agree q (Or.inr (Or.inl hq)))]; exact inp.2.1
  · rw [agree L.previous (Or.inr (Or.inr (Or.inl rfl)))]; exact inp.2.2.1
  · rw [agree L.ext (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; exact inp.2.2.2.1
  · rw [agree L.history (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]; exact inp.2.2.2.2.1
  · rw [regValue_congr L.carry (rawPack325 d raw).basis raw.basis
      (fun q hq => agree q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq))))))]; exact inp.2.2.2.2.2

theorem rawPack325_span_comm (d : Bool) (raw : State) :
    run (span 345 15) [] (rawPack325 d raw) = rawPack325 d (run (span 345 15) [] raw) := by
  have disj : Disjoint (wires (span 345 15)) (wires (Rolling1588.encodeAt base d 325)) := by
    rw [Finset.disjoint_left]
    intro q hsp hen
    obtain ⟨r, r1, r2, e | e⟩ := OrdinaryChainW.encode_cells d 325 q hen
    · exact pastOffSpan 345 15 q (by decide) ⟨r, by omega, Or.inl e⟩ hsp
    · exact pastOffSpan 345 15 q (by decide) ⟨r, by omega, Or.inr e⟩ hsp
  have hcm := run_disjoint_commute (span 345 15) (Rolling1588.encodeAt base d 325) disj [] [] raw
  simpa only [rawPack325] using hcm

attribute [local irreducible] run SkywalkNat.step Shadow.far nextWindow345 window345 withArchive345
  packProg345 archiveLoadP20 Shadow7.enterP Shadow7.body Shadow7.routed in
theorem pack345_hist_vals (d : Bool) (x p : Nat) (good : Bounds x p) (raw s : State) (m : List Bool)
    (dom : Domain 345 x p raw) (neg far long : Bool)
    (cut : PackedCut (EnterJ7.lowerPairs j20) (EnterJ7.upperPairs j20) (EnterJ7.gate j20) (EnterJ7.flagN j20)
      (EnterJ7.flagF j20) (EnterJ7.flagU j20) neg far long
      (pullState (EnterJ7.pull j20) raw) (eraseSites (EnterJ7.pending j20) s))
    (Z : SkywalkRails.State) (parity : (Z.a + Z.b) % 2 = 1)
    (active : Shadow7.onRails j20 0 Z (run (Shadow7.enterP j20) m s).basis) :
    let out := run (nextWindow345 d) m s
    (∀ i : Fin 10, out.basis (histA345 i) = (rawPack325 d raw).basis (plain325 i)) ∧
    (∀ i : Fin 10, out.basis (histB345 i) =
      (run (Rolling1588.encodeAt base d 330) [] (run (span 345 15) [] (rawPack325 d raw))).basis (plain330 i)) := by
  let pre := run (Shadow7.enterP j20) m s
  let tape := m.drop (measurementCount (Shadow7.enterP j20))
  let st1 := run (Shadow7.routed j20 0 1) tape pre
  let t1 := tape.drop (measurementCount (Shadow7.routed j20 0 1))
  have runEq : run (nextWindow345 d) m s = run (Shadow7.body j20 (withArchive345 d)) tape pre := by
    simp only [nextWindow345, window345, run_append, run_take, pre, tape]
  have hc := pack_codes345_aux d
  have hA_in : ∀ i : Fin 10, st1.basis (histA345 i) = raw.basis (plain325 i) := by
    intro i
    have g := hist345_geom.2.2.1 i
    have h1 := Shadow7.first_preserves j20 Z parity pre tape active (histA345 i)
      (firstFree345 (heads345_ok.2.1 i).1)
    have h2 := run_preserves_outside (Shadow7.enterP j20) m s (histA345 i)
      (EnterJ7.notWire j20 (heads345_ok.2.1 i).2.1)
    have h3 := cut.unchanged (histA345 i) g.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.1
      g.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [h1, h2]
    have e : s.basis (histA345 i) = (eraseSites (EnterJ7.pending j20) s).basis (histA345 i) := by
      simp [eraseSites, g.2.2.2.2.2.2.1]
    rw [e, h3]; change raw.basis (OB5.sig 344 (histA345 i)) = _; rw [g.1]
  have hB_in : ∀ i : Fin 10, st1.basis (histB345 i) = raw.basis (plain330 i) := by
    intro i
    have g := hist345_geom.2.2.1 i
    have h1 := Shadow7.first_preserves j20 Z parity pre tape active (histB345 i)
      (firstFree345 (heads345_ok.2.1 i).2.2.1)
    have h2 := run_preserves_outside (Shadow7.enterP j20) m s (histB345 i)
      (EnterJ7.notWire j20 (heads345_ok.2.1 i).2.2.2)
    have h3 := cut.unchanged (histB345 i) g.2.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.1
      g.2.2.2.2.2.2.2.2.2.2.2.2.2.1 g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [h1, h2]
    have e : s.basis (histB345 i) = (eraseSites (EnterJ7.pending j20) s).basis (histB345 i) := by
      simp [eraseSites, g.2.2.2.2.2.2.2.1]
    rw [e, h3]; change raw.basis (OB5.sig 344 (histB345 i)) = _; rw [g.2.2.1]
  have hA_offB (i : Fin 10) : histA345 i ∉ wires (MixedWindow.packW d 345 335) := by
    intro used
    rw [hc.2.2.2.2.2.2.1, Rolling1588.codeEncodeAt, renameProgram_support, (Rolling1588.code_support d).1] at used
    obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp used
    have lt := Finset.mem_range.mp hw
    simp only [MeasuredCodec5.label, dif_pos lt] at eq
    exact hist345_geom.2.2.2 i ⟨w, lt⟩ eq.symm
  have hB_offA (i : Fin 10) : histB345 i ∉ wires (MixedWindow.packW d 345 330) := by
    intro used
    rw [hc.2.2.2.2.1, Rolling1588.codeEncodeAt, renameProgram_support, (Rolling1588.code_support d).1] at used
    obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp used
    have lt := Finset.mem_range.mp hw
    simp only [MeasuredCodec5.label, dif_pos lt] at eq
    exact hist345_geom.2.2.2 ⟨w, lt⟩ i eq
  have hP330_stable (i : Fin 10) : raw.basis (plain330 i) = (run (span 345 15) [] (rawPack325 d raw)).basis (plain330 i) := by
    have hr : ∃ r, 330 ≤ r ∧ r ≤ 334 ∧ (plain330 i = base r ∨ plain330 i = base (1028 + r)) := by
      refine ⟨330 + i.val / 2, by omega, by omega, ?_⟩
      unfold plain330 History5.historyMap History5.historyId
      split_ifs
      · left; rfl
      · right; congr 1; omega
    obtain ⟨r, r1, r2, hq | hq⟩ := hr
    · have hsp : plain330 i ∉ wires (span 345 15) := pastOffSpan 345 15 _ (by decide) ⟨r, by omega, Or.inl hq⟩
      rw [run_preserves_outside _ _ _ _ hsp, rawPack325_outside d raw _ (fun r' a b => by
        rw [hq]; exact ⟨by simp only [base, Wire]; omega, by simp only [base, Wire]; omega⟩)]
    · have hsp : plain330 i ∉ wires (span 345 15) := pastOffSpan 345 15 _ (by decide) ⟨r, by omega, Or.inr hq⟩
      rw [run_preserves_outside _ _ _ _ hsp, rawPack325_outside d raw _ (fun r' a b => by
        rw [hq]; exact ⟨by simp only [base, Wire]; omega, by simp only [base, Wire]; omega⟩)]
  constructor
  · intro i
    have g := hist345_geom.2.2.1 i
    rw [runEq, OrdinaryJ.kept j20 (withArchive345 d) tape pre (histA345 i) g.2.2.2.2.1]
    simp only [withArchive345, packProg345, run_append, run_take]
    rw [run_preserves_outside (archiveLoadP20 k8 d) _ _ _ (fun h => g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (List.mem_toFinset.mp (load_cover_k8_pub d h))),
      run_preserves_outside (MixedWindow.packW d 345 335) _ _ _ (hA_offB i), hc.2.2.2.2.1]
    exact ArchiveOrdinaryFive.stock_relocated d histA345 plain325 hist345_geom.1 plain325_inj st1 raw _ [] hA_in i
  · intro i
    have g := hist345_geom.2.2.1 i
    rw [runEq, OrdinaryJ.kept j20 (withArchive345 d) tape pre (histB345 i) g.2.2.2.2.2.1]
    simp only [withArchive345, packProg345, run_append, run_take]
    rw [run_preserves_outside (archiveLoadP20 k8 d) _ _ _ (fun h => g.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
        (List.mem_toFinset.mp (load_cover_k8_pub d h))), hc.2.2.2.2.2.2.1]
    have hB_mid : ∀ k : Fin 10, (run (MixedWindow.packW d 345 330) t1 st1).basis (histB345 k) =
        (run (span 345 15) [] (rawPack325 d raw)).basis (plain330 k) := fun k =>
      (run_preserves_outside (MixedWindow.packW d 345 330) t1 st1 (histB345 k) (hB_offA k)).trans
        ((hB_in k).trans (hP330_stable k))
    exact ArchiveOrdinaryFive.stock_relocated d histB345 plain330 hist345_geom.2.1 plain330_inj _ _ _ [] hB_mid i

theorem cell325_eq_plain325 {q : Wire} (hr : ∃ r, 325 ≤ r ∧ r ≤ 329 ∧ (q = base r ∨ q = base (1028 + r))) :
    ∃ i : Fin 10, q = plain325 i := by
  obtain ⟨r, r1, r2, rfl | rfl⟩ := hr
  · refine ⟨⟨2 * (r - 325), by omega⟩, ?_⟩
    simp only [plain325, History5.historyMap, History5.historyId, Fin.val_mk]
    rw [if_pos (by omega)]; congr 1; omega
  · refine ⟨⟨2 * (r - 325) + 1, by omega⟩, ?_⟩
    simp only [plain325, History5.historyMap, History5.historyId, Fin.val_mk]
    rw [if_neg (by omega)]; congr 1; omega

theorem origin345_eq (d : Bool) (raw out : State)
    (hA : ∀ i : Fin 10, out.basis (histA345 i) = (rawPack325 d raw).basis (plain325 i)) :
    ∀ q : Wire, (WideReference.origin 345 (rawPack325 d raw) out).basis q =
      (WideReference20.origin 345 20 15 raw out).basis q := by
  intro q
  by_cases h15 : q ∈ WideReference.sites 345
  · have h20 : q ∈ WideReference20.sites 345 20 15 := by
      rw [WideReference.mem_sites (by decide)] at h15
      rw [WideReference20.mem_sites (by decide)]
      obtain ⟨r, r1, r2, e⟩ := WideReference.old_cell h15
      have hs : oldStart 345 = 330 ∧ oldCount 345 = 15 := by decide
      rw [hs.1] at r1 r2; rw [hs.2] at r2
      simp only [WideReference20.oldSites, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨r, ⟨by omega, by omega⟩, ?_⟩
      rw [show (345 : Nat) + 15 - 1 = 345 + 14 from rfl]
      rcases e with e | e
      · left; exact e
      · right; simp only [base, Wire] at e ⊢; omega
    rw [WideReference.inside 345 _ out q h15, WideReference20.inside 345 20 15 raw out q h20]
  · rw [WideReference.outside 345 _ out q h15]
    by_cases h20 : q ∈ WideReference20.sites 345 20 15
    · rw [WideReference20.inside 345 20 15 raw out q h20]
      rw [WideReference20.mem_sites (by decide)] at h20
      have hnot : OB5.sig 359 q ∉ WideReference.oldSites 345 := fun h =>
        h15 ((WideReference.mem_sites (by decide) q).mpr h)
      obtain ⟨r, r1, r2, e⟩ := WideReference20.old_cell h20
      rw [show (345 : Nat) + 15 - 1 = 359 from rfl] at e
      have hr : 325 ≤ r ∧ r ≤ 329 := by
        by_contra hbad
        apply hnot
        have hs : oldStart 345 = 330 ∧ oldCount 345 = 15 := by decide
        simp only [WideReference.oldSites, hs.1, hs.2, List.mem_flatMap, List.mem_range'_1,
          List.mem_cons, List.not_mem_nil, or_false]
        refine ⟨r, ⟨by omega, by omega⟩, ?_⟩
        rcases e with e | e
        · left; exact e
        · right; simp only [base, Wire] at e ⊢; omega
      obtain ⟨i, hi⟩ := cell325_eq_plain325 ⟨r, hr.1, hr.2, by
        rcases e with e | e; exact Or.inl e; exact Or.inr (by simp only [base, Wire] at e ⊢; omega)⟩
      have hq : q = histA345 i := by
        have h1 := (hist345_geom.2.2.1 i).2.1
        have h2 : OB5.sig 359 q = OB5.sig 359 (histA345 i) := hi.trans h1.symm
        exact OB5.sig_injective 359 (by decide) h2
      have hsp : plain325 i ∉ wires (span 345 15) := by
        apply pastOffSpan 345 15 _ (by decide)
        rcases e with e | e
        · exact ⟨r, by omega, Or.inl (hi.symm.trans e)⟩
        · exact ⟨r, by omega, Or.inr (hi.symm.trans (by simp only [base, Wire] at e ⊢; omega))⟩
      rw [show (345 : Nat) + 14 = 359 from rfl, hi, run_preserves_outside _ _ _ _ hsp, hq, hA i]
    · rw [WideReference20.outside 345 20 15 raw out q h20, show (345 : Nat) + 14 = 359 from rfl,
        show (345 : Nat) + 15 - 1 = 359 from rfl, rawPack325_span_comm]
      apply rawPack325_outside d _ _
      intro r r1 r2
      have hnot : OB5.sig 359 q ∉ WideReference20.oldSites 345 20 := fun h =>
        h20 ((WideReference20.mem_sites (by decide) q).mpr h)
      refine ⟨fun e => hnot ?_, fun e => hnot ?_⟩
      · simp only [WideReference20.oldSites, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨r, ⟨by omega, by omega⟩, Or.inl e⟩
      · simp only [WideReference20.oldSites, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨r, ⟨by omega, by omega⟩, Or.inr e⟩

/-! ### Section 2: `mirror_origin345`, `band_clean345`, `upper_clear345`, `admitted345`, `endpoint345` -/

theorem j20_vals :
    start j20 = 345 ∧ Shadow7.sbP 345 = 76 ∧ Shadow7.wpP 345 = 77 ∧ Shadow7.e0P 345 = 1650 ∧
    EnterJ7.flagN j20 = 1655 ∧ EnterJ7.flagF j20 = 1653 ∧ EnterJ7.flagU j20 = 1654 ∧
    EnterJ7.pending j20 = [1656, 1657, 1658] ∧ railP 345 = 168 ∧ railP 359 = 154 := by
  decide +kernel

theorem admin345_away (q : Wire)
    (hq : (1301 ≤ (q : Nat) ∧ (q : Nat) ≤ 1058 + 345) ∨
          (2070 ≤ (q : Nat) + 345 ∧ (q : Nat) ≤ 1812 ∧
           ¬ (2070 ≤ (q : Nat) + 345 ∧ (q : Nat) + 345 < 2090))) :
    q ∉ support345 ++ ArchiveJ20.rawPortsList k8 := by
  intro mem
  rw [List.mem_append, ArchiveJ20.raw_split, List.mem_append] at mem
  have hall : (support345 ++ ArchiveJ20.rawHead k8).all (fun w =>
      decide ((w : Nat) < 1301 ∨ (1058 + 345 < (w : Nat) ∧ (w : Nat) + 345 < 2070) ∨
        (2070 ≤ (w : Nat) + 345 ∧ (w : Nat) + 345 < 2090))) = true := by
    decide +kernel
  rcases mem with h | h | h
  · have := of_decide_eq_true (List.all_eq_true.mp hall q (List.mem_append_left _ h))
    simp only [Wire] at *; omega
  · have := of_decide_eq_true (List.all_eq_true.mp hall q (List.mem_append_right _ h))
    simp only [Wire] at *; omega
  · obtain ⟨k, hk, eq⟩ := List.mem_map.mp h; rw [List.mem_range] at hk
    have hb : 1556 ≤ (q : Nat) ∧ (q : Nat) ≤ 1699 := by
      rw [← eq]; unfold archScratch20; dsimp only; split_ifs <;> (unfold Wire; omega)
    simp only [Wire] at *; omega

attribute [local irreducible] run SkywalkNat.step nextWindow345 window345 withArchive345 Shadow7.enterP Shadow7.body in
theorem mirror_origin345 (d : Bool) (raw s : State) (m t : List Bool) (neg far long : Bool)
    (packed : PackedCut (EnterJ7.lowerPairs j20) (EnterJ7.upperPairs j20) (EnterJ7.gate j20) (EnterJ7.flagN j20)
      (EnterJ7.flagF j20) (EnterJ7.flagU j20) neg far long
      (pullState (EnterJ7.pull j20) raw) (eraseSites (EnterJ7.pending j20) s))
    (q : Wire) (lo : 2070 ≤ (q : Nat) + 345) (hi : (q : Nat) ≤ 1812) :
    let history := run (window345 d) t (run (Shadow7.enterP j20) m s)
    history.basis q = (WideReference20.origin 345 20 15 raw history).basis q := by
  intro history
  have ext : ¬ WideReference20.Box20 345 15 q := by
    unfold WideReference20.Box20
    rw [show 345 + 15 - 1 = 359 from rfl, WideReference.route_eq 345 (by decide), WideReference.route_eq 359 (by decide)]
    simp only [Wire] at *; split_ifs <;> omega
  have wn : windowNet j20 q = 3113 - q := by
    show OB5.sig 359 q = _
    exact NativeJ7.sig_moved 359 q (Or.inr ⟨by simp only [Wire] at *; omega, hi⟩)
  have free : ¬ Shadow7.MayTouch j20 (windowNet j20 q) := by
    rw [wn]; unfold Shadow7.MayTouch
    have jv := j20_vals; simp only [Shadow7.shape, Shadow7.smallBits, jv.1, jv.2.1, Wire] at *; omega
  have port : q ∉ EnterJ7.ports j20 := fun mem => by
    have r := EnterJ7.portsRegion j20 mem; have jv := j20_vals
    simp only [jv.1, jv.2.1, Wire] at *; omega
  apply WideReference20.box_origin20 (by decide) (by decide) (by decide) ext raw history
  intro notSite
  have notAdmin : q ∉ support345 ++ ArchiveJ20.rawPortsList k8 := by
    by_cases hb : 2070 ≤ (q : Nat) + 345 ∧ (q : Nat) + 345 < 2090
    · exfalso; apply notSite
      rw [WideReference20.mem_sites (by decide), show 345 + 15 - 1 = 359 from rfl,
        show OB5.sig 359 q = 3113 - q from wn]
      simp only [WideReference20.oldSites, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨2069 - (q : Nat), ⟨by simp only [Wire] at *; omega, by simp only [Wire] at *; omega⟩,
        Or.inr (by simp only [base, Wire] at *; omega)⟩
    · exact admin345_away q (Or.inr ⟨lo, hi, hb⟩)
  have stay := Shadow7.ext_head (Shadow7.enterP j20) j20 (withArchive345 d) (support345 ++ ArchiveJ20.rawPortsList k8)
    s m t q free (EnterJ7.notWire j20 port) notAdmin (admin_cover345 d)
  have jv := j20_vals
  have hn : q ≠ EnterJ7.flagN j20 := by rw [jv.2.2.2.2.1]; simp only [Wire] at *; omega
  have hf : q ≠ EnterJ7.flagF j20 := by rw [jv.2.2.2.2.2.1]; simp only [Wire] at *; omega
  have hu : q ≠ EnterJ7.flagU j20 := by rw [jv.2.2.2.2.2.2.1]; simp only [Wire] at *; omega
  have hi' : q ∉ RailPair.sites (EnterJ7.upperPairs j20) := fun mm => by
    have u := EnterJ7.upperSites j20 mm; simp only [jv.1, jv.2.1, jv.2.2.1, Wire] at *; omega
  have pend : q ∉ EnterJ7.pending j20 := by
    rw [jv.2.2.2.2.2.2.2.1]; simp only [List.mem_cons, List.not_mem_nil, or_false, Wire] at *; omega
  have old := packed.unchanged q hn hf hu hi'
  have pullEq : OB5.sig 344 q = 3113 - q := NativeJ7.sig_moved 344 q (Or.inr ⟨by simp only [Wire] at *; omega, hi⟩)
  have hwEq : window345 d = Shadow7.body j20 (withArchive345 d) := by unfold window345; rfl
  change (run (window345 d) t (run (Shadow7.enterP j20) m s)).basis q = _
  rw [hwEq, stay]
  have e : s.basis q = (eraseSites (EnterJ7.pending j20) s).basis q := by simp [eraseSites, pend]
  rw [e, old]; rfl

attribute [local irreducible] run SkywalkNat.step nextWindow345 window345 withArchive345 Shadow7.enterP Shadow7.body in
theorem band_clean345 (d : Bool) (x p : Nat) (good : Bounds x p) (raw s : State) (m : List Bool)
    (domain : Domain 345 x p raw) (neg far long : Bool)
    (cut : PackedCut (EnterJ7.lowerPairs j20) (EnterJ7.upperPairs j20) (EnterJ7.gate j20) (EnterJ7.flagN j20)
      (EnterJ7.flagF j20) (EnterJ7.flagU j20) neg far long
      (pullState (EnterJ7.pull j20) raw) (eraseSites (EnterJ7.pending j20) s)) :
    ∀ q : Nat, 1301 ≤ q → q ≤ 1058 + 345 → (run (nextWindow345 d) m s).basis q = false := by
  intro q lo hi
  have jv := j20_vals
  have split : run (nextWindow345 d) m s = run (Shadow7.body j20 (withArchive345 d))
      (m.drop (measurementCount (Shadow7.enterP j20))) (run (Shadow7.enterP j20) m s) := by
    simp only [nextWindow345, window345, run_append, run_take]
  rw [split]
  have wn : windowNet j20 q = 3113 - q := NativeJ7.sig_moved 359 q (Or.inl ⟨lo, by omega⟩)
  have free : ¬ Shadow7.MayTouch j20 (windowNet j20 q) := by
    rw [wn]; unfold Shadow7.MayTouch; simp only [Shadow7.shape, Shadow7.smallBits, jv.1, jv.2.1, Wire] at *; omega
  have port : q ∉ EnterJ7.ports j20 := fun mem => by
    have r := EnterJ7.portsRegion j20 mem; simp only [jv.1, jv.2.1, Wire] at *; omega
  have notAdmin := admin345_away q (Or.inl ⟨lo, hi⟩)
  rw [Shadow7.ext_head (Shadow7.enterP j20) j20 (withArchive345 d) _ s m _ q free (EnterJ7.notWire j20 port) notAdmin
    (admin_cover345 d)]
  have hn : (q : Wire) ≠ EnterJ7.flagN j20 := by rw [jv.2.2.2.2.1]; omega
  have hf : (q : Wire) ≠ EnterJ7.flagF j20 := by rw [jv.2.2.2.2.2.1]; omega
  have hu : (q : Wire) ≠ EnterJ7.flagU j20 := by rw [jv.2.2.2.2.2.2.1]; omega
  have hi' : (q : Wire) ∉ RailPair.sites (EnterJ7.upperPairs j20) := fun mm => by
    have u := EnterJ7.upperSites j20 mm; simp only [jv.1, jv.2.1, jv.2.2.1, Wire] at *; omega
  have pend : (q : Wire) ∉ EnterJ7.pending j20 := by
    rw [jv.2.2.2.2.2.2.2.1]; simp only [List.mem_cons, List.not_mem_nil, or_false, Wire]; omega
  have old := cut.unchanged q hn hf hu hi'
  have e1 : s.basis q = (eraseSites (EnterJ7.pending j20) s).basis q := by simp [eraseSites, pend]
  rw [e1, old]; show raw.basis (OB5.sig 344 q) = false
  by_cases mv : q ≤ 1043 + 345
  · rw [NativeJ7.sig_moved 344 q (Or.inl ⟨lo, by omega⟩)]
    have c := WideReference.full_carry 345 0 x p (by decide) good raw domain [] (3113 - q) (by omega) (by omega)
    simpa only [WideReference.span, run] using c
  · rw [NativeJ7.sig_kept 344 q (by omega) (by omega)]
    rw [show (q : Wire) = base (1028 + (q - 1044)) by simp only [base, Wire]; omega]
    exact WideReference.future_history (show 345 ≤ q - 1044 by omega) (by omega) domain

attribute [local irreducible] run SkywalkNat.step nextWindow345 window345 withArchive345 Shadow7.enterP Shadow7.body in
theorem upper_clear345 (d : Bool) (raw s : State) (x p : Nat) (domain : Domain 345 x p raw)
    (m t : List Bool) (neg far long : Bool)
    (cut : PackedCut (EnterJ7.lowerPairs j20) (EnterJ7.upperPairs j20) (EnterJ7.gate j20) (EnterJ7.flagN j20)
      (EnterJ7.flagF j20) (EnterJ7.flagU j20) neg far long
      (pullState (EnterJ7.pull j20) raw) (eraseSites (EnterJ7.pending j20) s)) :
    ∀ q : Nat, 345 + Shadow7.sbP 345 + 48 ≤ q → q ≤ min (345 + 30 + railP 359) 529 →
      (run (window345 d) t (run (Shadow7.enterP j20) m s)).basis q = false := by
  intro q lo hi
  have jv := j20_vals
  have hq : 469 ≤ q ∧ q ≤ 529 := by omega
  have wn : windowNet j20 q = q := NativeJ7.sig_kept 359 q (by omega) (by omega)
  have free : ¬ Shadow7.MayTouch j20 (windowNet j20 q) := by
    rw [wn]; unfold Shadow7.MayTouch; simp only [Shadow7.shape, Shadow7.smallBits, jv.1, jv.2.1, Wire] at *; omega
  have port : (q : Wire) ∉ EnterJ7.ports j20 := fun mem => by
    have r := EnterJ7.portsRegion j20 mem; simp only [jv.1, jv.2.1, Wire] at *; omega
  have notAdmin : (q : Wire) ∉ support345 ++ ArchiveJ20.rawPortsList k8 := by
    intro mem; rw [List.mem_append, ArchiveJ20.raw_split, List.mem_append] at mem
    rcases mem with h | h | h
    · have := (codesOld345.2.2.2.2 q (List.mem_append_right _ h)).2.2.2; simp only [Wire] at *; omega
    · have := (codesOld345.2.2.2.2 q (List.mem_append_left _ h)).2.2.2; simp only [Wire] at *; omega
    · obtain ⟨k, hk, eq⟩ := List.mem_map.mp h; rw [List.mem_range] at hk
      have hb : 1556 ≤ q ∧ q ≤ 1699 := by
        rw [← eq]; unfold archScratch20; dsimp only; split_ifs <;> (unfold Wire; omega)
      omega
  have stay := Shadow7.ext_head (Shadow7.enterP j20) j20 (withArchive345 d) _ s m t q free
    (EnterJ7.notWire j20 port) notAdmin (admin_cover345 d)
  have pend : (q : Wire) ∉ EnterJ7.pending j20 := by
    rw [jv.2.2.2.2.2.2.2.1]; simp only [List.mem_cons, List.not_mem_nil, or_false, Wire]; omega
  have hwEq : window345 d = Shadow7.body j20 (withArchive345 d) := by unfold window345; rfl
  rw [hwEq, stay]
  have e : s.basis q = (eraseSites (EnterJ7.pending j20) s).basis q := by simp [eraseSites, pend]
  rw [e]
  by_cases hq529 : q < 529
  · have hup : (q : Wire) ∈ (EnterJ7.upperPairs j20).map Prod.fst := by
      have hu : EnterJ7.upperPairs j20 = (List.range 75).map (fun i => (454 + i, 879 + i)) := by decide +kernel
      rw [hu, List.mem_map]
      refine ⟨(q, q + 425), ?_, rfl⟩
      rw [List.mem_map]; exact ⟨q - 454, List.mem_range.mpr (by omega), by ext <;> (simp only [Wire]; omega)⟩
    obtain ⟨pair, hpm, rfl⟩ := List.mem_map.mp hup
    exact (cut.upper pair hpm).1
  · have hqeq : q = 529 := by omega
    subst hqeq
    have hn : (529 : Wire) ≠ EnterJ7.flagN j20 := by rw [jv.2.2.2.2.1]; decide
    have hf : (529 : Wire) ≠ EnterJ7.flagF j20 := by rw [jv.2.2.2.2.2.1]; decide
    have hu : (529 : Wire) ≠ EnterJ7.flagU j20 := by rw [jv.2.2.2.2.2.2.1]; decide
    have notHi : (529 : Wire) ∉ RailPair.sites (EnterJ7.upperPairs j20) := fun mm => by
      have u := EnterJ7.upperSites j20 mm; simp only [jv.1, jv.2.1, jv.2.2.1, Wire] at *; omega
    have same : EnterJ7.pull j20 529 = 529 := by decide
    have free : (529 : Wire) ∈ (W.compactSkywalkSignPoolA base 345).released ∨ 345 + 274 ≤ 529 ∧ 529 < 786 := by decide +kernel
    have src := WideReference.incoming_free_A 345 x p (by decide) raw domain 529 (by omega) (by omega) free
    exact (cut.unchanged 529 hn hf hu notHi).trans (by simpa only [pullState, same] using src)

attribute [local irreducible] run SkywalkNat.step Shadow.far nextWindow345 nextUnwind345 window345 withArchive345
  Shadow7.enterP Shadow7.body in
theorem admitted345 (d : Bool) (x p : Nat) (good : Bounds x p) (raw s : State) (m : List Bool)
    (domain : Domain 345 x p raw) (G S : Bool)
    (cut : PackedCut (EnterJ7.lowerPairs j20) (EnterJ7.upperPairs j20) (EnterJ7.gate j20) (EnterJ7.flagN j20)
      (EnterJ7.flagF j20) (EnterJ7.flagU j20) (PortalValues.negative S (unsigned 345 x p).u)
      (decide (Shadow.far (Shadow7.sbP 345) 15 (unsigned 345 x p)))
      (decide (Shadow.far (Shadow7.sbP 345) 15 (unsigned 345 x p) ∧ 2 ^ Shadow7.sbP 345 ≤ (unsigned 345 x p).u))
      (pullState (EnterJ7.pull j20) raw) (eraseSites (EnterJ7.pending j20) s))
    (input : SkywalkIntegerInput (EnterJ7.lay j20)
      (encode G S (unsigned 345 x p).u (unsigned 345 x p).v).a
      (encode G S (unsigned 345 x p).u (unsigned 345 x p).v).b G raw.basis)
    (pg ps cross : Bool)
    (prior : PastFacts20 k8 (ArchiveJ20.rawPorts k8) (unsigned 325 x p) pg ps cross s) :
    let out := run (nextWindow345 d) m s
    LeaveJ7.Admission.Inputs j20 out (unsigned 345 x p) G S ∧
    out.phase = s.phase ∧
    (∀ t, run (TickCut.Reentry20.nextUnwind345 d) t out = s) := by
  have nums := LeaveJ7.Admission.actualNumbers j20 (by decide) (by decide) x p good
  have old := actualNumbers20 k8 x p good
  have hist := WideReference.pulled_history j20 rfl domain
  let pre := run (Shadow7.enterP j20) m s
  let tape := m.drop (measurementCount (Shadow7.enterP j20))
  let T := Shadow.reduced (Shadow7.sbP 345) 15 (unsigned 345 x p)
  let Z := encode G S T.u T.v
  have to' : T.v % 2 = 1 := shadow_odd_shadow7 (Shadow7.sbP 345) (unsigned 345 x p) nums.farSmall nums.odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum G S _ _ (by omega)
  have ready := EnterJ7.ready_pending_at j20 raw s (unsigned 345 x p) G S m nums.farSmall cut input hist
  have scr := scratch_raw_clean345 d raw s m x p good domain _ _ _ Z parity ready.2.1 cut
  have nw := TickCut.Reentry20.next_window345 d raw s m (unsigned 345 x p) G S nums.odd nums.farSmall cut input hist scr
    (unsigned 325 x p) pg ps cross old.odd old.small.1 prior
  obtain ⟨_, _, _, _, tags⟩ := real_receipt345 d raw s m (unsigned 345 x p) G S nums.odd nums.farSmall
    cut input hist scr (unsigned 325 x p) pg ps cross old.odd old.small.1 prior
  have sv := saved_with_pending345 d raw s (unsigned 345 x p) G S m tape nums.farSmall cut input
  have pk := parked_clean345 d raw s (unsigned 345 x p) G S m tape nums.farSmall cut input
  obtain ⟨_, _, row, limit, frame⟩ := admits345 d s m tape (tape.drop (measurementCount (Shadow7.routed j20 0 1)))
    Z parity ready.2.1 scr (unsigned 325 x p) pg ps cross old.odd old.small.1 prior
  have cframe : Frame (ArchiveJ20.codePorts k8) (code d) row
      (run (withArchive345 d) (tape.drop (measurementCount (Shadow7.routed j20 0 1))) (run (Shadow7.routed j20 0 1) tape pre)) := by
    rw [show withArchive345 d = packProg345 d ++ archiveLoadP20 k8 d by unfold withArchive345; rfl]
    exact from_append (prop := Frame (ArchiveJ20.codePorts k8) (code d) row)
      (ArchiveJ20.load_run k8 d row limit _ _ frame).2.1
  have top := top_clean345 d x p raw s domain m tape _ _ _ cut row cframe
  have top2 := top_clean345' d x p raw s domain m tape _ _ _ cut row cframe
  have tail := tail_clean345 d x p raw s domain m tape _ _ _ cut row cframe
  have runEq : run (nextWindow345 d) m s = run (window345 d) tape pre := by
    simp only [nextWindow345, run_append, run_take, pre, tape]
  refine ⟨?_, nw.1, nw.2.2.2⟩
  apply LeaveJ7.Admission.assemble j20 (by decide) (by decide) _ (unsigned 345 x p) G S nums nw.2.1 nw.2.2.1
  · rw [runEq, ← NativeJ7.saved_ys j20 (by decide) (by decide)]
    have jv := j20_vals
    refine ⟨sv.1, ?_, ?_, ?_⟩
    · rw [show Shadow7.e0P (start j20) + 5 = EnterJ7.flagN j20 by rw [jv.1, jv.2.2.2.1, jv.2.2.2.2.1]]; exact sv.2.1
    · rw [show Shadow7.e0P (start j20) + 3 = EnterJ7.flagF j20 by rw [jv.1, jv.2.2.2.1, jv.2.2.2.2.2.1]]; exact sv.2.2.1
    · rw [show Shadow7.e0P (start j20) + 4 = EnterJ7.flagU j20 by rw [jv.1, jv.2.2.2.1, jv.2.2.2.2.2.2.1]]; exact sv.2.2.2
  · intro q hq
    rw [LeaveJ7.Admission.mem_spare] at hq
    have jv := j20_vals
    rcases hq with rfl | rfl | ⟨lo, hi⟩
    · have t := tags ⟨0, by decide⟩
      rw [show Shadow7.e0P (start j20) + 6 = 1656 + 0 by rw [jv.1, jv.2.2.2.1]]; exact t
    · have t := tags ⟨1, by decide⟩
      rw [show Shadow7.e0P (start j20) + 7 = 1656 + 1 by rw [jv.1, jv.2.2.2.1]]; exact t
    · rw [runEq]
      apply tail q
      simp only [tailTemps345, List.mem_range'_1, jv.1, jv.2.2.1, jv.2.2.2.1] at lo hi ⊢
      simp only [Wire] at *; omega
  · intro q lo hi
    have jv := j20_vals
    rw [jv.1] at lo hi; rw [jv.2.2.1] at hi; omega
  · rw [runEq]; exact top
  · rw [runEq]; exact top2
  · rw [runEq]; exact pk

/-! ### Section 3: Canonical 20-Tick Key `value20`, `selected_receipt345`, `endpoint345`, `cleared_holes345` -/

noncomputable def value20 (x p : Nat) (k : Fin 9) : Nat → Bool :=
  let s := start20 k
  let z := unsigned s x p
  let xs := SkywalkTrace.trace 20 (WideReference.canonical s x p)
  let f := decide (Shadow.far (sbP20 s) 20 z)
  let u := f && StairArchiveTrace.afterFlags (decide (z.v < z.u)) (xs.take 10)
  let c := f && HighBankSum.crossBit (TrueMiddle20.d k z)
  StairArchiveRaw.rawBit (StairArchiveRaw.read (xs.drop 10)) f u c

theorem trace_drop_eq (n k : Nat) (z : SkywalkRails.State) :
    (SkywalkTrace.trace (k + n) z).drop k = SkywalkTrace.trace n (SkywalkTrace.next^[k] z) := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 + n = (k + n) + 1 by omega, SkywalkTrace.trace, List.drop_succ_cons, Function.iterate_succ_apply]
    exact ih (SkywalkTrace.next z)

theorem value20_chronology (x p : Nat) (k : Fin 9) (r : Nat) (h : Encodes (value20 x p k) r) :
    ArchiveStockRows.Chronology (start20 k + 5) x p r := by
  intro q
  have bit := h ⟨q.val, by omega⟩
  simp only [value20, StairArchiveRaw.rawBit, q.isLt, ↓reduceIte] at bit
  have h1 : (SkywalkTrace.trace 20 (WideReference.canonical (start20 k) x p)).drop 10 =
      SkywalkTrace.trace 10 (SkywalkTrace.next^[10] (WideReference.canonical (start20 k) x p)) :=
    trace_drop_eq 10 10 _
  have h2 : (SkywalkTrace.trace 15 (WideReference.canonical (start20 k + 5) x p)).drop 5 =
      SkywalkTrace.trace 10 (SkywalkTrace.next^[5] (WideReference.canonical (start20 k + 5) x p)) :=
    trace_drop_eq 10 5 _
  have h3 : SkywalkTrace.next^[5] (WideReference.canonical (start20 k + 5) x p) =
      SkywalkTrace.next^[10] (WideReference.canonical (start20 k) x p) := by
    unfold WideReference.canonical
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, show 5 + (start20 k + 5) = 10 + start20 k by omega]
  rw [h1, ← h3, ← h2] at bit
  exact bit

theorem frame_key20 (k : Fin 9) (ps : Ports) (chron : ∀ i : Fin 20, ps ⟨i, by omega⟩ = nativeRawPort20 k i)
    (r : Nat) (z : SkywalkNat.State) (g sg cross : Bool) (before out : State)
    (prior : PastFacts20 k ps z g sg cross before)
    (kept : ∀ i : Fin 23, out.basis (ps ⟨i, by omega⟩) = before.basis (ps ⟨i, by omega⟩))
    (frame : Frame ps raw r out) :
    let xs := SkywalkTrace.trace 20 (encode g sg z.u z.v)
    let f := decide (Shadow.far (sbP20 (start20 k)) 20 z)
    let u := f && StairArchiveTrace.afterFlags (decide (z.v < z.u)) (xs.take 10)
    Encodes (StairArchiveRaw.rawBit (StairArchiveRaw.read (xs.drop 10)) f u (f && cross)) r := by
  intro xs f u q
  have same : (rawCol q).testBit r = before.basis (ps ⟨q, by omega⟩) :=
    ((congrArg (fun n : Nat => n.testBit r) (io true true ⟨q, by omega⟩).1).trans (frame ⟨q, by omega⟩).symm).trans (kept q)
  by_cases h : q.val < 20
  · have eq := row_truth20 k ps chron r z g sg before out prior.records kept frame ⟨q, h⟩
    simpa only [StairArchiveRaw.rawBit, if_pos h] using eq
  · rcases q with ⟨q, bound⟩
    change ¬ q < 20 at h
    have cases : q = 20 ∨ q = 21 ∨ q = 22 := by omega
    rcases cases with rfl | rfl | rfl
    · exact same.trans prior.far
    · have h := same.trans prior.suffix; rw [prior.records] at h; exact h
    · exact same.trans prior.crossed

theorem fourHoles345_eq :
    fourHoles345 = (List.finRange 4).map (fun i : Fin 4 => ArchiveJ20.codePorts k8 ⟨150 + i.val, by omega⟩) := by
  decide +kernel

attribute [local irreducible] run SkywalkNat.step nextWindow345 window345 withArchive345 Shadow7.enterP Shadow7.body in
theorem selected_receipt345 (d : Bool) (x p : Nat) (good : Bounds x p) (raw s : State) (m : List Bool)
    (domain : Domain 345 x p raw) (G S : Bool)
    (cut : PackedCut (EnterJ7.lowerPairs j20) (EnterJ7.upperPairs j20) (EnterJ7.gate j20) (EnterJ7.flagN j20)
      (EnterJ7.flagF j20) (EnterJ7.flagU j20) (PortalValues.negative S (unsigned 345 x p).u)
      (decide (Shadow.far (Shadow7.sbP 345) 15 (unsigned 345 x p)))
      (decide (Shadow.far (Shadow7.sbP 345) 15 (unsigned 345 x p) ∧ 2 ^ Shadow7.sbP 345 ≤ (unsigned 345 x p).u))
      (pullState (EnterJ7.pull j20) raw) (eraseSites (EnterJ7.pending j20) s))
    (input : SkywalkIntegerInput (EnterJ7.lay j20)
      (encode G S (unsigned 345 x p).u (unsigned 345 x p).v).a
      (encode G S (unsigned 345 x p).u (unsigned 345 x p).v).b G raw.basis)
    (pg ps : Bool)
    (canon : StockWindowTicket.signedAt 325 x p pg ps = WideReference.canonical 325 x p)
    (prior : PastFacts20 k8 (ArchiveJ20.rawPorts k8) (unsigned 325 x p) pg ps
      (HighBankSum.crossBit (TrueMiddle20.d k8 (unsigned 325 x p))) s) :
    SavedKey (value20 x p k8) (ArchiveJ20.codePorts k8) d (run (nextWindow345 d) m s) := by
  have nums := LeaveJ7.Admission.actualNumbers j20 (by decide) (by decide) x p good
  have old := actualNumbers20 k8 x p good
  have hist := WideReference.pulled_history j20 rfl domain
  let pre := run (Shadow7.enterP j20) m s
  let tape := m.drop (measurementCount (Shadow7.enterP j20))
  let T := Shadow.reduced (Shadow7.sbP 345) 15 (unsigned 345 x p)
  let Z := encode G S T.u T.v
  have to' : T.v % 2 = 1 := shadow_odd_shadow7 (Shadow7.sbP 345) (unsigned 345 x p) nums.farSmall nums.odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum G S _ _ (by omega)
  have ready := EnterJ7.ready_pending_at j20 raw s (unsigned 345 x p) G S m nums.farSmall cut input hist
  have scr := scratch_raw_clean345 d raw s m x p good domain _ _ _ Z parity ready.2.1 cut
  obtain ⟨_, _, row, limit, frame⟩ := admits345 d s m tape (tape.drop (measurementCount (Shadow7.routed j20 0 1)))
    Z parity ready.2.1 scr (unsigned 325 x p) pg ps _ old.odd old.small.1 prior
  have held := bank_kept345 d s m tape (tape.drop (measurementCount (Shadow7.routed j20 0 1))) Z parity ready.2.1
  have all := frame_key20 k8 (ArchiveJ20.rawPorts k8) chron345 row (unsigned 325 x p) pg ps _ s _ prior held frame
  have hval : StairArchiveRaw.rawBit
      (StairArchiveRaw.read ((SkywalkTrace.trace 20 (encode pg ps (unsigned 325 x p).u (unsigned 325 x p).v)).drop 10))
      (decide (Shadow.far (sbP20 (start20 k8)) 20 (unsigned 325 x p)))
      (decide (Shadow.far (sbP20 (start20 k8)) 20 (unsigned 325 x p)) &&
        StairArchiveTrace.afterFlags (decide ((unsigned 325 x p).v < (unsigned 325 x p).u))
          ((SkywalkTrace.trace 20 (encode pg ps (unsigned 325 x p).u (unsigned 325 x p).v)).take 10))
      (decide (Shadow.far (sbP20 (start20 k8)) 20 (unsigned 325 x p)) &&
        HighBankSum.crossBit (TrueMiddle20.d k8 (unsigned 325 x p))) = value20 x p k8 := by
    unfold value20; dsimp only
    change _ = StairArchiveRaw.rawBit (StairArchiveRaw.read ((SkywalkTrace.trace 20 (WideReference.canonical 325 x p)).drop 10)) _ _ _
    unfold StockWindowTicket.signedAt at canon; rw [canon]; rfl
  dsimp only at all; rw [hval] at all
  have spec := select_spec ⟨row, limit, all⟩
  have rf := reframe limit all (ArchiveJ20.rawPorts k8) _ frame
  have cframe : Frame (ArchiveJ20.codePorts k8) (code d) (select (value20 x p k8))
      (run (withArchive345 d) (tape.drop (measurementCount (Shadow7.routed j20 0 1))) (run (Shadow7.routed j20 0 1) tape pre)) := by
    rw [show withArchive345 d = packProg345 d ++ archiveLoadP20 k8 d by unfold withArchive345; rfl]
    exact from_append (prop := Frame (ArchiveJ20.codePorts k8) (code d) (select (value20 x p k8)))
      (ArchiveJ20.load_run k8 d _ spec.1 _ _ rf).2.1
  have runEq : run (nextWindow345 d) m s = run (Shadow7.body j20 (withArchive345 d)) tape pre := by
    simp only [nextWindow345, window345, run_append, run_take, pre, tape]
  rw [runEq]
  exact ⟨spec.1, spec.2, Shadow7.body_keeps j20 (withArchive345 d) (ArchiveJ20.codePorts k8) d _ pre tape
    (fun i => Shadow7.old_clear (by decide) (codesOld345.1 i)) cframe⟩

attribute [local irreducible] run SkywalkNat.step nextWindow345 window345 withArchive345 Shadow7.enterP Shadow7.body in
theorem cleared_holes345 (d : Bool) (x p : Nat) (good : Bounds x p) (raw s : State) (m : List Bool)
    (domain : Domain 345 x p raw) (G S : Bool)
    (cut : PackedCut (EnterJ7.lowerPairs j20) (EnterJ7.upperPairs j20) (EnterJ7.gate j20) (EnterJ7.flagN j20)
      (EnterJ7.flagF j20) (EnterJ7.flagU j20) (PortalValues.negative S (unsigned 345 x p).u)
      (decide (Shadow.far (Shadow7.sbP 345) 15 (unsigned 345 x p)))
      (decide (Shadow.far (Shadow7.sbP 345) 15 (unsigned 345 x p) ∧ 2 ^ Shadow7.sbP 345 ≤ (unsigned 345 x p).u))
      (pullState (EnterJ7.pull j20) raw) (eraseSites (EnterJ7.pending j20) s))
    (input : SkywalkIntegerInput (EnterJ7.lay j20)
      (encode G S (unsigned 345 x p).u (unsigned 345 x p).v).a
      (encode G S (unsigned 345 x p).u (unsigned 345 x p).v).b G raw.basis)
    (pg ps cross : Bool)
    (prior : PastFacts20 k8 (ArchiveJ20.rawPorts k8) (unsigned 325 x p) pg ps cross s) :
    ∀ q ∈ fourHoles345, (run (nextWindow345 d) m s).basis q = false := by
  have nums := LeaveJ7.Admission.actualNumbers j20 (by decide) (by decide) x p good
  have old := actualNumbers20 k8 x p good
  have hist := WideReference.pulled_history j20 rfl domain
  let pre := run (Shadow7.enterP j20) m s
  let tape := m.drop (measurementCount (Shadow7.enterP j20))
  let T := Shadow.reduced (Shadow7.sbP 345) 15 (unsigned 345 x p)
  let Z := encode G S T.u T.v
  have to' : T.v % 2 = 1 := shadow_odd_shadow7 (Shadow7.sbP 345) (unsigned 345 x p) nums.farSmall nums.odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum G S _ _ (by omega)
  have ready := EnterJ7.ready_pending_at j20 raw s (unsigned 345 x p) G S m nums.farSmall cut input hist
  have scr := scratch_raw_clean345 d raw s m x p good domain _ _ _ Z parity ready.2.1 cut
  obtain ⟨_, _, row, limit, frame⟩ := admits345 d s m tape (tape.drop (measurementCount (Shadow7.routed j20 0 1)))
    Z parity ready.2.1 scr (unsigned 325 x p) pg ps cross old.odd old.small.1 prior
  have cframe : Frame (ArchiveJ20.codePorts k8) (code d) row
      (run (withArchive345 d) (tape.drop (measurementCount (Shadow7.routed j20 0 1))) (run (Shadow7.routed j20 0 1) tape pre)) := by
    rw [show withArchive345 d = packProg345 d ++ archiveLoadP20 k8 d by unfold withArchive345; rfl]
    exact from_append (prop := Frame (ArchiveJ20.codePorts k8) (code d) row)
      (ArchiveJ20.load_run k8 d row limit _ _ frame).2.1
  have runEq : run (nextWindow345 d) m s = run (Shadow7.body j20 (withArchive345 d)) tape pre := by
    simp only [nextWindow345, window345, run_append, run_take, pre, tape]
  intro q hq
  have hmem : ∃ i : Fin 4, ArchiveJ20.codePorts k8 ⟨150 + i.val, by omega⟩ = q := by
    rw [fourHoles345_eq, List.mem_map] at hq
    obtain ⟨i, _, eq⟩ := hq; exact ⟨i, eq⟩
  obtain ⟨i, hi⟩ := hmem
  rw [runEq]
  exact Shadow7.after_encoded j20 (withArchive345 d) (ArchiveJ20.codePorts k8) d row pre tape cframe
    ⟨150 + i.val, by omega⟩ (by dsimp; omega) q hi (codesOld345.2.2.1 q hq)

attribute [local irreducible] run SkywalkNat.step Shadow.far nextWindow345 nextUnwind345 window345 withArchive345
  Shadow7.enterP Shadow7.body CRTBarrel.leave CRTBarrel.unleave Shadow7.leaveP in
theorem endpoint345 (d : Bool) (x p : Nat) (good : Bounds x p) (raw s : State) (m n : List Bool)
    (domain : Domain 345 x p raw) (G S : Bool)
    (cut : PackedCut (EnterJ7.lowerPairs j20) (EnterJ7.upperPairs j20) (EnterJ7.gate j20) (EnterJ7.flagN j20)
      (EnterJ7.flagF j20) (EnterJ7.flagU j20) (PortalValues.negative S (unsigned 345 x p).u)
      (decide (Shadow.far (Shadow7.sbP 345) 15 (unsigned 345 x p)))
      (decide (Shadow.far (Shadow7.sbP 345) 15 (unsigned 345 x p) ∧ 2 ^ Shadow7.sbP 345 ≤ (unsigned 345 x p).u))
      (pullState (EnterJ7.pull j20) raw) (eraseSites (EnterJ7.pending j20) s))
    (input : SkywalkIntegerInput (EnterJ7.lay j20)
      (encode G S (unsigned 345 x p).u (unsigned 345 x p).v).a
      (encode G S (unsigned 345 x p).u (unsigned 345 x p).v).b G raw.basis)
    (pg ps cross : Bool)
    (prior : PastFacts20 k8 (ArchiveJ20.rawPorts k8) (unsigned 325 x p) pg ps cross s) :
    let v := run (nextWindow345 d) m s
    let out := run (CRTBarrel.leave j20) n v
    out.phase = s.phase ∧
    PackedCut (EnterJ7.lowerPairs ⟨21, by decide⟩) (EnterJ7.upperPairs ⟨21, by decide⟩)
      (EnterJ7.gate ⟨21, by decide⟩) (EnterJ7.flagN ⟨21, by decide⟩) (EnterJ7.flagF ⟨21, by decide⟩)
      (EnterJ7.flagU ⟨21, by decide⟩)
      (PortalValues.negative (LeaveJ7.Admission.flags (unsigned 345 x p) G S).2 (unsigned 360 x p).u)
      (decide (Shadow.far (Shadow7.sbP 360) 15 (unsigned 360 x p)))
      (decide (Shadow.far (Shadow7.sbP 360) 15 (unsigned 360 x p) ∧ 2 ^ Shadow7.sbP 360 ≤ (unsigned 360 x p).u))
      (pullState (EnterJ7.pull ⟨21, by decide⟩) (WideReference.endRaw 345 (rawPack325 d raw) v))
      (eraseSites (EnterJ7.pending ⟨21, by decide⟩) out) ∧
    PastFacts j20 (ArchiveJ7.rawPorts j20) (Shadow7.sbP 345) (unsigned 345 x p) G S
      (HighBankSum.crossBit (LeaveJ7.TrueMiddle.d j20 (unsigned 345 x p))) out ∧
    (∀ r, run (CRTBarrel.unleave j20) r out = v) ∧
    (∀ r, run (TickCut.Reentry20.nextUnwind345 d) r v = s) := by
  have nums := LeaveJ7.Admission.actualNumbers j20 (by decide) (by decide) x p good
  have old := actualNumbers20 k8 x p good
  have hist := WideReference.pulled_history j20 rfl domain
  let pre := run (Shadow7.enterP j20) m s
  let tape := m.drop (measurementCount (Shadow7.enterP j20))
  let T := Shadow.reduced (Shadow7.sbP 345) 15 (unsigned 345 x p)
  let Z := encode G S T.u T.v
  have to' : T.v % 2 = 1 := shadow_odd_shadow7 (Shadow7.sbP 345) (unsigned 345 x p) nums.farSmall nums.odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum G S _ _ (by omega)
  have ready := EnterJ7.ready_pending_at j20 raw s (unsigned 345 x p) G S m nums.farSmall cut input hist
  have scr := scratch_raw_clean345 d raw s m x p good domain _ _ _ Z parity ready.2.1 cut
  have adm := admitted345 d x p good raw s m domain G S cut input pg ps cross prior
  obtain ⟨_, _, _, _, tags⟩ := real_receipt345 d raw s m (unsigned 345 x p) G S nums.odd nums.farSmall
    cut input hist scr (unsigned 325 x p) pg ps cross old.odd old.small.1 prior
  obtain ⟨_, _, row, limit, frame⟩ := admits345 d s m tape (tape.drop (measurementCount (Shadow7.routed j20 0 1)))
    Z parity ready.2.1 scr (unsigned 325 x p) pg ps cross old.odd old.small.1 prior
  have cframe : Frame (ArchiveJ20.codePorts k8) (code d) row
      (run (withArchive345 d) (tape.drop (measurementCount (Shadow7.routed j20 0 1))) (run (Shadow7.routed j20 0 1) tape pre)) := by
    rw [show withArchive345 d = packProg345 d ++ archiveLoadP20 k8 d by unfold withArchive345; rfl]
    exact from_append (prop := Frame (ArchiveJ20.codePorts k8) (code d) row)
      (ArchiveJ20.load_run k8 d row limit _ _ frame).2.1
  have tail := tail_clean345 d x p raw s domain m tape _ _ _ cut row cframe
  have hpack := pack345_hist_vals d x p good raw s m domain _ _ _ cut Z parity ready.2.1
  let v := run (nextWindow345 d) m s
  have runEq : v = run (window345 d) tape pre := by
    simp only [v, nextWindow345, run_append, run_take, pre, tape]
  have origEq := origin345_eq d raw v hpack.1
  have crt := LeaveJ7.Admission.Inputs.crt_pair (j := j20) (by decide) (by decide) adm.1
  have hsame : run (CRTBarrel.leave j20) n v = run (Shadow7.leaveP j20) n v := crt.1 n
  have domP := rawPack325_domain d x p raw domain
  have gg : ∀ (g sg : Bool) (u v : Int), (encode g sg u v).g = g := fun g _ _ _ => by cases g <;> rfl
  have origIn : InputAt 345 (encode G S (unsigned 345 x p).u (unsigned 345 x p).v) raw := by
    unfold InputAt; rw [gg]; exact input
  have inpP := rawPack325_input d raw _ origIn
  have ph : v.phase = (WideReference.origin 345 (rawPack325 d raw) v).phase := by
    have h1 : v.phase = s.phase := adm.2.1
    have h2 : s.phase = raw.phase := cut.phase
    have h3 : (WideReference.origin 345 (rawPack325 d raw) v).phase = (rawPack325 d raw).phase :=
      WideReference.origin_phase 345 x p (by decide) good (rawPack325 d raw) v domP
    rw [h1, h2, h3, rawPack325_phase]
  have ag : ∀ q : Wire, ¬ WideReference.Box 345 q → ¬ LeaveJ7.AssembleCut.leftovers j20 q →
      ¬ (2070 ≤ (q : Nat) + 345 ∧ (q : Nat) ≤ 1812) →
      v.basis q = (WideReference.origin 345 (rawPack325 d raw) v).basis q := by
    intro q nb nl nm
    rw [origEq q, runEq]
    unfold LeaveJ7.AssembleCut.leftovers LeaveJ7.ReleasedOrigin.releasedSite at nl
    rw [show start j20 = 345 from rfl] at nl; simp only [not_or, not_and] at nl
    have nb20 : ¬ WideReference20.Box20 345 15 q := by
      intro h; apply nb; unfold WideReference20.Box20 at h; unfold WideReference.Box
      simpa only [show 345 + 15 - 1 = 345 + 14 from rfl] using h
    exact agree_origin345 d raw s m tape _ _ _ cut q nb20
      (by simp only [Wire] at *; omega) (by simp only [Wire] at *; omega)
  have mir : ∀ q : Nat, 2070 ≤ q + 345 → q ≤ 1812 →
      v.basis q = (WideReference.origin 345 (rawPack325 d raw) v).basis q := fun q lo hi => by
    rw [origEq q, runEq]
    exact mirror_origin345 d raw s m tape _ _ _ cut q lo hi
  have up : ∀ q : Nat, Shadow7.a0P 345 + 16 ≤ q → q ≤ min (345 + 30 + railP 359) 529 → v.basis q = false :=
    fun q lo hi => by rw [runEq]; exact upper_clear345 d raw s x p domain m tape _ _ _ cut q (by unfold Shadow7.a0P at lo; omega) hi
  have band := band_clean345 d x p good raw s m domain _ _ _ cut
  have hj20 : start j20 = 345 := rfl
  have quiet : ∀ q ∈ LeaveJ7.CoreCheckpoint.rawSites j20, v.basis q = false := by
    intro q hq
    simp only [LeaveJ7.CoreCheckpoint.rawSites, List.mem_append, List.mem_range'_1, List.mem_singleton] at hq
    rcases hq with (⟨lo, hi⟩ | ⟨lo, hi⟩) | p17
    rotate_right
    · rw [p17]; exact adm.1.parked
    · exact LeaveJ7.native_carryJ j20 (by decide) (by decide) _ v adm.1.ready adm.1.top adm.1.top2 q
        (by unfold Wire at *; omega) (by unfold Wire at *; omega)
    · by_cases e8 : (q : Nat) = Shadow7.e0P 345 + 8
      · have t2 := tags ⟨2, by decide⟩
        rw [show q = 1656 + 2 by unfold Wire at e8 ⊢; have := j20_vals; omega]; exact t2
      · rw [runEq]; exact tail q (by
          simp only [tailTemps345, List.mem_range'_1, hj20, show Shadow7.e0P 345 = 1650 by decide] at lo hi e8 ⊢
          unfold Wire at *; omega)
  have hcut := LeaveJ7.CertifiedCut.result j20 ⟨21, by decide⟩ (by decide) (by decide) (by decide) (by decide)
    rfl x p good (rawPack325 d raw) v n G S adm.1 domP inpP ph ag mir up band (fun _ h _ _ => by rw [hj20] at h; omega) quiet
  have harch := LeaveJ7.ArchiveCut.result j20 (by decide) (by decide) v n (unsigned 345 x p) G S adm.1
  have hph : (run (Shadow7.leaveP j20) n v).phase = s.phase := by
    have h1 := StockWindowTicket.cutPhase hcut
    have h2 := WideReference.endRaw_phase 345 x p (by decide) good (rawPack325 d raw) v domP
    rw [hj20] at h1
    rw [h1, h2, rawPack325_phase]
    exact cut.phase.symm
  dsimp only
  refine ⟨by rw [hsame]; exact hph, by rw [hsame]; exact hcut, by rw [hsame]; exact harch,
    fun r => crt.2 n r, adm.2.2⟩

end ECDSAAdd.Entrant.StairPacket.Shadow20.Reentry345
end
-- ==== end Shadow7Wide20ReentryEnd ====


-- ==== begin Shadow7Wide20Chain ====
section

/-!
# End-to-End Mixed 15/20-Tick Strong Chain (`Shadow7Wide20Chain`)

Proves `MixedChain.strong`: running `MixedWindow.forwardMixed d` from
`pullState (OB5.sig 44) raw` (at a valid `Rolling1588.Integer.Stage ... 45`) preserves phase,
stores all 22 key-selected archive banks (`MixedGeo.Bank = Fin 22`), and roundtrips exactly
under `MixedWindow.reverseMixed d` for arbitrary measurement tapes.
-/

end

end

end

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowParityCaller
open Arithmetic MappedCompressed Secp256k1 Baselines Challenge Stair44Resources Stair44Outer
open StairConcreteAssembly WindowFieldParity
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

/-! ### NC caller (converters deleted, square reads the odd word): counts -/

theorem squareNC_counts (k : Fp) :
    toffoliCount (squareNC k) = toffoliCount (Stair44Square.program k) ∧
    measurementCount (squareNC k) = measurementCount (Stair44Square.program k) ∧
    Challenge.gateSlots (squareNC k) = Challenge.gateSlots (Stair44Square.program k) + 510 :=
  SquareOdd.program_counts k

theorem squareNC_physical (k : Fp) : GatePhysical (squareNC k) := SquareOdd.program_physical k

theorem squareNC_sites (k : Fp) :
    StairSiteAvoidance.PieceOK Stair44Release.holes StairSiteAvoidance.UG (squareNC k) :=
  SquareOdd.program_sites k

theorem squareNC_rc (k : Fp) : 1 ≤ Baselines.repeatedControls (squareNC k) := SquareOdd.program_rc k

theorem tc_measure : tc.measure = toffoliCount := rfl
theorem mc_measure : mc.measure = measurementCount := rfl
theorem slots_measure : slots.measure = gateSlots := rfl

theorem slots_ge (P : Program) : toffoliCount P + measurementCount P ≤ gateSlots P := by
  induction P with
  | nil => simp [toffoliCount, measurementCount, gateSlots_nil]
  | cons i P ih =>
    cases i <;> simp only [toffoliCount, measurementCount, gateSlots_cons, instructionSlots] <;> omega

theorem fieldNC_cost (c : Cost) :
    c.measure entryFieldHostedCut =
      c.measure entryFieldHostedCutNC + c.measure OddFullPass.HalfConvertOdd.canon760OddLoan := by
  simp only [entryFieldHostedCut, entryFieldHostedCutNC, OddFullPass.P1LifeLoan.entryLowSuffixOdd, entryLowSuffixOddNC,
    entryTailSuffixOdd_eqNC, StairSchedule.fieldRename, StairSchedule.parityRename, c.append, c.rename]
  omega

theorem exitNC_cost (c : Cost) (p : StairSchedule.StairPrimitives) :
    c.measure (exitFieldHosted p) =
      c.measure (exitFieldHostedNC p) + c.measure OddFullPass.HalfConvertOdd.center760OddLoan := by
  simp only [exitFieldHosted, exitFieldHostedNC, OddFullPass.P1LifeLoan.exitLowPrefixOdd, exitLowPrefixOddNC,
    OddFullPass.P1LifeLoan.exitHeadPrefixOdd, exitHeadPrefixOddNC, StairSchedule.fieldRename,
    StairSchedule.parityRename, c.append, c.rename]
  omega

theorem divideNC_cost (c : Cost) :
    c.measure divide = c.measure divideNC + c.measure OddFullPass.HalfConvertOdd.canon760OddLoan := by
  simp only [divide, divideNC, kernelPlace, c.append, c.rename, fieldNC_cost c]
  omega

theorem multiplyNC_cost (c : Cost) (k : Nat) :
    c.measure (multiply k) = c.measure (multiplyNC k) + c.measure OddFullPass.HalfConvertOdd.center760OddLoan := by
  simp only [multiply, multiplyNC, kernelPlace, c.append, c.rename, exitNC_cost c]
  omega

theorem genericNC_cost (c : Cost) (cx cy : Fp) :
    c.measure (genericNC cx cy) + c.measure OddFullPass.HalfConvertOdd.canon760OddLoan +
        c.measure OddFullPass.HalfConvertOdd.center760OddLoan + c.measure (Stair44Square.program (ReflectionE1.correction cx)) =
      c.measure (genericOld cx cy) + c.measure (squareNC (ReflectionE1.correction cx)) := by
  simp only [genericNC, genericOld, Stair44PointMap.encodeY, Stair44PointMap.switchX, c.append, c.rename,
    divideNC_cost c, multiplyNC_cost c]
  omega

theorem programNC_cost (c : Cost) {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    c.measure (programNC (.some hc)) + c.measure OddFullPass.HalfConvertOdd.canon760OddLoan +
        c.measure OddFullPass.HalfConvertOdd.center760OddLoan + c.measure (Stair44Square.program (ReflectionE1.correction cx)) =
      c.measure (programOld (.some hc)) + c.measure (squareNC (ReflectionE1.correction cx)) := by
  have g := genericNC_cost c cx cy
  simp only [programNC, programOld, finiteNC, finiteOld, borrowGenericNC, borrowGenericOld, Stair44PointMap.encode,
    c.append, c.rename]
  omega

/-- Toffoli, measurement and slot bounds of the NC caller: 502 Toffolis and 502 measurements fewer. -/
theorem metricsNC (C : Point) : toffoliCount (programNC C) ≤ 2008138 ∧
    measurementCount (programNC C) ≤ 1445899 ∧ gateSlots (programNC C) ≤ 67209064 := by
  have m := metricsOld C
  cases C with
  | zero =>
    show toffoliCount [] ≤ _ ∧ measurementCount [] ≤ _ ∧ gateSlots [] ≤ _
    simp [toffoliCount, measurementCount, gateSlots_nil]
  | @some cx cy hc =>
    have hct := OddFullPass.HalfConvertOdd.canon760OddLoan_counts
    have hce := OddFullPass.HalfConvertOdd.center760OddLoan_counts
    have st := slots_ge OddFullPass.HalfConvertOdd.canon760OddLoan
    have se := slots_ge OddFullPass.HalfConvertOdd.center760OddLoan
    have sq := squareNC_counts (ReflectionE1.correction cx)
    have t := programNC_cost tc hc
    have u := programNC_cost mc hc
    have v := programNC_cost slots hc
    rw [tc_measure] at t
    rw [mc_measure] at u
    rw [slots_measure] at v
    exact ⟨by omega, by omega, by omega⟩

end ECDSAAdd.Entrant.StairPacket.WindowParityCaller

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowPhysical
open Arithmetic MappedCompressed Secp256k1 Baselines StairPhysicalV3 StairRestSupport
open Stair44Outer StairConcreteAssembly Stair44WalkMap
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000
attribute [local irreducible] wires GatePhysical

/-! ### NC caller: physical validity -/

theorem setup_eqNC : WindowFieldParity.setup = StairSchedule.paritySetup := by
  rw [WindowFieldParity.setup, show WindowFieldParity.correction = [] from rfl, List.append_nil]

theorem lowSuffixNC_sub (h : StairHostsSchedule.HostPlan) :
    (WindowParityCaller.entryLowSuffixOddNC h).Sublist (OddFullPass.P1LifeLoan.entryLowSuffixOdd h) := by
  unfold WindowParityCaller.entryLowSuffixOddNC OddFullPass.P1LifeLoan.entryLowSuffixOdd
  rw [WindowParityCaller.entryTailSuffixOdd_eqNC]
  exact ((List.Sublist.refl _).append (PackCutSub.rename_sub _ (List.sublist_append_left _ _))).append
    (List.Sublist.refl _)

theorem fieldNC_sub :
    WindowParityCaller.entryFieldHostedCutNC.Sublist (WindowCallerCosts.entryFieldHosted checkpointPrimitives) := by
  have f : (StairSchedule.fieldRename WindowCallerCosts.entryLowPrefixCut).Sublist
      (StairSchedule.fieldRename (WindowCallerCosts.entryLowPrefix checkpointPrimitives)) :=
    PackCutSub.rename_sub _ (PackCutSub.rename_sub _ WindowCallerCosts.low_sublist)
  have g : (StairSchedule.fieldRename (WindowParityCaller.entryLowSuffixOddNC OddFullPass.P1LifeLoan.hostPlan1542)).Sublist
      (StairSchedule.fieldRename (OddFullPass.P1LifeLoan.entryLowSuffixOdd OddFullPass.P1LifeLoan.hostPlan1542)) :=
    PackCutSub.rename_sub _ (PackCutSub.rename_sub _ (lowSuffixNC_sub _))
  unfold WindowParityCaller.entryFieldHostedCutNC WindowCallerCosts.entryFieldHosted
  rw [setup_eqNC]
  exact ((((f.append (List.Sublist.refl _)).append (List.Sublist.refl _)).append g).append
    (List.Sublist.refl _)).append (List.Sublist.refl _)

theorem headPrefixNC_sub (h : StairHostsSchedule.HostPlan) :
    (WindowParityCaller.exitHeadPrefixOddNC h).Sublist (OddFullPass.P1LifeLoan.exitHeadPrefixOdd h) := by
  have e : OddFullPass.P1LifeLoan.exitHeadPrefixOdd h =
      OddFullPass.HalfConvertOdd.center760OddLoan ++ WindowParityCaller.exitHeadPrefixOddNC h := by
    simp only [OddFullPass.P1LifeLoan.exitHeadPrefixOdd, WindowParityCaller.exitHeadPrefixOddNC, List.append_assoc]
  rw [e]; exact List.sublist_append_right _ _

theorem exitNC_sub (p : StairSchedule.StairPrimitives) :
    (WindowParityCaller.exitFieldHostedNC p).Sublist (WindowCallerCosts.exitFieldHosted p) := by
  have g : (StairSchedule.fieldRename (WindowParityCaller.exitLowPrefixOddNC OddFullPass.P1LifeLoan.hostPlan1542)).Sublist
      (StairSchedule.fieldRename (OddFullPass.P1LifeLoan.exitLowPrefixOdd OddFullPass.P1LifeLoan.hostPlan1542)) := by
    apply PackCutSub.rename_sub _ (PackCutSub.rename_sub _ _)
    unfold WindowParityCaller.exitLowPrefixOddNC OddFullPass.P1LifeLoan.exitLowPrefixOdd
    exact ((List.Sublist.refl _).append (PackCutSub.rename_sub _ (headPrefixNC_sub _))).append (List.Sublist.refl _)
  unfold WindowParityCaller.exitFieldHostedNC WindowCallerCosts.exitFieldHosted
  rw [setup_eqNC]
  exact ((((((List.Sublist.refl _).append (List.Sublist.refl _)).append g).append (List.Sublist.refl _)).append
    (List.Sublist.refl _)).append (List.Sublist.refl _))

variable (ff : ∀d,GatePhysical (Shadow20.MergeCut.forward d)) (rr : ∀d,GatePhysical (Shadow20.MergeCut.reverse d))

include ff rr in
theorem dividePhysicalNC : GatePhysical WindowParityCaller.divideNC := by
  have eq : InverseFive23.lastPhase15 false = reverseEnd ++
      Rolling1588.reverse false 1 505 ++ FrontierEntry1591NativeH.inverse base := by
    simp only [InverseFive23.lastPhase15,InverseFive23.stackReverse15,InverseFive23.reverseTail15,
      reverseEnd,List.append_assoc]
  have h := sound_lastPhase15
  rw [eq] at h
  have ⟨a,native⟩ := parts h
  have ⟨tail,walk⟩ := parts a
  let P := primitiveSlots_v3 primitiveChecks
  have field := PackCutSub.sound_sub fieldNC_sub
    (sound_entryFieldHosted StairOpenWiring.half760 P boundarySlots_current hostSlots_v3)
  simp only [WindowParityCaller.divideNC,gatePhysical_append]
  exact ⟨⟨⟨⟨⟨phase (fw true 4 424 rfl sound_forward424 (ff _)),phase P.firstPack⟩,rest_physical _ field⟩,
    phase tail⟩,phase (bw false 85 505 rfl walk (rr _))⟩,phase (sound_rename _ first.injective firstDom native)⟩

include ff rr in
theorem multiplyPhysicalNC (k : Nat) : GatePhysical (WindowParityCaller.multiplyNC k) := by
  have eq : Rolling1588TickGap.tailPhase false = Rolling1588TickGap.forward false 1 504 ++ forwardEnd := by
    simp only [Rolling1588TickGap.tailPhase,Rolling1588TickGap.stackForward,Six505.stackForward6,
      forwardEnd,List.append_assoc]
  have h := sound_tailPhase
  rw [eq] at h
  have ⟨walk,tail⟩ := parts h
  let P := primitiveSlots_v3 primitiveChecks
  have field := PackCutSub.sound_sub (exitNC_sub _)
    (sound_exitFieldHosted StairOpenWiring.half760 P boundarySlots_current hostSlots_v3)
  simp only [WindowParityCaller.multiplyNC,gatePhysical_append]
  exact ⟨⟨⟨⟨⟨phase (fw false 84 504 rfl walk (ff _)),phase tail⟩,rest_physical _ field⟩,phase P.firstUnpack⟩,
    phase (bw true 4 424 rfl sound_reverse424 (rr _))⟩,
    gatePhysical_rename _ Stair44PointMap.duringX.injective _ (phase (sound_x1N k))⟩

include ff rr in
theorem genericPhysicalNC (cx cy : Fp) : GatePhysical (WindowParityCaller.genericNC cx cy) := by
  have g := FlagTop2.genericN_physical cx cy
  simp only [FlagExit.genericN,FlagExit.secondStageN,gatePhysical_append] at g
  simp only [WindowParityCaller.genericNC,gatePhysical_append]
  exact ⟨⟨⟨⟨⟨gatePhysical_rename _ Stair44PointMap.duringY.injective _
      (EntryFuseOdd.entryYAllOdd_physical layout layout_widths layout_nodup (-cy)),
    gatePhysical_rename _ Stair44PointMap.duringX.injective _ g.1.1.2⟩,dividePhysicalNC ff rr⟩,
    WindowParityCaller.squareNC_physical _⟩,multiplyPhysicalNC ff rr _⟩,
    gatePhysical_rename _ Stair44PointMap.duringY.injective _
      (EntryFuseOdd.exitYAllOdd_physical layout layout_widths layout_nodup cy)⟩

include ff rr in
theorem physicalNC_of (C : Point) : GatePhysical (WindowParityCaller.programNC C) := by
  cases C with
  | zero => simp [WindowParityCaller.programNC,GatePhysical]
  | @some cx cy hc =>
    let C : Point := .some hc
    have m := AboveFieldPointDevelop.middle_physical C cx cy
    simp only [AboveFieldPointDevelop.middle,gatePhysical_append] at m
    apply gatePhysical_rename _ (Wrapper5.U layout).injective
    simp only [WindowParityCaller.finiteNC,gatePhysical_append]
    refine ⟨⟨gatePhysical_rename _ Stair44PointMap.outer.injective _ ?_,?_⟩,
      gatePhysical_rename _ Stair44PointMap.outer.injective _ ?_⟩
    · simp only [gatePhysical_append]
      exact ⟨⟨FlagTop.stageNew_physical hc,m.1.1.1.1⟩,m.1.1.1.2⟩
    · exact gatePhysical_rename _ (Equiv.swap _ _).injective _
        (gatePhysical_rename _ FlagTop.rho_injective _ (genericPhysicalNC ff rr cx cy))
    · simp only [gatePhysical_append]
      exact ⟨⟨m.1.2,m.2⟩,ControlPointEncodingDevelop.borrowOut_physical hc⟩

theorem physicalNC (C : Point) : GatePhysical (WindowParityCaller.programNC C) :=
  physicalNC_of (fun d => (Shadow20.MergeCut.physical d).1) (fun d => Shadow20.MergeCut.rphysical d) C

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

/-! ### NC caller: sites and width -/

theorem entryFieldCutNC : PieceOK reserved KP WindowParityCaller.entryFieldHostedCutNC :=
  pieceOK_sub (PackCutSub.wires_sub WindowPhysical.fieldNC_sub) entryField

theorem exitFieldNC : PieceOK reserved KP (WindowParityCaller.exitFieldHostedNC checkpointPrimitives) :=
  pieceOK_sub (PackCutSub.wires_sub (WindowPhysical.exitNC_sub _)) exitField

theorem divisionSitesNC (f : GoodWindow (Shadow20.MergeCut.forward true))
    (r : GoodWindow (Shadow20.MergeCut.reverse false)) :
    PieceOK reserved UG WindowParityCaller.divideNC :=
  (((((phase (walkF true 4 (by decide) f)).append (weaken (ok_kernel (ok_phase Stair44FirstRow.pack)))).append
    (ok_kernel entryFieldCutNC)).append (weaken (ok_kernel (ok_phase Stair44PhaseSites.reverseTail)))).append
    (phase (walkR false 85 (by decide) r))).append (weaken (ok_kernel (ok_phase Stair44PhaseSites.native)))

theorem multiplicationSitesNC (k : Nat) (f : GoodWindow (Shadow20.MergeCut.forward false))
    (r : GoodWindow (Shadow20.MergeCut.reverse true)) :
    PieceOK reserved UG (WindowParityCaller.multiplyNC k) :=
  (((((phase (walkF false 84 (by decide) f)).append (weaken (ok_kernel (ok_phase Stair44PhaseSites.forwardTail)))).append
    (ok_kernel exitFieldNC)).append (weaken (ok_kernel (ok_phase Stair44FirstRow.unpack)))).append
    (phase (walkR true 4 (by decide) r))).append (weaken (Stair44PhaseSites.exitX k))

theorem program_widthNC (C : Point) (f : ∀d, GoodWindow (Shadow20.MergeCut.forward d))
    (r : ∀d,GoodWindow (Shadow20.MergeCut.reverse d)) :
    Challenge.qubits (WindowParityCaller.programNC C) ≤ 1542 := by
  apply width
  cases C with
  | zero => exact pieceOK_nil _ _
  | @some cx cy hc =>
    apply ok_wrapper
    exact ((weaken (Stair44OuterSites.initial hc)).append (ok_generic
      ((((((weaken (Stair44OuterSites.entryY (-cy))).append (weaken (Stair44OuterSites.entryX (-cx)))).append
        (divisionSitesNC (f _) (r _))).append (weaken (WindowParityCaller.squareNC_sites (ReflectionE1.correction cx)))).append
          (multiplicationSitesNC cx.val (f _) (r _))).append (weaken (Stair44OuterSites.exitY cy))))).append
      (weaken (Stair44OuterSites.finalPart hc))

theorem widthNC (C : Point) : Challenge.qubits (WindowParityCaller.programNC C) ≤ 1542 :=
  program_widthNC C PartialSites.forwardMixed_fits PartialSites.reverseMixed_fits

end ECDSAAdd.Entrant.StairPacket.WindowSites
