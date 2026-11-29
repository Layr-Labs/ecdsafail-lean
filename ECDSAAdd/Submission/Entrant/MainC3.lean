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
import ECDSAAdd.Submission.Entrant.MainC2
-- (split from 6c298856 Main.lean lines 18838-25850; scoped state replayed)
section
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant ECDSAAdd.Arithmetic.MappedCompressed
section

end


section

namespace ECDSAAdd.Entrant.StairPacket.WindowParityCaller
open Arithmetic MappedCompressed Secp256k1 Baselines Challenge Stair44Resources Stair44Outer
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

/-- The square's `CCX G0 G0 _` is the one repeated control of the NC caller: normalization
turns it into a `CX`, so the entry has one Toffoli fewer than `programNC`. -/
theorem toffoliNC_normalized (C : Point) : toffoliCount (normalizeProgram (programNC C)) ≤ 2008137 := by
  have m := (metricsNC C).1
  cases C with
  | zero => exact Nat.zero_le _ |>.trans' (by simp [programNC, normalizeProgram, toffoliCount])
  | @some cx cy hc =>
    have e := normalize_toffoli_exact (programNC (.some hc))
    have hg : 1 ≤ repeatedControls (genericNC cx cy) := by
      have s := squareNC_rc (ReflectionE1.correction cx)
      rw [genericNC, SquareOdd.rc_append, SquareOdd.rc_append, SquareOdd.rc_append, SquareOdd.rc_append, SquareOdd.rc_append]
      omega
    have hb : 1 ≤ repeatedControls (borrowGenericNC cx cy) :=
      hg.trans ((SquareOdd.rc_rename _ _).trans (SquareOdd.rc_rename _ _))
    have hf : 1 ≤ repeatedControls (finiteNC (.some hc) cx cy) := by
      rw [finiteNC, SquareOdd.rc_append, SquareOdd.rc_append]; omega
    have hp : 1 ≤ repeatedControls (programNC (.some hc)) := hf.trans (SquareOdd.rc_rename _ _)
    omega

end ECDSAAdd.Entrant.StairPacket.WindowParityCaller

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowParityRelease
open Arithmetic Secp256k1 Challenge Baselines

/-- The NC entry: both field converters deleted, square reading the odd word. -/
def entryNC : Challenge.Entry := fun C => normalizeProgram (WindowParityCaller.programNC C)
def boundsNC : Challenge.Bounds := ⟨2008137,1445899,1542,67209064⟩

theorem certificateOfSemanticsNC
    (sem : ∀ C b R, Triple (encodes b R) (WindowParityCaller.programNC C)
      (encodes b (if b then R+C else R))) : Certificate entryNC boundsNC where
  correct C b R := (normalize_triple _ _ _).mpr (sem C b R)
  physical C := Baselines.normalize_physical _ (WindowPhysical.physicalNC C)
  toffoli_le C := WindowParityCaller.toffoliNC_normalized C
  measurements_le C := by
    change measurementCount (normalizeProgram _) ≤ 1445899
    rw [normalize_measurements]
    exact (WindowParityCaller.metricsNC C).2.1
  qubits_le C := by
    change qubits (normalizeProgram _) ≤ 1542
    rw [normalize_qubits]
    exact WindowSites.widthNC C
  gateSlots_le C := by
    change gateSlots (normalizeProgram _) ≤ 67209064
    rw [normalize_slots]
    exact (WindowParityCaller.metricsNC C).2.2

end ECDSAAdd.Entrant.StairPacket.WindowParityRelease

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowParityCaller
open Secp256k1

theorem squareNC_eq (k : Fp) : squareNC k = SquareOdd.program k := rfl

/-- The square reading `λ` in odd-word form satisfies the square contract `SqOddContract.SquareOddNC`. -/
theorem squareNC_correct (k : Fp) : SqOddContract.SquareOddNC (squareNC k) k := by
  rw [squareNC_eq]
  exact fun X Y G origin s t m v hph hag hy =>
    SquareOdd.program_run k SqOddContract.oddWord_square (SqOddContract.routed_avoids_y _)
      SquareOdd.placedO_counts.2.1 X Y G origin s t m v hph hag hy

end ECDSAAdd.Entrant.StairPacket.WindowParityCaller

end

end

section


section


section


section

namespace ECDSAAdd.Entrant.StairPacket.Shadow20.MixedChain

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
open ECDSAAdd.Entrant.StairPacket.StockCanonicalRow
open ECDSAAdd.Entrant.StairPacket.StockWindowW7
open ECDSAAdd.Entrant.StairPacket.StockStrongChain
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.NativeJ20
open ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
open ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
open ECDSAAdd.Entrant.StairPacket.Shadow20.Reentry345
open SkywalkRails

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

attribute [local irreducible] run Shadow7.portalP Shadow7.portalInvP Shadow7.parkP Shadow7.parkInvP
  Shadow7.enterP Shadow7.enterInvP Shadow7.routed Shadow7.unrouted
  Shadow7.archiveLoadP Shadow7.archiveRestoreP Shadow7.exitLoadP Shadow7.exitRestoreP
  CRTBarrel.leave CRTBarrel.unleave leave150To20 leaveInv150To20 leave150To20Red leaveInv150To20Red
  enterP20 enterInvP20 routed20 unrouted20 leaveP20 leaveInvP20 leaveP20Red leaveInvP20Red
  archiveLoadP20 archiveRestoreP20 archiveLoad150To20 archiveRestore150To20
  Rolling1588.packAtTick Rolling1588.unpackAtTick

/-! ### Section 1: Canonical 22-Bank Keys & Bank Cell Ranges -/

/-- Canonical archive key for each of the 22 mixed-window banks. -/
noncomputable def mixedKey (x p : Nat) (b : MixedGeo.Bank) : Nat → Bool :=
  if h1 : b.val < 7 then
    value x p (start ⟨b.val, by omega⟩) (Shadow7.sbP (start ⟨b.val, by omega⟩))
      (StockRowVectorW.crossW ⟨b.val, by omega⟩)
  else if h2 : b.val = 7 then
    value x p 150 (Shadow7.sbP 150) (StockRowVectorW.crossW MixedWindow.j7)
  else if h3 : b.val < 17 then
    Reentry345.value20 x p ⟨b.val - 8, by omega⟩
  else
    value x p (start ⟨b.val + 3, by have := b.isLt; omega⟩)
      (Shadow7.sbP (start ⟨b.val + 3, by have := b.isLt; omega⟩))
      (StockRowVectorW.crossW ⟨b.val + 3, by have := b.isLt; omega⟩)

noncomputable def mixedRow (x p : Nat) (b : MixedGeo.Bank) : Nat :=
  select (mixedKey x p b)

/-- Every bank `b : Fin 22` holds its key-selected row at `MixedGeo.bankPorts exitPorts b`. -/
def mixedFinal (exitPorts : Ports) (d : Bool) (x p : Nat) (s : State) : Prop :=
  ∀ b : MixedGeo.Bank, SavedKey (mixedKey x p b) (MixedGeo.bankPorts exitPorts b) d s

def BankKey (d : Bool) (x p : Nat) (b : MixedGeo.Bank) (s : State) : Prop :=
  SavedKey (mixedKey x p b) (MixedGeo.bankPorts StockWindowChainP.ExitPorts420 b) d s

def SavedBefore (d : Bool) (x p n : Nat) (s : State) : Prop :=
  ∀ b : MixedGeo.Bank, b.val < n → BankKey d x p b s

theorem bank_tick_match : ∀ b : MixedGeo.Bank,
    (∀ h : b.val < 7, MixedGeo.bankTick b = start ⟨b.val, by omega⟩) ∧
    (b.val = 7 → MixedGeo.bankTick b = 150) ∧
    (∀ h1 : 8 ≤ b.val, ∀ h2 : b.val < 17, MixedGeo.bankTick b = start20 ⟨b.val - 8, by omega⟩ + 5) ∧
    (∀ h1 : 17 ≤ b.val, MixedGeo.bankTick b = start ⟨b.val + 3, by have := b.isLt; omega⟩) ∧
    60 ≤ MixedGeo.endTick b ∧ MixedGeo.endTick b ≤ 420 := by
  decide +kernel

theorem mixedKey_chronology (x p : Nat) (b : MixedGeo.Bank) (r : Nat)
    (h : Encodes (mixedKey x p b) r) :
    ArchiveStockRows.Chronology (MixedGeo.bankTick b) x p r := by
  have tm := bank_tick_match b
  unfold mixedKey at h
  split_ifs at h with h1 h2 h3
  · rw [tm.1 h1]; exact StockRowVector.historical _ _ x p _ _ h
  · rw [tm.2.1 h2]; exact StockRowVector.historical _ _ x p _ _ h
  · rw [tm.2.2.1 (by omega) h3]; exact value20_chronology x p ⟨b.val - 8, by omega⟩ r h
  · rw [tm.2.2.2.1 (by omega)]; exact StockRowVector.historical _ _ x p _ _ h

theorem mixedFinal_trace {exitPorts d x p s} (h : mixedFinal exitPorts d x p s) (b : MixedGeo.Bank) :
    ArchiveStockRows.Chronology (MixedGeo.bankTick b) x p (mixedRow x p b) :=
  mixedKey_chronology x p b _ (h b).2.1

theorem bank_cells_mem (b : MixedGeo.Bank) (q : Wire)
    (hq : q ∈ ArchiveWindowPreserve.bank (MixedGeo.bankPorts StockWindowChainP.ExitPorts420 b)) :
    q ∈ cellsRestoreP (MixedGeo.endTick b) := by
  simp only [ArchiveWindowPreserve.bank, List.mem_map, List.mem_finRange, true_and] at hq
  obtain ⟨i, rfl⟩ := hq
  have eq := MixedGeo.site_eq StockWindowChainP.ExitPorts420 StockArchiveBanks.exitCells b i
  change MixedGeo.siteAt StockWindowChainP.ExitPorts420 b i ∈ cellsRestoreP (MixedGeo.endTick b)
  rw [eq, MixedGeo.bankSite, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by simp [cellsRestoreP]), Option.getD_some]
  exact List.getElem_mem _

theorem bank_range (b : MixedGeo.Bank) (q : Wire)
    (hq : q ∈ ArchiveWindowPreserve.bank (MixedGeo.bankPorts StockWindowChainP.ExitPorts420 b)) :
    let t := MixedGeo.endTick b
    (t + 6 ≤ (q : Nat) ∧ (q : Nat) ≤ t + 15) ∨
    (t + 1034 ≤ (q : Nat) ∧ (q : Nat) ≤ t + 1042 ∧ (q : Nat) ≤ 1300) ∨
    (2071 ≤ (q : Nat) + t ∧ (q : Nat) + t ≤ 2079 ∧ (q : Nat) ≤ 1812) :=
  StockWindowW7.cells_rangeG (MixedGeo.endTick b) (bank_tick_match b).2.2.2.2.2 q (bank_cells_mem b q hq)

theorem keep_savedKey {k : Nat → Bool} {ps : Ports} {d : Bool} {s t : State}
    (h : SavedKey k ps d s) (eq : ∀ q ∈ ArchiveWindowPreserve.bank ps, t.basis q = s.basis q) :
    SavedKey k ps d t :=
  ⟨h.1, h.2.1, ArchiveWindowPreserve.keep h.2.2 eq⟩

/-! ### Section 2: Hand-Off Predicates `At20`, `Ready20`, `At345`, `Ready345` -/

def prevTick20 (j : Fin 9) : Nat := if j.val = 0 then 150 else start20 (prev20 j)

def prevCross20 (j : Fin 9) (x p : Nat) : Bool :=
  if j.val = 0 then
    HighBankSum.crossBit (LeaveJ7.TrueMiddle.d MixedWindow.j7 (unsigned 150 x p))
  else
    HighBankSum.crossBit (TrueMiddle20.d (prev20 j) (unsigned (start20 (prev20 j)) x p))

structure At20 (j : Fin 9) (d : Bool) (x p : Nat) (raw s : State) (g sg pg ps : Bool) : Prop where
  domain : Domain (start20 j) x p raw
  input : InputAt (start20 j) (signedAt (start20 j) x p g sg) raw
  cut : PackedCut (EnterJ20.lowerPairs j) (EnterJ20.upperPairs j) (EnterJ20.gate j) (EnterJ20.flagN j)
    (EnterJ20.flagF j) (EnterJ20.flagU j) (PortalValues.negative sg (unsigned (start20 j) x p).u)
    (decide (Shadow.far (sbP20 (start20 j)) 20 (unsigned (start20 j) x p)))
    (decide (Shadow.far (sbP20 (start20 j)) 20 (unsigned (start20 j) x p) ∧
      2 ^ sbP20 (start20 j) ≤ (unsigned (start20 j) x p).u))
    (pullState (EnterJ20.pull j) raw) (eraseSites (EnterJ20.pending j) s)
  facts : PrevPast20 j (unsigned (prevTick20 j) x p) pg ps (prevCross20 j x p) s
  pastCanonical : signedAt (prevTick20 j) x p pg ps = WideReference.canonical (prevTick20 j) x p

def Ready20 (j : Fin 9) (d : Bool) (x p : Nat) (s : State) : Prop :=
  ∃ raw g sg pg ps, At20 j d x p raw s g sg pg ps

structure At345 (d : Bool) (x p : Nat) (raw s : State) (g sg pg ps : Bool) : Prop where
  domain : Domain 345 x p raw
  input : InputAt 345 (signedAt 345 x p g sg) raw
  cut : PackedCut (EnterJ7.lowerPairs MixedWindow.j20) (EnterJ7.upperPairs MixedWindow.j20)
    (EnterJ7.gate MixedWindow.j20) (EnterJ7.flagN MixedWindow.j20) (EnterJ7.flagF MixedWindow.j20)
    (EnterJ7.flagU MixedWindow.j20) (PortalValues.negative sg (unsigned 345 x p).u)
    (decide (Shadow.far (Shadow7.sbP 345) 15 (unsigned 345 x p)))
    (decide (Shadow.far (Shadow7.sbP 345) 15 (unsigned 345 x p) ∧
      2 ^ Shadow7.sbP 345 ≤ (unsigned 345 x p).u))
    (pullState (EnterJ7.pull MixedWindow.j20) raw) (eraseSites (EnterJ7.pending MixedWindow.j20) s)
  facts : PastFacts20 MixedWindow.k8 (ArchiveJ20.rawPorts MixedWindow.k8) (unsigned 325 x p) pg ps
    (HighBankSum.crossBit (TrueMiddle20.d MixedWindow.k8 (unsigned 325 x p))) s
  pastCanonical : signedAt 325 x p pg ps = WideReference.canonical 325 x p

def Ready345 (d : Bool) (x p : Nat) (s : State) : Prop :=
  ∃ raw g sg pg ps, At345 d x p raw s g sg pg ps

/-! ### Section 3: 20-Tick Selected Receipt (`selected_receipt20`) -/

theorem prev20_chron :
    (∀ i : Fin 20, Archive150.rawPorts ⟨i, by omega⟩ = nativeRawPort MixedWindow.j7 i) ∧
    (∀ j : Fin 9, 1 ≤ j.val → ∀ i : Fin 20, ArchiveJ20.rawPorts (prev20 j) ⟨i, by omega⟩ = nativeRawPort20 (prev20 j) i) ∧
    (∀ j : Fin 9, ∀ i : Fin 16, oldRange (start20 j + 1) (windowNet20 j (prevCodePorts20 j ⟨i.val, by omega⟩))) := by
  decide +kernel

attribute [local irreducible] SkywalkNat.step Shadow.far nextWindow20 window20 withArchive20 body20 in
theorem selected_receipt20 (j : Fin 9) (d : Bool) (x p : Nat) (good : Bounds x p)
    (raw s : State) (g sg pg ps : Bool) (m : List Bool)
    (pre : At20 j d x p raw s g sg pg ps) :
    SavedKey (mixedKey x p ⟨7 + j.val, by have := j.isLt; omega⟩)
      (prevCodePorts20 j) d (run (nextWindow20 j d) m s) := by
  have hj := j.isLt
  have nums := actualNumbers20 j x p good
  have hist := WideReference20.pulled_history20 j pre.domain
  have inp : SkywalkIntegerInput (EnterJ20.lay j)
      (encode g sg (unsigned (start20 j) x p).u (unsigned (start20 j) x p).v).a
      (encode g sg (unsigned (start20 j) x p).u (unsigned (start20 j) x p).v).b g raw.basis :=
    readInput (start20 j) x p raw g sg pre.input
  let preS := run (enterP20 j) m s
  let tape := m.drop (measurementCount (enterP20 j))
  let T := Shadow.reduced (sbP20 (start20 j)) 20 (unsigned (start20 j) x p)
  let Z := encode g sg T.u T.v
  have to' : T.v % 2 = 1 := shadow_odd20 (sbP20 (start20 j)) (unsigned (start20 j) x p) nums.small.1 nums.odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum g sg _ _ (by omega)
  have ready := EnterJ20.ready_pending_at j raw s (unsigned (start20 j) x p) g sg m nums.small.1 pre.cut inp hist
  have scr := scratch_raw_clean20 j d raw s m x p good pre.domain _ _ _ Z parity ready.2.1 pre.cut
  have hold := bank_kept20 j d s m tape (tape.drop (measurementCount (routed20 j 0 1))) Z parity ready.2.1
  have prevOdd : (unsigned (prevTick20 j) x p).v % 2 = 1 := by
    unfold prevTick20; split_ifs with h0
    · exact (LeaveJ7.Admission.actualNumbers MixedWindow.j7 (by decide) (by decide) x p good).odd
    · exact (actualNumbers20 (prev20 j) x p good).odd
  have prevSm : PrevSmall20 j (unsigned (prevTick20 j) x p) := by
    unfold PrevSmall20 prevTick20; split_ifs with h0
    · exact (LeaveJ7.Admission.actualNumbers MixedWindow.j7 (by decide) (by decide) x p good).farSmall
    · exact (actualNumbers20 (prev20 j) x p good).small.1
  obtain ⟨_, row, limit, _, frame⟩ := admits20 j d s m tape (tape.drop (measurementCount (routed20 j 0 1)))
    Z parity ready.2.1 scr (unsigned (prevTick20 j) x p) pg ps (prevCross20 j x p) prevOdd prevSm pre.facts
  have hEnc : Encodes (mixedKey x p ⟨7 + j.val, by omega⟩) row := by
    by_cases h0 : j.val = 0
    · have hj0 : j = ⟨0, by decide⟩ := Fin.ext h0
      subst hj0
      have all := StockCanonicalRow.frame_key MixedWindow.j7 Archive150.rawPorts prev20_chron.1 row
        (Shadow7.sbP 150) (unsigned 150 x p) pg ps _ s _ pre.facts hold frame
      have hcanon := pre.pastCanonical
      simp only [prevTick20, ↓reduceIte, signedAt] at hcanon
      dsimp only [mixedKey, prevCross20] at all ⊢
      rw [hcanon] at all
      exact all
    · have all := frame_key20 (prev20 j) (ArchiveJ20.rawPorts (prev20 j)) (prev20_chron.2.1 j (by omega)) row
        (unsigned (start20 (prev20 j)) x p) pg ps _ s _
        (by simpa only [PrevPast20, prevTick20, prevCross20, if_neg h0] using pre.facts)
        (by simpa only [prevRawPorts20, if_neg h0] using hold)
        (by simpa only [prevRawPorts20, if_neg h0] using frame)
      have hcanon := pre.pastCanonical
      simp only [prevTick20, if_neg h0, signedAt] at hcanon
      dsimp only at all
      rw [hcanon] at all
      have hmk : mixedKey x p ⟨7 + j.val, by omega⟩ = Reentry345.value20 x p (prev20 j) := by
        unfold mixedKey
        rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
        congr 1; apply Fin.ext; simp [prev20]; omega
      rw [hmk]; exact all
  have spec := select_spec ⟨row, limit, hEnc⟩
  have rf := reframe limit hEnc (prevRawPorts20 j) _ frame
  have final := archive_result20 j d _ spec.1 _ _ rf
  have runEq : run (nextWindow20 j d) m s = run (body20 j (withArchive20 j d)) tape preS := by
    simp only [nextWindow20, window20, run_append, run_take, preS, tape]
  rw [runEq]
  exact ⟨spec.1, spec.2, body20_keeps j (withArchive20 j d) (prevCodePorts20 j) d _ preS tape
    (fun i => old_clear20 (by decide) (prev20_chron.2.2 j i)) final⟩

/-! ### Section 4: Bank Preservation Across 15-Tick, Transition-150, 20-Tick, Reentry-345 & Exit-420 -/

theorem keep_cells_15 (i k : Fin 26) (hk : k.val = i.val + 1) (h1 : 1 ≤ k.val) (h24 : k.val ≤ 24)
    (d : Bool) (t : Nat) (ht0 : 60 ≤ t) (ht1 : t + 15 ≤ start k) (q : Wire) (hq : q ∈ cellsRestoreP t)
    (s : State) (m : List Bool) :
    (run (MixedWindow.block15F d i k).flatten m s).basis q = s.basis q := by
  have c := StockWindowW7.cells_rangeG t (by simp only [start] at ht1; omega) q hq
  have w1 : 45 ≤ start k := by simp only [start]; omega
  have w2 : start k ≤ 405 := by simp only [start]; omega
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, ew, ew', ee, ee', et, et', ea, eb, el, r20, r21⟩ := Shadow7.rail_win w1 w2
  have sk : start k ≤ 405 := by simp only [start]; omega
  have pk : NativeJ7.prev k = i := Fin.ext (by simp only [NativeJ7.prev]; omega)
  have hfl : (MixedWindow.block15F d i k).flatten = NativeJ7.nextWindow k d ++ CRTBarrel.leave k := by
    rw [← pk]
    simp only [MixedWindow.block15F, MixedWindow.packW, NativeJ7.nextWindow, NativeJ7.window,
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
  have port : q ∉ EnterJ7.ports k := fun hm => by
    have r := EnterJ7.portsRegion k hm
    simp only [Wire] at *; omega
  have admin : q ∉ NativeJ7.support k ++ ArchiveJ7.rawPortsList (NativeJ7.prev k) := by
    rw [List.mem_append, ArchiveJ7.raw_split]
    intro mem
    rcases mem with mem | mem
    · simp only [NativeJ7.support, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at mem
      obtain ⟨v, ⟨v1, v2⟩, e | e⟩ := mem
      · rw [NativeJ7.sig_kept _ _ (by simp only [base, Wire] at *; omega) (by simp only [base, Wire] at *; omega)] at e
        simp only [base, Wire] at *; omega
      · by_cases mv : 1301 ≤ 1044 + v
        · rw [NativeJ7.sig_moved _ _ (Or.inl ⟨by simp only [base, Wire] at *; omega, by simp only [base, Wire] at *; omega⟩)] at e
          simp only [base, Wire] at *; omega
        · rw [NativeJ7.sig_kept _ _ (by simp only [base, Wire] at *; omega) (by simp only [base, Wire] at *; omega)] at e
          simp only [base, Wire] at *; omega
    · rw [List.mem_append] at mem
      rcases mem with mem | mem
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
      · obtain ⟨v, hv, eq⟩ := List.mem_map.mp mem
        have hv' := List.mem_range.mp hv
        have hs : start (NativeJ7.prev k) + 15 = start k := by simp only [NativeJ7.prev, start]; omega
        rw [hs] at eq
        have qv : (q : Nat) = Shadow7.scratchS (start k) v := eq.symm
        rcases Shadow7.scratchS_cases (start k) v (by omega) hv' with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
          (simp only [Wire] at *; omega)
  exact Shadow7.ext_head (Shadow7.enterP k) k (NativeJ7.withArchive k d) _ s _ _ q native
    (EnterJ7.notWire k port) admin (NativeJ7.admin_cover k (by omega) h24 d)

theorem keep_leave150 (t : Nat) (ht0 : 60 ≤ t) (ht1 : t ≤ 150) (q : Wire) (hq : q ∈ cellsRestoreP t)
    (s : State) (m : List Bool) :
    (run leave150To20Red m s).basis q = s.basis q := by
  have c := StockWindowW7.cells_rangeG t (by omega) q hq
  rcases c with c | c | c
  · exact leave150To20Red_keeps q (by unfold Shadow7.leaveBox2 Shadow7.a0P Shadow7.b0P Shadow7.sbP railP; simp only [Wire] at *; split_ifs <;> omega) m s
  · exact leave150To20Red_keeps q (by unfold Shadow7.leaveBox2 Shadow7.a0P Shadow7.b0P Shadow7.sbP railP; simp only [Wire] at *; split_ifs <;> omega) m s
  · exact leave150To20Red_keeps_mirror q (by simp only [Wire] at *; omega) m s

theorem keep_leave20 (j : Fin 9) (t : Nat) (ht0 : 60 ≤ t) (ht1 : t ≤ start20 j) (q : Wire) (hq : q ∈ cellsRestoreP t)
    (s : State) (m : List Bool) :
    (run (leaveP20Red j) m s).basis q = s.basis q := by
  have hg := geom20_facts j
  have hbt : bTopP (start20 j) ≤ 1043 := by unfold bTopP railP; split_ifs <;> omega
  have c := StockWindowW7.cells_rangeG t (by omega) q hq
  rcases c with c | c | c
  · exact leaveP20Red_keeps j q (by unfold leaveBox20 a0P20 b0P20; simp only [Wire] at *; omega) m s
  · exact leaveP20Red_keeps j q (by unfold leaveBox20 a0P20 b0P20; simp only [Wire] at *; omega) m s
  · exact leaveP20Red_keeps_mirror j q (by simp only [Wire] at *; omega) m s

theorem keep_cells_20 (j : Fin 9) (d : Bool) (t : Nat) (ht0 : 60 ≤ t)
    (ht1 : t + prevLen20 j ≤ start20 j) (q : Wire) (hq : q ∈ cellsRestoreP t)
    (s : State) (m : List Bool) :
    (run (nextWindow20 j d ++ leaveP20Red j) m s).basis q = s.basis q := by
  have hg := geom20_facts j
  have hpl : 15 ≤ prevLen20 j ∧ prevLen20 j ≤ 20 := by unfold prevLen20; split_ifs <;> omega
  have c := StockWindowW7.cells_rangeG t (by omega) q hq
  rw [run_append, run_take, keep_leave20 j t ht0 (by omega) q hq]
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
    have hsum : ∀ m : Fin 9, e0P20 (start20 m) + start20 m ≤ 2045 := by decide +kernel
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
      · have hsum : ∀ m : Fin 9, e0P20 (start20 m) + start20 m ≤ 2045 := by decide +kernel
        have := hsum j
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with rfl | rfl | rfl <;> (simp only [Wire] at *; omega)
    · have sb : 1556 ≤ (q : Nat) ∧ (q : Nat) < 1700 := by
        unfold prevScratch20 at mem; split_ifs at mem with h0
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem; rw [List.mem_range] at hv
          unfold archScratch150; split_ifs <;> (unfold Wire; omega)
        · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem; rw [List.mem_range] at hv
          unfold archScratch20; dsimp only; split_ifs <;> (unfold Wire; omega)
      simp only [Wire] at *; omega
  exact ext_head20 (enterP20 j) j (withArchive20 j d) _ s _ _ q native (EnterJ20.notWire j port) admin (admin_cover20 j d)

theorem keep_cells_345 (d : Bool) (t : Nat) (ht0 : 60 ≤ t) (ht1 : t ≤ 325)
    (q : Wire) (hq : q ∈ cellsRestoreP t) (s : State) (m : List Bool) :
    (run (nextWindow345 d ++ CRTBarrel.leave MixedWindow.j20) m s).basis q = s.basis q := by
  have c := StockWindowW7.cells_rangeG t (by omega) q hq
  rw [run_append, run_take]
  rw [CRTWindow.leave_keeps MixedWindow.j20 (by decide) (by decide) q (by
    unfold Shadow7.leaveBox2 Shadow7.a0P Shadow7.b0P Shadow7.sbP railP
    rw [show start MixedWindow.j20 = 345 from rfl]; simp only [Wire] at *; split_ifs <;> omega)]
  simp only [nextWindow345, window345, run_append, run_take]
  have native : ¬ Shadow7.MayTouch MixedWindow.j20 (windowNet MixedWindow.j20 q) := by
    have mid : (Shadow7.shape MixedWindow.j20).mid = 91 := by decide
    rcases c with c | c | c
    · rw [show windowNet MixedWindow.j20 q = q from NativeJ7.sig_kept 359 q (by omega) (by omega)]
      unfold Shadow7.MayTouch; rw [mid]; rw [show start MixedWindow.j20 = 345 from rfl]; simp only [Wire] at *; omega
    · rw [show windowNet MixedWindow.j20 q = q from NativeJ7.sig_kept 359 q (by omega) (by omega)]
      unfold Shadow7.MayTouch; rw [mid]; rw [show start MixedWindow.j20 = 345 from rfl]; simp only [Wire] at *; omega
    · rw [show windowNet MixedWindow.j20 q = 3113 - q from NativeJ7.sig_moved 359 q (Or.inr ⟨by omega, c.2.2⟩)]
      unfold Shadow7.MayTouch; rw [mid]; rw [show start MixedWindow.j20 = 345 from rfl]; simp only [Wire] at *; omega
  have port : q ∉ EnterJ7.ports MixedWindow.j20 := fun hm => by
    have r := EnterJ7.portsRegion MixedWindow.j20 hm
    rw [show start MixedWindow.j20 = 345 from rfl, show Shadow7.sbP 345 = 76 by decide] at r
    simp only [Wire] at *; omega
  have admin : q ∉ support345 ++ ArchiveJ20.rawPortsList MixedWindow.k8 := by
    rw [List.mem_append, ArchiveJ20.raw_split, List.mem_append]
    have hall : (support345 ++ ArchiveJ20.rawHead MixedWindow.k8).all (fun w =>
        decide ((341 ≤ (w : Nat) ∧ (w : Nat) ≤ 360) ∨ (1725 ≤ (w : Nat) ∧ (w : Nat) ≤ 1744) ∨
          (1656 ≤ (w : Nat) ∧ (w : Nat) ≤ 1658))) = true := by decide +kernel
    rintro (h | h | h)
    · have := of_decide_eq_true (List.all_eq_true.mp hall q (List.mem_append_left _ h)); simp only [Wire] at *; omega
    · have := of_decide_eq_true (List.all_eq_true.mp hall q (List.mem_append_right _ h)); simp only [Wire] at *; omega
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h; rw [List.mem_range] at hv
      have sb : 1556 ≤ (archScratch20 (start20 MixedWindow.k8) v : Nat) ∧
          (archScratch20 (start20 MixedWindow.k8) v : Nat) < 1700 := by
        unfold archScratch20; dsimp only; split_ifs <;> (unfold Wire; omega)
      simp only [Wire] at *; omega
  exact Shadow7.ext_head (Shadow7.enterP j20) j20 (withArchive345 d) _ s _ _ q native
    (EnterJ7.notWire MixedWindow.j20 port) admin (admin_cover345 d)

theorem keep_cells_exit420 (d : Bool) (t : Nat) (ht0 : 60 ≤ t) (ht1 : t ≤ 405)
    (q : Wire) (hq : q ∈ cellsRestoreP t) (s : State) (m : List Bool) :
    (run (exitF CRTBarrel.params d 420).flatten m s).basis q = s.basis q := by
  have c := StockWindowW7.cells_rangeG t (by omega) q hq
  simp only [exitF, CRTBarrel.params, Shadow7.params, ofParts, List.flatten_cons, List.flatten_nil,
    List.append_nil, run_append, run_take]
  rw [run_preserves_outside (Shadow7.exitLoadP 420 d) _ _ q (fun hit => by
    have r := StockWindowW7.raw420_ranges q (List.mem_toFinset.mp (ArchiveBoundary4207.load_cover d hit))
    simp only [Wire] at *; omega)]
  rw [run_preserves_outside _ _ _ q (fun hit => by
    rw [renameProgram_support] at hit
    obtain ⟨w, hw, e⟩ := Finset.mem_image.mp hit
    have pc := (WindowCovered.pack_cells d 410 (by decide) (by decide)).1 w hw
    obtain ⟨r, r1, r2, er | er⟩ := pc
    · rw [er, NativeJ7.sig_kept 420 _ (by simp only [base, Wire]; omega) (by simp only [base, Wire]; omega)] at e
      rcases c with ⟨lo, hi⟩ | ⟨lo, hi, hh⟩ | ⟨lo, hi, hh⟩ <;> (simp only [base, Wire] at *; omega)
    · rw [er, NativeJ7.sig_moved 420 _ (Or.inl ⟨by simp only [base, Wire]; omega, by simp only [base, Wire]; omega⟩)] at e
      rcases c with ⟨lo, hi⟩ | ⟨lo, hi, hh⟩ | ⟨lo, hi, hh⟩ <;> (simp only [base, Wire] at *; omega))]
  have nt : q ∉ wires (renameProgram (OB5.sig 420) (TickRanges.tick base 420)) :=
    EndTick4207.physical_free EndTick4207.P EndTick4207.supports.1 q (by
      apply WideReference.away (by decide)
      rcases c with ⟨lo, hi⟩ | ⟨lo, hi, hh⟩ | ⟨lo, hi, hh⟩
      · rw [NativeJ7.sig_kept _ _ (by omega) (by omega)]
        exact ⟨q - 16, by omega, Or.inl (by simp only [base, Wire]; omega)⟩
      · rw [NativeJ7.sig_kept _ _ (by omega) (by omega)]
        exact ⟨q - 1044, by omega, Or.inr (by simp only [base, Wire]; omega)⟩
      · rw [NativeJ7.sig_moved _ _ (Or.inr ⟨by omega, hh⟩)]
        exact ⟨2069 - q, by omega, Or.inr (by simp only [base, Wire]; omega)⟩)
  rw [run_preserves_outside _ _ _ q nt]
  rw [run_preserves_outside (Shadow7.portalInvP 420) _ _ q (fun hit => by
    have f := StockWindowW7.portalInv_low420 q hit
    have f2 := (Shadow7.portal_wires 420 (by decide) (by decide)).2 q hit
    have hr : railP 420 = 93 := by decide
    unfold footP at f2; rw [hr] at f2
    rcases c with ⟨lo, hi⟩ | ⟨lo, hi, hh⟩ | ⟨lo, hi, hh⟩ <;> (simp only [Wire] at *; omega))]
  rw [run_preserves_outside (Shadow7.parkP 420) _ _ q (fun hit => by
    have f := StockWindowW7.park_low420 q hit
    have f2 := (Shadow7.park_wires 420 (by decide) (by decide)).1 q hit
    have hr : railP 420 = 93 := by decide
    unfold parkFootP at f2; rw [hr] at f2
    rcases c with ⟨lo, hi⟩ | ⟨lo, hi, hh⟩ | ⟨lo, hi, hh⟩ <;> (simp only [Wire] at *; omega))]

/-! ### Section 5: 7-Chunk Strong Composition (`MixedChain.strong`) -/

theorem chunk1_checked (d : Bool) (x : Nat) (good : Bounds x p) :
    Checked
      ([Shadow7.portalP 45, Shadow7.enterP MixedWindow.j0, Shadow7.routed MixedWindow.j0 0 1,
        MixedWindow.packW d 45 45, Shadow7.routed MixedWindow.j0 1 14, CRTBarrel.leave MixedWindow.j0]).flatten
      ([CRTBarrel.unleave MixedWindow.j0, TickCut.Hosted.unroutedHigh MixedWindow.j0 1 14,
        MixedWindow.unpackW d 45 45, Shadow7.unrouted MixedWindow.j0 0 1,
        Shadow7.enterInvP MixedWindow.j0, Shadow7.portalInvP 45]).flatten
      (BeforeW d x p) (fun s => ReadyW d x p 60 s ∧ SavedBefore d x p 0 s) := by
  have h := StockWindowW7.firstStepG 24 StockWindowW7.leaves22 d x p good
  intro s m hb
  obtain ⟨ph, post, undo⟩ := h s m hb
  exact ⟨ph, ⟨post, fun b hb0 => by omega⟩, undo⟩

theorem chunk15_step (d : Bool) (x : Nat) (good : Bounds x p)
    (i k : Fin 26) (hk : k.val = i.val + 1) (h1 : 1 ≤ k.val) (h24 : k.val ≤ 24)
    (n : Nat) (bNew : MixedGeo.Bank)
    (hbn : bNew.val = n)
    (hb_ports : MixedGeo.bankPorts StockWindowChainP.ExitPorts420 bNew = ArchiveJ7.codePorts i)
    (hb_key : mixedKey x p bNew = value x p (start i) (Shadow7.sbP (start i)) (StockRowVectorW.crossW i))
    (hprev : ∀ b : MixedGeo.Bank, b.val < n → MixedGeo.endTick b + 15 ≤ start k) :
    Checked (MixedWindow.block15F d i k).flatten (TickCut.Mixed.block15R d i k).flatten
      (fun s => ReadyW d x p (start k) s ∧ SavedBefore d x p n s)
      (fun s => ReadyW d x p (start k + 15) s ∧ SavedBefore d x p (n + 1) s) := by
  have step := StockWindowW7.interiorG 24 (by decide) StockWindowW7.leaves22 d x p good i k hk h1 h24
  have hrec := StockWindowChainP.receiptS d x p good i k hk h1 h24
  have hfe : (MixedWindow.block15F d i k).flatten = (nextF CRTBarrel.params d i k).flatten := by
    simp only [MixedWindow.block15F, MixedWindow.packW, nextF, CRTBarrel.params, Shadow7.params, ofParts,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  have hre : (TickCut.Mixed.block15R d i k).flatten = (nextR CRTBarrel.params d i k).flatten := by
    simp only [TickCut.Mixed.block15R, MixedWindow.unpackW, nextR, CRTBarrel.params, Shadow7.params, ofParts,
      TickCut.Tail.selected14_eq, TickCut.Tail.sel01, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.append_assoc]
  rw [hfe, hre]
  intro s m ⟨hr, hs⟩
  obtain ⟨ph, post, undo⟩ := step s m hr
  refine ⟨ph, ⟨post, fun b hb => ?_⟩, undo⟩
  by_cases he : b.val = n
  · have hbeq : b = bNew := Fin.ext (he.trans hbn.symm)
    subst hbeq
    unfold BankKey
    rw [hb_ports, hb_key]
    exact hrec s m hr
  · have hlt : b.val < n := by omega
    exact keep_savedKey (hs b hlt) (fun q hq => by
      rw [← hfe]; exact keep_cells_15 i k hk h1 h24 d (MixedGeo.endTick b) (bank_tick_match b).2.2.2.2.1
        (hprev b hlt) q (bank_cells_mem b q hq) s m)

theorem chunk2_checked (d : Bool) (x : Nat) (good : Bounds x p) :
    Checked (MixedWindow.prefixPairs.flatMap fun p => MixedWindow.block15F d p.1 p.2).flatten
      (MixedWindow.prefixPairs.reverse.flatMap fun p => TickCut.Mixed.block15R d p.1 p.2).flatten
      (fun s => ReadyW d x p 60 s ∧ SavedBefore d x p 0 s)
      (fun s => ReadyW d x p 150 s ∧ SavedBefore d x p 6 s) := by
  have mk (n : Nat) (hn : n < 6) :=
    chunk15_step d x good ⟨n, by omega⟩ ⟨n + 1, by omega⟩ rfl (by dsimp; omega) (by dsimp; omega) n ⟨n, by omega⟩ rfl
      (by simp only [MixedGeo.bankPorts, dif_pos (show n < 7 by omega)])
      (by unfold mixedKey; rw [dif_pos (show n < 7 by omega)])
      (fun b hb => by
        have h : ∀ k : MixedGeo.Bank, k.val < 6 → ∀ m : Nat, m < 6 → k.val < m → MixedGeo.endTick k + 15 ≤ 45 + 15 * (m + 1) := by
          decide +kernel
        exact h b (by omega) n hn hb)
  have c := composition (mk 0 (by decide)) (composition (mk 1 (by decide)) (composition (mk 2 (by decide))
    (composition (mk 3 (by decide)) (composition (mk 4 (by decide)) (mk 5 (by decide))))))
  simpa only [MixedWindow.prefixPairs, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatten_append, List.append_assoc] using c

theorem flags15_eq (s x p : Nat) (g sg : Bool) :
    LeaveJ7.Admission.flags (unsigned s x p) g sg =
      SharedSigned.flags g sg (SkywalkTrace.trace 15 (signedAt s x p g sg)) := rfl

theorem flags20_eq (s x p : Nat) (g sg : Bool) :
    flags20 (unsigned s x p) g sg =
      SharedSigned.flags g sg (SkywalkTrace.trace 20 (signedAt s x p g sg)) := rfl

theorem eraseSites_phase (ws : List Wire) (s : State) : (eraseSites ws s).phase = s.phase := by
  induction ws generalizing s with
  | nil => rfl
  | cons w ws ih => exact ih _

theorem pullState_phase (f : Wire → Wire) (s : State) : (pullState f s).phase = s.phase := rfl

theorem chunk3_checked (d : Bool) (x : Nat) (good : Bounds x p) :
    Checked
      ([Shadow7.enterP MixedWindow.j7, Shadow7.routed MixedWindow.j7 0 1, MixedWindow.packW d 150 140,
        Shadow7.archiveLoadP MixedWindow.j6 d, Shadow7.routed MixedWindow.j7 1 14, leave150To20Red]).flatten
      ([leaveInv150To20Red, TickCut.Hosted.unroutedHigh MixedWindow.j7 1 14, Shadow7.archiveRestoreP MixedWindow.j6 d,
        MixedWindow.unpackW d 150 140, Shadow7.unrouted MixedWindow.j7 0 1, Shadow7.enterInvP MixedWindow.j7]).flatten
      (fun s => ReadyW d x p 150 s ∧ SavedBefore d x p 6 s)
      (fun s => Ready20 ⟨0, by decide⟩ d x p s ∧ SavedBefore d x p 7 s) := by
  have hfl : ([Shadow7.enterP MixedWindow.j7, Shadow7.routed MixedWindow.j7 0 1, MixedWindow.packW d 150 140,
      Shadow7.archiveLoadP MixedWindow.j6 d, Shadow7.routed MixedWindow.j7 1 14, leave150To20Red]).flatten =
      NativeJ7.nextWindow MixedWindow.j7 d ++ leave150To20Red := by
    simp only [NativeJ7.nextWindow, NativeJ7.window, Shadow7.body, NativeJ7.withArchive, NativeJ7.program,
      MixedWindow.packW, show NativeJ7.prev MixedWindow.j7 = MixedWindow.j6 from rfl,
      show start MixedWindow.j7 = 150 from rfl,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  have hrl : ([leaveInv150To20Red, TickCut.Hosted.unroutedHigh MixedWindow.j7 1 14, Shadow7.archiveRestoreP MixedWindow.j6 d,
      MixedWindow.unpackW d 150 140, Shadow7.unrouted MixedWindow.j7 0 1, Shadow7.enterInvP MixedWindow.j7]).flatten =
      leaveInv150To20Red ++ NativeJ7.nextUnwind MixedWindow.j7 d := by
    simp only [NativeJ7.nextUnwind, NativeJ7.unwind, TickCut.Tail.unbodySelected, TickCut.Tail.selected14_eq,
      TickCut.Tail.sel01,
      NativeJ7.fromArchive, NativeJ7.reverse,
      MixedWindow.unpackW, show NativeJ7.prev MixedWindow.j7 = MixedWindow.j6 from rfl,
      show start MixedWindow.j7 = 150 from rfl,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [hfl, hrl]
  intro s m ⟨hr, hs⟩
  obtain ⟨k, ek, raw, g, sg, pg, ps, pre⟩ := hr
  have hk7 : k = MixedWindow.j7 := Fin.ext (by simp only [start] at ek; show k.val = 7; omega)
  subst hk7
  have hs150 : start MixedWindow.j7 = 150 := rfl
  have hdom150 : Domain 150 x p raw := hs150 ▸ pre.domain
  have hinp150 : InputAt 150 (signedAt 150 x p g sg) raw := hs150 ▸ pre.input
  have hcut150 := pre.cut
  rw [hs150] at hcut150
  have nums := LeaveJ7.Admission.actualNumbers MixedWindow.j7 (by decide) (by decide) x p good
  have old := LeaveJ7.Admission.actualNumbers MixedWindow.j6 (by decide) (by decide) x p good
  have hist := WideReference.pulled_history MixedWindow.j7 rfl pre.domain
  have inp := readInput 150 x p raw g sg hinp150
  have scr := StockWindowW7.leaves22.scratch MixedWindow.j7 (by decide) (by decide) d x p good raw s g sg pg ps m pre
  have nat := NativeJ7.from_domain_matched MixedWindow.j7 (by decide) (by decide) d x p good raw s m pre.domain g sg pre.cut (hs150.symm ▸ inp) scr pg ps _ pre.facts
  have ep := endpoint150To20 d x p good raw s m (m.drop (measurementCount (NativeJ7.nextWindow MixedWindow.j7 d)))
    hdom150 g sg hcut150 inp scr pg ps _ pre.facts
  have carried := stepInput_gen_shadow7 150 (Shadow7.sbP 150) x p (by decide) (by decide) good raw
    (run (NativeJ7.nextWindow MixedWindow.j7 d) m s) g sg hdom150 hinp150 (hs150 ▸ nums.farSmall)
  have canon := unique_input hinp150 (fixed_input 150 x p (by decide) good raw hdom150)
  have hnextSmall20 : Shadow7.SmallIfFar 163 20 (SkywalkNat.step^[15] (unsigned 150 x p)) := by
    have hs165 : start20 ⟨0, by decide⟩ = 165 := rfl
    have hsb163 : sbP20 (start20 ⟨0, by decide⟩) = 163 := rfl
    have h1 := (actualNumbers20 ⟨0, by decide⟩ x p good).small.1
    rw [hsb163, hs165] at h1
    have he165 : SkywalkNat.step^[15] (unsigned 150 x p) = unsigned 165 x p := by
      show SkywalkNat.step^[15] (SkywalkNat.step^[150] (SkywalkNat.init x p)) = SkywalkNat.step^[165] (SkywalkNat.init x p)
      rw [show (165 : Nat) = 150 + 15 by decide, Nat.add_comm, Function.iterate_add_apply]
    rw [he165]; exact h1
  have hred150 := leave150To20Red_pair (run (NativeJ7.nextWindow MixedWindow.j7 d) m s) (unsigned 150 x p) g sg nat.1 hnextSmall20
  have hph : (run (NativeJ7.nextWindow MixedWindow.j7 d ++ leave150To20Red) m s).phase = s.phase := by
    rw [run_append, run_take, hred150.1]
    have cph := ep.1.phase
    rw [eraseSites_phase, pullState_phase] at cph
    have hcp := hcut150.phase
    rw [eraseSites_phase, pullState_phase] at hcp
    have eph := WideReference.endRaw_phase 150 x p (by decide) good raw (run (NativeJ7.nextWindow MixedWindow.j7 d) m s) hdom150
    exact cph.trans (eph.trans hcp.symm)
  refine ⟨hph, ⟨?_, ?_⟩, ?_⟩
  · rw [run_append, run_take, hred150.1]
    have h165 : (150 : Nat) + 15 = start20 ⟨0, by decide⟩ := rfl
    have hpt0 : (150 : Nat) = prevTick20 ⟨0, by decide⟩ := rfl
    refine ⟨WideReference.endRaw 150 raw (run (NativeJ7.nextWindow MixedWindow.j7 d) m s),
      (LeaveJ7.Admission.flags (unsigned 150 x p) g sg).1,
      (LeaveJ7.Admission.flags (unsigned 150 x p) g sg).2, g, sg,
      ⟨h165 ▸ carried.1, ?_, ?_, ?_, hpt0 ▸ canon⟩⟩
    · rw [← h165, flags15_eq]; exact carried.2
    · simpa only [← h165] using ep.1
    · simpa only [PrevPast20, prevTick20, prevCross20, ↓reduceIte] using ep.2.1
  · intro b hb
    rw [run_append, run_take]
    by_cases h6 : b.val = 6
    · have hbeq : b = ⟨6, by decide⟩ := Fin.ext h6
      subst hbeq
      have cert := NativeJ7.selected_receipt MixedWindow.j7 (by decide) (by decide) d raw s m
        (unsigned 150 x p) g sg (hs150 ▸ nums.odd) (hs150 ▸ nums.farSmall) (hs150 ▸ pre.cut) (hs150.symm ▸ inp) hist scr
        (unsigned 135 x p) pg ps _ (by simpa only [show start MixedWindow.j6 = 135 from rfl] using old.odd)
        (by simpa only [show start MixedWindow.j6 = 135 from rfl] using old.farSmall)
        (by simpa only [show start (NativeJ7.prev MixedWindow.j7) = 135 from rfl] using pre.facts)
      have hpc := pre.pastCanonical
      rw [show start (NativeJ7.prev MixedWindow.j7) = 135 from rfl] at hpc
      unfold signedAt at hpc; dsimp only at cert; rw [hpc] at cert
      have hk6 : BankKey d x p ⟨6, by decide⟩ (run (NativeJ7.nextWindow MixedWindow.j7 d) m s) := by
        unfold BankKey MixedGeo.bankPorts mixedKey
        simp only [show (6 : Nat) < 7 by decide, ↓reduceDIte]
        rw [show NativeJ7.prev MixedWindow.j7 = ⟨6, by decide⟩ from rfl] at cert
        exact ⟨cert.1, cert.2.1, cert.2.2⟩
      exact keep_savedKey hk6 (fun q hq => keep_leave150 150 (by decide) (by decide) q (bank_cells_mem ⟨6, by decide⟩ q hq) _ _)
    · have hlt : b.val < 6 := by omega
      have hend : MixedGeo.endTick b ≤ 135 := by
        have h : ∀ k : MixedGeo.Bank, k.val < 6 → MixedGeo.endTick k ≤ 135 := by decide +kernel
        exact h b hlt
      exact keep_savedKey (hs b hlt) (fun q hq => by
        rw [keep_leave150 (MixedGeo.endTick b) (bank_tick_match b).2.2.2.2.1 (by omega) q (bank_cells_mem b q hq)]
        have h15 := keep_cells_15 MixedWindow.j6 MixedWindow.j7 rfl (by decide) (by decide) d
          (MixedGeo.endTick b) (bank_tick_match b).2.2.2.2.1 (by show MixedGeo.endTick b + 15 ≤ 150; omega)
          q (bank_cells_mem b q hq) s m
        have hfl15 : (MixedWindow.block15F d MixedWindow.j6 MixedWindow.j7).flatten =
            NativeJ7.nextWindow MixedWindow.j7 d ++ CRTBarrel.leave MixedWindow.j7 := by
          simp only [MixedWindow.block15F, MixedWindow.packW, NativeJ7.nextWindow, NativeJ7.window,
            Shadow7.body, NativeJ7.withArchive, NativeJ7.program,
            show NativeJ7.prev MixedWindow.j7 = MixedWindow.j6 from rfl,
            show start MixedWindow.j7 = 150 from rfl,
            List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
        rw [hfl15, run_append, run_take, CRTWindow.leave_keeps MixedWindow.j7 (by decide) (by decide) q (by
          have c := bank_range b q hq
          have h60 := (bank_tick_match b).2.2.2.2.1
          unfold Shadow7.leaveBox2 Shadow7.a0P Shadow7.b0P Shadow7.sbP railP
          rw [show start MixedWindow.j7 = 150 from rfl]
          simp only [Wire] at *; split_ifs <;> omega)] at h15
        exact h15)
  · intro t
    rw [run_append, run_take, run_append, run_take, hred150.2 _ t, nat.2.2.2]

theorem endRaw_phase20 (s prevLen x p : Nat) (lim : s + 20 ≤ 512) (good : Bounds x p)
    (raw history : State) (dom : Domain s x p raw) :
    (WideReference20.endRaw s prevLen 20 raw history).phase = raw.phase := by
  show (run (span s 20) [] raw).phase = raw.phase
  obtain ⟨ref, same, stage⟩ := dom
  have match' := WideReference.fixed_span s s 20 (Nat.le_refl _) lim raw ref [] same
  exact match'.1.trans ((WideReference.span_phase s 20 x p lim good ref [] stage).trans same.1.symm)

theorem endTick20_eq :
    ∀ r : Fin 9, MixedGeo.endTick ⟨7 + r.val, by have := r.isLt; omega⟩ = start20 r := by
  decide +kernel

theorem block20_flatten (d : Bool) (j : Fin 9) :
    (MixedWindow.block20F d j).flatten = nextWindow20 j d ++ leaveP20Red j ∧
    (TickCut.Mixed.block20R d j).flatten = leaveInvP20Red j ++ TickCut.Wide.nextUnwind20 j d := by
  unfold MixedWindow.block20F TickCut.Mixed.block20R nextWindow20 window20 body20 withArchive20 packProg20 archLoad20
    TickCut.Wide.nextUnwind20 TickCut.Wide.unwind20 TickCut.Wide.unbodySelected fromArchive20 packRev20 archRestore20
    prev20
  by_cases h0 : j.val = 0
  · simp only [h0, ↓reduceDIte, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
      and_self]
  · simp only [h0, ↓reduceDIte, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
      and_self]

theorem step20_next_checked (d : Bool) (x : Nat) (good : Bounds x p)
    (j k : Fin 9) (hk : k.val = j.val + 1) :
    Checked (MixedWindow.block20F d j).flatten (TickCut.Mixed.block20R d j).flatten
      (fun s => Ready20 j d x p s ∧ SavedBefore d x p (7 + j.val) s)
      (fun s => Ready20 k d x p s ∧ SavedBefore d x p (7 + j.val + 1) s) := by
  have hj := j.isLt
  rw [(block20_flatten d j).1, (block20_flatten d j).2]
  intro s m ⟨⟨raw, g, sg, pg, ps, pre⟩, hs⟩
  have nums := actualNumbers20 j x p good
  have hist := WideReference20.pulled_history20 j pre.domain
  have inp := readInput (start20 j) x p raw g sg pre.input
  let preS := run (enterP20 j) m s
  let tape := m.drop (measurementCount (enterP20 j))
  let T := Shadow.reduced (sbP20 (start20 j)) 20 (unsigned (start20 j) x p)
  let Z := encode g sg T.u T.v
  have to' : T.v % 2 = 1 := shadow_odd20 (sbP20 (start20 j)) (unsigned (start20 j) x p) nums.small.1 nums.odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum g sg _ _ (by omega)
  have ready := EnterJ20.ready_pending_at j raw s (unsigned (start20 j) x p) g sg m nums.small.1 pre.cut inp hist
  have scr := scratch_raw_clean20 j d raw s m x p good pre.domain _ _ _ Z parity ready.2.1 pre.cut
  have prevOdd : (unsigned (prevTick20 j) x p).v % 2 = 1 := by
    unfold prevTick20; split_ifs with h0
    · exact (LeaveJ7.Admission.actualNumbers MixedWindow.j7 (by decide) (by decide) x p good).odd
    · exact (actualNumbers20 (prev20 j) x p good).odd
  have prevSm : PrevSmall20 j (unsigned (prevTick20 j) x p) := by
    unfold PrevSmall20 prevTick20; split_ifs with h0
    · exact (LeaveJ7.Admission.actualNumbers MixedWindow.j7 (by decide) (by decide) x p good).farSmall
    · exact (actualNumbers20 (prev20 j) x p good).small.1
  have adm := TickCut.Leaf20.admitted20 j d x p good raw s m pre.domain g sg pre.cut inp scr
    (unsigned (prevTick20 j) x p) pg ps (prevCross20 j x p) prevOdd prevSm pre.facts
  have ep := endpoint20_next j k hk d x p good raw s m (m.drop (measurementCount (nextWindow20 j d)))
    pre.domain g sg pre.cut inp scr (unsigned (prevTick20 j) x p) pg ps (prevCross20 j x p) prevOdd prevSm pre.facts
  have hprev_le : prevLen20 j ≤ start20 j := by unfold prevLen20 start20; split_ifs <;> omega
  have carried := WideReference20.stepInput20 (start20 j) (prevLen20 j) (sbP20 (start20 j)) x p hprev_le (by unfold start20; omega)
    good raw (run (nextWindow20 j d) m s) g sg pre.domain pre.input nums.small.1
  have canon := unique_input pre.input (fixed_input (start20 j) x p (by unfold start20; omega) good raw pre.domain)
  have hsk : start20 k = start20 j + 20 := by unfold start20; omega
  have hpk : prev20 k = j := Fin.ext (by simp only [prev20]; omega)
  have hred20 := leaveP20Red_pair j (run (nextWindow20 j d) m s) (unsigned (start20 j) x p) g sg adm.1
  have hph : (run (nextWindow20 j d ++ leaveP20Red j) m s).phase = s.phase := by
    rw [run_append, run_take, hred20.1]
    have cph := ep.1.phase
    rw [eraseSites_phase, pullState_phase] at cph
    have hcp := pre.cut.phase
    rw [eraseSites_phase, pullState_phase] at hcp
    have eph := endRaw_phase20 (start20 j) (prevLen20 j) x p (by unfold start20; omega) good raw
      (run (nextWindow20 j d) m s) pre.domain
    exact cph.trans (eph.trans hcp.symm)
  refine ⟨hph, ⟨?_, ?_⟩, ?_⟩
  · rw [run_append, run_take, hred20.1]
    refine ⟨WideReference20.endRaw (start20 j) (prevLen20 j) 20 raw (run (nextWindow20 j d) m s),
      (flags20 (unsigned (start20 j) x p) g sg).1, (flags20 (unsigned (start20 j) x p) g sg).2, g, sg,
      ⟨hsk ▸ carried.1, by rw [flags20_eq]; exact hsk ▸ carried.2, ep.1, ?_, ?_⟩⟩
    · simp only [PrevPast20, prevTick20, prevCross20, if_neg (show k.val ≠ 0 by omega), hpk]; exact ep.2
    · simp only [prevTick20, if_neg (show k.val ≠ 0 by omega), hpk]; exact canon
  · intro b hb
    rw [run_append, run_take]
    by_cases he : b.val = 7 + j.val
    · have hbeq : b = ⟨7 + j.val, by omega⟩ := Fin.ext he
      rw [hbeq]
      have hrec := selected_receipt20 j d x p good raw s g sg pg ps m pre
      have hp : MixedGeo.bankPorts StockWindowChainP.ExitPorts420 ⟨7 + j.val, by omega⟩ = prevCodePorts20 j := by
        unfold MixedGeo.bankPorts prevCodePorts20
        by_cases h0 : j.val = 0
        · simp only [h0, Nat.add_zero, show ¬ ((7 : Nat) < 7) by decide, ↓reduceDIte, ↓reduceIte]
        · simp only [h0, show ¬ (7 + j.val < 7) by omega, show ¬ (7 + j.val = 7) by omega,
            show 7 + j.val < 17 by omega, ↓reduceDIte, ↓reduceIte]
          congr 1; apply Fin.ext; simp [prev20]; omega
      have hbk : BankKey d x p ⟨7 + j.val, by omega⟩ (run (nextWindow20 j d) m s) := by
        unfold BankKey; rw [hp]; exact hrec
      have hend : MixedGeo.endTick ⟨7 + j.val, by omega⟩ = start20 j := endTick20_eq j
      exact keep_savedKey hbk (fun q hq => keep_leave20 j (MixedGeo.endTick ⟨7 + j.val, by omega⟩)
        (bank_tick_match _).2.2.2.2.1 (by omega) q (bank_cells_mem _ q hq) _ _)
    · have hlt : b.val < 7 + j.val := by omega
      have hend : MixedGeo.endTick b + prevLen20 j ≤ start20 j := by
        have h : ∀ r : Fin 9, ∀ k' : MixedGeo.Bank, k'.val < 7 + r.val → MixedGeo.endTick k' + prevLen20 r ≤ start20 r := by
          decide +kernel
        exact h j b hlt
      exact keep_savedKey (hs b hlt) (fun q hq => by
        have hk := keep_cells_20 j d (MixedGeo.endTick b) (bank_tick_match b).2.2.2.2.1 hend q (bank_cells_mem b q hq) s m
        rw [run_append, run_take] at hk; exact hk)
  · intro t
    rw [run_append, run_take, run_append, run_take,
      hred20.2 _ t, adm.2.2.2.2]

theorem step20_last_checked (d : Bool) (x : Nat) (good : Bounds x p) :
    Checked (MixedWindow.block20F d MixedWindow.k8).flatten (TickCut.Mixed.block20R d MixedWindow.k8).flatten
      (fun s => Ready20 MixedWindow.k8 d x p s ∧ SavedBefore d x p 15 s)
      (fun s => Ready345 d x p s ∧ SavedBefore d x p 16 s) := by
  rw [(block20_flatten d MixedWindow.k8).1, (block20_flatten d MixedWindow.k8).2]
  intro s m ⟨⟨raw, g, sg, pg, ps, pre⟩, hs⟩
  have hs325 : start20 MixedWindow.k8 = 325 := rfl
  have hdom325 : Domain 325 x p raw := hs325 ▸ pre.domain
  have hinp325 : InputAt 325 (signedAt 325 x p g sg) raw := hs325 ▸ pre.input
  have hcut325 := pre.cut
  rw [hs325] at hcut325
  have nums := actualNumbers20 MixedWindow.k8 x p good
  have hnums_sm : Shadow7.SmallIfFar (sbP20 325) 20 (unsigned 325 x p) := hs325 ▸ nums.small.1
  have hnums_odd : (unsigned 325 x p).v % 2 = 1 := hs325 ▸ nums.odd
  have hist := WideReference20.pulled_history20 MixedWindow.k8 pre.domain
  have inp := readInput 325 x p raw g sg hinp325
  let preS := run (enterP20 MixedWindow.k8) m s
  let tape := m.drop (measurementCount (enterP20 MixedWindow.k8))
  let T := Shadow.reduced (sbP20 325) 20 (unsigned 325 x p)
  let Z := encode g sg T.u T.v
  have to' : T.v % 2 = 1 := shadow_odd20 (sbP20 325) (unsigned 325 x p) hnums_sm hnums_odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum g sg _ _ (by omega)
  have ready := EnterJ20.ready_pending_at MixedWindow.k8 raw s (unsigned (start20 MixedWindow.k8) x p) g sg m nums.small.1 pre.cut (hs325.symm ▸ inp) hist
  have scr := scratch_raw_clean20 MixedWindow.k8 d raw s m x p good pre.domain _ _ _ Z parity (by simpa only [hs325] using ready.2.1) pre.cut
  have hpt305 : prevTick20 MixedWindow.k8 = start20 (prev20 MixedWindow.k8) := rfl
  have prevOdd : (unsigned (prevTick20 MixedWindow.k8) x p).v % 2 = 1 :=
    hpt305.symm ▸ (actualNumbers20 (prev20 MixedWindow.k8) x p good).odd
  have prevSm : PrevSmall20 MixedWindow.k8 (unsigned (prevTick20 MixedWindow.k8) x p) :=
    hpt305.symm ▸ (actualNumbers20 (prev20 MixedWindow.k8) x p good).small.1
  have adm := TickCut.Leaf20.admitted20 MixedWindow.k8 d x p good raw s m pre.domain g sg pre.cut (hs325.symm ▸ inp) scr
    (unsigned (prevTick20 MixedWindow.k8) x p) pg ps (prevCross20 MixedWindow.k8 x p) prevOdd prevSm pre.facts
  have ep := endpoint20_reentry d x p good raw s m (m.drop (measurementCount (nextWindow20 MixedWindow.k8 d)))
    hdom325 g sg hcut325 inp scr (unsigned (prevTick20 MixedWindow.k8) x p) pg ps (prevCross20 MixedWindow.k8 x p) prevOdd prevSm pre.facts
  have carried := WideReference20.stepInput20 325 20 (sbP20 325) x p (by decide) (by decide)
    good raw (run (nextWindow20 MixedWindow.k8 d) m s) g sg hdom325 hinp325 hnums_sm
  have canon := unique_input hinp325 (fixed_input 325 x p (by decide) good raw hdom325)
  have hred20 := leaveP20Red_pair MixedWindow.k8 (run (nextWindow20 MixedWindow.k8 d) m s) (unsigned (start20 MixedWindow.k8) x p) g sg adm.1
  have hph : (run (nextWindow20 MixedWindow.k8 d ++ leaveP20Red MixedWindow.k8) m s).phase = s.phase := by
    rw [run_append, run_take, hred20.1]
    have cph := ep.1.phase
    rw [eraseSites_phase, pullState_phase] at cph
    have hcp := hcut325.phase
    rw [eraseSites_phase, pullState_phase] at hcp
    have eph := endRaw_phase20 325 20 x p (by decide) good raw
      (run (nextWindow20 MixedWindow.k8 d) m s) hdom325
    exact cph.trans (eph.trans hcp.symm)
  refine ⟨hph, ⟨?_, ?_⟩, ?_⟩
  · rw [run_append, run_take, hred20.1]
    have h345 : (325 : Nat) + 20 = 345 := rfl
    exact ⟨WideReference20.endRaw 325 20 20 raw (run (nextWindow20 MixedWindow.k8 d) m s),
      (flags20 (unsigned 325 x p) g sg).1, (flags20 (unsigned 325 x p) g sg).2, g, sg,
      ⟨h345 ▸ carried.1, by rw [← h345, flags20_eq]; exact carried.2, ep.1, ep.2, canon⟩⟩
  · intro b hb
    rw [run_append, run_take]
    by_cases h15 : b.val = 15
    · have hbeq : b = ⟨15, by decide⟩ := Fin.ext h15
      subst hbeq
      have hrec := selected_receipt20 MixedWindow.k8 d x p good raw s g sg pg ps m pre
      have hp : MixedGeo.bankPorts StockWindowChainP.ExitPorts420 ⟨15, by decide⟩ = prevCodePorts20 MixedWindow.k8 := by
        unfold MixedGeo.bankPorts prevCodePorts20
        simp only [show ¬ ((15 : Nat) < 7) by decide, show ¬ ((15 : Nat) = 7) by decide,
          show (15 : Nat) < 17 by decide, show MixedWindow.k8.val ≠ 0 by decide, ↓reduceDIte, ↓reduceIte]
        rfl
      have hbk : BankKey d x p ⟨15, by decide⟩ (run (nextWindow20 MixedWindow.k8 d) m s) := by
        unfold BankKey; rw [hp]; exact hrec
      exact keep_savedKey hbk (fun q hq => keep_leave20 MixedWindow.k8 325 (by decide) (by decide) q (bank_cells_mem ⟨15, by decide⟩ q hq) _ _)
    · have hlt : b.val < 15 := by omega
      have hend : MixedGeo.endTick b + prevLen20 MixedWindow.k8 ≤ start20 MixedWindow.k8 := by
        have h : ∀ k' : MixedGeo.Bank, k'.val < 15 → MixedGeo.endTick k' + prevLen20 MixedWindow.k8 ≤ start20 MixedWindow.k8 := by
          decide +kernel
        exact h b hlt
      exact keep_savedKey (hs b hlt) (fun q hq => by
        have hk := keep_cells_20 MixedWindow.k8 d (MixedGeo.endTick b) (bank_tick_match b).2.2.2.2.1 hend q (bank_cells_mem b q hq) s m
        rw [run_append, run_take] at hk; exact hk)
  · intro t
    rw [run_append, run_take, run_append, run_take,
      hred20.2 _ t, adm.2.2.2.2]

theorem chunk4_checked (d : Bool) (x : Nat) (good : Bounds x p) :
    Checked ((List.finRange 9).flatMap (MixedWindow.block20F d)).flatten
      ((List.finRange 9).reverse.flatMap (TickCut.Mixed.block20R d)).flatten
      (fun s => Ready20 ⟨0, by decide⟩ d x p s ∧ SavedBefore d x p 7 s)
      (fun s => Ready345 d x p s ∧ SavedBefore d x p 16 s) := by
  have c := composition (step20_next_checked d x good ⟨0, by decide⟩ ⟨1, by decide⟩ rfl)
    (composition (step20_next_checked d x good ⟨1, by decide⟩ ⟨2, by decide⟩ rfl)
    (composition (step20_next_checked d x good ⟨2, by decide⟩ ⟨3, by decide⟩ rfl)
    (composition (step20_next_checked d x good ⟨3, by decide⟩ ⟨4, by decide⟩ rfl)
    (composition (step20_next_checked d x good ⟨4, by decide⟩ ⟨5, by decide⟩ rfl)
    (composition (step20_next_checked d x good ⟨5, by decide⟩ ⟨6, by decide⟩ rfl)
    (composition (step20_next_checked d x good ⟨6, by decide⟩ ⟨7, by decide⟩ rfl)
    (composition (step20_next_checked d x good ⟨7, by decide⟩ ⟨8, by decide⟩ rfl)
      (step20_last_checked d x good))))))))
  have hfr : List.finRange 9 =
      [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
       ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩] := by decide
  rw [hfr]
  simpa only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatten_append, List.append_assoc] using c

theorem chunk5_checked (d : Bool) (x : Nat) (good : Bounds x p) :
    Checked
      ([Shadow7.enterP MixedWindow.j20, Shadow7.routed MixedWindow.j20 0 1,
        MixedWindow.packW d 345 330, MixedWindow.packW d 345 335, archiveLoadP20 MixedWindow.k8 d,
        Shadow7.routed MixedWindow.j20 1 14, CRTBarrel.leave MixedWindow.j20]).flatten
      ([CRTBarrel.unleave MixedWindow.j20, TickCut.Hosted.unroutedHigh MixedWindow.j20 1 14,
        archiveRestoreP20 MixedWindow.k8 d, MixedWindow.unpackW d 345 335, MixedWindow.unpackW d 345 330,
        Shadow7.unrouted MixedWindow.j20 0 1, Shadow7.enterInvP MixedWindow.j20]).flatten
      (fun s => Ready345 d x p s ∧ SavedBefore d x p 16 s)
      (fun s => ReadyW d x p 360 s ∧ SavedBefore d x p 17 s) := by
  have hfl : ([Shadow7.enterP MixedWindow.j20, Shadow7.routed MixedWindow.j20 0 1,
      MixedWindow.packW d 345 330, MixedWindow.packW d 345 335, archiveLoadP20 MixedWindow.k8 d,
      Shadow7.routed MixedWindow.j20 1 14, CRTBarrel.leave MixedWindow.j20]).flatten =
      nextWindow345 d ++ CRTBarrel.leave MixedWindow.j20 := by
    simp only [nextWindow345, window345, Shadow7.body, withArchive345, packProg345,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  have hrl : ([CRTBarrel.unleave MixedWindow.j20, TickCut.Hosted.unroutedHigh MixedWindow.j20 1 14,
      archiveRestoreP20 MixedWindow.k8 d, MixedWindow.unpackW d 345 335, MixedWindow.unpackW d 345 330,
      Shadow7.unrouted MixedWindow.j20 0 1, Shadow7.enterInvP MixedWindow.j20]).flatten =
      CRTBarrel.unleave MixedWindow.j20 ++ TickCut.Reentry20.nextUnwind345 d := by
    simp only [TickCut.Reentry20.nextUnwind345, TickCut.Reentry20.unwind345, TickCut.Tail.unbodySelected,
      TickCut.Tail.selected14_eq, TickCut.Tail.sel01, fromArchive345, packRev345,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [hfl, hrl]
  intro s m ⟨⟨raw, g, sg, pg, ps, pre⟩, hs⟩
  have nums := LeaveJ7.Admission.actualNumbers MixedWindow.j20 (by decide) (by decide) x p good
  have inp := readInput 345 x p raw g sg pre.input
  have ep := endpoint345 d x p good raw s m (m.drop (measurementCount (nextWindow345 d)))
    pre.domain g sg pre.cut inp pg ps _ pre.facts
  have domP := rawPack325_domain d x p raw pre.domain
  have inpP := rawPack325_input d raw _ pre.input
  have carried := stepInput_gen_shadow7 345 (Shadow7.sbP 345) x p (by decide) (by decide) good (rawPack325 d raw)
    (run (nextWindow345 d) m s) g sg domP inpP nums.farSmall
  have canon := unique_input pre.input (fixed_input 345 x p (by decide) good raw pre.domain)
  refine ⟨by rw [run_append, run_take]; exact ep.1, ⟨?_, ?_⟩, ?_⟩
  · rw [run_append, run_take]
    exact ⟨⟨21, by decide⟩, rfl, WideReference.endRaw 345 (rawPack325 d raw) (run (nextWindow345 d) m s),
      (LeaveJ7.Admission.flags (unsigned 345 x p) g sg).1,
      (LeaveJ7.Admission.flags (unsigned 345 x p) g sg).2, g, sg,
      ⟨carried.1, by rw [flags15_eq]; exact carried.2, ep.2.1, ep.2.2.1, canon⟩⟩
  · intro b hb
    by_cases h16 : b.val = 16
    · have hbeq : b = ⟨16, by decide⟩ := Fin.ext h16
      subst hbeq
      rw [run_append, run_take]
      have hrec := selected_receipt345 d x p good raw s m pre.domain g sg pre.cut inp pg ps pre.pastCanonical pre.facts
      have hbk : BankKey d x p ⟨16, by decide⟩ (run (nextWindow345 d) m s) := by
        unfold BankKey MixedGeo.bankPorts mixedKey
        simp only [show ¬ ((16 : Nat) < 7) by decide, show ¬ ((16 : Nat) = 7) by decide,
          show (16 : Nat) < 17 by decide, ↓reduceDIte]
        exact hrec
      exact keep_savedKey hbk (fun q hq => CRTWindow.leave_keeps MixedWindow.j20 (by decide) (by decide) q (by
        have c := bank_range ⟨16, by decide⟩ q hq
        unfold Shadow7.leaveBox2 Shadow7.a0P Shadow7.b0P Shadow7.sbP railP
        rw [show start MixedWindow.j20 = 345 from rfl, show MixedGeo.endTick ⟨16, by decide⟩ = 345 by decide] at *
        simp only [Wire] at *; split_ifs <;> omega) _ _)
    · have hlt : b.val < 16 := by omega
      have hend : MixedGeo.endTick b ≤ 325 := by
        have h : ∀ k' : MixedGeo.Bank, k'.val < 16 → MixedGeo.endTick k' ≤ 325 := by decide +kernel
        exact h b hlt
      exact keep_savedKey (hs b hlt) (fun q hq => keep_cells_345 d (MixedGeo.endTick b)
        (bank_tick_match b).2.2.2.2.1 hend q (bank_cells_mem b q hq) s m)
  · intro t
    rw [run_append, run_take, run_append, run_take, ep.2.2.2.1 t, ep.2.2.2.2]

theorem chunk6_checked (d : Bool) (x : Nat) (good : Bounds x p) :
    Checked (MixedWindow.suffixPairs.flatMap fun p => MixedWindow.block15F d p.1 p.2).flatten
      (MixedWindow.suffixPairs.reverse.flatMap fun p => TickCut.Mixed.block15R d p.1 p.2).flatten
      (fun s => ReadyW d x p 360 s ∧ SavedBefore d x p 17 s)
      (fun s => ReadyW d x p 420 s ∧ SavedBefore d x p 21 s) := by
  have mk (r : Nat) (hr : r < 4) :=
    chunk15_step d x good ⟨20 + r, by omega⟩ ⟨21 + r, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
      (17 + r) ⟨17 + r, by omega⟩ rfl
      (by unfold MixedGeo.bankPorts
          rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_pos (by dsimp; omega)]
          congr 1; apply Fin.ext; dsimp; omega)
      (by unfold mixedKey
          rw [dif_neg (by dsimp; omega), dif_neg (by dsimp; omega), dif_neg (by dsimp; omega)]
          have hfe : (⟨(⟨17 + r, by omega⟩ : MixedGeo.Bank).val + 3, by dsimp; omega⟩ : Fin 26) = ⟨20 + r, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [hfe])
      (fun b hb => by
        have h : ∀ k : MixedGeo.Bank, ∀ m : Nat, m < 4 → k.val < 17 + m → MixedGeo.endTick k + 15 ≤ 45 + 15 * (21 + m) := by
          decide +kernel
        exact h b r hr hb)
  have c := composition (mk 0 (by decide)) (composition (mk 1 (by decide))
    (composition (mk 2 (by decide)) (mk 3 (by decide))))
  simpa only [MixedWindow.suffixPairs, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatten_append, List.append_assoc] using c

theorem chunk7_checked (d : Bool) (x : Nat) (good : Bounds x p) :
    Checked
      ([Shadow7.parkP 420, Shadow7.portalInvP 420, MixedWindow.tickW 420, MixedWindow.packW d 420 410,
        Shadow7.exitLoadP 420 d]).flatten
      ([Shadow7.exitRestoreP 420 d, MixedWindow.unpackW d 420 410, MixedWindow.recvW 420,
        Shadow7.portalP 420, Shadow7.parkInvP 420]).flatten
      (fun s => ReadyW d x p 420 s ∧ SavedBefore d x p 21 s)
      (mixedFinal StockWindowChainP.ExitPorts420 d x p) := by
  have hfe : ([Shadow7.parkP 420, Shadow7.portalInvP 420, MixedWindow.tickW 420, MixedWindow.packW d 420 410,
      Shadow7.exitLoadP 420 d]).flatten = (exitF CRTBarrel.params d 420).flatten := by
    simp only [exitF, CRTBarrel.params, Shadow7.params, ofParts, MixedWindow.tickW, MixedWindow.packW,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  have hre : ([Shadow7.exitRestoreP 420 d, MixedWindow.unpackW d 420 410, MixedWindow.recvW 420,
      Shadow7.portalP 420, Shadow7.parkInvP 420]).flatten = (exitR CRTBarrel.params d 420).flatten := by
    simp only [exitR, CRTBarrel.params, Shadow7.params, ofParts, MixedWindow.recvW, MixedWindow.unpackW,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [hfe, hre]
  intro s m ⟨hr, hs⟩
  have e := StockWindowW7.exitLeaves420.step d x good s m hr
  refine ⟨e.1, fun b => ?_, e.2.2⟩
  by_cases h21 : b.val = 21
  · have hbeq : b = ⟨21, by decide⟩ := Fin.ext h21
    subst hbeq
    have fk := StockWindowChainP.finalKey420 d x good s m hr
    unfold MixedGeo.bankPorts mixedKey
    simp only [show ¬ ((21 : Nat) < 7) by decide, show ¬ ((21 : Nat) = 7) by decide,
      show ¬ ((21 : Nat) < 17) by decide, show ¬ ((21 : Nat) < 21) by decide, ↓reduceDIte]
    exact fk
  · have hlt : b.val < 21 := by have := b.isLt; omega
    have hend : MixedGeo.endTick b ≤ 405 := by
      have h : ∀ k' : MixedGeo.Bank, k'.val < 21 → MixedGeo.endTick k' ≤ 405 := by decide +kernel
      exact h b hlt
    exact keep_savedKey (hs b hlt) (fun q hq => keep_cells_exit420 d (MixedGeo.endTick b)
      (bank_tick_match b).2.2.2.2.1 hend q (bank_cells_mem b q hq) s m)

/-- End-to-end mixed 15/20-tick strong chain: phase preservation, all 22 saved archive keys,
and exact roundtrip under `MixedWindow.reverseMixed d`. -/
theorem strong (d : Bool) (x : Nat) (good : Bounds x p) (raw : State) (m : List Bool)
    (stage : Rolling1588.Integer.Stage base d x p 45 raw.basis) :
    let start0 := pullState (OB5.sig 44) raw
    let out := run (MixedWindow.forwardMixed d) m start0
    out.phase = raw.phase ∧
    mixedFinal StockWindowChainP.ExitPorts420 d x p out ∧
    ∀ n, run (TickCut.Mixed.reverseUncut d) n out = start0 := by
  have all := composition (chunk1_checked d x good)
    (composition (chunk2_checked d x good)
    (composition (chunk3_checked d x good)
    (composition (chunk4_checked d x good)
    (composition (chunk5_checked d x good)
    (composition (chunk6_checked d x good)
      (chunk7_checked d x good))))))
  have hf : MixedWindow.forwardMixed d =
      ([Shadow7.portalP 45, Shadow7.enterP MixedWindow.j0, Shadow7.routed MixedWindow.j0 0 1,
        MixedWindow.packW d 45 45, Shadow7.routed MixedWindow.j0 1 14, CRTBarrel.leave MixedWindow.j0]).flatten ++
      ((MixedWindow.prefixPairs.flatMap fun p => MixedWindow.block15F d p.1 p.2).flatten ++
      (([Shadow7.enterP MixedWindow.j7, Shadow7.routed MixedWindow.j7 0 1, MixedWindow.packW d 150 140,
        Shadow7.archiveLoadP MixedWindow.j6 d, Shadow7.routed MixedWindow.j7 1 14, leave150To20Red]).flatten ++
      (((List.finRange 9).flatMap (MixedWindow.block20F d)).flatten ++
      (([Shadow7.enterP MixedWindow.j20, Shadow7.routed MixedWindow.j20 0 1,
        MixedWindow.packW d 345 330, MixedWindow.packW d 345 335, archiveLoadP20 MixedWindow.k8 d,
        Shadow7.routed MixedWindow.j20 1 14, CRTBarrel.leave MixedWindow.j20]).flatten ++
      ((MixedWindow.suffixPairs.flatMap fun p => MixedWindow.block15F d p.1 p.2).flatten ++
      ([Shadow7.parkP 420, Shadow7.portalInvP 420, MixedWindow.tickW 420, MixedWindow.packW d 420 410,
        Shadow7.exitLoadP 420 d]).flatten))))) := by
    simp only [MixedWindow.forwardMixed, MixedWindow.forwardL, List.flatten_append, List.append_assoc]
  have hr : TickCut.Mixed.reverseUncut d =
      (((((([Shadow7.exitRestoreP 420 d, MixedWindow.unpackW d 420 410, MixedWindow.recvW 420,
        Shadow7.portalP 420, Shadow7.parkInvP 420]).flatten ++
      (MixedWindow.suffixPairs.reverse.flatMap fun p => TickCut.Mixed.block15R d p.1 p.2).flatten) ++
      ([CRTBarrel.unleave MixedWindow.j20, TickCut.Hosted.unroutedHigh MixedWindow.j20 1 14,
        archiveRestoreP20 MixedWindow.k8 d, MixedWindow.unpackW d 345 335, MixedWindow.unpackW d 345 330,
        Shadow7.unrouted MixedWindow.j20 0 1, Shadow7.enterInvP MixedWindow.j20]).flatten) ++
      ((List.finRange 9).reverse.flatMap (TickCut.Mixed.block20R d)).flatten) ++
      ([leaveInv150To20Red, TickCut.Hosted.unroutedHigh MixedWindow.j7 1 14, Shadow7.archiveRestoreP MixedWindow.j6 d,
        MixedWindow.unpackW d 150 140, Shadow7.unrouted MixedWindow.j7 0 1, Shadow7.enterInvP MixedWindow.j7]).flatten) ++
      (MixedWindow.prefixPairs.reverse.flatMap fun p => TickCut.Mixed.block15R d p.1 p.2).flatten) ++
      ([CRTBarrel.unleave MixedWindow.j0, TickCut.Hosted.unroutedHigh MixedWindow.j0 1 14,
        MixedWindow.unpackW d 45 45, Shadow7.unrouted MixedWindow.j0 0 1,
        Shadow7.enterInvP MixedWindow.j0, Shadow7.portalInvP 45]).flatten := by
    simp only [TickCut.Mixed.reverseUncut, TickCut.Mixed.reverseL, List.flatten_append, List.append_assoc]
  rw [hf, hr]
  exact all (pullState (OB5.sig 44) raw) m ⟨raw, stage, rfl⟩

end ECDSAAdd.Entrant.StairPacket.Shadow20.MixedChain
end
-- ==== end Shadow7Wide20Chain ====


-- ==== begin Shadow7Wide20Ord ====
section

/-!
# Mixed 15/20-Tick Ordinary Chain & 22-Bank Stock Comparison API (`Shadow7Wide20Ord`)

1. `MixedArchiveReference`: `ordinary d := StockGroupsW.batch 45 d MixedGeo.plain` and
   `common d raw := pullState (OB5.sig 420) (eraseSites MixedGeo.holes (run (ordinary d) [] (run (span 45 376) [] raw)))`.
2. `MixedOrdinary.wiresMixed`: proves `MixedWindow.forwardMixed d` agrees with
   `MixedArchiveReference.common d raw` off `MixedGeo.archives` (`352` archive cells).
3. `MixedBaseline.comparison`, `MixedArchiveBanks.Paired`, `MixedRowVector.binding`,
   `MixedNativeCompare.normalized`: drop-in 22-bank stock comparison API for `Main.lean`.
-/

namespace ECDSAAdd.Entrant.StairPacket.Shadow20.MixedOrd

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Secp256k1
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.ArchivePortAction
open ECDSAAdd.Entrant.StairPacket.ArchiveStockRows
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.ArchiveHistoryCompare
open ECDSAAdd.Entrant.StairPacket.StockWindowTicket
open ECDSAAdd.Entrant.StairPacket.WindowFold
open ECDSAAdd.Entrant.StairPacket.StockCanonicalRow
open ECDSAAdd.Entrant.StairPacket.StockWindowW7
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.NativeJ20
open ECDSAAdd.Entrant.StairPacket.Shadow20.LeaveCut20
open ECDSAAdd.Entrant.StairPacket.Shadow20.Trans150
open ECDSAAdd.Entrant.StairPacket.Shadow20.Reentry345
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedChain
open SkywalkRails

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

attribute [local irreducible] run Shadow7.portalP Shadow7.portalInvP Shadow7.parkP Shadow7.parkInvP
  Shadow7.enterP Shadow7.enterInvP Shadow7.routed Shadow7.unrouted
  Shadow7.archiveLoadP Shadow7.archiveRestoreP Shadow7.exitLoadP Shadow7.exitRestoreP
  CRTBarrel.leave CRTBarrel.unleave leave150To20 leaveInv150To20 leave150To20Red leaveInv150To20Red
  enterP20 enterInvP20 routed20 unrouted20 leaveP20 leaveInvP20 leaveP20Red leaveInvP20Red
  archiveLoadP20 archiveRestoreP20 archiveLoad150To20 archiveRestore150To20

/-! ### Section 1: `MixedArchiveReference` & Generalized Ordinary State `OrdInv` -/

def ordinary (d : Bool) : Program :=
  StockGroupsW.batch 45 d MixedGeo.plain

def common (d : Bool) (raw : State) : State :=
  pullState (OB5.sig 420) (eraseSites MixedGeo.holes (run (ordinary d) [] (run (span 45 376) [] raw)))

/-- Banks `0..n-1` masked cells. -/
def bankMask (n : Nat) : List Wire :=
  ((List.finRange 22).take n).flatMap fun b => MixedGeo.cells10 (MixedGeo.endTick b - 10)

/-- Banks `0..n-1` erased holes. -/
def bankHoles (n : Nat) : List Wire :=
  ((List.finRange 22).take n).flatMap fun b =>
    [base (1028 + (MixedGeo.endTick b - 8)), base (1028 + (MixedGeo.endTick b - 6)),
     base (1028 + (MixedGeo.endTick b - 3)), base (1028 + (MixedGeo.endTick b - 1))]

/-- Plain groups encoded before tick `t`. -/
def groupProg (d : Bool) (gs : List Nat) : Program :=
  StockGroupsW.batch 45 d gs

theorem groupProg_append (d : Bool) (a b : List Nat) :
    groupProg d (a ++ b) = groupProg d a ++ groupProg d b :=
  OrdinaryChainG.batch_append 45 d a b

theorem groupProg_singleton (d : Bool) (i : Nat) :
    groupProg d [i] = Rolling1588.encodeAt base d (40 + 5 * i) := by
  simp only [groupProg, StockGroupsW.batch, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    StockGroupsW.one, StockWindowGeo.gstart]

theorem bankMask_succ (b : MixedGeo.Bank) :
    bankMask (b.val + 1) = bankMask b.val ++ MixedGeo.cells10 (MixedGeo.endTick b - 10) := by
  have hb := b.isLt
  have ht : (List.finRange 22).take (b.val + 1) = (List.finRange 22).take b.val ++ [b] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hb]), Option.toList_some, List.getElem_finRange]
    simp only [Fin.cast_mk, Fin.eta, Fin.cast_eq_self]
  simp only [bankMask, ht, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem bankHoles_succ (b : MixedGeo.Bank) :
    bankHoles (b.val + 1) = bankHoles b.val ++
      [base (1028 + (MixedGeo.endTick b - 8)), base (1028 + (MixedGeo.endTick b - 6)),
       base (1028 + (MixedGeo.endTick b - 3)), base (1028 + (MixedGeo.endTick b - 1))] := by
  have hb := b.isLt
  have ht : (List.finRange 22).take (b.val + 1) = (List.finRange 22).take b.val ++ [b] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hb]), Option.toList_some, List.getElem_finRange]
    simp only [Fin.cast_mk, Fin.eta, Fin.cast_eq_self]
  simp only [bankHoles, ht, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem bankMask_cells (n : Nat) (bound : Nat)
    (hb : ∀ b : MixedGeo.Bank, b.val < n → MixedGeo.endTick b ≤ bound) :
    ∀ q ∈ bankMask n, ∃ r, r < bound ∧ (q = base r ∨ q = base (1028 + r)) := by
  intro q hq
  simp only [bankMask, List.mem_flatMap] at hq
  obtain ⟨b, hbt, hcq⟩ := hq
  have hblt : b.val < n := by
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hbt
    have hlen : ((List.finRange 22).take n).length = min n 22 := by simp
    have hin : i < n := by rw [hlen] at hi; omega
    rw [List.getElem_take, List.getElem_finRange] at eq
    rw [← eq]; exact hin
  have hbe := hb b hblt
  simp only [MixedGeo.cells10, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false] at hcq
  obtain ⟨r, ⟨r1, r2⟩, e⟩ := hcq
  have hge : 10 ≤ MixedGeo.endTick b := by
    have : ∀ k : MixedGeo.Bank, 60 ≤ MixedGeo.endTick k := by decide +kernel
    have := this b; omega
  exact ⟨r, by omega, e⟩

theorem bankHoles_cells (n : Nat) (bound : Nat)
    (hb : ∀ b : MixedGeo.Bank, b.val < n → MixedGeo.endTick b ≤ bound) :
    ∀ q ∈ bankHoles n, ∃ r, 50 ≤ r ∧ r < bound ∧ q = base (1028 + r) := by
  intro q hq
  simp only [bankHoles, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hq
  obtain ⟨b, hbt, e⟩ := hq
  have hblt : b.val < n := by
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hbt
    have hlen : ((List.finRange 22).take n).length = min n 22 := by simp
    have hin : i < n := by rw [hlen] at hi; omega
    rw [List.getElem_take, List.getElem_finRange] at eq
    rw [← eq]; exact hin
  have hbe := hb b hblt
  have hge : 60 ≤ MixedGeo.endTick b := by
    have : ∀ k : MixedGeo.Bank, 60 ≤ MixedGeo.endTick k := by decide +kernel
    exact this b
  rcases e with rfl | rfl | rfl | rfl
  · exact ⟨MixedGeo.endTick b - 8, by omega, by omega, rfl⟩
  · exact ⟨MixedGeo.endTick b - 6, by omega, by omega, rfl⟩
  · exact ⟨MixedGeo.endTick b - 3, by omega, by omega, rfl⟩
  · exact ⟨MixedGeo.endTick b - 1, by omega, by omega, rfl⟩

theorem groupProg_cells (d : Bool) (gs : List Nat) (bound : Nat)
    (hg : ∀ i ∈ gs, 40 + 5 * i + 5 ≤ bound) :
    ∀ q ∈ wires (groupProg d gs), ∃ r, r < bound ∧ (q = base r ∨ q = base (1028 + r)) := by
  induction gs with
  | nil => intro q h; simp [groupProg, StockGroupsW.batch, wires] at h
  | cons i gs ih =>
    intro q h
    change q ∈ wires (Rolling1588.encodeAt base d (40 + 5 * i) ++ groupProg d gs) at h
    rw [wires_append, Finset.mem_union] at h
    rcases h with h | h
    · obtain ⟨r, r1, r2, e⟩ := OrdinaryChainW.encode_cells d (40 + 5 * i) q h
      have hi := hg i List.mem_cons_self
      exact ⟨r, by omega, e⟩
    · exact ih (fun j hj => hg j (List.mem_cons_of_mem _ hj)) q h

/-- Generic ordinary-chain extension step of arbitrary tick length `len`, adding bank `b` (or none)
and plain groups `newGs`. -/
theorem extend_step (d : Bool) (t len : Nat) (h45 : 45 ≤ t) (hlim : t + len ≤ 512)
    (mask addedMask : List Wire) (oldGs newGs : List Nat) (raw initial out : State)
    (old : Except mask raw (run (groupProg d oldGs) [] (run (span 45 (t - 45)) [] initial)))
    (step : Except addedMask out (run (groupProg d newGs) [] (run (span t len) [] raw)))
    (hmask : ∀ q ∈ mask, ∃ r, r + 2 ≤ t ∧ (q = base r ∨ q = base (1028 + r)))
    (hprog : ∀ q ∈ wires (groupProg d oldGs), ∃ r, r + 2 ≤ t ∧ (q = base r ∨ q = base (1028 + r)))
    (havoid : ∀ q ∈ mask, q ∉ wires (groupProg d newGs)) :
    Except (mask ++ addedMask) out
      (run (groupProg d (oldGs ++ newGs)) [] (run (span 45 (t + len - 45)) [] initial)) := by
  have h := extend t len hlim mask addedMask (groupProg d oldGs) (groupProg d newGs)
    raw (run (span 45 (t - 45)) [] initial) out old step
    (fun q hq => by obtain ⟨r, hr, e⟩ := hmask q hq; exact ⟨r, hr, e⟩)
    (fun q hq => by obtain ⟨r, hr, e⟩ := hprog q hq; exact ⟨r, hr, e⟩)
    havoid
  rw [groupProg_append]
  have hsp : run (span 45 (t + len - 45)) [] initial =
      run (span t len) [] (run (span 45 (t - 45)) [] initial) := by
    rw [show t + len - 45 = (t - 45) + len by omega, spanAppend 45 (t - 45) len,
      show 45 + (t - 45) = t by omega, run_append, run_take, List.drop_nil]
  rw [hsp]
  exact h

theorem carry20_holes (s prevLen : Nat) (hprev1 : 1 ≤ prevLen) (hprev : prevLen ≤ s) (hs : s + 19 ≤ 511)
    (holes : List Wire) (hcells : ∀ q ∈ holes, ∃ r, r + prevLen < s ∧ q = base (1028 + r))
    (raw history : State) (clear : ∀ q ∈ holes, raw.basis q = false) :
    ∀ q ∈ holes, (WideReference20.endRaw s prevLen 20 raw history).basis q = false := by
  intro q hq
  obtain ⟨r, hr, rfl⟩ := hcells q hq
  have hoff : base (1028 + r) ∉ WideReference20.oldSites s prevLen := by
    intro hit
    obtain ⟨r', r1, r2, e | e⟩ := WideReference20.old_cell hit <;> simp only [base, Wire] at e <;> omega
  rw [WideReference20.endRaw_outside (by omega) raw history _ hoff,
    run_preserves_outside (span s 20) [] raw _ (pastOffSpan s 20 _ (by omega) ⟨r, by omega, Or.inr rfl⟩)]
  exact clear _ hq

/-! ### Section 2: Ordinary Step for 20-Tick Blocks & Re-Entry `j20` -/

theorem packW_eq_local (s t : Nat) (hs : s ≤ 511) (ht1 : t ≠ 5) (ht2 : History5.packDue t = true) (d : Bool) :
    MixedWindow.packW d s t = Rolling1588.codeEncodeAt d (hist20 s (t - 5)) := by
  have h1 : Rolling1588.packAtTick d t = Rolling1588.encodeAt base d (t - 5) := by
    simp only [Rolling1588.packAtTick, Rolling1588.Integer.packFirst, if_neg ht1,
      History5.packAfter, ht2, ↓reduceIte]; rfl
  rw [MixedWindow.packW, h1, Rolling1588.encodeAt, Rolling1588.codeEncodeAt,
    Rolling1588.codeEncodeAt, renameProgram_comp]
  apply renameProgram_congr_support
  intro q hq
  have lt : q < 10 := Finset.mem_range.mp ((Rolling1588.code_support d).1 ▸ hq)
  simp only [Function.comp, MeasuredCodec5.label, dif_pos lt, hist20]

attribute [local irreducible] Rolling1588.packAtTick Rolling1588.unpackAtTick measurementCount

theorem hist20_inj_local (s t : Nat) (hs : s ≤ 511) (ht : t + 5 ≤ 1028) :
    Function.Injective (hist20 s t) := by
  intro a b eq
  have inv := OB5.sig_invol s hs
  have e := congrArg (OB5.sig s) eq
  simp only [hist20, inv, History5.historyMap, History5.historyId, base] at e
  have ha := a.isLt; have hb := b.isLt
  apply Fin.ext
  split at e <;> split at e <;> simp only [Wire] at * <;> omega

theorem hist20_geom : ∀ j : Fin 9, ∀ t : Nat,
    ((j.val = 0 ∧ t = 150) ∨ (1 ≤ j.val ∧ (t = start20 j - 20 ∨ t = start20 j - 15))) →
    ∀ i : Fin 10,
      OB5.sig (start20 j - 1) (hist20 (start20 j) t i) = History5.historyMap base t i ∧
      OB5.sig (start20 j + 19) (hist20 (start20 j) t i) = History5.historyMap base t i ∧
      oldRange (start20 j + 1) (windowNet20 j (hist20 (start20 j) t i)) ∧
      hist20 (start20 j) t i ∉ EnterJ20.pending j ∧
      hist20 (start20 j) t i ≠ EnterJ20.flagN j ∧
      hist20 (start20 j) t i ≠ EnterJ20.flagF j ∧
      hist20 (start20 j) t i ≠ EnterJ20.flagU j ∧
      hist20 (start20 j) t i ∉ RailPair.sites (EnterJ20.upperPairs j) ∧
      hist20 (start20 j) t i ∉ prevRawPortsList20 j ∧
      hist20 (start20 j) t i ∉ EnterJ20.ports j ∧
      (windowNet20 j (hist20 (start20 j) t i) = start20 j + 15 ∨
        ¬(windowNet20 j (hist20 (start20 j) t i) = start20 j + 1044 ∨
          start20 j + 16 ≤ windowNet20 j (hist20 (start20 j) t i) ∧
            windowNet20 j (hist20 (start20 j) t i) ≤ start20 j + sbP20 (start20 j) + 39 ∨
          786 ≤ windowNet20 j (hist20 (start20 j) t i) ∧
            windowNet20 j (hist20 (start20 j) t i) ≤ sbP20 (start20 j) + 808 ∨
          1556 ≤ windowNet20 j (hist20 (start20 j) t i) ∧
            windowNet20 j (hist20 (start20 j) t i) ≤ sbP20 (start20 j) + 1576)) := by
  intro j t ht i
  have hj := j.isLt
  have hcheck : ∀ (r : Fin 9) (k : Fin 10),
      let ts : List Nat := if r.val = 0 then [150] else [start20 r - 20, start20 r - 15]
      ts.all (fun u =>
        decide (
          OB5.sig (start20 r - 1) (hist20 (start20 r) u k) = History5.historyMap base u k ∧
          OB5.sig (start20 r + 19) (hist20 (start20 r) u k) = History5.historyMap base u k ∧
          oldRange (start20 r + 1) (windowNet20 r (hist20 (start20 r) u k)) ∧
          (StairLoan.maskOf (EnterJ20.pending r)).testBit (hist20 (start20 r) u k) = false ∧
          hist20 (start20 r) u k ≠ EnterJ20.flagN r ∧
          hist20 (start20 r) u k ≠ EnterJ20.flagF r ∧
          hist20 (start20 r) u k ≠ EnterJ20.flagU r ∧
          (StairLoan.maskOf (RailPair.sites (EnterJ20.upperPairs r))).testBit (hist20 (start20 r) u k) = false ∧
          (StairLoan.maskOf (prevRawHead20 r)).testBit (hist20 (start20 r) u k) = false ∧
          (StairLoan.maskOf (EnterJ20.ports r)).testBit (hist20 (start20 r) u k) = false ∧
          (hist20 (start20 r) u k < 1556 ∨ 1700 ≤ hist20 (start20 r) u k) ∧
          (windowNet20 r (hist20 (start20 r) u k) = start20 r + 15 ∨
            ¬(windowNet20 r (hist20 (start20 r) u k) = start20 r + 1044 ∨
              start20 r + 16 ≤ windowNet20 r (hist20 (start20 r) u k) ∧
                windowNet20 r (hist20 (start20 r) u k) ≤ start20 r + sbP20 (start20 r) + 39 ∨
              786 ≤ windowNet20 r (hist20 (start20 r) u k) ∧
                windowNet20 r (hist20 (start20 r) u k) ≤ sbP20 (start20 r) + 808 ∨
              1556 ≤ windowNet20 r (hist20 (start20 r) u k) ∧
                windowNet20 r (hist20 (start20 r) u k) ≤ sbP20 (start20 r) + 1576)))) = true := by
    decide +kernel
  have hm : t ∈ (if j.val = 0 then [150] else [start20 j - 20, start20 j - 15]) := by
    rcases ht with ⟨h0, rfl⟩ | ⟨h1, rfl | rfl⟩
    · simp [h0]
    · simp [show j.val ≠ 0 by omega]
    · simp [show j.val ≠ 0 by omega]
  have hp := of_decide_eq_true (List.all_eq_true.mp (hcheck j i) t hm)
  refine ⟨hp.1, hp.2.1, hp.2.2.1, StairLoan.not_mem_of_maskOf hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
    hp.2.2.2.2.2.2.1, StairLoan.not_mem_of_maskOf hp.2.2.2.2.2.2.2.1, ?_,
    StairLoan.not_mem_of_maskOf hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2⟩
  rw [prevRaw_split, List.mem_append]
  rintro (h | h)
  · exact StairLoan.not_mem_of_maskOf hp.2.2.2.2.2.2.2.2.1 h
  · have sb : 1556 ≤ (hist20 (start20 j) t i : Nat) ∧ (hist20 (start20 j) t i : Nat) < 1700 := by
      unfold prevScratch20 at h; split_ifs at h with h0
      · obtain ⟨v, hv, eq⟩ := List.mem_map.mp h; rw [List.mem_range] at hv
        rw [← eq]; unfold archScratch150; split_ifs <;> (unfold Wire; omega)
      · obtain ⟨v, hv, eq⟩ := List.mem_map.mp h; rw [List.mem_range] at hv
        rw [← eq]; unfold archScratch20; dsimp only; split_ifs <;> (unfold Wire; omega)
    have hnb := hp.2.2.2.2.2.2.2.2.2.2.1; simp only [Wire] at *; omega

def groups20 (j : Fin 9) : List Nat :=
  if j.val = 0 then [22] else [(start20 j - 20 - 40) / 5, (start20 j - 15 - 40) / 5]

attribute [local irreducible] SkywalkNat.step Shadow.far nextWindow20 window20 withArchive20 body20 in
theorem ordinary20_step (j : Fin 9) (d : Bool) (x : Nat) (good : Bounds x p)
    (raw s : State) (g sg pg ps : Bool) (m : List Bool) (pre : At20 j d x p raw s g sg pg ps) :
    Except (MixedGeo.cells10 (start20 j - 10))
      (WideReference20.endRaw (start20 j) (prevLen20 j) 20 raw (run (nextWindow20 j d) m s))
      (run (groupProg d (groups20 j)) [] (run (span (start20 j) 20) [] raw)) := by
  have hj := j.isLt
  have hs_le : start20 j + 19 ≤ 511 := by unfold start20; omega
  have nums := actualNumbers20 j x p good
  have hist := WideReference20.pulled_history20 j pre.domain
  have inp := readInput (start20 j) x p raw g sg pre.input
  let preS := run (enterP20 j) m s
  let tape := m.drop (measurementCount (enterP20 j))
  let st1 := run (routed20 j 0 1) tape preS
  let t1 := tape.drop (measurementCount (routed20 j 0 1))
  let T := Shadow.reduced (sbP20 (start20 j)) 20 (unsigned (start20 j) x p)
  let Z := encode g sg T.u T.v
  have to' : T.v % 2 = 1 := shadow_odd20 (sbP20 (start20 j)) (unsigned (start20 j) x p) nums.small.1 nums.odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum g sg _ _ (by omega)
  have ready := EnterJ20.ready_pending_at j raw s (unsigned (start20 j) x p) g sg m nums.small.1 pre.cut inp hist
  have runEq : run (nextWindow20 j d) m s = run (body20 j (withArchive20 j d)) tape preS := by
    simp only [nextWindow20, window20, run_append, run_take, preS, tape]
  have hIn (t : Nat) (ht : (j.val = 0 ∧ t = 150) ∨ (1 ≤ j.val ∧ (t = start20 j - 20 ∨ t = start20 j - 15))) (i : Fin 10) :
      st1.basis (hist20 (start20 j) t i) = raw.basis (History5.historyMap base t i) := by
    have g' := hist20_geom j t ht i
    have h1 := first_preserves20 j Z parity preS tape ready.2.1 (hist20 (start20 j) t i) (firstFree20 j g'.2.2.2.2.2.2.2.2.2.2)
    have h2 := run_preserves_outside (enterP20 j) m s (hist20 (start20 j) t i) (EnterJ20.notWire j g'.2.2.2.2.2.2.2.2.2.1)
    have h3 := pre.cut.unchanged _ g'.2.2.2.2.1 g'.2.2.2.2.2.1 g'.2.2.2.2.2.2.1 g'.2.2.2.2.2.2.2.1
    rw [h1, h2]
    have e : s.basis (hist20 (start20 j) t i) = (eraseSites (EnterJ20.pending j) s).basis (hist20 (start20 j) t i) := by
      simp [eraseSites, g'.2.2.2.1]
    rw [e, h3]; change raw.basis (OB5.sig (start20 j - 1) _) = _; rw [g'.1]
  have hPast (t : Nat) (ht1 : t + 7 ≤ start20 j) (i : Fin 10) :
      raw.basis (History5.historyMap base t i) = (run (span (start20 j) 20) [] raw).basis (History5.historyMap base t i) := by
    have hsp : History5.historyMap base t i ∉ wires (span (start20 j) 20) := by
      apply pastOffSpan (start20 j) 20 _ (by omega)
      refine ⟨t + i.val / 2, by have := i.isLt; omega, ?_⟩
      unfold History5.historyMap History5.historyId; split_ifs
      · left; rfl
      · right; congr 1; omega
    exact (run_preserves_outside _ _ _ _ hsp).symm
  have cellMap (t : Nat) (q : Wire) (hr : ∃ r, t ≤ r ∧ r ≤ t + 4 ∧ (q = base r ∨ q = base (1028 + r))) :
      ∃ i : Fin 10, q = History5.historyMap base t i := by
    obtain ⟨r, r1, r2, rfl | rfl⟩ := hr
    · refine ⟨⟨2 * (r - t), by omega⟩, ?_⟩
      simp only [History5.historyMap, History5.historyId, Fin.val_mk]; rw [if_pos (by omega)]; congr 1; omega
    · refine ⟨⟨2 * (r - t) + 1, by omega⟩, ?_⟩
      simp only [History5.historyMap, History5.historyId, Fin.val_mk]; rw [if_neg (by omega)]; congr 1; omega
  intro q hnot
  by_cases hold : q ∈ WideReference20.oldSites (start20 j) (prevLen20 j)
  · rw [WideReference20.endRaw_inside hs_le _ _ q hold, show start20 j + 20 - 1 = start20 j + 19 by omega]
    obtain ⟨r, r1, r2, er⟩ := WideReference20.old_cell hold
    have hpl_le : prevLen20 j ≤ start20 j := by unfold prevLen20 start20; split_ifs <;> omega
    have hr_lt : r < start20 j - 10 := by
      by_contra hge
      apply hnot
      simp only [MixedGeo.cells10, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨r, ⟨by omega, by omega⟩, by rcases er with e | e; exact Or.inl e; exact Or.inr (by simp only [base, Wire] at e ⊢; omega)⟩
    have hr_base : q = base r ∨ q = base (1028 + r) := by
      rcases er with e | e; exact Or.inl e; exact Or.inr (by simp only [base, Wire] at e ⊢; omega)
    by_cases h0 : j.val = 0
    · have hs0 : start20 j = 165 := by simp [start20, h0]
      have hpl0 : prevLen20 j = 15 := by simp [prevLen20, h0]
      rw [hs0, hpl0] at r1
      rw [hs0] at hr_lt
      obtain ⟨i, hi⟩ := cellMap 150 q ⟨r, by omega, by omega, hr_base⟩
      have g' := hist20_geom j 150 (Or.inl ⟨h0, rfl⟩) i
      have hsig : OB5.sig (start20 j + 19) q = hist20 (start20 j) 150 i := by
        rw [hi, ← g'.2.1, OB5.sig_invol (start20 j + 19) hs_le]
      rw [hsig, runEq, body20, run_append, run_take, run_append, run_take,
        route20_outside j 1 19 (by decide) _ (old_clear20 (by decide) g'.2.2.1),
        withArchive20, run_append, run_take,
        run_preserves_outside (archLoad20 j d) _ _ _ (fun h => g'.2.2.2.2.2.2.2.2.1 (List.mem_toFinset.mp (prevArch_load_cover j d h)))]
      have hp0 : packProg20 j d = Rolling1588.codeEncodeAt d (hist20 (start20 j) 150) := by
        unfold packProg20; rw [if_pos h0, ← hs0]
        exact packW_eq_local (start20 j) 155 (by omega) (by decide) (by decide) d
      have hg0 : groupProg d (groups20 j) = Rolling1588.encodeAt base d 150 := by
        unfold groups20; rw [if_pos h0, groupProg_singleton]
      rw [hp0, hg0, hi]
      exact ArchiveOrdinaryFive.stock_relocated d (hist20 (start20 j) 150) (History5.historyMap base 150)
        (hist20_inj_local (start20 j) 150 (by omega) (by decide))
        (History5.historyMap_injective base base_pool_nodup 150 (by decide))
        st1 (run (span (start20 j) 20) [] raw) _ []
        (fun k => (hIn 150 (Or.inl ⟨h0, rfl⟩) k).trans (hPast 150 (by omega) k)) i
    · have hpl : prevLen20 j = 20 := by simp [prevLen20, h0]
      have hs_rng : 185 ≤ start20 j ∧ start20 j ≤ 325 := by unfold start20; omega
      rw [hpl] at r1
      have hdue1 : History5.packDue (start20 j - 15) = true := by simp only [History5.packDue, start20, decide_eq_true_eq]; omega
      have hdue2 : History5.packDue (start20 j - 10) = true := by simp only [History5.packDue, start20, decide_eq_true_eq]; omega
      have he1 := packW_eq_local (start20 j) (start20 j - 15) (by omega) (by unfold start20; omega) hdue1 d
      have he2 := packW_eq_local (start20 j) (start20 j - 10) (by omega) (by unfold start20; omega) hdue2 d
      rw [show start20 j - 15 - 5 = start20 j - 20 by omega] at he1
      rw [show start20 j - 10 - 5 = start20 j - 15 by omega] at he2
      have hg_eq : groupProg d (groups20 j) =
          Rolling1588.encodeAt base d (start20 j - 20) ++ Rolling1588.encodeAt base d (start20 j - 15) := by
        unfold groups20; rw [if_neg h0]
        change groupProg d ([(start20 j - 20 - 40) / 5] ++ [(start20 j - 15 - 40) / 5]) = _
        rw [groupProg_append, groupProg_singleton, groupProg_singleton]
        congr 1 <;> (congr 1; unfold start20; omega)
      have hdisjH : ∀ a b : Fin 10, hist20 (start20 j) (start20 j - 20) a ≠ hist20 (start20 j) (start20 j - 15) b := by
        intro a b eq
        have e := congrArg (OB5.sig (start20 j)) eq
        simp only [hist20, OB5.sig_invol (start20 j) (by omega), History5.historyMap, History5.historyId, base] at e
        have := a.isLt; have := b.isLt; split at e <;> split at e <;> simp only [start20, Wire] at * <;> omega
      have hdisjP : Disjoint (wires (Rolling1588.encodeAt base d (start20 j - 20)))
          (wires (Rolling1588.encodeAt base d (start20 j - 15))) := by
        rw [Finset.disjoint_left]; intro w hw1 hw2
        obtain ⟨a, a1, a2, ea⟩ := OrdinaryChainW.encode_cells d (start20 j - 20) w hw1
        obtain ⟨b, b1, b2, eb⟩ := OrdinaryChainW.encode_cells d (start20 j - 15) w hw2
        rcases ea with rfl | rfl <;> rcases eb with eb | eb <;> simp only [base, Wire] at eb <;> omega
      by_cases hr1 : r < start20 j - 15
      · obtain ⟨i, hi⟩ := cellMap (start20 j - 20) q ⟨r, by omega, by omega, hr_base⟩
        have g' := hist20_geom j (start20 j - 20) (Or.inr ⟨by omega, Or.inl rfl⟩) i
        have hsig : OB5.sig (start20 j + 19) q = hist20 (start20 j) (start20 j - 20) i := by
          rw [hi, ← g'.2.1, OB5.sig_invol (start20 j + 19) hs_le]
        have hoff2 : hist20 (start20 j) (start20 j - 20) i ∉ wires (MixedWindow.packW d (start20 j) (start20 j - 10)) := by
          rw [he2, Rolling1588.codeEncodeAt, renameProgram_support, (Rolling1588.code_support d).1]
          intro hm; obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp hm; have lt := Finset.mem_range.mp hw
          simp only [MeasuredCodec5.label, dif_pos lt] at eq; exact hdisjH i ⟨w, lt⟩ eq.symm
        have hoffR : q ∉ wires (Rolling1588.encodeAt base d (start20 j - 15)) := by
          intro hm; obtain ⟨b, b1, b2, eb⟩ := OrdinaryChainW.encode_cells d (start20 j - 15) q hm
          rcases hr_base with rfl | rfl <;> rcases eb with eb | eb <;> simp only [base, Wire] at eb <;> omega
        rw [hsig, runEq, body20, run_append, run_take, run_append, run_take,
          route20_outside j 1 19 (by decide) _ (old_clear20 (by decide) g'.2.2.1),
          withArchive20, run_append, run_take,
          run_preserves_outside (archLoad20 j d) _ _ _ (fun h => g'.2.2.2.2.2.2.2.2.1 (List.mem_toFinset.mp (prevArch_load_cover j d h))),
          packProg20, if_neg h0, run_append, run_take,
          run_preserves_outside _ _ _ _ hoff2, he1, hg_eq, run_append, run_take, List.drop_nil,
          run_preserves_outside _ _ _ _ hoffR, hi]
        exact ArchiveOrdinaryFive.stock_relocated d _ _ (hist20_inj_local _ _ (by omega) (by unfold start20; omega))
          (History5.historyMap_injective base base_pool_nodup _ (by unfold start20; omega))
          st1 (run (span (start20 j) 20) [] raw) _ []
          (fun k => (hIn _ (Or.inr ⟨by omega, Or.inl rfl⟩) k).trans (hPast _ (by omega) k)) i
      · obtain ⟨i, hi⟩ := cellMap (start20 j - 15) q ⟨r, by omega, by omega, hr_base⟩
        have g' := hist20_geom j (start20 j - 15) (Or.inr ⟨by omega, Or.inr rfl⟩) i
        have hsig : OB5.sig (start20 j + 19) q = hist20 (start20 j) (start20 j - 15) i := by
          rw [hi, ← g'.2.1, OB5.sig_invol (start20 j + 19) hs_le]
        have hoff1 (k : Fin 10) : hist20 (start20 j) (start20 j - 15) k ∉ wires (MixedWindow.packW d (start20 j) (start20 j - 15)) := by
          rw [he1, Rolling1588.codeEncodeAt, renameProgram_support, (Rolling1588.code_support d).1]
          intro hm; obtain ⟨w, hw, eq⟩ := Finset.mem_image.mp hm; have lt := Finset.mem_range.mp hw
          simp only [MeasuredCodec5.label, dif_pos lt] at eq; exact hdisjH ⟨w, lt⟩ k eq
        have hoffR (k : Fin 10) : History5.historyMap base (start20 j - 15) k ∉ wires (Rolling1588.encodeAt base d (start20 j - 20)) := by
          intro hm; obtain ⟨a, a1, a2, ea⟩ := OrdinaryChainW.encode_cells d (start20 j - 20) _ hm
          have := k.isLt; unfold History5.historyMap History5.historyId at ea
          split_ifs at ea <;> rcases ea with ea | ea <;> simp only [base, Wire] at ea <;> omega
        rw [hsig, runEq, body20, run_append, run_take, run_append, run_take,
          route20_outside j 1 19 (by decide) _ (old_clear20 (by decide) g'.2.2.1),
          withArchive20, run_append, run_take,
          run_preserves_outside (archLoad20 j d) _ _ _ (fun h => g'.2.2.2.2.2.2.2.2.1 (List.mem_toFinset.mp (prevArch_load_cover j d h))),
          packProg20, if_neg h0, run_append, run_take, he2, hg_eq, run_append, run_take, List.drop_nil, hi]
        exact ArchiveOrdinaryFive.stock_relocated d _ _ (hist20_inj_local _ _ (by omega) (by unfold start20; omega))
          (History5.historyMap_injective base base_pool_nodup _ (by unfold start20; omega)) _ _ _ []
          (fun k => (run_preserves_outside _ _ _ _ (hoff1 k)).trans
            ((hIn _ (Or.inr ⟨by omega, Or.inr rfl⟩) k).trans
              ((hPast _ (by omega) k).trans (run_preserves_outside _ _ _ _ (hoffR k)).symm))) i
  · rw [WideReference20.endRaw_outside hs_le _ _ q hold]
    symm; apply run_preserves_outside
    intro used
    apply hold
    have hcells : ∃ r, start20 j - prevLen20 j ≤ r ∧ r < start20 j - 10 ∧ (q = base r ∨ q = base (1028 + r)) := by
      unfold groups20 at used; split_ifs at used with h0
      · rw [groupProg_singleton] at used
        obtain ⟨r, r1, r2, e⟩ := OrdinaryChainW.encode_cells d 150 q used
        have hs0 : start20 j = 165 := by simp [start20, h0]
        have hpl0 : prevLen20 j = 15 := by simp [prevLen20, h0]
        exact ⟨r, by omega, by omega, e⟩
      · have hpl : prevLen20 j = 20 := by simp [prevLen20, h0]
        change q ∈ wires (groupProg d ([(start20 j - 20 - 40) / 5] ++ [(start20 j - 15 - 40) / 5])) at used
        rw [groupProg_append, wires_append, Finset.mem_union, groupProg_singleton, groupProg_singleton] at used
        rcases used with u | u
        · obtain ⟨r, r1, r2, e⟩ := OrdinaryChainW.encode_cells d _ q u
          exact ⟨r, by unfold start20 at *; omega, by unfold start20 at *; omega, e⟩
        · obtain ⟨r, r1, r2, e⟩ := OrdinaryChainW.encode_cells d _ q u
          exact ⟨r, by unfold start20 at *; omega, by unfold start20 at *; omega, e⟩
    obtain ⟨r, r1, r2, e⟩ := hcells
    simp only [WideReference20.oldSites, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨r, ⟨by omega, by omega⟩, e⟩

attribute [local irreducible] SkywalkNat.step Shadow.far nextWindow20 window20 withArchive20 body20 in
theorem holes20_step (j : Fin 9) (d : Bool) (x : Nat) (good : Bounds x p)
    (raw s : State) (g sg pg ps : Bool) (m : List Bool) (pre : At20 j d x p raw s g sg pg ps)
    (r : Nat) (hr : r = start20 j - 8 ∨ r = start20 j - 6 ∨ r = start20 j - 3 ∨ r = start20 j - 1) :
    (WideReference20.endRaw (start20 j) (prevLen20 j) 20 raw (run (nextWindow20 j d) m s)).basis (base (1028 + r)) = false := by
  have hj := j.isLt
  have hs_le : start20 j + 19 ≤ 511 := by unfold start20; omega
  have nums := actualNumbers20 j x p good
  have hist := WideReference20.pulled_history20 j pre.domain
  have inp := readInput (start20 j) x p raw g sg pre.input
  let T := Shadow.reduced (sbP20 (start20 j)) 20 (unsigned (start20 j) x p)
  let Z := encode g sg T.u T.v
  have to' : T.v % 2 = 1 := shadow_odd20 (sbP20 (start20 j)) (unsigned (start20 j) x p) nums.small.1 nums.odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum g sg _ _ (by omega)
  have ready := EnterJ20.ready_pending_at j raw s (unsigned (start20 j) x p) g sg m nums.small.1 pre.cut inp hist
  have scr := scratch_raw_clean20 j d raw s m x p good pre.domain _ _ _ Z parity ready.2.1 pre.cut
  have prevOdd : (unsigned (prevTick20 j) x p).v % 2 = 1 := by
    unfold prevTick20; split_ifs with h0
    · exact (LeaveJ7.Admission.actualNumbers MixedWindow.j7 (by decide) (by decide) x p good).odd
    · exact (actualNumbers20 (prev20 j) x p good).odd
  have prevSm : PrevSmall20 j (unsigned (prevTick20 j) x p) := by
    unfold PrevSmall20 prevTick20; split_ifs with h0
    · exact (LeaveJ7.Admission.actualNumbers MixedWindow.j7 (by decide) (by decide) x p good).farSmall
    · exact (actualNumbers20 (prev20 j) x p good).small.1
  have cl := cleared_holes20 j d raw s m (unsigned (start20 j) x p) g sg nums.odd nums.small.1 pre.cut inp hist scr
    (unsigned (prevTick20 j) x p) pg ps (prevCross20 j x p) prevOdd prevSm pre.facts
  have hmem : base (1028 + r) ∈ WideReference20.oldSites (start20 j) (prevLen20 j) := by
    have hpl : 15 ≤ prevLen20 j := by unfold prevLen20; split_ifs <;> decide
    simp only [WideReference20.oldSites, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨r, ⟨by rcases hr with rfl | rfl | rfl | rfl <;> omega, by rcases hr with rfl | rfl | rfl | rfl <;> omega⟩, Or.inr rfl⟩
  rw [WideReference20.endRaw_inside hs_le _ _ _ hmem, show start20 j + 20 - 1 = start20 j + 19 by omega]
  have hsig : ∀ k : Fin 9, ∀ δ ∈ [8, 6, 3, 1],
      OB5.sig (start20 k + 19) (base (1028 + (start20 k - δ))) =
      OB5.sig (start20 k) (base (1028 + (start20 k - δ))) := by decide +kernel
  have h4 : ∀ k : Fin 9, ∀ δ ∈ [8, 6, 3, 1], OB5.sig (start20 k) (base (1028 + (start20 k - δ))) ∈ fourHoles20 k := by
    decide +kernel
  rcases hr with rfl | rfl | rfl | rfl
  · rw [hsig j 8 (by decide)]; exact cl _ (h4 j 8 (by decide))
  · rw [hsig j 6 (by decide)]; exact cl _ (h4 j 6 (by decide))
  · rw [hsig j 3 (by decide)]; exact cl _ (h4 j 3 (by decide))
  · rw [hsig j 1 (by decide)]; exact cl _ (h4 j 1 (by decide))

theorem ordinary345_step (d : Bool) (x : Nat) (good : Bounds x p)
    (raw s : State) (g sg pg ps : Bool) (m : List Bool) (pre : At345 d x p raw s g sg pg ps) :
    Except (MixedGeo.cells10 335)
      (WideReference.endRaw 345 (rawPack325 d raw) (run (nextWindow345 d) m s))
      (run (groupProg d [57, 58]) [] (run (span 345 15) [] raw)) := by
  have nums := LeaveJ7.Admission.actualNumbers MixedWindow.j20 (by decide) (by decide) x p good
  have hist := WideReference.pulled_history MixedWindow.j20 rfl pre.domain
  have inp := readInput 345 x p raw g sg pre.input
  let T := Shadow.reduced (Shadow7.sbP 345) 15 (unsigned 345 x p)
  let Z := encode g sg T.u T.v
  have to' : T.v % 2 = 1 := shadow_odd_shadow7 (Shadow7.sbP 345) (unsigned 345 x p) nums.farSmall nums.odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum g sg _ _ (by omega)
  have ready := EnterJ7.ready_pending_at MixedWindow.j20 raw s (unsigned 345 x p) g sg m nums.farSmall pre.cut inp hist
  have hp := pack345_hist_vals d x p good raw s m pre.domain _ _ _ pre.cut Z parity ready.2.1
  have hgp : groupProg d [57, 58] = Rolling1588.encodeAt base d 325 ++ Rolling1588.encodeAt base d 330 := by
    change groupProg d ([57] ++ [58]) = _
    rw [groupProg_append, groupProg_singleton, groupProg_singleton]
  have hrun : run (groupProg d [57, 58]) [] (run (span 345 15) [] raw) =
      run (Rolling1588.encodeAt base d 330) [] (run (span 345 15) [] (rawPack325 d raw)) := by
    rw [hgp, run_append, run_take, List.drop_nil, rawPack325_span_comm]; rfl
  rw [hrun]
  intro q hnot
  by_cases hold : q ∈ WideReference.oldSites 345
  · rw [WideReference.endRaw_inside_gen 345 (by decide) _ _ q hold]
    obtain ⟨r, r1, r2, er⟩ := WideReference.old_cell hold
    have hs345 : oldStart 345 = 330 ∧ oldCount 345 = 15 := by decide
    rw [hs345.1] at r1 r2; rw [hs345.2] at r2
    have hr_lt : r < 335 := by
      by_contra hge; apply hnot
      simp only [MixedGeo.cells10, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨r, ⟨by omega, by omega⟩, by rcases er with e | e; exact Or.inl e; exact Or.inr (by simp only [base, Wire] at e ⊢; omega)⟩
    have hi : ∃ i : Fin 10, q = plain330 i := by
      rcases er with rfl | rfl
      · refine ⟨⟨2 * (r - 330), by omega⟩, ?_⟩
        simp only [plain330, History5.historyMap, History5.historyId, base, Wire, Fin.val_mk]; rw [if_pos (by omega)]; omega
      · refine ⟨⟨2 * (r - 330) + 1, by omega⟩, ?_⟩
        simp only [plain330, History5.historyMap, History5.historyId, base, Wire, Fin.val_mk]; rw [if_neg (by omega)]; omega
    obtain ⟨i, rfl⟩ := hi
    have hsig : OB5.sig 359 (plain330 i) = histB345 i := by
      have h : ∀ k : Fin 10, OB5.sig 359 (plain330 k) = histB345 k := by decide +kernel
      exact h i
    rw [show (345 : Nat) + 14 = 359 from rfl, hsig]
    exact hp.2 i
  · rw [WideReference.endRaw_outside_gen 345 (by decide) _ _ q hold]
    symm; apply run_preserves_outside
    intro used; apply hold
    obtain ⟨r, r1, r2, e⟩ := OrdinaryChainW.encode_cells d 330 q used
    have hs345 : oldStart 345 = 330 ∧ oldCount 345 = 15 := by decide
    simp only [WideReference.oldSites, hs345.1, hs345.2, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨r, ⟨by omega, by omega⟩, e⟩

theorem holes345_step (d : Bool) (x : Nat) (good : Bounds x p)
    (raw s : State) (g sg pg ps : Bool) (m : List Bool) (pre : At345 d x p raw s g sg pg ps)
    (r : Nat) (hr : r = 337 ∨ r = 339 ∨ r = 342 ∨ r = 344) :
    (WideReference.endRaw 345 (rawPack325 d raw) (run (nextWindow345 d) m s)).basis (base (1028 + r)) = false := by
  have inp := readInput 345 x p raw g sg pre.input
  have cl := cleared_holes345 d x p good raw s m pre.domain g sg pre.cut inp pg ps _ pre.facts
  have hmem : base (1028 + r) ∈ WideReference.oldSites 345 := by
    have hs345 : oldStart 345 = 330 ∧ oldCount 345 = 15 := by decide
    simp only [WideReference.oldSites, hs345.1, hs345.2, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨r, ⟨by rcases hr with rfl | rfl | rfl | rfl <;> omega, by rcases hr with rfl | rfl | rfl | rfl <;> omega⟩, Or.inr rfl⟩
  rw [WideReference.endRaw_inside_gen 345 (by decide) _ _ _ hmem, show (345 : Nat) + 14 = 359 from rfl]
  have h4 : ∀ v ∈ [337, 339, 342, 344], OB5.sig 359 (base (1028 + v)) ∈ fourHoles345 := by decide +kernel
  exact cl _ (h4 r (by rcases hr with rfl | rfl | rfl | rfl <;> decide))

/-! ### Section 3: End-to-End Mixed Ordinary Chain (`wiresMixed`) -/

attribute [local irreducible] WideReference.endRaw WideReference20.endRaw

def Ord15 (j : Fin 26) (n : Nat) (gs : List Nat) (d : Bool) (x : Nat) (initial s : State) : Prop :=
  ∃ (raw : State) (g sg pg ps : Bool),
    AtJ j d x p raw s g sg pg ps ∧
    Except (bankMask n) raw (run (groupProg d gs) [] (run (span 45 (start j - 45)) [] initial)) ∧
    ∀ q ∈ bankHoles n, raw.basis q = false

def Ord20 (j : Fin 9) (n : Nat) (gs : List Nat) (d : Bool) (x : Nat) (initial s : State) : Prop :=
  ∃ (raw : State) (g sg pg ps : Bool),
    At20 j d x p raw s g sg pg ps ∧
    Except (bankMask n) raw (run (groupProg d gs) [] (run (span 45 (start20 j - 45)) [] initial)) ∧
    ∀ q ∈ bankHoles n, raw.basis q = false

def Ord345 (n : Nat) (gs : List Nat) (d : Bool) (x : Nat) (initial s : State) : Prop :=
  ∃ (raw : State) (g sg pg ps : Bool),
    At345 d x p raw s g sg pg ps ∧
    Except (bankMask n) raw (run (groupProg d gs) [] (run (span 45 300) [] initial)) ∧
    ∀ q ∈ bankHoles n, raw.basis q = false

theorem ord_prefix (d : Bool) (x : Nat) (good : Bounds x p) (initial : State) (m : List Bool)
    (stage : Rolling1588.Integer.Stage base d x p 45 initial.basis) :
    let ch1 := ([Shadow7.portalP 45, Shadow7.enterP MixedWindow.j0, Shadow7.routed MixedWindow.j0 0 1,
      MixedWindow.packW d 45 45, Shadow7.routed MixedWindow.j0 1 14, CRTBarrel.leave MixedWindow.j0]).flatten
    let ch2 := (MixedWindow.prefixPairs.flatMap fun p => MixedWindow.block15F d p.1 p.2).flatten
    Ord15 MixedWindow.j7 6 [0, 1, 4, 7, 10, 13, 16] d x initial
      (run (ch1 ++ ch2) m (pullState (OB5.sig 44) initial)) := by
  have beg := OrdinaryChainG.beginG WindowParams.first ⟨1, by decide⟩ (by decide) (by decide) rfl
    (OrdinaryChainG.first_ship StockWindowW7.leaves22.first)
    (OrdinaryChainG.firstOrdinary_ship OrdinaryChainG.firstOrdinary)
    d x good initial m stage
  let js : List (Fin 26) := [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩]
  have hconsec : Consec WindowParams.first js := ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
  have ch := OrdinaryChainG.chainG WindowParams.first rfl 1 24 (by decide) (by decide) (by decide)
    StockWindowW7.leaves22.endpoint StockWindowW7.leaves22.scratch d x good initial
    WindowParams.first js hconsec (by intro k hk; simp only [js, List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    ⟨1, by decide⟩ MixedWindow.j7 rfl rfl _ (m.drop (measurementCount ((Shadow7.portalP 45 ++ NativeFirstJ7.enteredWindow WindowParams.first d) ++ CRTBarrel.leave WindowParams.first))) beg
  have heq1 : ([Shadow7.portalP 45, Shadow7.enterP MixedWindow.j0, Shadow7.routed MixedWindow.j0 0 1,
      MixedWindow.packW d 45 45, Shadow7.routed MixedWindow.j0 1 14, CRTBarrel.leave MixedWindow.j0]).flatten =
      (Shadow7.portalP 45 ++ NativeFirstJ7.enteredWindow WindowParams.first d) ++ CRTBarrel.leave WindowParams.first := by
    have := OrdinaryChainG.first_eqF d WindowParams.first
    simpa only [firstF, CRTBarrel.params, Shadow7.params, ofParts, MixedWindow.packW,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using this
  have heq2 : (MixedWindow.prefixPairs.flatMap fun p => MixedWindow.block15F d p.1 p.2).flatten =
      (chainF CRTBarrel.params d WindowParams.first js).flatten := by
    simp only [MixedWindow.prefixPairs, MixedWindow.block15F, MixedWindow.packW, js, chainF, nextF,
      WindowParams.first, CRTBarrel.params, Shadow7.params, ofParts, List.flatMap_cons, List.flatMap_nil,
      List.flatten_cons, List.flatten_nil, List.flatten_append, List.append_nil, List.append_assoc]
  dsimp only
  rw [run_append, run_take, heq1, heq2]
  obtain ⟨raw, g, sg, pg, ps, atJ, hist, zeros⟩ := ch
  have hm : OrdinaryChainW.mask 45 7 = bankMask 6 := by decide +kernel
  have hp : OrdinaryChainW.progW 45 d 7 = groupProg d [0, 1, 4, 7, 10, 13, 16] := by
    have := OrdinaryChainG.progW_plain 45 (by decide) d 6
    simpa only [groupProg, show StockWindowGeo.plain 6 = [0, 1, 4, 7, 10, 13, 16] by decide +kernel] using this
  have hh : StockWindowGeo.holes 45 6 = bankHoles 6 := by decide +kernel
  rw [show start WindowParams.first = 45 from rfl, show MixedWindow.j7.val - WindowParams.first.val = 7 from rfl,
    show 15 * 7 = start MixedWindow.j7 - 45 from rfl, hm, hp] at hist
  rw [show start WindowParams.first = 45 from rfl, show MixedWindow.j7.val - WindowParams.first.val - 1 = 6 from rfl, hh] at zeros
  exact ⟨raw, g, sg, pg, ps, atJ, hist, zeros⟩

theorem ord_150To20 (d : Bool) (x : Nat) (good : Bounds x p) (initial s : State) (m : List Bool)
    (h : Ord15 MixedWindow.j7 6 [0, 1, 4, 7, 10, 13, 16] d x initial s) :
    let ch3 := ([Shadow7.enterP MixedWindow.j7, Shadow7.routed MixedWindow.j7 0 1, MixedWindow.packW d 150 140,
      Shadow7.archiveLoadP MixedWindow.j6 d, Shadow7.routed MixedWindow.j7 1 14, leave150To20Red]).flatten
    Ord20 ⟨0, by decide⟩ 7 [0, 1, 4, 7, 10, 13, 16, 19] d x initial (run ch3 m s) := by
  have hfl : ([Shadow7.enterP MixedWindow.j7, Shadow7.routed MixedWindow.j7 0 1, MixedWindow.packW d 150 140,
      Shadow7.archiveLoadP MixedWindow.j6 d, Shadow7.routed MixedWindow.j7 1 14, leave150To20Red]).flatten =
      NativeJ7.nextWindow MixedWindow.j7 d ++ leave150To20Red := by
    simp only [NativeJ7.nextWindow, NativeJ7.window, Shadow7.body, NativeJ7.withArchive, NativeJ7.program,
      MixedWindow.packW, show NativeJ7.prev MixedWindow.j7 = MixedWindow.j6 from rfl,
      show start MixedWindow.j7 = 150 from rfl, show (150 : Nat) - 10 = 140 from rfl,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  dsimp only
  rw [hfl, run_append, run_take]
  obtain ⟨raw, g, sg, pg, ps, pre, old, zeros⟩ := h
  have hs150 : start MixedWindow.j7 = 150 := rfl
  have hdom150 : Domain 150 x p raw := hs150 ▸ pre.domain
  have hinp150 : InputAt 150 (signedAt 150 x p g sg) raw := hs150 ▸ pre.input
  have hcut150 := pre.cut
  rw [hs150] at hcut150
  have nums := LeaveJ7.Admission.actualNumbers MixedWindow.j7 (by decide) (by decide) x p good
  have inp := readInput 150 x p raw g sg hinp150
  have scr := StockWindowW7.leaves22.scratch MixedWindow.j7 (by decide) (by decide) d x p good raw s g sg pg ps m pre
  have nat := NativeJ7.from_domain_matched MixedWindow.j7 (by decide) (by decide) d x p good raw s m pre.domain g sg pre.cut (hs150.symm ▸ inp) scr pg ps _ pre.facts
  have hnextSmall20 : Shadow7.SmallIfFar 163 20 (SkywalkNat.step^[15] (unsigned 150 x p)) := by
    have hs165 : start20 ⟨0, by decide⟩ = 165 := rfl
    have hsb163 : sbP20 (start20 ⟨0, by decide⟩) = 163 := rfl
    have h1 := (actualNumbers20 ⟨0, by decide⟩ x p good).small.1
    rw [hsb163, hs165] at h1
    have he165 : SkywalkNat.step^[15] (unsigned 150 x p) = unsigned 165 x p := by
      show SkywalkNat.step^[15] (SkywalkNat.step^[150] (SkywalkNat.init x p)) = SkywalkNat.step^[165] (SkywalkNat.init x p)
      rw [show (165 : Nat) = 150 + 15 by decide, Nat.add_comm, Function.iterate_add_apply]
    rw [he165]; exact h1
  have hred150 := leave150To20Red_pair (run (NativeJ7.nextWindow MixedWindow.j7 d) m s) (unsigned 150 x p) g sg nat.1 hnextSmall20
  rw [hred150.1]
  have ep := endpoint150To20 d x p good raw s m (m.drop (measurementCount (NativeJ7.nextWindow MixedWindow.j7 d)))
    hdom150 g sg hcut150 inp scr pg ps _ pre.facts
  have carried := stepInput_gen_shadow7 150 (Shadow7.sbP 150) x p (by decide) (by decide) good raw
    (run (NativeJ7.nextWindow MixedWindow.j7 d) m s) g sg hdom150 hinp150 (hs150 ▸ nums.farSmall)
  have canon := unique_input hinp150 (fixed_input 150 x p (by decide) good raw hdom150)
  have step := OrdinaryChainG.ordinaryG WindowParams.first rfl MixedWindow.j7 (by decide) (by decide) d x good raw s g sg pg ps m pre
  rw [hs150] at step
  have hbm : bankMask 7 = bankMask 6 ++ OrdinaryJ.newBank MixedWindow.j7 := by
    rw [bankMask_succ ⟨6, by decide⟩]
    have hnb : MixedGeo.cells10 (MixedGeo.endTick ⟨6, by decide⟩ - 10) = OrdinaryJ.newBank MixedWindow.j7 := by
      decide +kernel
    rw [hnb]
  have h165 : (150 : Nat) + 15 = start20 ⟨0, by decide⟩ := rfl
  have hpt0 : (150 : Nat) = prevTick20 ⟨0, by decide⟩ := rfl
  have hend6 : ∀ b : MixedGeo.Bank, b.val < 6 → MixedGeo.endTick b ≤ 135 := by decide +kernel
  refine ⟨WideReference.endRaw 150 raw (run (NativeJ7.nextWindow MixedWindow.j7 d) m s),
    (LeaveJ7.Admission.flags (unsigned 150 x p) g sg).1,
    (LeaveJ7.Admission.flags (unsigned 150 x p) g sg).2, g, sg,
    ⟨h165 ▸ carried.1, by rw [← h165, flags15_eq]; exact carried.2, by simpa only [← h165] using ep.1,
      by simpa only [PrevPast20, prevTick20, prevCross20, ↓reduceIte] using ep.2.1, hpt0 ▸ canon⟩, ?_, ?_⟩
  · rw [hbm, ← h165]
    rw [hs150] at old
    have h19 : [0, 1, 4, 7, 10, 13, 16, 19] = [0, 1, 4, 7, 10, 13, 16] ++ [19] := rfl
    rw [h19]
    refine extend_step d 150 15 (by decide) (by decide) (bankMask 6) (OrdinaryJ.newBank MixedWindow.j7)
      [0, 1, 4, 7, 10, 13, 16] [19] raw initial _ old
      (by rw [groupProg_singleton, show (40 : Nat) + 5 * 19 = 150 - 15 from rfl]; exact step) ?_ ?_ ?_
    · intro q hq
      obtain ⟨r, hr, e⟩ := bankMask_cells 6 135 hend6 q hq
      exact ⟨r, by omega, e⟩
    · intro q hq
      obtain ⟨r, hr, e⟩ := groupProg_cells d [0, 1, 4, 7, 10, 13, 16] 135 (by decide +kernel) q hq
      exact ⟨r, by omega, e⟩
    · intro q hq used
      rw [groupProg_singleton] at used
      obtain ⟨r, hr, e⟩ := bankMask_cells 6 135 hend6 q hq
      obtain ⟨r', r1, r2, e'⟩ := OrdinaryChainW.encode_cells d 135 q used
      rcases e with rfl | rfl <;> rcases e' with e' | e' <;> simp only [base, Wire] at e' <;> omega
  · rw [bankHoles_succ ⟨6, by decide⟩]
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · apply OrdinaryChainW.carry 150 (by decide) (bankHoles 6) ?_ ?_ raw _ zeros q hq
      · intro w hw hit
        obtain ⟨r, _, hr, rfl⟩ := bankHoles_cells 6 135 hend6 w hw
        obtain ⟨r', r1, r2, e'⟩ := WideReference.old_cell hit
        have hs150 : oldStart 150 = 135 ∧ oldCount 150 = 15 := by decide
        rw [hs150.1] at r1 r2; rw [hs150.2] at r2
        rcases e' with e' | e' <;> simp only [base, Wire] at e' <;> omega
      · intro w hw
        obtain ⟨r, _, hr, rfl⟩ := bankHoles_cells 6 135 hend6 w hw
        right; simp only [base, Wire]; omega
    · simp only [show MixedGeo.endTick ⟨6, by decide⟩ = 150 by decide +kernel, List.mem_cons, List.not_mem_nil, or_false] at hq
      have hG := fun r hr => hs150 ▸ OrdinaryChainG.holesG WindowParams.first rfl StockWindowW7.leaves22.scratch MixedWindow.j7 (by decide) (by decide) (by decide) d x good raw s g sg pg ps m pre r hr
      rcases hq with rfl | rfl | rfl | rfl
      · exact hG (150 - 8) (Or.inl rfl)
      · exact hG (150 - 6) (Or.inr (Or.inl rfl))
      · exact hG (150 - 3) (Or.inr (Or.inr (Or.inl rfl)))
      · exact hG (150 - 1) (Or.inr (Or.inr (Or.inr rfl)))

theorem endTick20_prev_ord :
    ∀ (r : Fin 9) (b : MixedGeo.Bank), b.val < 7 + r.val → MixedGeo.endTick b ≤ start20 r - prevLen20 r := by
  decide +kernel

theorem endTick20_cur_ord :
    ∀ r : Fin 9, MixedGeo.endTick ⟨7 + r.val, by have := r.isLt; omega⟩ = start20 r := by
  decide +kernel

theorem endTick15_prev_ord :
    ∀ (r : Fin 26), 21 ≤ r.val → r.val ≤ 24 → ∀ b' : MixedGeo.Bank, b'.val < r.val - 4 → MixedGeo.endTick b' ≤ start r - 15 := by
  decide +kernel

theorem endTick15_cur_ord :
    ∀ (r : Fin 26), 21 ≤ r.val → r.val ≤ 24 → MixedGeo.endTick ⟨r.val - 4, by have := r.isLt; omega⟩ = start r := by
  decide +kernel

theorem ord_20_next (j k : Fin 9) (hk : k.val = j.val + 1) (gs : List Nat) (d : Bool) (x : Nat) (good : Bounds x p)
    (hgs : ∀ i ∈ gs, 40 + 5 * i + 5 ≤ start20 j - prevLen20 j)
    (initial s : State) (m : List Bool) (h : Ord20 j (7 + j.val) gs d x initial s) :
    Ord20 k (7 + k.val) (gs ++ groups20 j) d x initial (run (MixedWindow.block20F d j).flatten m s) := by
  have hj := j.isLt
  have hfl : (MixedWindow.block20F d j).flatten = nextWindow20 j d ++ leaveP20Red j := by
    unfold MixedWindow.block20F nextWindow20 window20 body20 withArchive20 packProg20 archLoad20 prev20
    by_cases h0 : j.val = 0 <;> simp only [h0, ↓reduceDIte, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [hfl, run_append, run_take]
  obtain ⟨raw, g, sg, pg, ps, pre, old, zeros⟩ := h
  have nums := actualNumbers20 j x p good
  have hist := WideReference20.pulled_history20 j pre.domain
  have inp := readInput (start20 j) x p raw g sg pre.input
  let T := Shadow.reduced (sbP20 (start20 j)) 20 (unsigned (start20 j) x p)
  let Z := encode g sg T.u T.v
  have to' : T.v % 2 = 1 := shadow_odd20 (sbP20 (start20 j)) (unsigned (start20 j) x p) nums.small.1 nums.odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum g sg _ _ (by omega)
  have ready := EnterJ20.ready_pending_at j raw s (unsigned (start20 j) x p) g sg m nums.small.1 pre.cut inp hist
  have scr := scratch_raw_clean20 j d raw s m x p good pre.domain _ _ _ Z parity ready.2.1 pre.cut
  have prevOdd : (unsigned (prevTick20 j) x p).v % 2 = 1 := by
    unfold prevTick20; split_ifs with h0
    · exact (LeaveJ7.Admission.actualNumbers MixedWindow.j7 (by decide) (by decide) x p good).odd
    · exact (actualNumbers20 (prev20 j) x p good).odd
  have prevSm : PrevSmall20 j (unsigned (prevTick20 j) x p) := by
    unfold PrevSmall20 prevTick20; split_ifs with h0
    · exact (LeaveJ7.Admission.actualNumbers MixedWindow.j7 (by decide) (by decide) x p good).farSmall
    · exact (actualNumbers20 (prev20 j) x p good).small.1
  have adm := admitted20 j d x p good raw s m pre.domain g sg pre.cut inp scr
    (unsigned (prevTick20 j) x p) pg ps (prevCross20 j x p) prevOdd prevSm pre.facts
  have hred20 := leaveP20Red_pair j (run (nextWindow20 j d) m s) (unsigned (start20 j) x p) g sg adm.1
  rw [hred20.1]
  have ep := endpoint20_next j k hk d x p good raw s m (m.drop (measurementCount (nextWindow20 j d)))
    pre.domain g sg pre.cut inp scr (unsigned (prevTick20 j) x p) pg ps (prevCross20 j x p) prevOdd prevSm pre.facts
  have hprev_le : prevLen20 j ≤ start20 j := by unfold prevLen20 start20; split_ifs <;> omega
  have carried := WideReference20.stepInput20 (start20 j) (prevLen20 j) (sbP20 (start20 j)) x p hprev_le (by unfold start20; omega)
    good raw (run (nextWindow20 j d) m s) g sg pre.domain pre.input nums.small.1
  have canon := unique_input pre.input (fixed_input (start20 j) x p (by unfold start20; omega) good raw pre.domain)
  have hsk : start20 k = start20 j + 20 := by unfold start20; omega
  have hpk : prev20 k = j := Fin.ext (by simp only [prev20]; omega)
  have hend_prev : ∀ b : MixedGeo.Bank, b.val < 7 + j.val → MixedGeo.endTick b ≤ start20 j - prevLen20 j :=
    endTick20_prev_ord j
  have hend_cur : MixedGeo.endTick ⟨7 + j.val, by omega⟩ = start20 j := endTick20_cur_ord j
  refine ⟨WideReference20.endRaw (start20 j) (prevLen20 j) 20 raw (run (nextWindow20 j d) m s),
    (flags20 (unsigned (start20 j) x p) g sg).1, (flags20 (unsigned (start20 j) x p) g sg).2, g, sg,
    ⟨hsk ▸ carried.1, by rw [flags20_eq]; exact hsk ▸ carried.2, ep.1,
      by simp only [PrevPast20, prevTick20, prevCross20, if_neg (show k.val ≠ 0 by omega), hpk]; exact ep.2,
      by simp only [prevTick20, if_neg (show k.val ≠ 0 by omega), hpk]; exact canon⟩, ?_, ?_⟩
  · rw [hk, show 7 + (j.val + 1) = (7 + j.val) + 1 by omega, bankMask_succ ⟨7 + j.val, by omega⟩, hend_cur, hsk]
    refine extend_step d (start20 j) 20 (by unfold start20; omega) (by unfold start20; omega)
      (bankMask (7 + j.val)) (MixedGeo.cells10 (start20 j - 10)) gs (groups20 j) raw initial _ old
      (ordinary20_step j d x good raw s g sg pg ps m pre) ?_ ?_ ?_
    · intro q hq; obtain ⟨r, hr, e⟩ := bankMask_cells (7 + j.val) (start20 j - prevLen20 j) hend_prev q hq
      have : 15 ≤ prevLen20 j := by unfold prevLen20; split_ifs <;> decide
      exact ⟨r, by omega, e⟩
    · intro q hq; obtain ⟨r, hr, e⟩ := groupProg_cells d gs (start20 j - prevLen20 j) hgs q hq
      have : 15 ≤ prevLen20 j := by unfold prevLen20; split_ifs <;> decide
      exact ⟨r, by omega, e⟩
    · intro q hq used
      obtain ⟨r, hr, e⟩ := bankMask_cells (7 + j.val) (start20 j - prevLen20 j) hend_prev q hq
      have hge : ∃ r', start20 j - prevLen20 j ≤ r' ∧ r' < 512 ∧ (q = base r' ∨ q = base (1028 + r')) := by
        unfold groups20 at used; split_ifs at used with h0
        · rw [groupProg_singleton] at used; obtain ⟨r', r1, r2, e'⟩ := OrdinaryChainW.encode_cells d 150 q used
          have : start20 j - prevLen20 j = 150 := by simp [start20, prevLen20, h0]
          exact ⟨r', by omega, by omega, e'⟩
        · change q ∈ wires (groupProg d ([(start20 j - 20 - 40) / 5] ++ [(start20 j - 15 - 40) / 5])) at used
          rw [groupProg_append, wires_append, Finset.mem_union, groupProg_singleton, groupProg_singleton] at used
          have : prevLen20 j = 20 := by simp [prevLen20, h0]
          rcases used with u | u
          · obtain ⟨r', r1, r2, e'⟩ := OrdinaryChainW.encode_cells d _ q u
            exact ⟨r', by unfold start20 at *; omega, by unfold start20 at *; omega, e'⟩
          · obtain ⟨r', r1, r2, e'⟩ := OrdinaryChainW.encode_cells d _ q u
            exact ⟨r', by unfold start20 at *; omega, by unfold start20 at *; omega, e'⟩
      obtain ⟨r', hr', hr2', e'⟩ := hge
      rcases e with rfl | rfl <;> rcases e' with e' | e' <;> simp only [base, Wire] at e' <;> omega
  · rw [hk, show 7 + (j.val + 1) = (7 + j.val) + 1 by omega, bankHoles_succ ⟨7 + j.val, by omega⟩, hend_cur]
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact carry20_holes (start20 j) (prevLen20 j) (by unfold prevLen20; split_ifs <;> decide) hprev_le (by unfold start20; omega) (bankHoles (7 + j.val))
        (fun w hw => by obtain ⟨r, _, hr, rfl⟩ := bankHoles_cells (7 + j.val) (start20 j - prevLen20 j) hend_prev w hw; exact ⟨r, by omega, rfl⟩)
        raw _ zeros q hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact holes20_step j d x good raw s g sg pg ps m pre _ (Or.inl rfl)
      · exact holes20_step j d x good raw s g sg pg ps m pre _ (Or.inr (Or.inl rfl))
      · exact holes20_step j d x good raw s g sg pg ps m pre _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact holes20_step j d x good raw s g sg pg ps m pre _ (Or.inr (Or.inr (Or.inr rfl)))

theorem ord_20_last (gs : List Nat) (d : Bool) (x : Nat) (good : Bounds x p)
    (hgs : ∀ i ∈ gs, 40 + 5 * i + 5 ≤ 305)
    (initial s : State) (m : List Bool) (h : Ord20 MixedWindow.k8 15 gs d x initial s) :
    Ord345 16 (gs ++ groups20 MixedWindow.k8) d x initial (run (MixedWindow.block20F d MixedWindow.k8).flatten m s) := by
  have hfl : (MixedWindow.block20F d MixedWindow.k8).flatten = nextWindow20 MixedWindow.k8 d ++ leaveP20Red MixedWindow.k8 := by
    unfold MixedWindow.block20F nextWindow20 window20 body20 withArchive20 packProg20 archLoad20 prev20
    simp only [show MixedWindow.k8.val ≠ 0 by decide, ↓reduceDIte, ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  rw [hfl, run_append, run_take]
  obtain ⟨raw, g, sg, pg, ps, pre, old, zeros⟩ := h
  have hs325 : start20 MixedWindow.k8 = 325 := rfl
  have hdom325 : Domain 325 x p raw := hs325 ▸ pre.domain
  have hinp325 : InputAt 325 (signedAt 325 x p g sg) raw := hs325 ▸ pre.input
  have hcut325 := pre.cut
  rw [hs325] at hcut325
  have nums := actualNumbers20 MixedWindow.k8 x p good
  have hnums_sm : Shadow7.SmallIfFar (sbP20 325) 20 (unsigned 325 x p) := hs325 ▸ nums.small.1
  have hnums_odd : (unsigned 325 x p).v % 2 = 1 := hs325 ▸ nums.odd
  have hist := WideReference20.pulled_history20 MixedWindow.k8 pre.domain
  have inp := readInput 325 x p raw g sg hinp325
  let T := Shadow.reduced (sbP20 325) 20 (unsigned 325 x p)
  let Z := encode g sg T.u T.v
  have to' : T.v % 2 = 1 := shadow_odd20 (sbP20 325) (unsigned 325 x p) hnums_sm hnums_odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum g sg _ _ (by omega)
  have ready := EnterJ20.ready_pending_at MixedWindow.k8 raw s (unsigned (start20 MixedWindow.k8) x p) g sg m nums.small.1 pre.cut (hs325.symm ▸ inp) hist
  have scr := scratch_raw_clean20 MixedWindow.k8 d raw s m x p good pre.domain _ _ _ Z parity (by simpa only [hs325] using ready.2.1) pre.cut
  have hpt305 : prevTick20 MixedWindow.k8 = start20 (prev20 MixedWindow.k8) := rfl
  have prevOdd : (unsigned (prevTick20 MixedWindow.k8) x p).v % 2 = 1 :=
    hpt305.symm ▸ (actualNumbers20 (prev20 MixedWindow.k8) x p good).odd
  have prevSm : PrevSmall20 MixedWindow.k8 (unsigned (prevTick20 MixedWindow.k8) x p) :=
    hpt305.symm ▸ (actualNumbers20 (prev20 MixedWindow.k8) x p good).small.1
  have adm := admitted20 MixedWindow.k8 d x p good raw s m pre.domain g sg pre.cut (hs325.symm ▸ inp) scr
    (unsigned (prevTick20 MixedWindow.k8) x p) pg ps (prevCross20 MixedWindow.k8 x p) prevOdd prevSm pre.facts
  have hred20 := leaveP20Red_pair MixedWindow.k8 (run (nextWindow20 MixedWindow.k8 d) m s) (unsigned (start20 MixedWindow.k8) x p) g sg adm.1
  rw [hred20.1]
  have ep := endpoint20_reentry d x p good raw s m (m.drop (measurementCount (nextWindow20 MixedWindow.k8 d)))
    hdom325 g sg hcut325 inp scr (unsigned (prevTick20 MixedWindow.k8) x p) pg ps (prevCross20 MixedWindow.k8 x p) prevOdd prevSm pre.facts
  have carried := WideReference20.stepInput20 325 20 (sbP20 325) x p (by decide) (by decide)
    good raw (run (nextWindow20 MixedWindow.k8 d) m s) g sg hdom325 hinp325 hnums_sm
  have canon := unique_input hinp325 (fixed_input 325 x p (by decide) good raw hdom325)
  have hend_prev : ∀ b : MixedGeo.Bank, b.val < 15 → MixedGeo.endTick b ≤ 305 := by decide +kernel
  have h345 : (325 : Nat) + 20 = 345 := rfl
  refine ⟨WideReference20.endRaw 325 20 20 raw (run (nextWindow20 MixedWindow.k8 d) m s),
    (flags20 (unsigned 325 x p) g sg).1, (flags20 (unsigned 325 x p) g sg).2, g, sg,
    ⟨h345 ▸ carried.1, by rw [← h345, flags20_eq]; exact carried.2, ep.1, ep.2, canon⟩, ?_, ?_⟩
  · rw [bankMask_succ ⟨15, by decide⟩, show MixedGeo.endTick ⟨15, by decide⟩ = 325 by decide,
      show (300 : Nat) = 325 + 20 - 45 from rfl]
    rw [hs325] at old
    have hstep := ordinary20_step MixedWindow.k8 d x good raw s g sg pg ps m pre
    rw [hs325, show prevLen20 MixedWindow.k8 = 20 from rfl] at hstep
    refine extend_step d 325 20 (by decide) (by decide)
      (bankMask 15) (MixedGeo.cells10 (325 - 10)) gs (groups20 MixedWindow.k8) raw initial _ old
      hstep ?_ ?_ ?_
    · intro q hq; obtain ⟨r, hr, e⟩ := bankMask_cells 15 305 hend_prev q hq; exact ⟨r, by omega, e⟩
    · intro q hq; obtain ⟨r, hr, e⟩ := groupProg_cells d gs 305 hgs q hq; exact ⟨r, by omega, e⟩
    · intro q hq used
      obtain ⟨r, hr, e⟩ := bankMask_cells 15 305 hend_prev q hq
      have hge : ∃ r', 305 ≤ r' ∧ r' < 512 ∧ (q = base r' ∨ q = base (1028 + r')) := by
        rw [show groups20 MixedWindow.k8 = [53] ++ [54] by decide, groupProg_append, wires_append, Finset.mem_union,
          groupProg_singleton, groupProg_singleton] at used
        rcases used with u | u
        · obtain ⟨r', r1, r2, e'⟩ := OrdinaryChainW.encode_cells d _ q u; exact ⟨r', by omega, by omega, e'⟩
        · obtain ⟨r', r1, r2, e'⟩ := OrdinaryChainW.encode_cells d _ q u; exact ⟨r', by omega, by omega, e'⟩
      obtain ⟨r', hr', hr2', e'⟩ := hge
      rcases e with rfl | rfl <;> rcases e' with e' | e' <;> simp only [base, Wire] at e' <;> omega
  · rw [bankHoles_succ ⟨15, by decide⟩, show MixedGeo.endTick ⟨15, by decide⟩ = 325 by decide]
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact carry20_holes 325 20 (by decide) (by decide) (by decide) (bankHoles 15)
        (fun w hw => by obtain ⟨r, _, hr, rfl⟩ := bankHoles_cells 15 305 hend_prev w hw; exact ⟨r, by omega, rfl⟩)
        raw _ zeros q hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      have hH := fun r hr => by
        have hh := holes20_step MixedWindow.k8 d x good raw s g sg pg ps m pre r hr
        rw [hs325, show prevLen20 MixedWindow.k8 = 20 from rfl] at hh
        exact hh
      rcases hq with rfl | rfl | rfl | rfl
      · exact hH (325 - 8) (Or.inl rfl)
      · exact hH (325 - 6) (Or.inr (Or.inl rfl))
      · exact hH (325 - 3) (Or.inr (Or.inr (Or.inl rfl)))
      · exact hH (325 - 1) (Or.inr (Or.inr (Or.inr rfl)))

theorem ord_345 (gs : List Nat) (d : Bool) (x : Nat) (good : Bounds x p)
    (hgs : ∀ i ∈ gs, 40 + 5 * i + 5 ≤ 325)
    (initial s : State) (m : List Bool) (h : Ord345 16 gs d x initial s) :
    let ch5 := ([Shadow7.enterP MixedWindow.j20, Shadow7.routed MixedWindow.j20 0 1,
      MixedWindow.packW d 345 330, MixedWindow.packW d 345 335, archiveLoadP20 MixedWindow.k8 d,
      Shadow7.routed MixedWindow.j20 1 14, CRTBarrel.leave MixedWindow.j20]).flatten
    Ord15 ⟨21, by decide⟩ 17 (gs ++ [57, 58]) d x initial (run ch5 m s) := by
  have hfl : ([Shadow7.enterP MixedWindow.j20, Shadow7.routed MixedWindow.j20 0 1,
      MixedWindow.packW d 345 330, MixedWindow.packW d 345 335, archiveLoadP20 MixedWindow.k8 d,
      Shadow7.routed MixedWindow.j20 1 14, CRTBarrel.leave MixedWindow.j20]).flatten =
      nextWindow345 d ++ CRTBarrel.leave MixedWindow.j20 := by
    simp only [nextWindow345, window345, Shadow7.body, withArchive345, packProg345,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  dsimp only
  rw [hfl, run_append, run_take]
  obtain ⟨raw, g, sg, pg, ps, pre, old, zeros⟩ := h
  have nums := LeaveJ7.Admission.actualNumbers MixedWindow.j20 (by decide) (by decide) x p good
  have inp := readInput 345 x p raw g sg pre.input
  have ep := endpoint345 d x p good raw s m (m.drop (measurementCount (nextWindow345 d)))
    pre.domain g sg pre.cut inp pg ps _ pre.facts
  have domP := rawPack325_domain d x p raw pre.domain
  have inpP := rawPack325_input d raw _ pre.input
  have carried := stepInput_gen_shadow7 345 (Shadow7.sbP 345) x p (by decide) (by decide) good (rawPack325 d raw)
    (run (nextWindow345 d) m s) g sg domP inpP nums.farSmall
  have canon := unique_input pre.input (fixed_input 345 x p (by decide) good raw pre.domain)
  have hend_prev : ∀ b : MixedGeo.Bank, b.val < 16 → MixedGeo.endTick b ≤ 325 := by decide +kernel
  refine ⟨WideReference.endRaw 345 (rawPack325 d raw) (run (nextWindow345 d) m s),
    (LeaveJ7.Admission.flags (unsigned 345 x p) g sg).1,
    (LeaveJ7.Admission.flags (unsigned 345 x p) g sg).2, g, sg,
    ⟨carried.1, by rw [flags15_eq]; exact carried.2, ep.2.1, ep.2.2.1, canon⟩, ?_, ?_⟩
  · rw [bankMask_succ ⟨16, by decide⟩, show MixedGeo.endTick ⟨16, by decide⟩ = 345 by decide,
      show start ⟨21, by decide⟩ = 345 + 15 from rfl]
    rw [show (300 : Nat) = 345 - 45 from rfl] at old
    refine extend_step d 345 15 (by decide) (by decide)
      (bankMask 16) (MixedGeo.cells10 (345 - 10)) gs [57, 58] raw initial _ old
      (ordinary345_step d x good raw s g sg pg ps m pre) ?_ ?_ ?_
    · intro q hq; obtain ⟨r, hr, e⟩ := bankMask_cells 16 325 hend_prev q hq; exact ⟨r, by omega, e⟩
    · intro q hq; obtain ⟨r, hr, e⟩ := groupProg_cells d gs 325 hgs q hq; exact ⟨r, by omega, e⟩
    · intro q hq used
      obtain ⟨r, hr, e⟩ := bankMask_cells 16 325 hend_prev q hq
      change q ∈ wires (groupProg d ([57] ++ [58])) at used
      rw [groupProg_append, wires_append, Finset.mem_union, groupProg_singleton, groupProg_singleton] at used
      rcases used with u | u
      · obtain ⟨r', r1, r2, e'⟩ := OrdinaryChainW.encode_cells d _ q u
        rcases e with rfl | rfl <;> rcases e' with e' | e' <;> simp only [base, Wire] at e' <;> omega
      · obtain ⟨r', r1, r2, e'⟩ := OrdinaryChainW.encode_cells d _ q u
        rcases e with rfl | rfl <;> rcases e' with e' | e' <;> simp only [base, Wire] at e' <;> omega
  · rw [bankHoles_succ ⟨16, by decide⟩, show MixedGeo.endTick ⟨16, by decide⟩ = 345 by decide]
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · apply OrdinaryChainW.carry 345 (by decide) (bankHoles 16) ?_ ?_ (rawPack325 d raw) _ ?_ q hq
      · intro w hw hit
        obtain ⟨r, _, hr, rfl⟩ := bankHoles_cells 16 325 hend_prev w hw
        obtain ⟨r', r1, r2, e'⟩ := WideReference.old_cell hit
        have hs345 : oldStart 345 = 330 ∧ oldCount 345 = 15 := by decide
        rw [hs345.1] at r1 r2; rw [hs345.2] at r2
        rcases e' with e' | e' <;> simp only [base, Wire] at e' <;> omega
      · intro w hw
        obtain ⟨r, _, hr, rfl⟩ := bankHoles_cells 16 325 hend_prev w hw
        right; simp only [base, Wire]; omega
      · intro w hw
        obtain ⟨r, _, hr, rfl⟩ := bankHoles_cells 16 325 hend_prev w hw
        have hout : (rawPack325 d raw).basis (base (1028 + r)) = raw.basis (base (1028 + r)) := by
          apply run_preserves_outside; intro used
          obtain ⟨r', r1, r2, e' | e'⟩ := OrdinaryChainW.encode_cells d 325 _ used <;> simp only [base, Wire] at e' <;> omega
        rw [hout]; exact zeros _ hw
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact holes345_step d x good raw s g sg pg ps m pre (345 - 8) (Or.inl rfl)
      · exact holes345_step d x good raw s g sg pg ps m pre (345 - 6) (Or.inr (Or.inl rfl))
      · exact holes345_step d x good raw s g sg pg ps m pre (345 - 3) (Or.inr (Or.inr (Or.inl rfl)))
      · exact holes345_step d x good raw s g sg pg ps m pre (345 - 1) (Or.inr (Or.inr (Or.inr rfl)))

theorem ord_15_suffix_step (i k k1 : Fin 26) (hk : k.val = i.val + 1) (hk1 : k1.val = k.val + 1)
    (h21 : 21 ≤ k.val) (h24 : k.val ≤ 24) (n : Nat) (hn : n = k.val - 4) (gs : List Nat) (d : Bool)
    (x : Nat) (good : Bounds x p) (hgs : ∀ g ∈ gs, 40 + 5 * g + 5 ≤ start k - 15)
    (initial s : State) (m : List Bool) (h : Ord15 k n gs d x initial s) :
    Ord15 k1 (n + 1) (gs ++ [(start k - 15 - 40) / 5]) d x initial (run (MixedWindow.block15F d i k).flatten m s) := by
  have pk : NativeJ7.prev k = i := Fin.ext (by simp only [NativeJ7.prev]; omega)
  have hfl : (MixedWindow.block15F d i k).flatten = NativeJ7.nextWindow k d ++ CRTBarrel.leave k := by
    rw [← pk]
    simp only [MixedWindow.block15F, MixedWindow.packW, NativeJ7.nextWindow, NativeJ7.window,
      Shadow7.body, NativeJ7.withArchive, NativeJ7.program, List.flatten_cons, List.flatten_nil,
      List.append_nil, List.append_assoc]
  rw [hfl, run_append, run_take]
  obtain ⟨raw, g, sg, pg, ps, pre, old, zeros⟩ := h
  have hwf : WindowParams.first.val = 0 := rfl
  have hfb : WideReference.firstBlock = 45 := rfl
  have hsk : start k = 45 + 15 * k.val := rfl
  rw [StockWindowW7.sameAt StockWindowW7.leaves22.scratch k (by omega) h24 d x p good raw s g sg pg ps m pre]
  obtain ⟨a, b, c, e, pre'⟩ := OrdinaryChainG.pinnedG 1 24 (by decide) (by decide) StockWindowW7.leaves22.endpoint
    StockWindowW7.leaves22.scratch k k1 hk1 (by omega) h24 d x good raw s g sg pg ps m pre
  have step := OrdinaryChainG.ordinaryG WindowParams.first rfl k (by omega) h24 d x good raw s g sg pg ps m pre
  have hsk1 : start k1 = start k + 15 := by simp only [start]; omega
  have hend_prev : ∀ b' : MixedGeo.Bank, b'.val < n → MixedGeo.endTick b' ≤ start k - 15 :=
    fun b' hb' => endTick15_prev_ord k h21 h24 b' (by omega)
  have hend_cur : MixedGeo.endTick ⟨n, by omega⟩ = start k := by
    have := endTick15_cur_ord k h21 h24; simpa only [hn] using this
  have hgp_eq : groupProg d [(start k - 15 - 40) / 5] = Rolling1588.encodeAt base d (start k - 15) := by
    rw [groupProg_singleton]; congr 1; simp only [start]; omega
  refine ⟨WideReference.endRaw (start k) raw (run (NativeJ7.nextWindow k d) m s), a, b, c, e, pre', ?_, ?_⟩
  · rw [bankMask_succ ⟨n, by omega⟩, hend_cur, hsk1]
    refine extend_step d (start k) 15 (by simp only [start]; omega) (by simp only [start]; omega)
      (bankMask n) (MixedGeo.cells10 (start k - 10)) gs [(start k - 15 - 40) / 5] raw initial _ old
      (by rw [hgp_eq]; exact step) ?_ ?_ ?_
    · intro q hq; obtain ⟨r, hr, e'⟩ := bankMask_cells n (start k - 15) hend_prev q hq; exact ⟨r, by omega, e'⟩
    · intro q hq; obtain ⟨r, hr, e'⟩ := groupProg_cells d gs (start k - 15) hgs q hq; exact ⟨r, by omega, e'⟩
    · intro q hq used
      rw [hgp_eq] at used
      obtain ⟨r, hr, e'⟩ := bankMask_cells n (start k - 15) hend_prev q hq
      obtain ⟨r', r1, r2, e''⟩ := OrdinaryChainW.encode_cells d (start k - 15) q used
      rcases e' with rfl | rfl <;> rcases e'' with e'' | e'' <;> simp only [base, Wire] at e'' <;> omega
  · rw [bankHoles_succ ⟨n, by omega⟩, hend_cur]
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · apply OrdinaryChainW.carry (start k) (by simp only [start]; omega) (bankHoles n) ?_ ?_ raw _ zeros q hq
      · intro w hw hit
        obtain ⟨r, _, hr, rfl⟩ := bankHoles_cells n (start k - 15) hend_prev w hw
        obtain ⟨r', r1, r2, e'⟩ := WideReference.old_cell hit
        have hne : start k ≠ WideReference.firstBlock := by simp only [start, WideReference.firstBlock]; omega
        rw [oldStart_interior hne] at r1 r2; rw [oldCount_interior hne] at r2
        rcases e' with e' | e' <;> simp only [base, Wire] at e' <;> omega
      · intro w hw
        obtain ⟨r, _, hr, rfl⟩ := bankHoles_cells n (start k - 15) hend_prev w hw
        right; simp only [base, Wire]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact OrdinaryChainG.holesG WindowParams.first rfl StockWindowW7.leaves22.scratch k (by omega) (by omega) h24 d x good raw s g sg pg ps m pre _ (Or.inl rfl)
      · exact OrdinaryChainG.holesG WindowParams.first rfl StockWindowW7.leaves22.scratch k (by omega) (by omega) h24 d x good raw s g sg pg ps m pre _ (Or.inr (Or.inl rfl))
      · exact OrdinaryChainG.holesG WindowParams.first rfl StockWindowW7.leaves22.scratch k (by omega) (by omega) h24 d x good raw s g sg pg ps m pre _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact OrdinaryChainG.holesG WindowParams.first rfl StockWindowW7.leaves22.scratch k (by omega) (by omega) h24 d x good raw s g sg pg ps m pre _ (Or.inr (Or.inr (Or.inr rfl)))

theorem mixed_plain_eq :
    ((((((((((((([0, 1, 4, 7, 10, 13, 16, 19] ++ groups20 ⟨0, by decide⟩) ++
      groups20 ⟨1, by decide⟩) ++ groups20 ⟨2, by decide⟩) ++ groups20 ⟨3, by decide⟩) ++
      groups20 ⟨4, by decide⟩) ++ groups20 ⟨5, by decide⟩) ++ groups20 ⟨6, by decide⟩) ++
      groups20 ⟨7, by decide⟩) ++ groups20 ⟨8, by decide⟩) ++ [57, 58]) ++
      [(start ⟨21, by decide⟩ - 15 - 40) / 5]) ++ [(start ⟨22, by decide⟩ - 15 - 40) / 5]) ++
      [(start ⟨23, by decide⟩ - 15 - 40) / 5]) ++ [(start ⟨24, by decide⟩ - 15 - 40) / 5] ++ [73] =
      MixedGeo.plain := by
  decide +kernel

theorem bankHoles_22_eq : bankHoles 22 = MixedGeo.holes := by decide +kernel

theorem census_mixed (w : Wire) (hw : w ∈ bankMask 22) :
    w ∈ MixedGeo.holes ∨ OB5.sig 420 w ∈ MixedGeo.archives := by
  simp only [bankMask, List.take_of_length_le (by simp : (List.finRange 22).length ≤ 22),
    List.mem_flatMap, List.mem_finRange, true_and] at hw
  obtain ⟨b, hb⟩ := hw
  exact MixedGeo.cells_census b w hb

/-- End-to-end ordinary-chain agreement of `MixedWindow.forwardMixed d` with `common d raw` off `MixedGeo.archives`. -/
theorem wiresMixed (d : Bool) (x : Nat) (good : Bounds x p) (raw : State) (m : List Bool)
    (stage : Rolling1588.Integer.Stage base d x p 45 raw.basis) :
    ∀ q ∉ MixedGeo.archives,
      (run (MixedWindow.forwardMixed d) m (pullState (OB5.sig 44) raw)).basis q =
      (common d raw).basis q := by
  let ch1 := ([Shadow7.portalP 45, Shadow7.enterP MixedWindow.j0, Shadow7.routed MixedWindow.j0 0 1,
    MixedWindow.packW d 45 45, Shadow7.routed MixedWindow.j0 1 14, CRTBarrel.leave MixedWindow.j0]).flatten
  let ch2 := (MixedWindow.prefixPairs.flatMap fun p => MixedWindow.block15F d p.1 p.2).flatten
  let ch3 := ([Shadow7.enterP MixedWindow.j7, Shadow7.routed MixedWindow.j7 0 1, MixedWindow.packW d 150 140,
    Shadow7.archiveLoadP MixedWindow.j6 d, Shadow7.routed MixedWindow.j7 1 14, leave150To20Red]).flatten
  let ch5 := ([Shadow7.enterP MixedWindow.j20, Shadow7.routed MixedWindow.j20 0 1,
    MixedWindow.packW d 345 330, MixedWindow.packW d 345 335, archiveLoadP20 MixedWindow.k8 d,
    Shadow7.routed MixedWindow.j20 1 14, CRTBarrel.leave MixedWindow.j20]).flatten
  let ch7 := (exitF CRTBarrel.params d 420).flatten
  let p0 := ch1 ++ ch2
  let p1 := p0 ++ ch3
  let p2 := p1 ++ (MixedWindow.block20F d ⟨0, by decide⟩).flatten
  let p3 := p2 ++ (MixedWindow.block20F d ⟨1, by decide⟩).flatten
  let p4 := p3 ++ (MixedWindow.block20F d ⟨2, by decide⟩).flatten
  let p5 := p4 ++ (MixedWindow.block20F d ⟨3, by decide⟩).flatten
  let p6 := p5 ++ (MixedWindow.block20F d ⟨4, by decide⟩).flatten
  let p7 := p6 ++ (MixedWindow.block20F d ⟨5, by decide⟩).flatten
  let p8 := p7 ++ (MixedWindow.block20F d ⟨6, by decide⟩).flatten
  let p9 := p8 ++ (MixedWindow.block20F d ⟨7, by decide⟩).flatten
  let p10 := p9 ++ (MixedWindow.block20F d ⟨8, by decide⟩).flatten
  let p11 := p10 ++ ch5
  let p12 := p11 ++ (MixedWindow.block15F d ⟨20, by decide⟩ ⟨21, by decide⟩).flatten
  let p13 := p12 ++ (MixedWindow.block15F d ⟨21, by decide⟩ ⟨22, by decide⟩).flatten
  let p14 := p13 ++ (MixedWindow.block15F d ⟨22, by decide⟩ ⟨23, by decide⟩).flatten
  let p15 := p14 ++ (MixedWindow.block15F d ⟨23, by decide⟩ ⟨24, by decide⟩).flatten
  have hf : MixedWindow.forwardMixed d = p15 ++ ch7 := by
    have hfr : List.finRange 9 =
        [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩,
         ⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩, ⟨8, by decide⟩] := by decide
    simp only [MixedWindow.forwardMixed, MixedWindow.forwardL,
      p15, p14, p13, p12, p11, p10, p9, p8, p7, p6, p5, p4, p3, p2, p1, p0,
      ch1, ch2, ch3, ch5, ch7, hfr,
      MixedWindow.suffixPairs, exitF, CRTBarrel.params, Shadow7.params, ofParts, MixedWindow.tickW, MixedWindow.packW,
      List.flatMap_cons, List.flatMap_nil, List.flatten_cons, List.flatten_nil, List.flatten_append,
      List.append_nil, List.append_assoc]
  let init := pullState (OB5.sig 44) raw
  let g1 : List Nat := [0, 1, 4, 7, 10, 13, 16, 19]
  let g2 := g1 ++ groups20 ⟨0, by decide⟩
  let g3 := g2 ++ groups20 ⟨1, by decide⟩
  let g4 := g3 ++ groups20 ⟨2, by decide⟩
  let g5 := g4 ++ groups20 ⟨3, by decide⟩
  let g6 := g5 ++ groups20 ⟨4, by decide⟩
  let g7 := g6 ++ groups20 ⟨5, by decide⟩
  let g8 := g7 ++ groups20 ⟨6, by decide⟩
  let g9 := g8 ++ groups20 ⟨7, by decide⟩
  let g10 := g9 ++ groups20 ⟨8, by decide⟩
  let g11 := g10 ++ [57, 58]
  let g12 := g11 ++ [(start ⟨21, by decide⟩ - 15 - 40) / 5]
  let g13 := g12 ++ [(start ⟨22, by decide⟩ - 15 - 40) / 5]
  let g14 := g13 ++ [(start ⟨23, by decide⟩ - 15 - 40) / 5]
  let g15 := g14 ++ [(start ⟨24, by decide⟩ - 15 - 40) / 5]
  have o0 : Ord15 MixedWindow.j7 6 [0, 1, 4, 7, 10, 13, 16] d x raw (run p0 m init) :=
    ord_prefix d x good raw m stage
  have o1 : Ord20 ⟨0, by decide⟩ 7 g1 d x raw (run p1 m init) := by
    rw [show p1 = p0 ++ ch3 from rfl, run_append, run_take]; exact ord_150To20 d x good raw _ _ o0
  have o2 : Ord20 ⟨1, by decide⟩ 8 g2 d x raw (run p2 m init) := by
    rw [show p2 = p1 ++ (MixedWindow.block20F d ⟨0, by decide⟩).flatten from rfl, run_append, run_take]
    exact ord_20_next ⟨0, by decide⟩ ⟨1, by decide⟩ rfl g1 d x good (by decide +kernel) raw _ _ o1
  have o3 : Ord20 ⟨2, by decide⟩ 9 g3 d x raw (run p3 m init) := by
    rw [show p3 = p2 ++ (MixedWindow.block20F d ⟨1, by decide⟩).flatten from rfl, run_append, run_take]
    exact ord_20_next ⟨1, by decide⟩ ⟨2, by decide⟩ rfl g2 d x good (by decide +kernel) raw _ _ o2
  have o4 : Ord20 ⟨3, by decide⟩ 10 g4 d x raw (run p4 m init) := by
    rw [show p4 = p3 ++ (MixedWindow.block20F d ⟨2, by decide⟩).flatten from rfl, run_append, run_take]
    exact ord_20_next ⟨2, by decide⟩ ⟨3, by decide⟩ rfl g3 d x good (by decide +kernel) raw _ _ o3
  have o5 : Ord20 ⟨4, by decide⟩ 11 g5 d x raw (run p5 m init) := by
    rw [show p5 = p4 ++ (MixedWindow.block20F d ⟨3, by decide⟩).flatten from rfl, run_append, run_take]
    exact ord_20_next ⟨3, by decide⟩ ⟨4, by decide⟩ rfl g4 d x good (by decide +kernel) raw _ _ o4
  have o6 : Ord20 ⟨5, by decide⟩ 12 g6 d x raw (run p6 m init) := by
    rw [show p6 = p5 ++ (MixedWindow.block20F d ⟨4, by decide⟩).flatten from rfl, run_append, run_take]
    exact ord_20_next ⟨4, by decide⟩ ⟨5, by decide⟩ rfl g5 d x good (by decide +kernel) raw _ _ o5
  have o7 : Ord20 ⟨6, by decide⟩ 13 g7 d x raw (run p7 m init) := by
    rw [show p7 = p6 ++ (MixedWindow.block20F d ⟨5, by decide⟩).flatten from rfl, run_append, run_take]
    exact ord_20_next ⟨5, by decide⟩ ⟨6, by decide⟩ rfl g6 d x good (by decide +kernel) raw _ _ o6
  have o8 : Ord20 ⟨7, by decide⟩ 14 g8 d x raw (run p8 m init) := by
    rw [show p8 = p7 ++ (MixedWindow.block20F d ⟨6, by decide⟩).flatten from rfl, run_append, run_take]
    exact ord_20_next ⟨6, by decide⟩ ⟨7, by decide⟩ rfl g7 d x good (by decide +kernel) raw _ _ o7
  have o9 : Ord20 ⟨8, by decide⟩ 15 g9 d x raw (run p9 m init) := by
    rw [show p9 = p8 ++ (MixedWindow.block20F d ⟨7, by decide⟩).flatten from rfl, run_append, run_take]
    exact ord_20_next ⟨7, by decide⟩ ⟨8, by decide⟩ rfl g8 d x good (by decide +kernel) raw _ _ o8
  have o10 : Ord345 16 g10 d x raw (run p10 m init) := by
    rw [show p10 = p9 ++ (MixedWindow.block20F d ⟨8, by decide⟩).flatten from rfl, run_append, run_take]
    exact ord_20_last g9 d x good (by decide +kernel) raw _ _ o9
  have o11 : Ord15 ⟨21, by decide⟩ 17 g11 d x raw (run p11 m init) := by
    rw [show p11 = p10 ++ ch5 from rfl, run_append, run_take]
    exact ord_345 g10 d x good (by decide +kernel) raw _ _ o10
  have o12 : Ord15 ⟨22, by decide⟩ 18 g12 d x raw (run p12 m init) := by
    rw [show p12 = p11 ++ (MixedWindow.block15F d ⟨20, by decide⟩ ⟨21, by decide⟩).flatten from rfl, run_append, run_take]
    exact ord_15_suffix_step ⟨20, by decide⟩ ⟨21, by decide⟩ ⟨22, by decide⟩ rfl rfl (by decide) (by decide) 17 rfl g11 d x good (by decide +kernel) raw _ _ o11
  have o13 : Ord15 ⟨23, by decide⟩ 19 g13 d x raw (run p13 m init) := by
    rw [show p13 = p12 ++ (MixedWindow.block15F d ⟨21, by decide⟩ ⟨22, by decide⟩).flatten from rfl, run_append, run_take]
    exact ord_15_suffix_step ⟨21, by decide⟩ ⟨22, by decide⟩ ⟨23, by decide⟩ rfl rfl (by decide) (by decide) 18 rfl g12 d x good (by decide +kernel) raw _ _ o12
  have o14 : Ord15 ⟨24, by decide⟩ 20 g14 d x raw (run p14 m init) := by
    rw [show p14 = p13 ++ (MixedWindow.block15F d ⟨22, by decide⟩ ⟨23, by decide⟩).flatten from rfl, run_append, run_take]
    exact ord_15_suffix_step ⟨22, by decide⟩ ⟨23, by decide⟩ ⟨24, by decide⟩ rfl rfl (by decide) (by decide) 19 rfl g13 d x good (by decide +kernel) raw _ _ o13
  have o15 : Ord15 ⟨25, by decide⟩ 21 g15 d x raw (run p15 m init) := by
    rw [show p15 = p14 ++ (MixedWindow.block15F d ⟨23, by decide⟩ ⟨24, by decide⟩).flatten from rfl, run_append, run_take]
    exact ord_15_suffix_step ⟨23, by decide⟩ ⟨24, by decide⟩ ⟨25, by decide⟩ rfl rfl (by decide) (by decide) 20 rfl g14 d x good (by decide +kernel) raw _ _ o14
  obtain ⟨rawF, gF, sgF, pgF, psF, preF, oldF, zerosF⟩ := o15
  let s15 := run p15 m init
  let m15 := m.drop (measurementCount p15)
  rw [hf, run_append, run_take]
  change ∀ q ∉ MixedGeo.archives, (run ch7 m15 s15).basis q = (common d raw).basis q
  obtain ⟨direct, lastHoles⟩ := OrdinaryChainG.exit420 d x good rawF s15 gF sgF pgF psF m15 preF
  have hend21 : ∀ b' : MixedGeo.Bank, b'.val < 21 → MixedGeo.endTick b' ≤ 405 := by decide +kernel
  have all : Except (bankMask 22) (pullState (OB5.sig 420) (run ch7 m15 s15))
      (run (ordinary d) [] (run (span 45 376) [] raw)) := by
    rw [bankMask_succ ⟨21, by decide⟩, show MixedGeo.endTick ⟨21, by decide⟩ = 420 by decide,
      ordinary, ← mixed_plain_eq, show (376 : Nat) = 420 + 1 - 45 from rfl]
    rw [show start ⟨25, by decide⟩ = 420 from rfl] at oldF
    refine extend_step d 420 1 (by decide) (by decide) (bankMask 21) (MixedGeo.cells10 (420 - 10)) _ [73]
      rawF raw _ oldF
      (by rw [groupProg_singleton, show (40 : Nat) + 5 * 73 = 420 - 15 from rfl]
          exact OrdinaryChainG.projectG 420 (by decide) rawF _ _ direct) ?_ ?_ ?_
    · intro q hq; obtain ⟨r, hr, e⟩ := bankMask_cells 21 405 hend21 q hq; exact ⟨r, by omega, e⟩
    · intro q hq; obtain ⟨r, hr, e⟩ := groupProg_cells d _ 405 (by decide +kernel) q hq; exact ⟨r, by omega, e⟩
    · intro q hq used
      rw [groupProg_singleton] at used
      obtain ⟨r, hr, e⟩ := bankMask_cells 21 405 hend21 q hq
      obtain ⟨r', r1, r2, e'⟩ := OrdinaryChainW.encode_cells d 405 q used
      rcases e with rfl | rfl <;> rcases e' with e' | e' <;> simp only [base, Wire] at e' <;> omega
  have zeroH : ∀ w ∈ MixedGeo.holes, (run ch7 m15 s15).basis (OB5.sig 420 w) = false := by
    rw [← bankHoles_22_eq, bankHoles_succ ⟨21, by decide⟩, show MixedGeo.endTick ⟨21, by decide⟩ = 420 by decide]
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · obtain ⟨r, _, hr, rfl⟩ := bankHoles_cells 21 405 hend21 w h
      exact OrdinaryChainG.old_hole_G 420 (by decide) d rawF _ r (by omega) direct (zerosF _ h)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact lastHoles (420 - 8) (Or.inl rfl)
      · exact lastHoles (420 - 6) (Or.inr (Or.inl rfl))
      · exact lastHoles (420 - 3) (Or.inr (Or.inr (Or.inl rfl)))
      · exact lastHoles (420 - 1) (Or.inr (Or.inr (Or.inr rfl)))
  intro q away
  have inv : OB5.sig 420 (OB5.sig 420 q) = q := OB5.sig_invol 420 (by decide) q
  generalize ey : OB5.sig 420 q = y at inv
  have goal : (common d raw).basis q =
      (eraseSites MixedGeo.holes (run (ordinary d) [] (run (span 45 376) [] raw))).basis y := by
    rw [← ey]; rfl
  rw [goal]
  by_cases hole : y ∈ MixedGeo.holes
  · simp only [eraseSites, if_pos hole]
    have z := zeroH y hole; rw [inv] at z; exact z
  · have free : y ∉ bankMask 22 := fun hit => by
      rcases census_mixed y hit with h | h
      · exact hole h
      · rw [inv] at h; exact away h
    have val := all y free
    change (run ch7 m15 s15).basis (OB5.sig 420 y) = _ at val
    rw [inv] at val
    simpa only [eraseSites, if_neg hole] using val

/-! ### Section 4: 22-Bank Stock Comparison API (`comparison`, `stored`, `Paired`, `binding`, `normalized`) -/

theorem receipt_mixed (d : Bool) (x : Nat) (good : Bounds x p) (s : State) (dom : Domain 45 x p s)
    (i : Nat) (active : i ∈ MixedGeo.packed) (row : Nat) (lim : row < 63145)
    (truth : ArchiveStockRows.Chronology (MixedGeo.packet i) x p row) (j : Fin 10) :
    let raw := run (span 45 376) [] s
    (run (StockGroupsW.batch 45 d (StockGroupsW.all 25)) [] raw).basis (MixedGeo.slot i j) =
      (CodecBitSliceVerify.get (StairArchiveNativeRows.storage (StairArchiveNativeRows.native d (MixedGeo.high i))) j).testBit row := by
  have ⟨shape, lo', hi', _⟩ := MixedGeo.packed_chart active
  let raw := run (span 45 376) [] s
  have obs := StockArchiveTruthW.native_byte 45 376 x p (by decide) good s dom (MixedGeo.packet i) lo' (by omega)
    row lim truth d (MixedGeo.high i) []
  have bit := obs.2 j
  have hlt : i < 76 := MixedGeo.packed_lt active
  have hslot : MixedGeo.slot i j = StockWindowGeo.slot 45 i j := rfl
  dsimp only
  rw [hslot, StockGroupsW.isolated 45 (by decide) d (StockGroupsW.all 25) (StockGroupsW.allNodup 25)
    (StockGroupsW.small_all 45 25 (by decide) (by decide)) raw i (StockGroupsW.inAll hlt) _
    (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)]
  change (run (Rolling1588.codeEncodeAt d (History5.historyMap base (MixedGeo.gstart i))) [] raw).basis
    (History5.historyMap base (MixedGeo.gstart i) j) = _
  rw [shape]
  exact bit

theorem comparison (d : Bool) (x : Nat) (good : Bounds x p) (s a : State) (m : List Bool)
    (stage : Rolling1588.Integer.Stage base d x p 45 s.basis)
    (results : mixedFinal StockWindowChainP.ExitPorts420 d x p a) :
    MixedArchiveSuffix.Same
      (run (Rolling1588TickGap.forward d 45 376) m (pullState (OB5.sig 44) s))
      (common d s) := by
  let raw := run (span 45 376) [] s
  have stock := StockDelayed.window d x good.nonzero good.small 45 376 (by decide) (by decide) s m stage
  change run (Rolling1588TickGap.forward d 45 376) m (pullState (OB5.sig 44) s) =
    pullState (OB5.sig 420) (run (StockDelayed.packs d 45 376) [] raw) at stock
  rw [stock, StockGroupsW.packs_bridge, StockGroupsW.stockEq d 45 25 (by decide) (by decide), common, ordinary]
  have hsmall_plain : ∀ i ∈ MixedGeo.plain, StockWindowGeo.gstart 45 i + 5 ≤ 512 := fun i hi => by
    have := MixedGeo.plain_lt hi; simp only [StockWindowGeo.gstart]; omega
  refine ⟨(StockBaselineW.phase_batch 45 d (StockGroupsW.all 25)
      (StockBaselineW.small512 45 25 (by decide) (by decide) _ (fun i hi => List.mem_range.mp hi)) raw).trans
      (StockBaselineW.phase_batch 45 d MixedGeo.plain hsmall_plain raw).symm, ?_⟩
  intro q safe
  let y := OB5.sig 420 q
  change (run (StockGroupsW.batch 45 d (StockGroupsW.all 25)) [] raw).basis y =
    (if y ∈ MixedGeo.holes then false else (run (StockGroupsW.batch 45 d MixedGeo.plain) [] raw).basis y)
  have away : OB5.sig 420 y ∉ MixedGeo.archives := by simpa only [y, OB5.sig_invol 420 (by decide)] using safe
  by_cases old : ∃ i ∈ MixedGeo.packed, y ∈ StockGroupsW.ports 45 i
  · obtain ⟨i, used, inside⟩ := old
    obtain ⟨j, _, atSite⟩ := Finset.mem_image.mp inside
    rcases MixedGeo.sparse i used j with ⟨blank, hit⟩ | covered
    · have hslot : StockWindowGeo.slot 45 i j = MixedGeo.slot i j := rfl
      rw [← atSite, hslot, if_pos hit]
      obtain ⟨_, _, _, b, hb⟩ := MixedGeo.packed_chart used
      have dom := WideReference.initial 45 x p (by decide) d s stage
      have bit := receipt_mixed d x good s dom i used (mixedRow x p b) (results b).1
        (by rw [hb]; exact mixedFinal_trace results b) j
      have cleared (k : Nat) (ok : k = 5 ∨ k = 9) :
          CodecBitSliceVerify.get (StairArchiveNativeRows.storage (StairArchiveNativeRows.native d (MixedGeo.high i))) k = 0 := by
        rcases ok with rfl | rfl <;> rfl
      exact bit.trans ((congrArg (fun n : Nat => n.testBit _) (cleared j (by rcases blank with rfl | rfl <;> decide))).trans
        (Nat.zero_testBit _))
    · exact (away (atSite ▸ covered)).elim
  · have nh : y ∉ MixedGeo.holes := fun h => by
      obtain ⟨i, used, j, e⟩ := MixedGeo.hole_slot y h
      exact old ⟨i, used, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, e.symm⟩⟩
    rw [if_neg nh]
    have hsp_plain : ∀ i ∈ MixedGeo.plain, StockWindowGeo.gstart 45 i + 5 ≤ 1028 := fun i hi => by
      have := MixedGeo.plain_lt hi; simp only [StockWindowGeo.gstart]; omega
    by_cases saved : ∃ i ∈ MixedGeo.plain, y ∈ StockGroupsW.ports 45 i
    · obtain ⟨i, mem, h⟩ := saved
      exact (StockGroupsW.isolated 45 (by decide) d (StockGroupsW.all 25) (StockGroupsW.allNodup 25)
          (StockGroupsW.small_all 45 25 (by decide) (by decide)) raw i (StockGroupsW.inAll (MixedGeo.plain_lt mem)) y h).trans
        (StockGroupsW.isolated 45 (by decide) d MixedGeo.plain MixedGeo.plain_nodup hsp_plain raw i mem y h).symm
    · have off (i : Nat) (hi : i < 76) : y ∉ StockGroupsW.ports 45 i := fun h => by
        rcases MixedGeo.split_all i hi with m' | m'
        · exact saved ⟨i, m', h⟩
        · exact old ⟨i, m', h⟩
      exact (StockGroupsW.outside 45 d (StockGroupsW.all 25) raw y (fun i hi => off i (List.mem_range.mp hi))).trans
        (StockGroupsW.outside 45 d MixedGeo.plain raw y (fun i hi => off i (MixedGeo.plain_lt hi))).symm

theorem stored (d : Bool) (x : Nat) (good : Bounds x p) (s : State) (m : List Bool)
    (stage : Rolling1588.Integer.Stage base d x p 45 s.basis) (b : MixedGeo.Bank) (row : Nat)
    (lim : row < 63145) (truth : ArchiveStockRows.Chronology (MixedGeo.bankTick b) x p row) :
    StockArchiveBanksW.nativeAt (MixedGeo.siteAt StockWindowChainP.ExitPorts420 b) d row
      (run (Rolling1588TickGap.forward d 45 376) m (pullState (OB5.sig 44) s)) := by
  let ports := MixedGeo.siteAt StockWindowChainP.ExitPorts420 b
  let z := run (StockGroupsW.batch 45 d (StockGroupsW.all 25)) [] (run (span 45 376) [] s)
  have stock :
      run (Rolling1588TickGap.forward d 45 376) m (pullState (OB5.sig 44) s) =
        pullState (OB5.sig 420) z :=
    StockArchiveBanksW.stock_state 45 25 (by decide) (by decide) (by decide) d x good s m stage
  have saved : StockArchiveBanksW.nativeAt ports d row (pullState (OB5.sig 420) z) := by
    intro j
    obtain ⟨addr, clock, used, hj⟩ := MixedGeo.chart b j
    let i := MixedGeo.groupOf b j
    let k := MixedGeo.index j
    have chronology : ArchiveStockRows.Chronology (MixedGeo.packet i) x p row :=
      (congrArg (fun t : Nat => ArchiveStockRows.Chronology t x p row) clock).mpr truth
    have dom := WideReference.initial 45 x p (by decide) d s stage
    have bit := receipt_mixed d x good s dom i used row lim chronology k
    have hbyte : CodecBitSliceVerify.get
        (StairArchiveNativeRows.storage (StairArchiveNativeRows.native d (MixedGeo.high i))) k =
          CodecBitSliceVerify.get (StairArchiveNativeCut.canonical d d) j :=
      (congrArg (fun h : Bool =>
        CodecBitSliceVerify.get (StairArchiveNativeRows.storage (StairArchiveNativeRows.native d h)) k) hj).trans
        (StockArchiveBanksW.byte d j)
    have haddr : ports j = OB5.sig 420 (MixedGeo.slot i k) :=
      (MixedGeo.site_eq StockWindowChainP.ExitPorts420 StockArchiveBanks.exitCells b j).trans addr
    exact (StockArchiveBanksW.readback 420 (by decide) z _ _ haddr).trans
      (bit.trans (congrArg (fun n : Nat => n.testBit row) hbyte))
  exact (congrArg (StockArchiveBanksW.nativeAt ports d row) stock).mpr saved

theorem common_phase (d : Bool) (x : Nat) (good : Bounds x p) (s : State)
    (stage : Rolling1588.Integer.Stage base d x p 45 s.basis) :
    (common d s).phase = s.phase := by
  have final := (MixedChain.strong d x good s [] stage).2.1
  have same := comparison d x good s _ [] stage final
  exact same.1.symm.trans (StockBaseline.forward_phase d x good 45 376 (by decide) (by decide) s [] stage)

theorem normalized (d : Bool) (x : Nat) (good : Bounds x p) (raw : State) (m : List Bool)
    (stage : Rolling1588.Integer.Stage base d x p 45 raw.basis) :
    MixedArchiveSuffix.Same
      (run (MixedWindow.forwardMixed d) m (pullState (OB5.sig 44) raw))
      (common d raw) :=
  ⟨(MixedChain.strong d x good raw m stage).1.trans (common_phase d x good raw stage).symm,
    wiresMixed d x good raw m stage⟩

end ECDSAAdd.Entrant.StairPacket.Shadow20.MixedOrd
end
-- ==== end Shadow7Wide20Ord ====

section
namespace ECDSAAdd.Entrant.StairPacket.StockStrongChain
open Arithmetic MappedCompressed IntegerPacket WideReference SkywalkRails Partial ArchivePortAction ArchiveStockRows
open StockWindowTicket WindowFold WindowChain Secp256k1 StockCanonicalRow StockWindowW7
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
attribute [local irreducible] run measurementCount key select WideReference.canonical

theorem result (d:Bool) (x:Nat) (good:Bounds x p) (raw:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 45 raw.basis) :
    let start0:=pullState (OB5.sig 44) raw
    let out:=run (Shadow20.MergeCut.forward d) m start0
    out.phase=raw.phase ∧ Shadow20.MixedChain.mixedFinal StockWindowChainP.ExitPorts420 d x p out ∧
      ∀n,run (Shadow20.MergeCut.reverse d) n out=start0 := by
  have h := Shadow20.MixedChain.strong d x good raw m stage
  rw [← (Shadow20.MergeCut.run_eq d).1, ← Shadow20.MergeCut.reverse_run_eq d] at h
  exact h

end ECDSAAdd.Entrant.StairPacket.StockStrongChain
end

section
namespace ECDSAAdd.Entrant.StairPacket.StockArchiveReference
open Arithmetic MappedCompressed WideReference
def common (d:Bool) (raw:State):State:=Shadow20.MixedOrd.common d raw
end ECDSAAdd.Entrant.StairPacket.StockArchiveReference

namespace ECDSAAdd.Entrant.StairPacket.StockArchiveBanks
open Arithmetic MappedCompressed Secp256k1 WideReference ArchivePortAction StairArchiveNativeRows CodecBitSliceVerify
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
attribute [local irreducible] run span
abbrev Bank := Shadow20.MixedGeo.Bank
def ports (b:Bank):Ports:=Shadow20.MixedGeo.bankPorts StockWindowChainP.ExitPorts420 b
def siteAt (b:Bank) (j:Fin 16):Wire:=ports b ⟨j.val,by omega⟩
def tick (b:Bank):Nat:=Shadow20.MixedGeo.bankTick b
def archives:List Wire:=Shadow20.MixedGeo.archives
def Same (a b:State):Prop:=Shadow20.MixedArchiveSuffix.Same a b
def nativeAt (d:Bool) (b:Bank) (r:Nat) (s:State):Prop:=StockArchiveBanksW.nativeAt (siteAt b) d r s

theorem site_eq (b:Bank) (j:Fin 16) : siteAt b j=Shadow20.MixedGeo.bankSite b j :=
  Shadow20.MixedGeo.site_eq StockWindowChainP.ExitPorts420 exitCells b j
theorem mem (b:Bank) (j:Fin 16) : siteAt b j∈archives := by
  rw [site_eq]; exact Shadow20.MixedGeo.bank_mem b j
theorem bank_rep (q:Wire) (h:q∈archives) : ∃(b:Bank)(j:Fin 16),siteAt b j=q :=
  Shadow20.MixedGeo.bank_rep StockWindowChainP.ExitPorts420 exitCells q h

structure Paired (d:Bool) (x:Nat) (a s:State) (rows:Bank→Nat):Prop where
  equality:Same a s
  labels:∀b,rows b<63145 ∧ ArchiveStockRows.Chronology (tick b) x p (rows b)
  custom:∀b,Kept (ports b) d (rows b) a
  stock:∀b,nativeAt d b (rows b) s

theorem Paired.through {d x a s rows} (pair:Paired d x a s rows) (P:Program)
    (off:∀q∈archives,q∉wires P) (m:List Bool):Paired d x (run P m a) (run P m s) rows:=by
  have h:=Shadow20.MixedArchiveSuffix.independent P off m a s pair.equality
  refine ⟨h.1,pair.labels,?_,?_⟩
  · intro b j
    exact (h.2 (siteAt b j) (mem b j)).trans (pair.custom b j)
  · intro b j
    exact (run_preserves_outside P m s (siteAt b j) (off _ (mem b j))).trans (pair.stock b j)

theorem safe (d:Bool) (i n:Nat) (lo:421 ≤ i) (hi:i+n ≤ 512) (q:Wire) (mem:q∈archives) :
    q∉wires (Rolling1588TickGap.forward d i n) ∧ q∉wires (Rolling1588.reverse d i n) :=
  Shadow20.MixedArchiveSuffix.safe d i n lo hi q mem
end ECDSAAdd.Entrant.StairPacket.StockArchiveBanks

namespace ECDSAAdd.Entrant.StairPacket.StockRowVector
open Arithmetic MappedCompressed Secp256k1 WideReference StockArchiveBanks
noncomputable def rows (x p:Nat) (b:Bank):Nat:=Shadow20.MixedChain.mixedRow x p b
theorem binding (d:Bool) (x:Nat) (good:Bounds x p) (raw a:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 45 raw.basis)
    (stored:Shadow20.MixedChain.mixedFinal StockWindowChainP.ExitPorts420 d x p a)
    (same:Same a (run (Rolling1588TickGap.forward d 45 376) m (pullState (OB5.sig 44) raw))) :
    Paired d x a (run (Rolling1588TickGap.forward d 45 376) m (pullState (OB5.sig 44) raw)) (rows x p) := by
  refine ⟨same, fun b => ⟨(stored b).1, Shadow20.MixedChain.mixedFinal_trace stored b⟩,
    fun b => (stored b).2.2, fun b => ?_⟩
  exact Shadow20.MixedOrd.stored d x good raw m stage b (rows x p b) (stored b).1 (Shadow20.MixedChain.mixedFinal_trace stored b)
end ECDSAAdd.Entrant.StairPacket.StockRowVector

namespace ECDSAAdd.Entrant.StairPacket.StockBaseline
open Arithmetic MappedCompressed WideReference Secp256k1 StockArchiveBanks
theorem comparison (d:Bool) (x:Nat) (good:Bounds x p) (s a:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 45 s.basis)
    (results:Shadow20.MixedChain.mixedFinal StockWindowChainP.ExitPorts420 d x p a) :
    Same (run (Rolling1588TickGap.forward d 45 376) m (pullState (OB5.sig 44) s)) (StockArchiveReference.common d s) :=
  Shadow20.MixedOrd.comparison d x good s a m stage results
end ECDSAAdd.Entrant.StairPacket.StockBaseline
end
-- ==== end build-main2 ship API ====



section

namespace ECDSAAdd.Entrant.StairPacket.WindowFieldView
open Arithmetic Secp256k1 MappedCompressed StairArchiveRelease StairArchiveNativeCut StairArchiveTen
open WindowFieldMask WindowFieldCosts WindowFieldJourney StairField2V3Seg StairPhysicalLayout
open StairField2V3LastRecX StairField2V3RecScratch StairField2V3Replay StairField2V3Delta
open StairOuterPlacement
set_option maxRecDepth 1600
set_option maxHeartbeats 300000
attribute [local irreducible] run

theorem exitFrame (c x : Nat) (t : State) (h : StairField2V3ExitRec.InvE x c t) : FrameAt x c t := by
  obtain ⟨o,X,Y,s,ctx,en,tr,_,frame,agree⟩ := h
  exact ⟨o,X,Y,s,ctx,en,tr,frame,agree⟩

/-- Instantiate the three real windows from an odd-word cut endpoint `OCut`. -/
theorem ocaller (d : Bool) (x : Nat) (rows : Nat→Nat) (rb : ∀j∈bankIds,rows j<63145)
    (history : ∀j∈bankIds,ArchiveStockRows.Chronology (5*j-5) x ECDSAAdd.p (rows j))
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (en : origin (base 2400)=true) (tr : TraceOK x origin)
    (actual ref : State) (m : List Bool)
    (initial : Fits rows (initialCode d) actual (pullIn ref))
    (start : OCut (if d then 1 else 85) origin (pullIn ref))
    (htag : TagReady (pullIn ref)) :
    Fits rows (finalCode d (plan d) (initialCode d)) (run (group84 d) m actual)
      (run (PacketSequence.program d (opk d) 1 84) (oreferenceTape1542 d m) (pullIn ref)) :=
  othree_run d x rows rb origin ctx en tr history m actual (pullIn ref) initial start htag
end ECDSAAdd.Entrant.StairPacket.WindowFieldView

end

section

namespace ECDSAAdd.Entrant.Stair44Kernel
open Arithmetic MappedCompressed Secp256k1 DirectSkywalk StairConcreteAssembly Rolling1588Lifetime
open ParityXExitInverse23Kernel
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000
attribute [local irreducible] run measurementCount wires renameProgram

def finishM := Six505.merged6 ++ Six505.packP false ++ ForwardSixPlacement.after false ++ skywalkArithmeticClear base
def mulLead := renameProgram phaseHost (openR false 489 ++ finishM)
def beforeX := (mulLead ++ StairHostsSchedule.exitFieldHosted checkpointPrimitives hostPlan) ++
  renameProgram phaseHost checkpointPrimitives.firstUnpack
def stockBeforeX := Stair44MultiplyCut.beforeClose hostPlan ++ renameProgram phaseHost checkpointPrimitives.firstUnpack
def mulRawTail (k : Nat) := Stair44WalkRun.backward true 409 ++ renameProgram rawX (x1N k)
def stockTail (k : Nat) := Rolling1588.reverse true 1 424 ++ x1N k
def multiplication (k : Nat) := beforeX ++ renameProgram phaseHost (mulRawTail k)
def outMap : Equiv.Perm Wire := (phaseHost.symm.trans rawOut).trans phaseHost

theorem actualOpening : Rolling1588TickGap.firstPhase false = openS false 489 ++ finishM := by
  simp only [Rolling1588TickGap.firstPhase, Rolling1588TickGap.tailPhase, Rolling1588TickGap.stackForward,
    Six505.stackForward6,openS,finishM,List.append_assoc]

theorem leadCountM : measurementCount mulLead = measurementCount StairField2V3Replay.exitReferenceOpening := by
  rw [StairField2V3Replay.exitReferenceOpening,actualOpening,mulLead,(renameProgram_counts _ _).2,
    (renameProgram_counts _ _).2,measurementCount_append,measurementCount_append,open_count]

theorem leadRunM (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    run mulLead m s=run StairField2V3Replay.exitReferenceOpening m s := by
  apply MappedCompressed.pullState_perm_injective phaseHost
  rw [mulLead, StairField2V3Replay.exitReferenceOpening,run_rename _ phaseHost.injective,
    run_rename _ phaseHost.injective,StairField13V3Clean.pull_phaseHost_exit F,actualOpening]
  exact with_tail false 489 F.x _ (by decide) F.x_pos F.x_lt F.sharedNodup s F.input _ m

theorem prefixCount (A B V W : Program) (h : measurementCount A=measurementCount B) :
    measurementCount ((A++V)++W)=measurementCount ((B++V)++W) := by
  simp only [measurementCount_append,h]

theorem prefixRun (A B V W : Program) (s : State) (m : List Bool)
    (cnt : measurementCount A=measurementCount B) (same : ∀ n,run A n s=run B n s) :
    run ((A++V)++W) m s=run ((B++V)++W) m s := by
  simp only [run_append,measurementCount_append,cnt,same]

theorem countHead : measurementCount beforeX=measurementCount stockBeforeX :=
  prefixCount mulLead StairField2V3Replay.exitReferenceOpening
    (StairHostsSchedule.exitFieldHosted checkpointPrimitives hostPlan)
    (renameProgram phaseHost checkpointPrimitives.firstUnpack) leadCountM

theorem runHead (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    run beforeX m s=run stockBeforeX m s :=
  prefixRun mulLead StairField2V3Replay.exitReferenceOpening
    (StairHostsSchedule.exitFieldHosted checkpointPrimitives hostPlan)
    (renameProgram phaseHost checkpointPrimitives.firstUnpack) s m leadCountM (leadRunM k F)

theorem stockShape (k : Nat) : StairHostsSchedule.exitKernel checkpointPrimitives hostPlan k=
    stockBeforeX ++ renameProgram phaseHost (stockTail k) := by
  simp only [StairHostsSchedule.exitKernel,stockBeforeX,Stair44MultiplyCut.beforeClose,
    StairField2V3Replay.exitReferenceOpening,StairHostsSchedule.lastXN,StairSchedule.stackReverse15,
    stockTail,Six505.rename_append,List.append_assoc]

theorem actualStockZeros (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    let out := run (StairHostsSchedule.exitKernel checkpointPrimitives hostPlan k) m s
    (pullState phaseHost out).basis (base 1026)=false ∧ (pullState phaseHost out).basis (base 514)=false := by
  have old := StairCallerReplay.hostedExit_pw hostReplay k F.k_lt F.sharedNodup F.historyAbove F.selectorsAway
    F.transcript F.x F.Y F.x_pos F.x_lt s m F.input F.selectorG_zero F.selectorS_zero
  have info := kernelX_correct k F.k_lt F.sharedNodup F.historyAbove F.selectorsAway F.transcript
    F.x F.Y F.x_pos F.x_lt s m F.input F.selectorG_zero F.selectorS_zero
  dsimp only
  rw [old]
  have z (j : Nat) (h : j=721 ∨ j=514) : (run (kernelX k) m s).basis (base j)=false := by
    rcases h with rfl|rfl
    all_goals exact (info.2.2.2 _ (by decide) (by decide)).trans (F.input.2.2 _ (by decide) (by decide) (by decide))
  simp only [pullState,show phaseHost (base 1026)=base 721 by decide +kernel,
    show phaseHost (base 514)=base 514 by decide +kernel]
  simpa only [ParityEven.put,writeBit,Function.update_of_ne (by decide : base 721≠pkP),
    Function.update_of_ne (by decide : base 514≠pkP)] using And.intro (z 721 (Or.inl rfl)) (z 514 (Or.inr rfl))

theorem tailJoin (beforeX stockBeforeX : Program) (old : Nat→Program) (k x : Nat) {s : State} (m : List Bool)
    (countHead : measurementCount beforeX=measurementCount stockBeforeX)
    (runHead : ∀ u,run beforeX u s=run stockBeforeX u s)
    (hp : 0<x) (hx : x<p)
    (quantified : ∀u,∃ (s1 : State) (enc : List Bool),W.CompactSkywalkStage base
      (SkywalkRails.encode false false (x:Int) (p:Int)) 1 s1.basis ∧
      pullState phaseHost (run stockBeforeX u s)=run (Rolling1588TickGap.forward true 1 424) enc s1)
    (stockShape : old k=stockBeforeX ++ renameProgram phaseHost (stockTail k))
    (z0 : (pullState phaseHost (run (old k) m s)).basis (base 1026)=false ∧ (pullState phaseHost (run (old k) m s)).basis (base 514)=false) :
    run (beforeX ++ renameProgram phaseHost (mulRawTail k)) m s=pullState outMap.symm (run (old k) m s) := by
  let out := run (old k) m s
  let suffix := m.drop (measurementCount stockBeforeX)
  let tape := m.take (measurementCount stockBeforeX)
  obtain ⟨v,ev⟩ : ∃ u : State,run stockBeforeX tape s=u := ⟨_,rfl⟩
  have quant : ∃ s1 enc,
      W.CompactSkywalkStage base (SkywalkRails.encode false false (x:Int) (p:Int)) 1 (State.basis s1) ∧
      pullState phaseHost v=run (Rolling1588TickGap.forward true 1 424) enc s1 := by
    rw [←ev];exact quantified tape
  obtain ⟨s1,enc,stage,eq⟩ := quant
  have src : pullState phaseHost out=run (stockTail k) suffix (pullState phaseHost v) := by
    change pullState phaseHost (run (old k) m s)=_
    rw [stockShape,run_append]
    change pullState phaseHost (run (renameProgram phaseHost (stockTail k)) suffix (run stockBeforeX tape s))=_
    rw [ev,run_rename _ phaseHost.injective]
  have z := z0
  have reduce := reverseX k x hp hx s1 stage (pullState phaseHost v) enc eq suffix
  change run (mulRawTail k) suffix _ = pullState rawX.symm (run (stockTail k) suffix _) at reduce
  rw [←src,xAfter _ z.1 z.2] at reduce
  change run (beforeX ++ renameProgram phaseHost (mulRawTail k)) m s=pullState outMap.symm out
  rw [run_append,countHead,runHead];change run _ suffix (run stockBeforeX tape s)=_
  rw [ev]
  apply MappedCompressed.pullState_perm_injective phaseHost
  rw [run_rename _ phaseHost.injective,reduce]
  apply State.extensionality
  · simp only [out, pullState]
  · funext q
    simp only [out,pullState,outMap,Equiv.symm_trans_apply,Equiv.symm_symm,Equiv.symm_apply_apply]

theorem mul_run (k : Nat) {s : State} (F : ExitFrame k s) (m : List Bool) :
    run (multiplication k) m s=pullState outMap.symm
      (run (StairHostsSchedule.exitKernel checkpointPrimitives hostPlan k) m s) := by
  apply tailJoin beforeX stockBeforeX (StairHostsSchedule.exitKernel checkpointPrimitives hostPlan)
    k F.x m countHead (runHead k F) F.x_pos F.x_lt _ (stockShape k) (actualStockZeros k F m)
  intro u
  rw [stockBeforeX,run_append]
  exact Stair44MultiplyCut.pool k F _ _

end ECDSAAdd.Entrant.Stair44Kernel

end

section

namespace ECDSAAdd.Entrant.Stair44Placement
open Arithmetic MappedCompressed Baselines StairPlaceFast Stair44PointMap Stair44WalkMap Stair44Kernel
set_option maxRecDepth 20000
set_option maxHeartbeats 2500000

def phys (q : Wire) := wireFn2 layout (Rolling1588Lifetime.phaseHost q)
def fast (q : Wire) := pwB (swB 785 1813 (phaseHostB q)-16)

theorem phys_fast (q : Wire) : phys q=fast q := by
  simp only [phys,fast,wireFn2_eqN,phaseHost_eqN,phaseHostB,phaseHostN,pwB_eq,swB_eq]

def test (q : Wire) := fast (first q)==integerFirst (fast q) &&
  fast (rawX q)==duringX (fast q) && fast (rawOut q)==outer (fast q)

def nearOutput (y : Nat) : Prop :=
  (4615 ≤ y ∧ y ≤ 4619) ∨ (4835 ≤ y ∧ y ≤ 4839) ∨ y = 4629

def nearIndex (i : Nat) : Prop :=
  (500 ≤ i ∧ i ≤ 504) ∨ (720 ≤ i ∧ i ≤ 724) ∨ i = 514

theorem outsideMeta (j : Nat) : ¬ nearOutput (metaN j) := by
  unfold nearOutput
  rcases Nat.lt_or_ge j 12 with hj | hj
  · have h : ∀ k : Fin 12, ¬ ((4615 ≤ metaN k.val ∧ metaN k.val ≤ 4619) ∨
        (4835 ≤ metaN k.val ∧ metaN k.val ≤ 4839) ∨ metaN k.val = 4629) := by decide +kernel
    exact h ⟨j, hj⟩
  · have h0 : metaN j = 0 := by
      simp only [metaN, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
        show j ≠ 3 by omega, show j ≠ 4 by omega, show j ≠ 5 by omega, show j ≠ 6 by omega,
        show j ≠ 7 by omega, show j ≠ 8 by omega, show j ≠ 9 by omega, show j ≠ 10 by omega,
        show j ≠ 11 by omega, ↓reduceIte]
    rw [h0]; omega

theorem nearIndex_of_output (i : Nat) (h : nearOutput (pwN i)) : nearIndex i := by
  unfold pwN at h
  split_ifs at h <;> first
    | exact (outsideMeta _ h).elim
    | (unfold nearOutput at h; unfold nearIndex; omega)

def testInputs : List Wire := [1558,1042,1557,739,740,516,517,518,519,520,530,737,738,736,785,1813]

theorem outside_input (q : Nat) (outside : q ∉ testInputs) : ¬ nearOutput (fast q) := by
  intro hit
  rw [fast,pwB_eq] at hit
  have index := nearIndex_of_output _ hit
  simp only [testInputs,List.mem_cons,List.not_mem_nil,or_false,not_or] at outside
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l,u,v,w,x,y⟩ := outside
  simp only [phaseHostB,swB_eq,sw,a,b,c,u,v,w,x,y,ite_false] at index
  unfold nearIndex at index
  omega

theorem fixed_input (q : Wire) (h : q ∉ changeList) :
    first q=q ∧ rawX q=q ∧ rawOut q=q := by
  simp only [changeList,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false,not_or] at h
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l⟩ := h
  simp [rawX,rawOut,first,shared,chain,Equiv.swap_apply_def,a,b,c,d,e,f,g,i,j,k,l]

theorem fixed_output (q : Wire) (h : ¬ nearOutput q) :
    integerFirst q=q ∧ duringX q=q ∧ outer q=q := by
  have off : q ∉ Stair44PointMap.changed := by
    intro used
    apply h
    simp only [Stair44PointMap.changed,List.mem_cons,List.not_mem_nil,or_false] at used
    unfold nearOutput
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [Stair44PointMap.changed,List.mem_cons,List.not_mem_nil,or_false,not_or] at off
  obtain ⟨a,b,c,d,e,f,g,i,j,k,l⟩ := off
  simp [integerFirst,duringX,outer,earlyPairs,chain,Equiv.swap_apply_def,a,b,c,d,e,f,g,i,j,k,l]

theorem checkedInputs : ∀ q ∈ testInputs, test q = true := by decide +kernel

theorem maps (q : Wire) : phys (first q)=integerFirst (phys q) ∧
    phys (rawX q)=duringX (phys q) ∧ phys (rawOut q)=outer (phys q) := by
  simp only [phys_fast]
  by_cases h : q ∈ testInputs
  · simpa only [test,Bool.and_eq_true,beq_iff_eq,and_assoc] using checkedInputs q h
  · have subset : ∀ w ∈ changeList, w ∈ testInputs := by decide
    have a := fixed_input q (fun use => h (subset _ use))
    have b := fixed_output _ (outside_input q h)
    rw [a.1,a.2.1,a.2.2,b.1,b.2.1,b.2.2]
    exact ⟨rfl,rfl,rfl⟩

end ECDSAAdd.Entrant.Stair44Placement

end


section

namespace ECDSAAdd.Entrant.Stair44CallerSupport
open Arithmetic MappedCompressed DirectSkywalk StairConcreteAssembly StairSemanticFinal
open Stair44WalkMap Stair44Kernel
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
attribute [local irreducible] wires renameProgram

theorem swap (i j : Nat) (hi : i < 2314) (hj : j < 2314) :
    PreservesCaller (Equiv.swap (base i) (base j)) :=
  preserves_swap _ _ (base_mem_caller _ (Or.inl hi)) (base_mem_caller _ (Or.inl hj))

theorem firstOK : PreservesCaller Stair44WalkMap.first := by
  unfold Stair44WalkMap.first shared
  repeat' apply preserves_perm_trans
  all_goals exact swap _ _ (by decide) (by decide)

theorem restOK : PreservesCaller rest := by
  unfold rest shared
  repeat' apply preserves_perm_trans
  all_goals exact swap _ _ (by decide) (by decide)

theorem rawOK : PreservesCaller rawX := by
  unfold rawX rawOut
  simp only [Stair44PointMap.chain]
  repeat' apply preserves_perm_trans
  all_goals first | exact swap _ _ (by decide) (by decide) | exact fun _ h => h

theorem forward (d : Bool) (a : Nat) (h : 15+a ≤ 504) :
    wires (Stair44WalkRun.forward d a) ⊆ callerDomain := by
  have both := forward_own d (15+a) h
  rw [tickGap_forward_split d 15 1 a, wires_append, Finset.union_subset_iff] at both
  exact wires_sub_of_parts _ _ (rename_caller _ firstOK _ both.1) (rename_caller _ restOK _ both.2)

theorem backward (d : Bool) (a : Nat) (h : 15+a ≤ 505) :
    wires (Stair44WalkRun.backward d a) ⊆ callerDomain := by
  have both := reverse_own d (15+a) h
  rw [reverse_split d 15 1 a,wires_append,Finset.union_subset_iff] at both
  exact wires_sub_of_parts _ _ (rename_caller _ restOK _ both.1) (rename_caller _ firstOK _ both.2)

theorem opening (d : Bool) (a : Nat) (h : 15+a ≤ 504) :
    wires (openR d a) ⊆ callerDomain :=
  wires_sub_of_parts _ _ (rename_caller _ firstOK _ nativeForward_own) (forward d a h)

theorem closing : wires Stair44DivTerm.routedClose ⊆ callerDomain := by
  have h := lastPhase_false_own
  simp only [InverseFive23.lastPhase15,InverseFive23.stackReverse15,InverseFive23.reverseTail15,
    wires_append,Finset.union_subset_iff] at h
  unfold Stair44DivTerm.routedClose Stair44DivTerm.head
  exact wires_sub_of_parts _ _
    (wires_sub_of_parts _ _ h.1.1 (wires_sub_of_parts _ _ h.1.2.1 h.1.2.2.1))
    (wires_sub_of_parts _ _ (backward false 490 (by decide)) (rename_caller _ firstOK _ h.2))

theorem division : wires Stair44Kernel.division ⊆ callerDomain :=
  wires_sub_of_parts _ _
    (wires_sub_of_parts _ _ (phaseHost_caller _ (wires_sub_of_parts _ _
      (opening true 409 (by decide)) cp_firstPack)) entryFieldHostedV3_caller)
    (phaseHost_caller _ closing)

theorem finish : wires finishM ⊆ callerDomain := by
  have h := firstPhase_own false
  simp only [Rolling1588TickGap.firstPhase, Rolling1588TickGap.tailPhase,
    Rolling1588TickGap.stackForward,Six505.stackForward6,wires_append,Finset.union_subset_iff] at h
  exact wires_sub_of_parts _ _ (wires_sub_of_parts _ _
    (wires_sub_of_parts _ _ h.2.1.2.1 h.2.1.2.2.1) h.2.1.2.2.2) h.2.2

theorem multiplication (k : Nat) : wires (Stair44Kernel.multiplication k) ⊆ callerDomain :=
  wires_sub_of_parts _ _ (wires_sub_of_parts _ _ (wires_sub_of_parts _ _
    (phaseHost_caller _ (wires_sub_of_parts _ _ (opening false 489 (by decide)) finish))
    exitFieldHostedV3_caller) (phaseHost_caller _ cp_firstUnpack))
    (phaseHost_caller _ (wires_sub_of_parts _ _ (backward true 409 (by decide))
      (rename_caller _ rawOK _ (x1N_own k))))

end ECDSAAdd.Entrant.Stair44CallerSupport

end

section

namespace ECDSAAdd.Entrant.Stair44Splits
open Arithmetic MappedCompressed Baselines Stair44Placement Stair44PointMap Stair44WalkMap Stair44Kernel
open Stair44Outer Rolling1588Lifetime Secp256k1
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

def tick := renameProgram integerFirst (E1QubitPlacement.tickF layout)

theorem placeMove (f g : Wire → Wire) (h : ∀q,phys (f q)=g (phys q)) (P : Program) :
    phasePlace (renameProgram f P)=renameProgram g (phasePlace P) := by
  simp only [phasePlace,kernelPlace,renameProgram_comp]
  congr 1; funext q;exact h q

theorem tick_eq : phasePlace firstR=tick := by
  rw [firstR,placeMove first integerFirst (fun q => (maps q).1)]
  exact congrArg (renameProgram integerFirst) (E1QubitPlacement.tick_eq layout)

end ECDSAAdd.Entrant.Stair44Splits

end


section

namespace ECDSAAdd.Entrant.Stair44PointWord
open Arithmetic MappedCompressed DirectSkywalk Secp256k1 Rolling1588Lifetime BalancedField
  ControlledPointLayout CompressedPointDialog ParityEven ParityXExitInverse23Kernel StairSemanticFinal
  Stair44Kernel Stair44PointMap Baselines StairConcreteAssembly
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
attribute [local irreducible] run wires measurementCount

end ECDSAAdd.Entrant.Stair44PointWord

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorCaller
open Arithmetic MappedCompressed Secp256k1 BalancedField Baselines StairSemanticFinal StairConcreteAssembly
open StairRestSupport StairPhysicalV3 ArchiveFieldScratch StairArchiveRelease StairArchiveGates
open StairArchiveInactive StairArchiveNativeCut StairArchiveTen WindowFieldCosts
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
attribute [local irreducible] wires packet renameProgram
def GoodP (P:Program):Prop:=wires P ⊆ callerDomain
theorem app {a b:Program} (ha:GoodP a) (hb:GoodP b):GoodP (a++b):=by
  intro w hit
  exact (Finset.mem_union.mp (wires_append a b ▸ hit)).elim (fun x=>ha x) (fun x=>hb x)
theorem ordinary (d:Bool) (j n:Nat) (hi:j+n≤102):GoodP (group d j n):=hostedGroupV3_caller d 0 j n (by decide) hi
theorem singleton (d:Bool) (j:Nat) (hi:j+1≤102):GoodP (packet d j):=by
  have pass:=ordinary d j 1 hi
  change GoodP (StairHostsSchedule.hostedGroup hostPlan d 0 j 1) at pass
  rw [distribute] at pass
  cases d <;> simpa only [distributed,PacketSequence.program,if_true,if_false,Bool.false_eq_true,List.append_nil,List.nil_append] using pass
theorem hook (j:Nat) (hj:j∈[10,13,16,19,22,25,28,31,35,39,43,47,51,55,59,63,67,70,73,76,79,82]) (op:Stage):GoodP (fieldHook j op):=by
  have span:j∈List.range' 1 83:=by simp only [List.mem_cons,List.not_mem_nil,or_false] at hj;apply List.mem_range'_1.mpr;omega
  have chk:(fieldSites j).all (fun q=>decide (16 ≤ q ∧ q < 2330))=true:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  intro q hit
  rw [fieldHook,renameProgram_support] at hit
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hit
  have len:(fieldSites j).length=121:=by have hh:=(layout_frame j span).2;rwa [←field_layout,List.length_map] at hh
  have lt:w < (fieldSites j).length:=len ▸ (Finset.mem_range.mp (sub op hw))
  have pos:=of_decide_eq_true (List.all_eq_true.mp chk ((fieldSites j)[w]) (List.getElem_mem lt))
  have toCaller (v:Nat) (h:16≤v ∧ v<2330):v∈callerDomain:=by
    have baseEq:base (v-16)=v:=by simp only [base,Wire];omega
    rw [←baseEq]
    exact base_mem_caller _ (Or.inl (by omega))
  have yes:=toCaller _ pos
  simpa only [fieldPort,List.getElem?_eq_getElem lt,Option.getD_some] using yes
theorem pair (d:Bool) (j:Nat) (hj:j∈[10,13,16,19,22,25,28,31,35,39,43,47,51,55,59,63,67,70,73,76,79,82]) (hi:j≤83):GoodP (ten j (!d)):=by
  have here:=singleton d j (by omega)
  have next:=singleton d (j+1) (by omega)
  have a:GoodP (first j (!d)):=by cases d <;> first | exact here | exact next
  have b:GoodP (second j (!d)):=by cases d <;> first | exact here | exact next
  exact app (hook j hj _) (app a (app (hook j hj _) (app b (hook j hj _))))
-- oddten:begin GOOD
theorem callerDomain_of_range {q : Wire} (hlo : 16 ≤ q) (hhi : q < 2330) : q ∈ callerDomain := by
  dsimp only [Wire] at hlo hhi
  rw [StairSemanticFinal.callerDomain, List.mem_toFinset, List.mem_map]
  refine ⟨q - 16, ?_, by unfold MappedCompressed.base; dsimp only [Wire]; omega⟩
  rw [StairSemanticFinal.callerIndices, List.mem_append, List.mem_range'_1]
  exact Or.inl ⟨by omega, by omega⟩

theorem tagSites_range : tagSites.all (fun q => decide (16 ≤ q ∧ q < 2330)) = true := by
  decide +kernel

theorem packTag_good : GoodP packTag := by
  intro q hq
  rw [packTag, renameProgram_support] at hq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  have lt : x < tagSites.length := tagSites_length ▸ TagPack1542.packTagProg_wires_lt x hx
  have hmem : tagPort x ∈ tagSites := by
    simp only [tagPort, List.getElem?_eq_getElem lt, Option.getD_some, List.getElem_mem]
  have hr := of_decide_eq_true (List.all_eq_true.mp tagSites_range _ hmem)
  exact callerDomain_of_range hr.1 hr.2

theorem unpackTag_good : GoodP unpackTag := by
  intro q hq
  rw [unpackTag, renameProgram_support] at hq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  have lt : x < tagSites.length := tagSites_length ▸ TagPack1542.unpackTagProg_wires_lt x hx
  have hmem : tagPort x ∈ tagSites := by
    simp only [tagPort, List.getElem?_eq_getElem lt, Option.getD_some, List.getElem_mem]
  have hr := of_decide_eq_true (List.all_eq_true.mp tagSites_range _ hmem)
  exact callerDomain_of_range hr.1 hr.2

theorem tagSwap_caller (q : Wire) (hq : q ∈ callerDomain) : tagSwap q ∈ callerDomain := by
  by_cases h1 : q = base 720
  · subst h1; rw [show tagSwap (base 720) = StairPhysicalLayout.sLetter 435 from Equiv.swap_apply_left _ _]
    have hr : 16 ≤ StairPhysicalLayout.sLetter 435 ∧ StairPhysicalLayout.sLetter 435 < 2330 := by decide +kernel
    exact callerDomain_of_range hr.1 hr.2
  · by_cases h2 : q = StairPhysicalLayout.sLetter 435
    · subst h2; rw [show tagSwap (StairPhysicalLayout.sLetter 435) = base 720 from Equiv.swap_apply_right _ _]
      exact callerDomain_of_range (by decide) (by decide)
    · rwa [tagSwap, Equiv.swap_apply_of_ne_of_ne h1 h2]

theorem group84Body_good (d:Bool):GoodP (group84Body d):=by
  have ord {a b:Program} (x:GoodP a) (y:GoodP b):GoodP (ordered d a b):=by cases d <;> first | exact app x y | exact app y x
  have og (j n:Nat) (hi:j+n≤102):GoodP (rgroup d j n):= by
    intro q hq
    rcases Finset.mem_insert.mp (WindowFieldCosts.rgroup_sub d j n hq) with e|h
    · subst e; exact callerDomain_of_range (by decide) (by decide)
    · exact Finset.Subset.trans (WindowFieldCosts.ot_ogroup_sub d j n) (ordinary d j n hi) h
  have ot (j:Nat) (hj:j∈[10,13,16,19,22,25,28,31,35,39,43,47,51,55,59,63,67,70,73,76,79,82]) (hi:j≤83):GoodP (oten j (!d)):=
    Finset.Subset.trans (WindowFieldCosts.ot_oten_sub j (!d)) (pair d j hj hi)
  have c43 := ord (ot 82 (by decide) (by decide)) (og 84 1 (by decide))
  have c42 := ord (og 81 1 (by decide)) c43
  have c41 := ord (ot 79 (by decide) (by decide)) c42
  have c40 := ord (og 78 1 (by decide)) c41
  have c39 := ord (ot 76 (by decide) (by decide)) c40
  have c38 := ord (og 75 1 (by decide)) c39
  have c37 := ord (ot 73 (by decide) (by decide)) c38
  have c36 := ord (og 72 1 (by decide)) c37
  have c35 := ord (ot 70 (by decide) (by decide)) c36
  have c34 := ord (og 69 1 (by decide)) c35
  have c33 := ord (ot 67 (by decide) (by decide)) c34
  have c32 := ord (og 65 2 (by decide)) c33
  have c31 := ord (ot 63 (by decide) (by decide)) c32
  have c30 := ord (og 61 2 (by decide)) c31
  have c29 := ord (ot 59 (by decide) (by decide)) c30
  have c28 := ord (og 57 2 (by decide)) c29
  have c27 := ord (ot 55 (by decide) (by decide)) c28
  have c26 := ord (og 53 2 (by decide)) c27
  have c25 := ord (ot 51 (by decide) (by decide)) c26
  have c24 := ord (og 49 2 (by decide)) c25
  have c23 := ord (ot 47 (by decide) (by decide)) c24
  have c22 := ord (og 45 2 (by decide)) c23
  have c21 := ord (ot 43 (by decide) (by decide)) c22
  have c20 := ord (og 41 2 (by decide)) c21
  have c19 := ord (ot 39 (by decide) (by decide)) c20
  have c18 := ord (og 37 2 (by decide)) c19
  have c17 := ord (ot 35 (by decide) (by decide)) c18
  have c16 := ord (og 33 2 (by decide)) c17
  have c15 := ord (ot 31 (by decide) (by decide)) c16
  have c14 := ord (og 30 1 (by decide)) c15
  have c13 := ord (ot 28 (by decide) (by decide)) c14
  have c12 := ord (og 27 1 (by decide)) c13
  have c11 := ord (ot 25 (by decide) (by decide)) c12
  have c10 := ord (og 24 1 (by decide)) c11
  have c9 := ord (ot 22 (by decide) (by decide)) c10
  have c8 := ord (og 21 1 (by decide)) c9
  have c7 := ord (ot 19 (by decide) (by decide)) c8
  have c6 := ord (og 18 1 (by decide)) c7
  have c5 := ord (ot 16 (by decide) (by decide)) c6
  have c4 := ord (og 15 1 (by decide)) c5
  have c3 := ord (ot 13 (by decide) (by decide)) c4
  have c2 := ord (og 12 1 (by decide)) c3
  exact ord (ot 10 (by decide) (by decide)) c2

theorem group84_good (d:Bool):GoodP (group84 d):=by
  have ord {a b:Program} (x:GoodP a) (y:GoodP b):GoodP (ordered d a b):=by cases d <;> first | exact app x y | exact app y x
  have og19 : GoodP (ogroup d 1 9) :=
    Finset.Subset.trans (WindowFieldCosts.ot_ogroup_sub d 1 9) (ordinary d 1 9 (by decide))
  have hbody : GoodP (renameProgram tagSwap (group84Body d)) := by
    intro q hq
    rw [renameProgram_support] at hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    exact tagSwap_caller v (group84Body_good d hv)
  exact ord og19 (app (app packTag_good hbody) unpackTag_good)
-- oddten:end GOOD

theorem entryTailPrefix_ours :
    wires (WindowCallerCosts.entryTailPrefix StairConcreteAssembly.checkpointPrimitives) ⊆ callerDomain := by
  have oddDom (d f c : Nat) (hd : d ≤ 44) (hfc : f + c ≤ 102) :
      wires (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 true d f c) ⊆ callerDomain :=
    OddFullPass.P1LifeLoan.hostedGroup_wires_sub_1542 true d f c hd hfc
  unfold WindowCallerCosts.entryTailPrefix
  simp only [wires_append, Finset.union_subset_iff, and_assoc]
  exact ⟨group84_good true,
    fseg_caller 87 62 (by decide) (by decide) (by decide) (by decide),
    oddDom 14 85 5 (by decide) (by decide),
    fseg_caller 62 47 (by decide) (by decide) (by decide) (by decide),
    oddDom 23 90 3 (by decide) (by decide),
    fseg_caller 47 32 (by decide) (by decide) (by decide) (by decide),
    oddDom 31 93 3 (by decide) (by decide),
    fseg_caller 32 22 (by decide) (by decide) (by decide) (by decide),
    oddDom 37 96 2 (by decide) (by decide),
    fseg_caller 22 12 (by decide) (by decide) (by decide) (by decide),
    oddDom 42 98 2 (by decide) (by decide),
    forwardLastV3_caller⟩

theorem exitHeadSuffix_ours :
    wires (WindowCallerCosts.exitHeadSuffix StairConcreteAssembly.checkpointPrimitives) ⊆ callerDomain := by
  have oddDom (d f c : Nat) (hd : d ≤ 44) (hfc : f + c ≤ 102) :
      wires (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false d f c) ⊆ callerDomain :=
    OddFullPass.P1LifeLoan.hostedGroup_wires_sub_1542 false d f c hd hfc
  have cutDom (B N s f d first c : Nat)
      (hw : wires (PackCutOddExit.cutRowOddPk B N s f d first c) ⊆
        wires (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false d first (c + 1)) ∪
        wires (StairSchedule.reverseSegment StairConcreteAssembly.checkpointPrimitives B N s f))
      (h1 : wires (OddFullPass.P1LifeLoan.hostedGroup OddFullPass.P1LifeLoan.hostPlan1542 false d first (c + 1)) ⊆ callerDomain)
      (h2 : wires (StairSchedule.reverseSegment StairConcreteAssembly.checkpointPrimitives B N s f) ⊆ callerDomain) :
      wires (PackCutOddExit.cutRowOddPk B N s f d first c) ⊆ callerDomain :=
    hw.trans (Finset.union_subset h1 h2)
  unfold WindowCallerCosts.exitHeadSuffix
  simp only [wires_append, Finset.union_subset_iff, and_assoc]
  exact ⟨reverseLastV3_caller,
    cutDom 22 12 490 500 42 98 1 PackCutOddExit.cutRow4_wires (oddDom 42 98 2 (by decide) (by decide))
      (rseg_caller 22 12 (by decide) (by decide) (by decide) (by decide) (by decide)),
    cutDom 32 22 480 490 37 96 1 PackCutOddExit.cutRow3_wires (oddDom 37 96 2 (by decide) (by decide))
      (rseg_caller 32 22 (by decide) (by decide) (by decide) (by decide) (by decide)),
    cutDom 47 32 465 480 31 93 2 PackCutOddExit.cutRow2_wires (oddDom 31 93 3 (by decide) (by decide))
      (rseg_caller 47 32 (by decide) (by decide) (by decide) (by decide) (by decide)),
    cutDom 62 47 450 465 23 90 2 PackCutOddExit.cutRow1_wires (oddDom 23 90 3 (by decide) (by decide))
      (rseg_caller 62 47 (by decide) (by decide) (by decide) (by decide) (by decide)),
    cutDom 87 62 425 450 14 85 4 PackCutOddExit.cutRow0_wires (oddDom 14 85 5 (by decide) (by decide))
      (rseg_caller 87 62 (by decide) (by decide) (by decide) (by decide) (by decide)),
    group84_good false⟩

theorem hostedFirstPacketOdd_caller (divide : Bool) :
    wires (StairLoan.rebindMany StairSchedule.exclusiveRoles
      (StairConcreteAssembly.hostPlan.firstPacket divide)
      (JointOdd1588.placedFirstPacketOdd WindowCallerCosts.oddFirstHalf divide)) ⊆ callerDomain := by
  refine rebindMany_caller _ _ _ exclusive_caller (hostPlan_firstPacket_caller divide) ?_
  intro q hq
  have hsup := StairWireCheck.allSites_sound StairWireCheck.fpSup _
    (JointOdd1588.placedFirstPacketOdd_passSup WindowCallerCosts.oddFirstHalf divide
      (WindowCallerCosts.oddFirstHalf_support divide)) q hq
  rcases WindowCallerCosts.fpSup_bounds q hsup with ⟨hlo, hhi⟩ | rfl
  · have heq : base (q - 16) = q := Nat.sub_add_cancel hlo
    rw [← heq]
    exact base_mem_caller _ (Or.inl (Nat.sub_lt_left_of_lt_add hlo hhi))
  · exact base_mem_caller 2409 (Or.inr (Or.inr (Or.inl rfl)))

theorem entryLowPrefix_ours :
    wires (WindowCallerCosts.entryLowPrefix StairConcreteAssembly.checkpointPrimitives) ⊆ callerDomain := by
  unfold WindowCallerCosts.entryLowPrefix
  exact wires_sub_of_parts _ _ (wires_sub_of_parts _ _ (wires_sub_of_parts _ _
    (hostedFirstPacketOdd_caller true) glue_own.2.2.1)
    (borrow_caller _ entryTailPrefix_ours)) glue_own.2.2.2

theorem exitLowSuffix_ours :
    wires (WindowCallerCosts.exitLowSuffix StairConcreteAssembly.checkpointPrimitives) ⊆ callerDomain := by
  unfold WindowCallerCosts.exitLowSuffix
  exact wires_sub_of_parts _ _ (wires_sub_of_parts _ _ (wires_sub_of_parts _ _ glue_own.2.2.1
    (borrow_caller _ exitHeadSuffix_ours)) glue_own.2.2.2)
    (hostedFirstPacketOdd_caller false)

end ECDSAAdd.Entrant.StairPacket.ExteriorCaller

end


section

namespace ECDSAAdd.Entrant.StairPacket.WindowKernelPrograms
open Arithmetic MappedCompressed Baselines Stair44Placement Stair44PointMap Stair44WalkMap Stair44Kernel
open Stair44Outer Rolling1588Lifetime Secp256k1 StairConcreteAssembly StairSemanticFinal
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

def openWalk (d:Bool) (tail:Nat):Program:=Stair44Kernel.firstR++WindowWalkCosts.forward d tail
def divBefore:Program:=renameProgram phaseHost (openWalk true 4++checkpointPrimitives.firstPack)++WindowParityCaller.entryFieldHostedCut
def divAfter:Program:=Stair44Outer.reverseEnd++(WindowWalkCosts.backward false 85++renameProgram first (FrontierEntry1591NativeH.inverse base))
def division:Program:=divBefore++renameProgram phaseHost divAfter
def mulBefore:Program:=(renameProgram phaseHost (openWalk false 84++Stair44Outer.forwardEnd)++WindowParityCaller.exitFieldHosted checkpointPrimitives)++renameProgram phaseHost checkpointPrimitives.firstUnpack
def mulAfter (k:Nat):Program:=WindowWalkCosts.backward true 4++renameProgram rawX (ParityXExitInverse23Kernel.x1N k)
def multiplication (k:Nat):Program:=mulBefore++renameProgram phaseHost (mulAfter k)

theorem div_split : FrontierEntry1591Callers.entry division layout = Stair44Splits.tick ++ WindowParityCaller.divide := by
  change kernelPlace (divBefore++renameProgram phaseHost divAfter)=_
  simp only [divBefore,divAfter,openWalk,WindowParityCaller.divide,kernelPlace,Six505.rename_append,List.append_assoc]
  change phasePlace Stair44Kernel.firstR ++ _=Stair44Splits.tick ++ _
  rw [Stair44Splits.tick_eq]
  rfl
theorem mul_split (k:Nat) : FrontierEntry1591Callers.exit (multiplication k) layout=Stair44Splits.tick ++ WindowParityCaller.multiply k := by
  change kernelPlace (multiplication k)=_
  simp only [multiplication,mulBefore,mulAfter,openWalk,WindowParityCaller.multiply,kernelPlace,Six505.rename_append,List.append_assoc]
  change phasePlace Stair44Kernel.firstR ++ _=Stair44Splits.tick ++ _
  rw [Stair44Splits.tick_eq]
  rw [show Stair44PointMap.switchX (phasePlace (ParityXExitInverse23Kernel.x1N k)) =
      phasePlace (renameProgram rawX (ParityXExitInverse23Kernel.x1N k)) from
    (Stair44Splits.placeMove rawX duringX (fun q => (maps q).2.1) _).symm]
  rfl

structure Contracts:Prop where
  divSites:wires division⊆callerDomain
  mulSites:∀k,wires (multiplication k)⊆callerDomain
  enter:OddOuterBridge.EntryCorrectOdd division
  exit:∀k, k < p → OddOuterBridge.ExitMatchesOdd (renameProgram outMap.symm (multiplication k)) k
end ECDSAAdd.Entrant.StairPacket.WindowKernelPrograms

end

section

namespace ECDSAAdd.Entrant.Stair44PointSecond
open Arithmetic MappedCompressed Secp256k1 BalancedField Baselines ControlledPointLayout
  CompressedPointDialog CompressedAllocation CompressedFieldSupport EntryFuse EntryFuseFinite FlagEntry FlagExit
  DirectSkywalk ParityUniform ParityEven ParityXExitInverse23Kernel ParityStageBothInverse23 A161Generic
  Stair44PointMap Stair44PlacedHead
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
attribute [local irreducible] run measurementCount fastConstAdd

theorem joinRecords (A B : Program) (a b : List Bool) (s : State) :
    run (A++B) (pfx (measurementCount A) a ++ b) s=run B b (run A a s) := by
  rw [run_append,List.take_append_of_le_length (by rw [pfx_length]),List.take_of_length_le (by rw [pfx_length]),
    List.drop_append_of_le_length (by rw [pfx_length]),List.drop_of_length_le (by rw [pfx_length]),run_pfx]
  rfl

theorem tripleRun (A B C : Program) (m : List Bool) (s : State) :
    let a := m.take (measurementCount A)
    let tail := m.drop (measurementCount A)
    run ((A++B)++C) m s=run C (tail.drop (measurementCount B)) (run B (tail.take (measurementCount B)) (run A a s)) := by
  rw [List.append_assoc,run_append A,run_append B]

theorem chosenRun (A B C : Program) (r y : List Bool) (s : State) :
    run ((A++B)++C) (pfx (measurementCount A) []++(pfx (measurementCount B) r++y)) s=
    run C y (run B r (run A [] s)) := by
  rw [List.append_assoc,run_pre A,joinRecords B]

theorem runNil (A B : Program) (s : State) : run (A++B) [] s=run B [] (run A [] s) := by
  rw [run_append,List.take_nil,List.drop_nil]

theorem stockCut (k X Y : Fp) (G : Bool) (origin : BasisState) (s w : State)
    (v : PointDialogValues layout X Y G origin s.basis)
    (ew : run (SquareCarryLoan719BF.program layout ++ fastConstAdd layout layout.point.x k) [] s=w) :
    run (squareEntry layout k) [] s=run (E1QubitPlacement.tickF layout) [] w :=
  (squareEntry_base layout layout_widths layout_nodup k X Y G origin s [] [] v).trans
    ((runNil _ _ s).trans (congrArg (run (E1QubitPlacement.tickF layout) []) ew))

theorem squareCut (k X Y : Fp) (G : Bool) (origin : BasisState) (s w : State) (m : List Bool)
    (v : PointDialogValues layout X Y G origin s.basis)
    (ew : run (SquareCarryLoan719BF.program layout ++ fastConstAdd layout layout.point.x k) [] s=w)
    (x : Nat) (vx : regValue layout.point.x w.basis=x) (hx : x<p) (hc : regValue layout.dialogPool w.basis=0) :
    run (Stair44Square.program k) m s=pullState integerFirst.symm (run (E1QubitPlacement.tickF layout) [] w) := by
  have sq := Stair44Square.fullRun k X Y G origin s m [] v
  rw [runNil,ew] at sq
  exact sq.trans (square_to_integer _ (fun q hq => Stair44OuterX.tickZero w [] x vx hx hc q
    ((by decide +kernel : ∀i∈([4835,4837,4615,4616]:List Wire),i∈firstClean) q hq)))

end ECDSAAdd.Entrant.Stair44PointSecond

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorCaller
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly StairSemanticFinal
set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
attribute [local irreducible] wires renameProgram
theorem localSite {q:Nat} (h:16 ≤ q ∧ q < 2330):q∈callerDomain:=by
  have e:base (q-16)=q:=by simp only [base,Wire];omega
  exact e ▸ base_mem_caller _ (Or.inl (by omega))
theorem setup:GoodP WindowFieldParity.setup:=by
  apply wires_sub_of_parts _ _ glue_own.2.1
  -- one decide per bank region (a single decide over the 16-region `correction` overflows the stack)
  have app:∀ P Q:Program,StairWireCheck.allSites (fun q=>decide (16 ≤ q ∧ q < 2330)) P=true →
      StairWireCheck.allSites (fun q=>decide (16 ≤ q ∧ q < 2330)) Q=true →
      StairWireCheck.allSites (fun q=>decide (16 ≤ q ∧ q < 2330)) (P++Q)=true:=by
    intro P Q a b
    simp only [StairWireCheck.allSites,List.all_append,Bool.and_eq_true] at a b ⊢
    exact ⟨a,b⟩
  have bk:∀ j∈[10, 13, 16, 19, 22, 25, 28, 31, 35, 39, 43, 47, 51, 55, 59, 63, 67, 70, 73, 76, 79, 82],StairWireCheck.allSites (fun q=>decide (16 ≤ q ∧ q < 2330))
      (WindowFieldParity.bankCorrection j)=true:=by
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have table:StairWireCheck.allSites (fun q=>decide (16 ≤ q ∧ q < 2330)) WindowFieldParity.correction=true:=by
    unfold WindowFieldParity.correction
    exact (app _ _ (bk 10 (by decide)) (app _ _ (bk 13 (by decide)) (app _ _ (bk 16 (by decide)) (app _ _ (bk 19 (by decide)) (app _ _ (bk 22 (by decide)) (app _ _ (bk 25 (by decide)) (app _ _ (bk 28 (by decide)) (app _ _ (bk 31 (by decide)) (app _ _ (bk 35 (by decide)) (app _ _ (bk 39 (by decide)) (app _ _ (bk 43 (by decide)) (app _ _ (bk 47 (by decide)) (app _ _ (bk 51 (by decide)) (app _ _ (bk 55 (by decide)) (app _ _ (bk 59 (by decide)) (app _ _ (bk 63 (by decide)) (app _ _ (bk 67 (by decide)) (app _ _ (bk 70 (by decide)) (app _ _ (bk 73 (by decide)) (app _ _ (bk 76 (by decide)) (app _ _ (bk 79 (by decide)) (bk 82 (by decide)))))))))))))))))))))))
  intro q h
  exact localSite (of_decide_eq_true (StairWireCheck.allSites_sound _ _ table q h))

theorem entryFieldHosted_corrected :
    wires (WindowParityCaller.entryFieldHosted StairConcreteAssembly.checkpointPrimitives) ⊆ callerDomain := by
  have hSuf : wires (OddFullPass.P1LifeLoan.entryLowSuffixOdd OddFullPass.P1LifeLoan.hostPlan1542) ⊆ callerDomain :=
    OddFullPass.P1LifeLoan.entryLowSuffixOdd_wires_sub
  unfold WindowParityCaller.entryFieldHosted
  exact wires_sub_of_parts _ _ (wires_sub_of_parts _ _ (wires_sub_of_parts _ _
    (wires_sub_of_parts _ _ (wires_sub_of_parts _ _
      (fieldRename_caller _ entryLowPrefix_ours) setup) glue_own.1)
    (fieldRename_caller _ hSuf)) glue_own.1) setup

theorem entryFieldHostedCut_corrected :
    wires WindowParityCaller.entryFieldHostedCut ⊆ callerDomain :=
  fun q hq => entryFieldHosted_corrected (PackCutSub.wires_sub WindowParityCaller.field_sublist q hq)

theorem exitFieldHosted_corrected :
    wires (WindowParityCaller.exitFieldHosted StairConcreteAssembly.checkpointPrimitives) ⊆ callerDomain := by
  have hPre : wires (OddFullPass.P1LifeLoan.exitLowPrefixOdd OddFullPass.P1LifeLoan.hostPlan1542) ⊆ callerDomain :=
    OddFullPass.P1LifeLoan.exitLowPrefixOdd_wires_sub
  unfold WindowParityCaller.exitFieldHosted
  exact wires_sub_of_parts _ _ (wires_sub_of_parts _ _ (wires_sub_of_parts _ _
    (wires_sub_of_parts _ _ (wires_sub_of_parts _ _ setup glue_own.1)
      (fieldRename_caller _ hPre)) setup) glue_own.1)
    (fieldRename_caller _ exitLowSuffix_ours)

end ECDSAAdd.Entrant.StairPacket.ExteriorCaller

end


section

namespace ECDSAAdd.Entrant.StairPacket.StockNativeCompare
open Arithmetic MappedCompressed WideReference Secp256k1
attribute [local irreducible] run
theorem common_phase (d:Bool) (x:Nat) (good:Bounds x p) (s:State)
    (stage:Rolling1588.Integer.Stage base d x p 45 s.basis) :
    (StockArchiveReference.common d s).phase=s.phase :=
  Shadow20.MixedOrd.common_phase d x good s stage

theorem normalized (d:Bool) (x:Nat) (good:Bounds x p) (raw:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 45 raw.basis) :
    StockArchiveBanks.Same (run (Shadow20.MergeCut.forward d) m (pullState (OB5.sig 44) raw))
      (StockArchiveReference.common d raw) := by
  rw [(Shadow20.MergeCut.run_eq d).1]
  exact Shadow20.MixedOrd.normalized d x good raw m stage
end ECDSAAdd.Entrant.StairPacket.StockNativeCompare

end

section

namespace ECDSAAdd.Entrant.StairPacket.StockWalkWindow
open Arithmetic MappedCompressed Secp256k1 WideReference StockArchiveBanks StockWalkPrefix
set_option maxRecDepth 9500
set_option maxHeartbeats 3000000
attribute [local irreducible] run Rolling1588TickGap.forward Rolling1588.Integer.regularForward measurementCount Shadow20.MergeCut.forward
def NewNormalized (d:Bool) (x:Nat):Prop:=∀(raw:State)(m:List Bool),Rolling1588.Integer.Stage base d x p 45 raw.basis →
    Same (run (Shadow20.MergeCut.forward d) m (pullState (OB5.sig 44) raw)) (StockArchiveReference.common d raw)

theorem steady (d:Bool) (x:Nat) (good:Bounds x p) (i n:Nat) (lo:0 < i) (hi:i+n≤512) (s:State) (u v:List Bool) (stage:Rolling1588.Integer.Stage base d x p i s.basis):
    run (Rolling1588TickGap.forward d i n) u (pullState (OB5.sig (i-1)) s)=run (Rolling1588TickGap.forward d i n) v (pullState (OB5.sig (i-1)) s):=
  (StockDelayed.window d x good.nonzero good.small i n lo hi s u stage).trans
    (StockDelayed.window d x good.nonzero good.small i n lo hi s v stage).symm
theorem suffix_independent (d:Bool) (n x:Nat) (good:Bounds x p) (bound:421+n≤512) (s:State)
    (stage:Rolling1588.Integer.Stage base d x p 45 s.basis) (u v y z:List Bool):
    let t:=pullState (OB5.sig 44) s
    let old:=Rolling1588TickGap.forward d 45 376
    let tail:=Rolling1588TickGap.forward d 421 n
    run tail u (run old v t)=run tail y (run old z t):=by
  let t:=pullState (OB5.sig 44) s
  let A:=Rolling1588TickGap.forward d 45 376
  let B:=Rolling1588TickGap.forward d 421 n
  let mix (v u:List Bool):=FlagEntry.pfx (measurementCount A) v++u
  have eq:=steady d x good 45 (376+n) (by decide) (by omega) s (mix v u) (mix z y) stage
  rw [StairRestSupport.forward_append d 376 45 n] at eq
  exact (Stair44PointSecond.joinRecords A B v u t).symm.trans (eq.trans (Stair44PointSecond.joinRecords A B z y t))

theorem window (d:Bool) (n x:Nat) (good:Bounds x p) (bound:421+n≤512) (raw:State)
    (stage:Rolling1588.Integer.Stage base d x p 45 raw.basis) (m stockTape:List Bool) (norm:NewNormalized d x):
    let s:=pullState (OB5.sig 44) raw
    Paired d x (run (forwardEnd d n) m s) (run (Rolling1588TickGap.forward d 45 (376+n)) stockTape s) (StockRowVector.rows x p):=by
  let s:=pullState (OB5.sig 44) raw
  have result:=StockStrongChain.result d x good raw m stage
  have old:=StockBaseline.comparison d x good raw _ m stage result.2.1
  have new:=norm raw m stage
  have eq:Same _ _:=⟨new.1.trans old.1.symm,fun q off=>(new.2 q off).trans (old.2 q off).symm⟩
  have h:=StockRowVector.binding d x good raw _ m stage result.2.1 eq
  have onward:=h.through (Rolling1588TickGap.forward d 421 n) (fun q h=>(safe d 421 n (by decide) bound q h).1) (m.drop (measurementCount (Shadow20.MergeCut.forward d)))
  simp only [forwardEnd,StairRestSupport.forward_append d 376 45 n,run_append,run_take]
  rw [←suffix_independent d n x good bound raw stage (m.drop (measurementCount (Shadow20.MergeCut.forward d))) m (stockTape.drop (measurementCount (Rolling1588TickGap.forward d 45 376))) stockTape]
  exact onward
end ECDSAAdd.Entrant.StairPacket.StockWalkWindow

end

section

namespace ECDSAAdd.Entrant.StairPacket.StockPlacedWindow
open Arithmetic MappedCompressed Secp256k1 WideReference StockArchiveBanks StockWalkPrefix StockWalkWindow
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
attribute [local irreducible] run Rolling1588TickGap.forward Rolling1588.Integer.regularForward measurementCount Shadow20.MergeCut.forward
theorem fixed:∀(b:Bank)(j:Fin 16),Stair44WalkMap.rest (siteAt b j)=siteAt b j:=by
  intro b j; rw [site_eq]; exact Shadow20.MixedGeo.fixed_rest b j
theorem unplace {d x a s rows} (pair:Paired d x (pullState Stair44WalkMap.rest a) (pullState Stair44WalkMap.rest s) rows):Paired d x a s rows:=by
  refine ⟨⟨pair.equality.1,?_⟩,pair.labels,?_,?_⟩
  · intro q off
    have safe:Stair44WalkMap.rest.symm q∉archives:=by
      intro hit
      obtain ⟨b,j,e⟩:=bank_rep _ hit
      apply off
      have same:=congrArg Stair44WalkMap.rest e
      rw [fixed,Equiv.apply_symm_apply] at same
      exact same ▸ (StockArchiveBanks.mem b j)
    simpa only [pullState,Equiv.apply_symm_apply] using pair.equality.2 _ safe
  · intro b j
    change a.basis (siteAt b j)=_
    rw [←fixed b j]
    exact pair.custom b j
  · intro b j
    rw [←fixed b j]
    exact pair.stock b j

theorem old_split (d:Bool) (n:Nat):Stair44WalkRun.forward d (405+n)=
    first d++renameProgram Stair44WalkMap.rest (Rolling1588TickGap.forward d 45 (376+n)):=by
  have e:=StairRestSupport.forward_append d 29 16 (376+n)
  change Rolling1588TickGap.forward d 16 (29+(376+n))=Rolling1588TickGap.forward d 16 29++Rolling1588TickGap.forward d 45 (376+n) at e
  rw [show 405+n=29+(376+n) by omega]
  simp only [Stair44WalkRun.forward,first,e,renameProgram,List.map_append,List.append_assoc]

theorem forward (d:Bool) (n x:Nat) (good:Bounds x p) (bound:421+n≤512) (s a:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 1 s.basis) (input:pullState Stair44WalkMap.first a=s) (norm:NewNormalized d x):
    Paired d x (run (WindowWalkCosts.forward d n) m a) (run (Stair44WalkRun.forward d (405+n)) m a) (StockRowVector.rows x p):=by
  let t:=m.drop (measurementCount (first d))
  have rel:=window d n x good bound (regular d s m) (cut120 d x good s a m stage input).1 t t norm
  apply unplace
  rw [placed d n x good s a m stage input,old_split,run_append,run_take,run_rename _ Stair44WalkMap.rest.injective,(cut120 d x good s a m stage input).2]
  exact rel
end ECDSAAdd.Entrant.StairPacket.StockPlacedWindow

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open Arithmetic MappedCompressed Secp256k1 StockArchiveBanks StairArchiveRelease WindowFieldMask
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
/-- Field bank of the ship's bank `b` (22 mixed 15/20-tick archive banks). -/
def groupId (b:Bank):Nat:=Shadow20.MixedGeo.groupId b
def parityPort (b:Bank) (i:Fin 16):Wire:=OB5.sig 511 (NewHistory5.payloadWire base (8*groupId b+i.val))
theorem native_ports:∀(b:Bank)(i:Fin 16),parityPort b i=siteAt b i:=by
  intro b i; rw [site_eq]; exact Shadow20.MixedGeo.parity_ports b i
theorem host_ports:∀(b:Bank)(i:Fin 16),Rolling1588Lifetime.phaseHost (siteAt b i)=siteAt b i:=by
  intro b i; rw [site_eq]; exact Shadow20.MixedGeo.fixed_phaseHost b i
theorem field_ports:∀(b:Bank)(i:Fin 16),fieldPort (groupId b) i.val=siteAt b i:=by
  intro b i; rw [site_eq]; exact Shadow20.MixedGeo.field_ports b i
theorem whole_iff (q:Wire):q∈allBanks ↔ q∈archives := by
  have hb : bankIds = Shadow20.MixedGeo.bankIds := rfl
  simp only [allBanks, archives, hb]
  exact Shadow20.MixedGeo.whole_iff q
end ECDSAAdd.Entrant.StairPacket.ExteriorPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.StockInverseReplay
open Arithmetic MappedCompressed Secp256k1 WideReference StockArchiveBanks StockWalkWindow StockPlacedWindow
set_option maxRecDepth 11000
set_option maxHeartbeats 3000000
attribute [local irreducible] run measurementCount Rolling1588TickGap.forward Rolling1588.reverse
  Rolling1588.Integer.regularForward Rolling1588.Integer.regularReverse Shadow20.MergeCut.forward Shadow20.MergeCut.reverse
abbrev pool := (skywalkPoolWires base).toFinset
def poolEq (a b:State):Prop:=∀q∈pool,a.basis q=b.basis q

theorem reverse_forward (d:Bool) (x:Nat) (good:Bounds x p) (i n:Nat) (lo:1 ≤ i) (hi:i+n≤512) (raw:State) (m r:List Bool)
    (st:Rolling1588.Integer.Stage base d x p i raw.basis):
    let start:=pullState (OB5.sig (i-1)) raw
    run (Rolling1588.reverse d i n) r (run (Rolling1588TickGap.forward d i n) m start)=start:=by
  dsimp only
  let v:=run (Rolling1588.Integer.regularForward base d i n) m raw
  obtain ⟨hp0,odd,cap,cop⟩:=StackOB5.prime_facts x good.nonzero good.small
  have one:=Rolling1588TickGap.forward_gen d x good.nonzero good.small n i lo hi raw m st
  have two:=(Rolling1588.Integer.reverse_gen d x good.nonzero good.small n i lo hi raw m v r st (fun _ _=>rfl)).1
  rw [Rolling1588.Integer.reverse_eq_packets] at two
  have undo:=Rolling1588.Integer.regularReverse_roundtrip base d base_pool_nodup StackOB5.historyAbove x p hp0 good.nonzero odd cap (by norm_num [p]) good.small cop n i hi raw m r st
  exact (congrArg (run (Rolling1588.reverse d i n) r) one).trans (two.trans (congrArg (pullState (OB5.sig (i-1))) undo))

theorem paired_pool {d x rows a ref b old} (actual:Paired d x a ref rows) (ghost:Paired d x b old rows)
    (agree:poolEq ref old):poolEq a b:=by
  intro q hq
  by_cases h:q∈archives
  · obtain ⟨k,j,rfl⟩:=bank_rep q h
    exact (actual.custom k j).trans (ghost.custom k j).symm
  · exact (actual.equality.2 q h).trans ((agree q hq).trans (ghost.equality.2 q h).symm)

theorem replay (P Q:Program) (m:List Bool) (a ref b old origin:State) (A:wires P⊆pool) (B:wires Q⊆pool)
    (outside:∀q∉pool,a.basis q=ref.basis q) (phase:a.phase=ref.phase) (gp:b.phase=old.phase)
    (h1:poolEq a b) (h2:poolEq ref old) (one:run P m b=origin) (two:run Q m old=origin):
    run P m a=run Q m ref:=by
  have frame (h:poolEq a b):∀q∈wires P,a.basis q=b.basis q:=fun q hq=>h q (A hq)
  have left:=run_local_increment P a b m (frame h1)
  have right:=run_local_increment Q ref old m (fun q hq=>h2 q (B hq))
  rw [one] at left
  rw [two] at right
  apply State.extensionality
  · have h:=(left.1.trans (congrArg (fun v:Bool=>origin.phase ^^ v) gp)).trans right.1.symm
    rw [phase] at h
    cases ref.phase <;> simpa using h
  · funext q
    by_cases u:q∈pool
    · have output (C:Program) (ac gh:State) (g:poolEq ac gh) (h:run C m gh=origin)
          (eq:∀q∈wires C,(run C m ac).basis q=origin.basis q):
          (run C m ac).basis q=origin.basis q:=by
        by_cases use:q∈wires C
        · exact eq q use
        · rw [←h,run_preserves_outside C m ac q use,run_preserves_outside C m gh q use]
          exact g q u
      exact (output P a b h1 one left.2).trans (output Q ref old h2 two right.2).symm
    · rw [run_preserves_outside P m a q (fun hit=>u (A hit)),run_preserves_outside Q m ref q (fun hit=>u (B hit))]
      exact outside q u

theorem archives_pool (q:Wire) (hit:q∈archives):q∈pool:=by
  obtain ⟨b,j,rfl⟩:=bank_rep q hit
  have good:∀(b:Bank)(j:Fin 16),16≤siteAt b j ∧ siteAt b j≤1812:=by decide +kernel
  exact List.mem_toFinset.mpr (PartialSites.range_pool _ (good b j).1 (good b j).2)
end ECDSAAdd.Entrant.StairPacket.StockInverseReplay

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open Arithmetic MappedCompressed Secp256k1 StockArchiveBanks StairArchiveRelease WindowFieldMask CodecBitSliceVerify ArchivePortAction
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
def fieldRows (r:Bank→Nat) (j:Nat):Nat:=Shadow20.MixedGeo.fieldRows r j
theorem rowsAt (r:Bank→Nat) (b:Bank):fieldRows r (groupId b)=r b:=
  Shadow20.MixedGeo.rowsAt r b
theorem idAt : ∀j∈bankIds,∃b:Bank,groupId b=j:=Shadow20.MixedGeo.idAt
theorem enterCode (d:Bool) (j:Nat): (code d).take 16=(WindowFieldJourney.initialCode d j).take 16:=by
  cases d
  · simpa only [code,List.take_take,Nat.min_self] using StairArchiveHandoff.archive_edges.2.1
  · simpa only [code,List.take_take,Nat.min_self] using StairArchiveHandoff.archive_edges.1
theorem fits {d x a s rows} (pair:Paired d x a s rows):
    Fits (fieldRows rows) (WindowFieldJourney.initialCode d) a s := by
  refine ⟨pair.equality.1,fun q h=>pair.equality.2 q (fun hit=>h ((whole_iff q).mpr hit)),?_⟩
  intro j hj q hq
  obtain ⟨b,rfl⟩:=idAt j hj
  let i:Fin 16:=⟨q,Finset.mem_range.mp hq⟩
  rw [rowsAt]
  have h:=pair.custom b i
  rw [show fieldPort (groupId b) q=siteAt b i from field_ports b i]
  exact h.trans (StairArchiveHandoff.wires_eq _ _ 16 (enterCode d _) q _ i.isLt)
end ECDSAAdd.Entrant.StairPacket.ExteriorPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.StockBackWindow
open Arithmetic MappedCompressed Secp256k1 WideReference StockArchiveBanks StockWalkWindow StockInverseReplay
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
attribute [local irreducible] run measurementCount Rolling1588TickGap.forward Rolling1588.reverse
  Rolling1588.Integer.regularForward Shadow20.MergeCut.forward Shadow20.MergeCut.reverse

def real (d:Bool) (raw:State):State:=run (Shadow20.MergeCut.forward d) [] (pullState (OB5.sig 44) raw)
def stock (d:Bool) (raw:State):State:=run (Rolling1588TickGap.forward d 45 376) [] (pullState (OB5.sig 44) raw)
theorem shadow (d:Bool) (x:Nat) (good:Bounds x p) (raw:State)
    (stage:Rolling1588.Integer.Stage base d x p 45 raw.basis) (norm:NewNormalized d x):
    Paired d x (real d raw) (stock d raw) (StockRowVector.rows x p):=by
  have e:=norm raw [] stage
  have res:=StockStrongChain.result d x good raw [] stage
  have cmp:=StockBaseline.comparison d x good raw _ [] stage res.2.1
  exact StockRowVector.binding d x good raw _ [] stage res.2.1
    ⟨e.1.trans cmp.1.symm,fun q off=>(e.2 q off).trans (cmp.2 q off).symm⟩
theorem candidate_undo (d:Bool) (x:Nat) (good:Bounds x p) (raw:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 45 raw.basis):
    run (Shadow20.MergeCut.reverse d) m (real d raw)=pullState (OB5.sig 44) raw:=
  (StockStrongChain.result d x good raw [] stage).2.2 m
theorem stock_undo (d:Bool) (x:Nat) (good:Bounds x p) (raw:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 45 raw.basis):
    run (Rolling1588.reverse d 45 376) m (stock d raw)=pullState (OB5.sig 44) raw:=
  reverse_forward d x good 45 376 (by decide) (by decide) raw [] m stage
attribute [local irreducible] real stock poolEq
theorem inner (d:Bool) (x:Nat) (good:Bounds x p) (raw a ref:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 45 raw.basis) (norm:NewNormalized d x)
    (pair:Paired d x a ref (StockRowVector.rows x p))
    (agree:poolEq ref (stock d raw)):
    run (Shadow20.MergeCut.reverse d) m a=run (Rolling1588.reverse d 45 376) m ref:=by
  have ghost:=shadow d x good raw stage norm
  exact replay _ _ m a ref (real d raw) (stock d raw) _ (PartialSites.pool_partial d) (PartialSites.pool_old d 45 376 (by decide) (by decide))
    (fun q off=>pair.equality.2 q (fun h=>off (archives_pool q h))) pair.equality.1 ghost.equality.1
    (paired_pool pair ghost agree) agree (candidate_undo d x good raw m stage) (stock_undo d x good raw m stage)

theorem pool_run {C:Program} (cover:wires C⊆pool) {a b} (h:poolEq a b) (m:List Bool):poolEq (run C m a) (run C m b):=by
  unfold poolEq at h ⊢
  have use:=run_local_increment C a b m (fun q hq=>h q (cover hq))
  intro q hq
  by_cases hit:q∈wires C
  · exact use.2 q hit
  · rw [run_preserves_outside C m a q hit,run_preserves_outside C m b q hit]
    exact h q hq

theorem transport (F R:Program) (m:List Bool) (a b:State) (eq:a=b) (inv:run R m (run F [] b)=b):
    run R m (run F [] a)=a:=eq ▸ inv
theorem stageAt (d:Bool) (x:Nat) (good:Bounds x p) (i n:Nat) (hi:i+n≤512) (raw:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p i raw.basis):
    Rolling1588.Integer.Stage base d x p (i+n) (run (Rolling1588.Integer.regularForward base d i n) m raw).basis:=by
  obtain ⟨hp0,odd,cap,cop⟩:=StackOB5.prime_facts x good.nonzero good.small
  exact (Rolling1588.Integer.regularForward_spec base d base_pool_nodup StackOB5.historyAbove x p i n hp0 good.nonzero odd cap (by norm_num [p]) good.small cop hi raw m stage).2
theorem tail_cancel (d:Bool) (x i h n:Nat) (good:Bounds x p) (lo:1 ≤ i) (bound:i+h+n≤512) (raw:State)
    (stage:Rolling1588.Integer.Stage base d x p i raw.basis) (m:List Bool):
    let s:=pullState (OB5.sig (i-1)) raw
    let old:=run (Rolling1588TickGap.forward d i h) [] s
    run (Rolling1588.reverse d (i+h) n) m (run (Rolling1588TickGap.forward d (i+h) n) [] old)=old:=by
  let t:=run (Rolling1588.Integer.regularForward base d i h) [] raw
  have cut:i+h≤512:=by omega
  have st:=stageAt d x good i h cut raw [] stage
  have eq:=Rolling1588TickGap.forward_gen d x good.nonzero good.small h i lo cut raw [] stage
  exact transport _ _ _ _ _ eq (reverse_forward d x good (i+h) n (by omega) bound t [] m st)

def backwards (d:Bool) (n:Nat):Program:=Rolling1588.reverse d 421 n++Shadow20.MergeCut.reverse d

theorem result (d:Bool) (n x:Nat) (good:Bounds x p) (bound:421+n≤512) (raw a ref:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 45 raw.basis) (norm:NewNormalized d x)
    (pair:Paired d x a ref (StockRowVector.rows x p))
    (agree:poolEq ref (run (Rolling1588TickGap.forward d 45 (376+n)) [] (pullState (OB5.sig 44) raw))):
    run (backwards d n) m a=run (Rolling1588.reverse d 45 (376+n)) m ref:=by
  have h:=pair.through (Rolling1588.reverse d 421 n) (fun q hq=>(safe d 421 n (by decide) bound q hq).2) m
  have pools:=pool_run (PartialSites.pool_old d 421 n (by decide) bound) agree m
  simp only [StairRestSupport.forward_append d 376 45 n,run_append,run_take,List.drop_nil] at pools
  rw [tail_cancel d x 45 376 n good (by decide) bound raw stage m] at pools
  simp only [backwards,StairRestSupport.reverse_append d 376 45 n,run_append,run_take]
  apply inner d x good raw _ _ _ stage norm h
  unfold stock
  exact pools
end ECDSAAdd.Entrant.StairPacket.StockBackWindow

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open Arithmetic MappedCompressed Secp256k1 StockArchiveBanks StairArchiveRelease WindowFieldMask CodecBitSliceVerify ArchivePortAction WindowFieldJourney
set_option maxRecDepth 25000
set_option maxHeartbeats 3200000
def Fixed (f:Wire→Wire):Prop:=∀b i,f (siteAt b i)=siteAt b i
theorem archive_pre {f:Wire→Wire} (inj:Function.Injective f) (fix:Fixed f) (q:Wire) (off:q∉archives):f q∉archives:=by
  intro hit
  obtain ⟨b,i,e⟩:=StockArchiveBanks.bank_rep _ hit
  have eq:=inj ((fix b i).trans e)
  exact off (eq ▸ (StockArchiveBanks.mem b i))
theorem pairPull (f:Wire→Wire) (inj:Function.Injective f) (fix:Fixed f) {d x rows a r}
    (pair:Paired d x a r rows):Paired d x (pullState f a) (pullState f r) rows:=by
  refine ⟨⟨pair.equality.1,fun q h=>pair.equality.2 _ (archive_pre inj fix q h)⟩,pair.labels,?_,?_⟩
  · intro b i
    change a.basis (f (siteAt b i))=_
    rw [fix];exact pair.custom b i
  · intro b i
    change r.basis (f (siteAt b i))=_
    rw [fix];exact pair.stock b i
theorem fitsPull (f:Wire→Wire) (inj:Function.Injective f) (fix:Fixed f) {rows cs a r}
    (ff:Fits rows cs a r):Fits rows cs (pullState f a) (pullState f r):=by
  refine ⟨ff.phase,?_,?_⟩
  · intro q off
    exact ff.outside _ (fun hit=>archive_pre inj fix q (fun h=>off ((whole_iff q).mpr h)) ((whole_iff _).mp hit))
  · intro j hj q hq
    obtain ⟨b,rfl⟩:=idAt _ hj
    let i:Fin 16:=⟨q,Finset.mem_range.mp hq⟩
    have fx:f (fieldPort (groupId b) q)=fieldPort (groupId b) q:=by change f (fieldPort (groupId b) i.val)=_;rw [field_ports,fix]
    change a.basis (f (fieldPort (groupId b) q))=_
    rw [fx];exact ff.bytes _ hj _ hq

theorem completeCode (d:Bool) (b:Bank):
    (finalCode d (plan d) (initialCode d) (groupId b)).take 16=(code (!d)).take 16:=by
  have toward:∀(d:Bool)(b:Bank),(finalCode d (plan d) (initialCode d) (groupId b)).take 16=
      (outputCols (StairArchiveNativeCut.leave (!d))).take 16:=by decide +kernel
  rw [toward]
  cases d
  · exact StairArchiveHandoff.archive_edges.2.2.2.2.2.2.2.trans ((enterCode true (groupId b)).symm)
  · exact StairArchiveHandoff.archive_edges.2.2.2.2.2.2.1.trans ((enterCode false (groupId b)).symm)

theorem pairFinished {d x rows a r} (ff:Fits (fieldRows rows) (finalCode d (plan d) (initialCode d)) a r)
    (labels:∀b,rows b<63145 ∧ ArchiveStockRows.Chronology (tick b) x p (rows b))
    (old:∀b,nativeAt (!d) b (rows b) r):Paired (!d) x a r rows:=by
  refine ⟨⟨ff.phase,fun q h=>ff.outside q (fun hit=>h ((whole_iff q).mp hit))⟩,labels,?_,old⟩
  intro b i
  have pick:∀b:Bank,groupId b∈bankIds:=by decide +kernel
  have v:=ff.bytes _ (pick b) i.val (Finset.mem_range.mpr i.isLt)
  rw [field_ports b i,rowsAt] at v
  exact v.trans (StairArchiveHandoff.wires_eq _ _ 16 (completeCode d b) i.val _ i.isLt)
end ECDSAAdd.Entrant.StairPacket.ExteriorPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.StockPlacedBack
open Arithmetic MappedCompressed Secp256k1 WideReference StockArchiveBanks StockWalkWindow StockInverseReplay FlagEntry
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
attribute [local irreducible] run measurementCount Rolling1588TickGap.forward Rolling1588.reverse Shadow20.MergeCut.reverse
theorem pull {d x a s rows} (h:Paired d x a s rows):
    Paired d x (pullState Stair44WalkMap.rest a) (pullState Stair44WalkMap.rest s) rows:=by
  refine ⟨⟨h.equality.1,?_⟩,h.labels,?_,?_⟩
  · intro q off
    apply h.equality.2
    intro hit
    obtain ⟨b,j,atSite⟩:=StockArchiveBanks.bank_rep _ hit
    have eq:siteAt b j=q:=Stair44WalkMap.rest.injective ((StockPlacedWindow.fixed b j).trans atSite)
    exact off (eq ▸ (StockArchiveBanks.mem b j))
  · intro b j
    change a.basis (Stair44WalkMap.rest (siteAt b j))=_
    rw [StockPlacedWindow.fixed]
    exact h.custom b j
  · intro b j
    change s.basis (Stair44WalkMap.rest (siteAt b j))=_
    rw [StockPlacedWindow.fixed]
    exact h.stock b j
def R (P:Program):Program:=renameProgram Stair44WalkMap.rest P
def remaining (d:Bool):Program:=R (Rolling1588.reverse d 16 29)++renameProgram Stair44WalkMap.first (Rolling1588.reverse d 1 15)
theorem split (d:Bool) (n:Nat):WindowWalkCosts.backward d n=R (StockBackWindow.backwards d n)++remaining d:=by
  simp only [WindowWalkCosts.backward,StockBackWindow.backwards,R,remaining,renameProgram,List.map_append,List.append_assoc]
theorem old_split (d:Bool) (n:Nat):Stair44WalkRun.backward d (405+n)=R (Rolling1588.reverse d 45 (376+n))++remaining d:=by
  have e:=StairRestSupport.reverse_append d 29 16 (376+n)
  change Rolling1588.reverse d 16 (29+(376+n))=Rolling1588.reverse d 45 (376+n)++Rolling1588.reverse d 16 29 at e
  rw [show 405+n=29+(376+n) by omega]
  simp only [remaining,Stair44WalkRun.backward,e,R,renameProgram,List.map_append,List.append_assoc]

theorem backward (d:Bool) (n x:Nat) (good:Bounds x p) (bound:421+n≤512) (raw a ref:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 45 raw.basis) (norm:NewNormalized d x)
    (pair:Paired d x a ref (StockRowVector.rows x p))
    (agree:poolEq (pullState Stair44WalkMap.rest ref) (run (Rolling1588TickGap.forward d 45 (376+n)) [] (pullState (OB5.sig 44) raw))):
    ∃old,run (WindowWalkCosts.backward d n) m a=run (Stair44WalkRun.backward d (405+n)) old ref:=by
  let A:=R (StockBackWindow.backwards d n)
  let B:=R (Rolling1588.reverse d 45 (376+n))
  let tail:=m.drop (measurementCount A)
  have eq:run A m a=run B m ref:=by
    apply MappedCompressed.pullState_perm_injective Stair44WalkMap.rest
    simp only [A,B,R,run_rename _ Stair44WalkMap.rest.injective]
    exact StockBackWindow.result d n x good bound raw _ _ m stage norm (pull pair) agree
  refine ⟨pfx (measurementCount B) m++tail,?_⟩
  rw [split,old_split,Stair44PointSecond.joinRecords]
  rw [run_append,run_take]
  exact congrArg (run (remaining d) tail) eq
end ECDSAAdd.Entrant.StairPacket.StockPlacedBack

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open Arithmetic MappedCompressed Secp256k1 StockArchiveBanks WindowFieldMask CodecBitSliceVerify
open StairOuterPlacement StairField2V3Seg
set_option maxRecDepth 25000
set_option maxHeartbeats 1800000
attribute [local irreducible] run
def fieldEquiv:Equiv.Perm Wire:=⟨fieldPlace,fieldPlaceInv,inv_fieldPlace,fieldPlace_inv⟩
theorem fieldFix:Fixed fieldEquiv:=by unfold Fixed; decide +kernel
theorem phaseFix:Fixed Rolling1588Lifetime.phaseHost:=host_ports
theorem inverseFix {f:Equiv.Perm Wire} (fixed:Fixed f):Fixed f.symm:=by
  intro b i
  exact f.injective (by rw [Equiv.apply_symm_apply,fixed b i])
theorem pairUnpull (f:Equiv.Perm Wire) (fix:Fixed f) {d x rows a r}
    (pair:Paired d x (pullState f a) (pullState f r) rows):Paired d x a r rows:=by
  have h:=pairPull f.symm f.symm.injective (inverseFix fix) pair
  rwa [Stair44PlacedHead.unpull,Stair44PlacedHead.unpull] at h
theorem fitsUnpull (f:Equiv.Perm Wire) (fix:Fixed f) {rows cs a r}
    (ff:Fits rows cs (pullState f a) (pullState f r)):Fits rows cs a r:=by
  have h:=fitsPull f.symm f.symm.injective (inverseFix fix) ff
  rwa [Stair44PlacedHead.unpull,Stair44PlacedHead.unpull] at h
theorem hosted {rows cs A B a r m n}
    (ff:Fits rows cs (run A m (pullState fieldEquiv a)) (run B n (pullState fieldEquiv r))):
    Fits rows cs (run (renameProgram fieldEquiv A) m a) (run (renameProgram fieldEquiv B) n r):=by
  apply fitsUnpull fieldEquiv fieldFix
  rwa [run_rename _ fieldEquiv.injective,run_rename _ fieldEquiv.injective]
theorem placedShape (A:Program):StairSchedule.fieldRename (renameProgram Prefix1590.borrow A)=renameProgram fieldEquiv A:=by
  simp only [StairSchedule.fieldRename,StairSchedule.parityRename,renameProgram_comp]
  rfl
end ECDSAAdd.Entrant.StairPacket.ExteriorPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.StockWalkEndpoints
open Arithmetic MappedCompressed Secp256k1 WideReference StockArchiveBanks StockPlacedWindow StockInverseReplay StockWalkPrefix
set_option maxRecDepth 14000
set_option maxHeartbeats 2500000
attribute [local irreducible] run measurementCount Rolling1588TickGap.forward Rolling1588.reverse Rolling1588.Integer.regularForward

theorem bounds (x:Nat) (nz:0 < x) (lt:x<p):Bounds x p:=by
  obtain ⟨h,odd,cap,cop⟩:=StackOB5.prime_facts x nz lt
  exact ⟨h,nz,odd,cap,by norm_num [p],lt,cop⟩
theorem opened (d:Bool) (n x:Nat) (nz:0 < x) (lt:x<p) (bound:421+n≤512) (s a:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 1 s.basis) (input:pullState Stair44WalkMap.first a=s):
    Paired d x (run (WindowWalkCosts.forward d n) m a) (run (Stair44WalkRun.forward d (405+n)) m a) (StockRowVector.rows x p):=
  StockPlacedWindow.forward d n x (bounds x nz lt) bound s a m stage input (StockNativeCompare.normalized d x (bounds x nz lt))

theorem rest_pool (q:Wire) (h:q∈pool):Stair44WalkMap.rest q∈pool:=by
  simp only [Stair44WalkMap.rest,Stair44WalkMap.shared,Equiv.trans_apply,Equiv.swap_apply_def]
  split_ifs <;> first | exact h | exact List.mem_toFinset.mpr (OB5.base_pool _ (by decide))
theorem fixed_old (d:Bool) (n x:Nat) (good:Bounds x p) (atCut:421+n∈[425,505,506]) (s:State)
    (stage:Rolling1588.Integer.Stage base d x p 1 s.basis) (m:List Bool):
    let v:=run (Rolling1588TickGap.forward d 1 (420+n)) m s
    pullState Stair44WalkMap.rest v=v:=by
  let a:=pullState Stair44WalkMap.first.symm s
  have input:pullState Stair44WalkMap.first a=s:=Stair44PlacedHead.unpull Stair44WalkMap.first.symm s
  have num:15+(405+n)=420+n:=by omega
  have cut:1+(15+(405+n))∈[425,505,506]:=by simpa only [show 1+(15+(405+n))=421+n by omega] using atCut
  have one:=Stair44WalkRun.forward_run d (405+n) x good.nonzero good.small s a m stage input
  have two:=Stair44WalkCuts.forward_done d (405+n) x cut good.nonzero good.small s a m stage input
  rw [two,num] at one
  exact one

theorem decompose (d:Bool) (x n:Nat) (good:Bounds x p) (s:State) (m:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 1 s.basis) (bound:421+n≤512):
    let raw:=regular d s []
    run (Rolling1588TickGap.forward d 1 (420+n)) m s=
      run (Rolling1588TickGap.forward d 45 (376+n)) [] (pullState (OB5.sig 44) raw):=by
  have init:pullState (OB5.sig 0) s=s:=by
    apply State.extensionality _ s
    · rfl
    · funext q;exact congrArg s.basis (OB5.sig_zero q)
  have same:=StockWalkWindow.steady d x good 1 (420+n) (by decide) (by omega) s m [] stage
  rw [show 1-1=0 from rfl,init] at same
  have cut:=Rolling1588TickGap.forward_gen d x good.nonzero good.small 44 1 (by decide) (by decide) s [] stage
  rw [show 1-1=0 from rfl,init] at cut
  have shape:420+n=44+(376+n):=by omega
  rw [same,shape,StairRestSupport.forward_append d 44 1 (376+n),run_append,run_take,List.drop_nil,cut]
  rfl

theorem move {f:Wire→Wire} (a b c:State) (mem:∀q∈pool,f q∈pool) (eq:poolEq a b)
    (fixed:pullState f b=b) (next:b=c):poolEq (pullState f a) c:=by
  intro q hq
  exact (eq _ (mem q hq)).trans ((congrArg (fun s:State=>s.basis q) fixed).trans (congrArg (fun s:State=>s.basis q) next))
theorem endpoint_stage (d:Bool) (x:Nat) (good:Bounds x p) (s:State) (stage:Rolling1588.Integer.Stage base d x p 1 s.basis):
    Rolling1588.Integer.Stage base d x p 45 (regular d s []).basis:=StockBackWindow.stageAt d x good 1 44 (by decide) s [] stage
theorem endpoint_pool (d:Bool) (n x:Nat) (good:Bounds x p) (atCut:421+n∈[425,505,506]) (s ref:State) (enc:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 1 s.basis) (bound:421+n≤512)
    (agree:poolEq ref (run (Rolling1588TickGap.forward d 1 (420+n)) enc s)):
    poolEq (pullState Stair44WalkMap.rest ref) (run (Rolling1588TickGap.forward d 45 (376+n)) [] (pullState (OB5.sig 44) (regular d s []))):=
  move _ _ _ rest_pool agree (fixed_old d n x good atCut s stage enc) (decompose d x n good s enc stage bound)
theorem closed (d:Bool) (n x:Nat) (nz:0 < x) (lt:x<p) (atCut:421+n∈[425,505,506]) (one a ref:State) (m enc:List Bool)
    (stage:Rolling1588.Integer.Stage base d x p 1 one.basis)
    (pair:Paired d x a ref (StockRowVector.rows x p))
    (agree:poolEq ref (run (Rolling1588TickGap.forward d 1 (420+n)) enc one)):
    ∃old,run (WindowWalkCosts.backward d n) m a=run (Stair44WalkRun.backward d (405+n)) old ref:=by
  have good:=bounds x nz lt
  have bound:421+n≤512:=by simp only [List.mem_cons,List.not_mem_nil,or_false] at atCut;omega
  exact StockPlacedBack.backward d n x good bound (regular d one []) a ref m (endpoint_stage d x good one stage)
    (StockNativeCompare.normalized d x good) pair (endpoint_pool d n x good atCut one ref enc stage bound agree)
end ECDSAAdd.Entrant.StairPacket.StockWalkEndpoints

end

section

namespace ECDSAAdd.Entrant.StairPacket.ExteriorPorts
open Arithmetic MappedCompressed WindowFieldMask
set_option maxRecDepth 6000
attribute [local irreducible] run measurementCount
/-- Change reference tapes separately at the field window and reuse the actual measurement suffix. -/
def Relates (A B:Program) (start finish:State→State→Prop):Prop:=
  ∀a r,start a r→∀m,∃n,finish (run A m a) (run B n r)
theorem compose {A B C D:Program} {src mid finish:State→State→Prop}
    (p:Relates A B src mid) (q:Relates C D mid finish):Relates (A++C) (B++D) src finish:=by
  intro a r h m
  obtain ⟨u,hm⟩:=p a r h m
  obtain ⟨v,hf⟩:=q _ _ hm (m.drop (measurementCount A))
  refine ⟨WindowFieldJourney.joinTapes B u v,?_⟩
  rw [WindowFieldJourney.joined,run_append,run_take]
  exact hf

theorem pass {rows cs P} (clear:avoids P allBanks):Relates P P (Fits rows cs) (Fits rows cs):=by
  intro a r h m
  exact ⟨m,plain P rows cs m a r h clear⟩
end ECDSAAdd.Entrant.StairPacket.ExteriorPorts

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowMiddleContract
open Arithmetic MappedCompressed Rolling1588Lifetime Secp256k1 StairConcreteAssembly
open WindowKernelPrograms StockArchiveBanks
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

def divHead:=divBefore++renameProgram phaseHost Stair44Outer.reverseEnd
def oldDivHead:=(Stair44Kernel.divLead++Stair44Kernel.fieldD)++renameProgram phaseHost Stair44Outer.reverseEnd
def mulHead:=mulBefore
def oldMulHead:=Stair44Kernel.beforeX

def entry:Prop:=∀{t:State} (F:EntryFrame t) (m:List Bool),
  ∃old,Paired false F.x (pullState phaseHost (run divHead m t))
    (pullState phaseHost (run oldDivHead old t)) (StockRowVector.rows F.x p)
def exit:Prop:=∀(k:Nat) {t:State} (F:ExitFrame k t) (m:List Bool),
  ∃old,Paired true F.x (pullState phaseHost (run mulHead m t))
    (pullState phaseHost (run oldMulHead old t)) (StockRowVector.rows F.x p)

theorem div_head_split:WindowKernelPrograms.division=divHead++renameProgram phaseHost
    (WindowWalkCosts.backward false 85++renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base)):=by
  simp only [WindowKernelPrograms.division,divAfter,divHead,Six505.rename_append,List.append_assoc]
theorem old_div_head_split:Stair44Kernel.division=oldDivHead++renameProgram phaseHost
    (Stair44WalkRun.backward false 490++renameProgram Stair44WalkMap.first (FrontierEntry1591NativeH.inverse base)):=by
  simp only [Stair44Kernel.division,oldDivHead,Stair44DivTerm.routedClose,Stair44Outer.reverseEnd,Stair44DivTerm.head,Stair44DivTerm.P1,Six505.rename_append,List.append_assoc]
theorem mul_head_split (k:Nat):WindowKernelPrograms.multiplication k=mulHead++renameProgram phaseHost
    (WindowWalkCosts.backward true 4++renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k)):=rfl
theorem old_mul_head_split (k:Nat):Stair44Kernel.multiplication k=oldMulHead++renameProgram phaseHost
    (Stair44WalkRun.backward true 409++renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k)):=rfl
end ECDSAAdd.Entrant.StairPacket.WindowMiddleContract

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowStartStates
open Arithmetic MappedCompressed Secp256k1 WideReference Stair44Kernel Rolling1588Lifetime StairConcreteAssembly
open WindowKernelPrograms StockArchiveBanks
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
attribute [local irreducible] run measurementCount FrontierEntry1591Native.forward

def opening (d:Bool) (n:Nat):Program:=renameProgram phaseHost (openWalk d n)
def original (d:Bool) (n:Nat):Program:=renameProgram phaseHost (openR d (405+n))

theorem fixed (x y:Nat) (s:State) (h:SkywalkArithmeticInput base x y s.basis):
    pullState Stair44WalkMap.first s=s:=by
  let idx:List Nat:=[1026,514,1541,501,1542,500]
  have all:∀j∈idx,base j∈skywalkSharedWires base ∧ base j∉skywalkArithmeticDivisor base ∧ base j∉skywalkArithmeticNumerator base:=by decide +kernel
  have zero (j:Nat) (hj:j∈idx):s.basis (base j)=false:=h.2.2 _ (all j hj).1 (all j hj).2.1 (all j hj).2.2
  have a:=cleanWireRebind id s s _ _ rfl (zero 1026 (by decide)) (zero 514 (by decide))
  have b:=cleanWireRebind _ s s _ _ a (zero 1541 (by decide)) (zero 501 (by decide))
  exact cleanWireRebind _ s s _ _ b (zero 1542 (by decide)) (zero 500 (by decide))

theorem open_raw (d:Bool) (n x y:Nat) (nz:0 < x) (lt:x<p) (bound:421+n≤512)
    (hn:(skywalkSharedWires base).Nodup) (s:State) (input:SkywalkArithmeticInput base x y s.basis) (m:List Bool):
    Paired d x (run (openWalk d n) m s) (run (openR d (405+n)) m s) (StockRowVector.rows x p):=by
  let N:=FrontierEntry1591Native.forward base
  let t:=m.take (measurementCount firstR)
  have stage:=Rolling1588.Integer.stage_one base d x p _ (FrontierEntry1591Native.caller_first_stageW base hn x y nz lt s t input)
  have eq:=run_rename Stair44WalkMap.first Stair44WalkMap.first.injective N t s
  rw [fixed x y s input] at eq
  simp only [openWalk,openR,run_append]
  exact StockWalkEndpoints.opened d n x nz lt bound _ _ _ stage eq
theorem division {s:State} (F:EntryFrame s) (m:List Bool):
    Paired true F.x (pullState phaseHost (run (opening true 4) m s))
      (pullState phaseHost (run (original true 4) m s)) (StockRowVector.rows F.x p):=by
  rw [opening,original,run_rename _ phaseHost.injective,run_rename _ phaseHost.injective,StairField13V3Clean.pull_phaseHost_entry F]
  exact open_raw true 4 F.x _ F.x_pos F.x_lt (by decide) F.sharedNodup s (StairField13V3Clean.entryInput F) m
theorem multiplication (k:Nat) {s:State} (F:ExitFrame k s) (m:List Bool):
    Paired false F.x (pullState phaseHost (run (opening false 84) m s))
      (pullState phaseHost (run (original false 84) m s)) (StockRowVector.rows F.x p):=by
  rw [opening,original,run_rename _ phaseHost.injective,run_rename _ phaseHost.injective,StairField13V3Clean.pull_phaseHost_exit F]
  exact open_raw false 84 F.x _ F.x_pos F.x_lt (by decide) F.sharedNodup s F.input m
end ECDSAAdd.Entrant.StairPacket.WindowStartStates

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowStockHead
open Arithmetic MappedCompressed Secp256k1 WideReference Stair44Kernel Rolling1588Lifetime StairConcreteAssembly
open StockInverseReplay WindowMiddleContract
set_option maxRecDepth 17000
set_option maxHeartbeats 3000000
attribute [local irreducible] run measurementCount renameProgram Rolling1588TickGap.forward Rolling1588.Integer.regularForward

theorem shapeD:StairSchedule.firstPhase checkpointPrimitives=openS true 409++checkpointPrimitives.firstPack:=by
  simp only [openS,StairSchedule.firstPhase,StairSchedule.stackForward6,List.append_assoc]
theorem shapeM:Rolling1588TickGap.firstPhase false=openS false 489++finishM:=by
  simp only [Rolling1588TickGap.firstPhase,Rolling1588TickGap.tailPhase,Rolling1588TickGap.stackForward,Six505.stackForward6,openS,finishM,List.append_assoc]

theorem leadD {t:State} (F:EntryFrame t) (m:List Bool):
    run divLead m t=run (renameProgram phaseHost (StairSchedule.firstPhase checkpointPrimitives)) m t:=by
  apply MappedCompressed.pullState_perm_injective phaseHost
  rw [run_rename _ phaseHost.injective,run_rename _ phaseHost.injective,StairField13V3Clean.pull_phaseHost_entry F,shapeD]
  exact with_tail true 409 F.x _ (by decide) F.x_pos F.x_lt F.sharedNodup t (StairField13V3Clean.entryInput F) _ m
theorem leadM (k:Nat) {t:State} (F:ExitFrame k t) (m:List Bool):
    run mulLead m t=run StairField2V3Replay.exitReferenceOpening m t:=by
  apply MappedCompressed.pullState_perm_injective phaseHost
  rw [mulLead,StairField2V3Replay.exitReferenceOpening,run_rename _ phaseHost.injective,run_rename _ phaseHost.injective,
    StairField13V3Clean.pull_phaseHost_exit F,shapeM]
  exact with_tail false 489 F.x _ (by decide) F.x_pos F.x_lt F.sharedNodup t F.input _ m

theorem beforeD {t:State} (F:EntryFrame t) (m:List Bool):
    run (divLead++fieldD) m t=run (Stair44DivisionCut.beforeClose checkpointPrimitives hostPlan) m t:=by
  have cnt:measurementCount divLead=measurementCount (renameProgram phaseHost (StairSchedule.firstPhase checkpointPrimitives)):=by
    rw [shapeD,(renameProgram_counts _ _).2,(renameProgram_counts _ _).2,measurementCount_append,measurementCount_append,open_count]
  change run (_++_) m t=run (_++_) m t
  rw [run_append,run_append,leadD F,cnt]
theorem roundHead (A B V W:Program) (s:State) (m:List Bool) (cnt:measurementCount A=measurementCount B)
    (same:∀u,run A u s=run B u s):run ((A++V)++W) m s=run ((B++V)++W) m s:=by
  simp only [run_append,measurementCount_append,cnt,same]
theorem countM:measurementCount mulLead=measurementCount StairField2V3Replay.exitReferenceOpening:=by
  rw [StairField2V3Replay.exitReferenceOpening,shapeM,mulLead,(renameProgram_counts _ _).2,(renameProgram_counts _ _).2,measurementCount_append,measurementCount_append,open_count]
theorem beforeM (k:Nat) {t:State} (F:ExitFrame k t) (m:List Bool):run beforeX m t=run stockBeforeX m t:=
  roundHead mulLead StairField2V3Replay.exitReferenceOpening (StairHostsSchedule.exitFieldHosted checkpointPrimitives hostPlan)
    (renameProgram phaseHost checkpointPrimitives.firstUnpack) t m countM (leadM k F)

def Endpoint (d:Bool) (x n:Nat) (ref:State):Prop:=
  ∃s enc,Rolling1588.Integer.Stage base d x p 1 s.basis ∧ poolEq ref (run (Rolling1588TickGap.forward d 1 n) enc s)
theorem mul_endpoint (k:Nat) {t:State} (F:ExitFrame k t) (m:List Bool):Endpoint true F.x 424 (pullState phaseHost (run oldMulHead m t)):=by
  change Endpoint true F.x 424 (pullState phaseHost (run beforeX m t))
  rw [beforeM k F,stockBeforeX,run_append]
  obtain ⟨s,enc,st,eq⟩:=Stair44MultiplyCut.pool k F _ _
  exact ⟨s,enc,Rolling1588.Integer.stage_one base true F.x p s st,fun q _=>congrArg (fun u:State=>u.basis q) eq⟩

theorem transfer {v old target:State} (e:pullState phaseHost old=target)
    (h:v.phase=old.phase ∧ ∀q∈skywalkPoolWires base,v.basis q=old.basis q):
    (pullState phaseHost v).phase=target.phase ∧ ∀q∈skywalkPoolWires base,(pullState phaseHost v).basis q=target.basis q:=by
  subst target
  exact ⟨h.1,fun q hq=>h.2 _ (Stair44DivTerm.host_pool q hq)⟩
theorem div_pool {t:State} (F:EntryFrame t) (m:List Bool):
    let v:=run (divLead++fieldD) m t
    let want:=run (Rolling1588TickGap.firstPhase false) [] t
    (pullState phaseHost v).phase=want.phase ∧ ∀q∈skywalkPoolWires base,(pullState phaseHost v).basis q=want.basis q:=by
  dsimp only
  rw [beforeD F]
  have first:=StairLoanField7Values.first_phase_hosted false F.sharedNodup F.historyAbove F.x _ F.x_pos F.x_lt t [] (StairField13V3Clean.entryInput F)
  have before:=run_rename phaseHost phaseHost.injective (Rolling1588TickGap.firstPhase false) [] t
  change pullState phaseHost (run (renameProgram phaseHost (Rolling1588TickGap.firstPhase false)) [] t)=_ at before
  rw [first,StairField13V3Clean.pull_phaseHost_entry F] at before
  exact transfer before (Stair44DivisionCut.pool F m)

theorem regular_endpoint (d:Bool) (x i:Nat) (nz:0 < x) (lt:x<p) (bound:1+i≤512) (one raw:State)
    (stage:Rolling1588.Integer.Stage base d x p 1 one.basis)
    (same:∀q∈skywalkPoolWires base,raw.basis q=(run (Rolling1588.Integer.regularForward base d 1 i) [] one).basis q):
    Endpoint d x i (pullState (OB5.sig i) raw):=by
  have eq:=Rolling1588TickGap.forward_gen d x nz lt i 1 (by decide) bound one [] stage
  have init:pullState (OB5.sig 0) one=one:=by
    apply State.extensionality _ one
    · rfl
    · funext q;exact congrArg one.basis (OB5.sig_zero q)
  rw [show 1-1=0 from rfl,init,show 1+i-1=i by omega] at eq
  refine ⟨one,[],stage,?_⟩
  rw [eq]
  intro q hq
  exact same _ (Stair44DivTerm.sig_pool i (by omega) q (List.mem_toFinset.mp hq))

def beforeDiv:Program:=divLead++fieldD
theorem reverseShape:Stair44Outer.reverseEnd=skywalkArithmeticClear base++Stair44DivTerm.head:=by
  simp only [Stair44Outer.reverseEnd,Stair44DivTerm.head,Stair44DivTerm.P1,List.append_assoc]
attribute [local irreducible] Endpoint Stair44Outer.reverseEnd SkywalkArithmeticInput FrontierEntry1591Native.forward
theorem gather (d:Bool) (x i:Nat) (nz:0 < x) (lt:x<p) (bound:1+i≤512) (one out:State)
    (stage:Rolling1588.Integer.Stage base d x p 1 one.basis)
    (result:∃r:State,out=pullState (OB5.sig i) r ∧ ∀q∈skywalkPoolWires base,r.basis q=(run (Rolling1588.Integer.regularForward base d 1 i) [] one).basis q):
    Endpoint d x i out:=by
  obtain ⟨r,rfl,eq⟩:=result
  exact regular_endpoint d x i nz lt bound one r stage eq
theorem afterTick (d:Bool) (x y:Nat) (nz:0 < x) (lt:x<p) (hn:(skywalkSharedWires base).Nodup)
    (s:State) (input:SkywalkArithmeticInput base x y s.basis):
    Rolling1588.Integer.Stage base d x p 1 (run (FrontierEntry1591Native.forward base) [] s).basis:=
  Rolling1588.Integer.stage_one base d x p _ (FrontierEntry1591Native.caller_first_stageW base hn x y nz lt s [] input)
theorem reverseRaw (x y:Nat) (nz:0 < x) (lt:x<p) (hn:(skywalkSharedWires base).Nodup) (s z:State)
    (input:SkywalkArithmeticInput base x y s.basis) (m:List Bool)
    (hp:z.phase=(run (Rolling1588TickGap.firstPhase false) [] s).phase)
    (hb:∀q∈skywalkPoolWires base,z.basis q=(run (Rolling1588TickGap.firstPhase false) [] s).basis q):
    Endpoint false x 505 (run Stair44Outer.reverseEnd m z):=by
  rw [reverseShape]
  exact gather false x 505 nz lt (by decide) _ _ (afterTick false x y nz lt hn s input)
    (Stair44DivTerm.reverse_input x y nz lt hn s z input hp hb m)

theorem divState (t:State) (m:List Bool):pullState phaseHost (run oldDivHead m t)=
    run Stair44Outer.reverseEnd (m.drop (measurementCount beforeDiv)) (pullState phaseHost (run beforeDiv (m.take (measurementCount beforeDiv)) t)):=by
  rw [oldDivHead,run_append,run_rename _ phaseHost.injective]
  rfl
theorem div_endpoint {t:State} (F:EntryFrame t) (m:List Bool):Endpoint false F.x 505 (pullState phaseHost (run oldDivHead m t)):=by
  rw [divState]
  have h:=div_pool F (m.take (measurementCount beforeDiv))
  exact reverseRaw F.x _ F.x_pos F.x_lt F.sharedNodup t _ (StairField13V3Clean.entryInput F) _ h.1 h.2

end ECDSAAdd.Entrant.StairPacket.WindowStockHead

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowEndBytes
open Arithmetic MappedCompressed Secp256k1 WideReference StockArchiveBanks StockInverseReplay WindowStockHead WindowMiddleContract
open Rolling1588Lifetime
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
attribute [local irreducible] run measurementCount Rolling1588TickGap.forward

structure Native (d:Bool) (x:Nat) (ref:State):Prop where
  ids:∀b,StockRowVector.rows x p b<63145 ∧ ArchiveStockRows.Chronology (tick b) x p (StockRowVector.rows x p b)
  bytes:∀b,nativeAt d b (StockRowVector.rows x p b) ref

theorem ofEndpoint (d:Bool) (n x:Nat) (nz:0 < x) (lt:x<p) (atCut:421+n∈[425,505,506]) (ref:State)
    (h:Endpoint d x (420+n) ref):Native d x ref:=by
  obtain ⟨s,enc,stage,eq⟩:=h
  let a:=pullState Stair44WalkMap.first.symm s
  have input:pullState Stair44WalkMap.first a=s:=Stair44PlacedHead.unpull Stair44WalkMap.first.symm s
  have bound:421+n≤512:=by simp only [List.mem_cons,List.not_mem_nil,or_false] at atCut;omega
  have pair:=StockWalkEndpoints.opened d n x nz lt bound s a enc stage input
  have cut:1+(15+(405+n))∈[425,505,506]:=by simpa only [show 1+(15+(405+n))=421+n by omega] using atCut
  have same:=Stair44WalkCuts.forward_done d (405+n) x cut nz lt s a enc stage input
  rw [show 15+(405+n)=420+n by omega] at same
  refine ⟨pair.labels,?_⟩
  intro b j
  have loc:siteAt b j∈pool:=archives_pool _ (StockArchiveBanks.mem b j)
  exact (eq _ loc).trans ((congrArg (fun s:State=>s.basis (siteAt b j)) same.symm).trans (pair.stock b j))

theorem div_native {s:State} (F:StairConcreteAssembly.EntryFrame s) (m:List Bool):
    Native false F.x (pullState phaseHost (run oldDivHead m s)):=
  ofEndpoint false 85 F.x F.x_pos F.x_lt (by decide) _ (div_endpoint F m)
theorem mul_native (k:Nat) {s:State} (F:StairConcreteAssembly.ExitFrame k s) (m:List Bool):
    Native true F.x (pullState phaseHost (run oldMulHead m s)):=
  ofEndpoint true 4 F.x F.x_pos F.x_lt (by decide) _ (mul_endpoint k F m)

end ECDSAAdd.Entrant.StairPacket.WindowEndBytes

end

section

namespace ECDSAAdd.Entrant.StairPacket.WindowMiddlePieces
open Arithmetic MappedCompressed Secp256k1 StairConcreteAssembly Rolling1588Lifetime FlagEntry StockArchiveBanks
open WindowMiddleContract WindowStartStates
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
attribute [local irreducible] run measurementCount renameProgram

end ECDSAAdd.Entrant.StairPacket.WindowMiddlePieces

end

section

namespace ECDSAAdd.Entrant.Stair44PointDivision
open Arithmetic MappedCompressed Secp256k1 BalancedField Baselines ControlledPointLayout
  CompressedPointDialog CompressedAllocation CompressedFieldSupport EntryFuse EntryFuseFinite FlagEntry FlagExit
  DirectSkywalk ParityUniform ParityEven ParityXEntry FrontierEntry1591Callers Stair44PlacedHead
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
attribute [local irreducible] run measurementCount fastConstAdd fusedY

def reference (kx ky : Fp) := fastConstAdd layout layout.point.x kx ++ fusedY layout ky

theorem standardHead (cx cy X Y : Fp) (G : Bool) (s : State) (m : List Bool)
    (v : PointDialogValues layout X Y G s.basis s.basis) :
    let e := if s.basis layout.core.generic then decide (EntryFuseArithmetic.prime ≤ X.val+(-cx).val) else false
    run (entryYAll layout (-cy) ++ entryXNew layout (pkW layout) (-cx)) m (put s (pkW layout) e) =
    run (E1QubitPlacement.tickF layout) [] (run (reference (-cx) (-cy)) [] s) := by
  intro e
  have a := (StairCallerEntry.head_pad_rest layout layout_widths layout_nodup cx cy X Y []
    s v.x v.y v.clean (by decide +kernel)).run_eq m
  have b := StairCallerEntry.stageAll_eq_ref layout layout_widths layout_nodup X Y (-cx) (-cy) []
    s (padE layout cy cx m) v.x v.y v.clean
  have c := E1QubitPlacement.entry1_eq layout layout_widths layout_nodup (-cx) (-cy) s X.val X.isLt Y G
    v.x v.y v.generic v.clean (padE layout cy cx m) []
  simp only [List.append_nil] at a b
  rw [a,b,c,run_append,List.take_nil,List.drop_nil,reference]

theorem prepClean (kx ky X Y : Fp) (G : Bool) (s : State)
    (v : PointDialogValues layout X Y G s.basis s.basis) :
    regValue layout.dialogPool (run (reference kx ky) [] s).basis=0 := by
  let P := fastConstAdd layout layout.point.x kx
  have u := fastStep_addX layout layout_widths layout_nodup X Y G s.basis kx s [] v
  have f := fusedY_correct layout layout_widths layout_nodup Y ky (run P [] s) [] u.2.y u.2.clean
  rw [reference,run_append,List.take_nil,List.drop_nil]
  exact (regValue_congr _ _ (run P [] s).basis (fun q hq => f.2.2 q
    (((E1QubitPlacement.lay layout layout_widths layout_nodup q).2.1 hq).2))).trans u.2.clean

end ECDSAAdd.Entrant.Stair44PointDivision

end

section

namespace ECDSAAdd.Entrant.StairPacket.PartialSites
open Arithmetic MappedCompressed Partial
set_option maxRecDepth 20000
attribute [local irreducible] wires domain
theorem forward_domain (d : Bool) : ∀ q ∈ wires (Shadow20.MergeCut.forward d), domain q = true := by
  intro q h
  rw [domain_eq]
  exact (Shadow20.MergeCut.covered d).1 q h
end ECDSAAdd.Entrant.StairPacket.PartialSites
namespace ECDSAAdd.Entrant.StairPacket.WindowIntegerSites
open Arithmetic MappedCompressed StairSemanticFinal Stair44WalkMap PartialSites WindowKernelPrograms
open DirectSkywalk StairConcreteAssembly Stair44Kernel
set_option maxRecDepth 12000
attribute [local irreducible] wires renameProgram

theorem swap (a b:Nat) (ha:a<2314) (hb:b<2314):PreservesCaller (Equiv.swap (base a) (base b)):=
  preserves_swap _ _ (base_mem_caller _ (Or.inl ha)) (base_mem_caller _ (Or.inl hb))
theorem firstOK:PreservesCaller Stair44WalkMap.first:=by
  unfold Stair44WalkMap.first Stair44WalkMap.shared
  repeat' apply preserves_perm_trans
  all_goals exact swap _ _ (by decide) (by decide)
theorem restOK:PreservesCaller Stair44WalkMap.rest:=by
  unfold Stair44WalkMap.rest Stair44WalkMap.shared
  repeat' apply preserves_perm_trans
  all_goals exact swap _ _ (by decide) (by decide)
theorem range_ok (q:Nat) (use:PartialSites.domain q=true):q∈callerDomain:=by
  have h:=PartialSites.inside q use
  have eq:base (q-16)=q:=by change q-16+16=q;exact Nat.sub_add_cancel h.1
  exact eq ▸ base_mem_caller (q-16) (Or.inl (by omega))
theorem part (d:Bool):wires (Shadow20.MergeCut.forward d)⊆callerDomain ∧ wires (Shadow20.MergeCut.reverse d)⊆callerDomain:=
  ⟨fun q h=>range_ok q (forward_domain d _ h),fun q h=>range_ok q (reverse_domain d _ h)⟩

theorem forward (d:Bool) (n:Nat) (bound:420+n≤504):wires (WindowWalkCosts.forward d n)⊆callerDomain:=by
  have stock:=forward_own d (420+n) bound
  have shape:420+n=15+(29+(376+n)):=by omega
  rw [shape,tickGap_forward_split d 15 1 (29+(376+n)),tickGap_forward_split d 29 16 (376+n),tickGap_forward_split d 376 45 n] at stock
  simp only [wires_append,Finset.union_subset_iff] at stock
  apply wires_sub_of_parts _ _
  · exact rename_caller _ firstOK _ stock.1
  · apply rename_caller _ restOK
    exact wires_sub_of_parts _ _ (wires_sub_of_parts _ _ stock.2.1 (part d).1) stock.2.2.2

theorem backward (d:Bool) (n:Nat) (bound:420+n≤505):wires (WindowWalkCosts.backward d n)⊆callerDomain:=by
  have stock:=reverse_own d (420+n) bound
  have shape:420+n=15+(29+(376+n)):=by omega
  rw [shape,reverse_split d 15 1 (29+(376+n)),reverse_split d 29 16 (376+n),reverse_split d 376 45 n] at stock
  simp only [wires_append,Finset.union_subset_iff] at stock
  apply wires_sub_of_parts _ _
  · apply rename_caller _ restOK
    exact wires_sub_of_parts _ _ (wires_sub_of_parts _ _ stock.1.1.1 (part d).2) stock.1.2
  · exact rename_caller _ firstOK _ stock.2
end ECDSAAdd.Entrant.StairPacket.WindowIntegerSites

end

end

-- ==== begin OddTailPart1 ====
section

section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OddFullPassBridge
open ECDSAAdd Arithmetic Challenge MappedCompressed Secp256k1 BalancedField BalancedCircuit
open OddFullPass.P1LifeLoan

theorem run_zero_meas (P : Program) (h : measurementCount P = 0) (m n : List Bool) (s : State) :
    run P m s = run P n s := by
  induction P generalizing s m n with
  | nil => rfl
  | cons g gs ih =>
    cases g with
    | measureX _ _ _ => simp [measurementCount] at h
    | X _ | CX _ _ | CCX _ _ _ =>
      exact ih (by simpa [measurementCount] using h) m n _

theorem meas_X (q : Wire) : measurementCount [.X q] = 0 := rfl

attribute [local irreducible] run wires measurementCount
  OddFullPass.P1LifeLoan.rawAddLoan OddFullPass.P1LifeLoan.foldLoan
  OddFullPass.P1LifeLoan.unfoldLoan OddFullPass.P1LifeLoan.compareBlockLoan
  OddFullPass.P1LifeLoan.rawSubLoan OddFullPass.P1LifeLoan.shortConstAddLoan
  OddFullPass.P1LifeLoan.forwardLoan OddFullPass.P1LifeLoan.inverseLoan
  OddFullPass.P1LifeLoan.half760OddLoan
  P1Life.rawAdd P1Life.fold P1Life.unfoldStep P1Life.compare P1Life.rawSub
  P1Life.shortConstAdd P1Life.forward P1Life.inverse P1Life.half

abbrev L760 : BalancedCircuit.Layout := Q6EndpointCell.ports base (base 2409)

theorem mem_wireBlock_iff (w : Nat → Wire) (s n q : Nat) :
    q ∈ wireBlock w s n ↔ ∃ i, i < n ∧ q = w (s + i) := by
  simp only [wireBlock, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, hkq⟩; exact ⟨k - s, by omega, by rw [← hkq]; congr 1; omega⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨s + i, ⟨by omega, by omega⟩, rfl⟩

theorem base_eq_add (k : Nat) : (base k : Nat) = k + 16 := rfl

theorem mem_L760_r_iff (q : Nat) : q ∈ L760.r ↔ 2072 ≤ q ∧ q < 2328 := by
  simp only [L760, BalancedCleanup.Layout.r, BalancedCleanup.Layout.low, Q6EndpointCell.ports,
    List.mem_cons, List.mem_append, List.not_mem_nil, or_false, mem_wireBlock_iff]
  simp only [base_eq_add]
  constructor
  · rintro ((rfl | ⟨i, hi, rfl⟩) | rfl) <;> omega
  · rintro ⟨hlo, hhi⟩
    by_cases h0 : q = 2072
    · exact Or.inl (Or.inl h0)
    · by_cases h1 : q = 2327
      · exact Or.inr h1
      · exact Or.inl (Or.inr ⟨q - 2073, by omega, by omega⟩)

theorem mem_L760_y_iff (q : Nat) : q ∈ L760.y ↔ 786 ≤ q ∧ q < 1042 := by
  simp only [L760, BalancedCleanup.Layout.y, Q6EndpointCell.ports,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_wireBlock_iff]
  simp only [base_eq_add]
  constructor
  · rintro (⟨i, hi, rfl⟩ | rfl) <;> omega
  · rintro ⟨hlo, hhi⟩
    by_cases h1 : q = 1041
    · exact Or.inr h1
    · exact Or.inl ⟨q - 786, by omega, by omega⟩

theorem mem_L760_carry_iff (q : Nat) :
    q ∈ L760.carry ↔ (528 ≤ q ∧ q < 781) ∨ q = 1556 ∨ q = 1557 ∨ q = 1042 := by
  simp only [L760, Q6EndpointCell.ports, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, mem_wireBlock_iff]
  simp only [base_eq_add]
  constructor
  · rintro (⟨i, hi, rfl⟩ | h)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr h
  · rintro (⟨h1, h2⟩ | h)
    · exact Or.inl ⟨q - 528, by omega, by omega⟩
    · exact Or.inr h

theorem mem_L760_carry254_iff (q : Nat) :
    q ∈ L760.carry.take 254 ↔ (528 ≤ q ∧ q < 781) ∨ q = 1556 := by
  have htake : L760.carry.take 254 = wireBlock base 512 253 ++ [base 1540] := by
    have hlen : (wireBlock base 512 253).length = 253 := wireBlock_length base 512 253
    simp only [L760, Q6EndpointCell.ports, List.take_append, hlen]
    rfl
  rw [htake]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_wireBlock_iff]
  simp only [base_eq_add]
  constructor
  · rintro (⟨i, hi, rfl⟩ | rfl) <;> omega
  · rintro (⟨h1, h2⟩ | rfl)
    · exact Or.inl ⟨q - 528, by omega, by omega⟩
    · exact Or.inr rfl

theorem L760_carry_away (q : Nat) (hq : q ∈ L760.carry) :
    q ≠ L760.lower ∧ q ∉ L760.r ∧ q ∉ L760.y := by
  rw [mem_L760_carry_iff] at hq
  rw [mem_L760_r_iff, mem_L760_y_iff]
  have hlo : (L760.lower : Nat) = 1813 := rfl
  rw [hlo]
  omega

theorem mem_q6Carry255_drop1_iff (q : Nat) :
    q ∈ ((Q6Structural.q6Carry L760).take 255).drop 1 ↔
      (529 ≤ q ∧ q < 781) ∨ q = 1556 ∨ q = 1813 := by
  have hshape : ((Q6Structural.q6Carry L760).take 255).drop 1 =
      wireBlock base 513 252 ++ [base 1540, base 1797] := by
    have h1 : L760.carry.take 254 = wireBlock base 512 253 ++ [base 1540] := by
      have hlen : (wireBlock base 512 253).length = 253 := wireBlock_length base 512 253
      simp only [L760, Q6EndpointCell.ports, List.take_append, hlen]; rfl
    have hlen254 : (L760.carry.take 254).length = 254 := by rw [h1]; simp [wireBlock_length]
    have h2 : (Q6Structural.q6Carry L760).take 255 = L760.carry.take 254 ++ [L760.lower] := by
      rw [Q6Structural.q6Carry, List.append_assoc, List.take_append, hlen254]
      rw [List.take_of_length_le (by rw [hlen254]; omega)]
      rfl
    rw [h2, h1]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
    change (base 512 :: (wireBlock base 513 252 ++ [base 1540, base 1797])).drop 1 = _
    rfl
  rw [hshape]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_wireBlock_iff]
  simp only [base_eq_add]
  constructor
  · rintro (⟨i, hi, rfl⟩ | h)
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr h
  · rintro (⟨h1, h2⟩ | h)
    · exact Or.inl ⟨q - 529, by omega, by omega⟩
    · exact Or.inr h

theorem not_mem_L760_r_of_eq {q : Wire} (n : Nat) (heq : n = q)
    (hn : ¬(2072 ≤ n ∧ n < 2328)) : q ∉ L760.r := by
  rw [← heq, mem_L760_r_iff]; exact hn

theorem not_mem_L760_y_of_eq {q : Wire} (n : Nat) (heq : n = q)
    (hn : ¬(786 ≤ n ∧ n < 1042)) : q ∉ L760.y := by
  rw [← heq, mem_L760_y_iff]; exact hn

theorem not_mem_L760_carry254_of_eq {q : Wire} (n : Nat) (heq : n = q)
    (hn : ¬((528 ≤ n ∧ n < 781) ∨ n = 1556)) : q ∉ L760.carry.take 254 := by
  rw [← heq, mem_L760_carry254_iff]; exact hn

theorem p1Seed_eq : p1Seed L760 = P1Life.p1Seed L760 := rfl
theorem prepareCompare_eq : prepareCompare L760 = P1Life.prepareCompare L760 := rfl
theorem exposure_eq : exposure L760 = P1Life.exposure L760 := rfl
theorem orMajor_eq (a b c : Wire) : orMajor a b c = P1Life.orMajor a b c := rfl
theorem orErase_eq (a b c : Wire) : orErase a b c = P1Life.orErase a b c := rfl
theorem oddEncoding_norm (x : Int) :
    DirectPass.oddEncoding.normalized x = encodeWord 255 (P1Life.oddNormalized x) := rfl
theorem regValue_singleton_false (w : Wire) (b : BasisState) (h : b w = false) :
    regValue [w] b = 0 := by
  simp [regValue, h]
theorem L760_sign_ne_parity : L760.sign ≠ L760.parity := by decide +kernel
theorem L760_sign_ne_lower : L760.sign ≠ L760.lower := by decide +kernel
theorem L760_sign_ne_one : L760.sign ≠ L760.one := by decide +kernel
theorem L760_one_ne_lower : L760.one ≠ L760.lower := by decide +kernel
theorem L760_parity_ne_lower : L760.parity ≠ L760.lower := by decide +kernel

theorem mem_mappedWires_read (ws : List Wire) (q : Wire)
    (hq : q ∈ mappedWires (mappedRead ws false)) : q ∈ ws := by
  induction ws with
  | nil => simp [mappedWires, mappedRead] at hq
  | cons w ws ih =>
    simp only [mappedRead, mappedWires, List.map_cons, List.flatMap_cons, List.mem_append,
      Option.toList_some, List.mem_singleton] at hq
    rcases hq with rfl | hrest
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih hrest)

theorem hw760 : L760.Widths := Q6EndpointCell.ports_widths base (base 2409)
theorem hn760 : L760.wires.Nodup := Rolling1588Lifetime.half_ports_nodup760
theorem mem760 : base 760 ∈ (L760.carry.take 254).drop 1 := R2Life760.member760

theorem pull_swap_invol (a b : Wire) (s : State) :
    pullState (Equiv.swap a b) (pullState (Equiv.swap a b) s) = s := by
  apply State.extensionality
  · rfl
  · funext q; simp [pullState]

theorem move_run_eq (a b : Wire) (P Q : Program) (s : State) (m n : List Bool)
    (h : run P m (pullState (Equiv.swap a b) s) = run Q n (pullState (Equiv.swap a b) s)) :
    run (Q6LifetimeResearch.move a b P) m s = run (Q6LifetimeResearch.move a b Q) n s := by
  have hp := run_rename (Equiv.swap a b) (Equiv.swap a b).injective P m s
  have hq := run_rename (Equiv.swap a b) (Equiv.swap a b).injective Q n s
  have heq : pullState (Equiv.swap a b) (run (Q6LifetimeResearch.move a b P) m s) =
      pullState (Equiv.swap a b) (run (Q6LifetimeResearch.move a b Q) n s) :=
    hp.trans (h.trans hq.symm)
  simpa only [pull_swap_invol] using congrArg (pullState (Equiv.swap a b)) heq

theorem replace_mid (A P Q B : Program) (s : State) (m : List Bool)
    (h : ∀ x, ∃ y, run P x (run A (m.take (measurementCount A)) s) =
      run Q y (run A (m.take (measurementCount A)) s)) :
    ∃ n, run (A ++ (P ++ B)) m s = run (A ++ (Q ++ B)) n s := by
  let t1 := m.take (measurementCount A)
  let rest := m.drop (measurementCount A)
  let t2 := rest.take (measurementCount P)
  let t3 := rest.drop (measurementCount P)
  obtain ⟨y, hy⟩ := h t2
  refine ⟨StairPacket.WindowFieldJourney.joinTapes A t1
      (StairPacket.WindowFieldJourney.joinTapes Q y t3), ?_⟩
  rw [run_append A (P ++ B), run_append P B,
      StairPacket.WindowFieldJourney.joined, StairPacket.WindowFieldJourney.joined]
  exact congrArg (run B t3) hy

theorem replace_last (A P Q : Program) (s : State) (m : List Bool)
    (h : ∀ x, ∃ y, run P x (run A (m.take (measurementCount A)) s) =
      run Q y (run A (m.take (measurementCount A)) s)) :
    ∃ n, run (A ++ P) m s = run (A ++ Q) n s := by
  simpa only [List.append_nil] using replace_mid A P Q [] s m h

theorem carry_all_zero_of_outside (origin : BasisState)
    (horig : ∀ q ∈ L760.carry, origin q = false)
    (b : BasisState)
    (hclean : DirectPass.CleanExcept (L760.carry.take 254) (base 760) b)
    (hframe : DirectPass.HalfOutside L760 origin b)
    (h760 : b (base 760) = false) :
    ∀ q ∈ L760.carry, b q = false := by
  intro q hq
  by_cases htake : q ∈ L760.carry.take 254
  · by_cases hq760 : q = base 760
    · exact hq760 ▸ h760
    · exact hclean q htake hq760
  · have hq2 : q = base 1541 ∨ q = base 1026 := by
      rcases (mem_L760_carry_iff q).mp hq with h1 | h2 | h3 | h4
      · exact absurd ((mem_L760_carry254_iff q).mpr (Or.inl h1)) htake
      · exact absurd ((mem_L760_carry254_iff q).mpr (Or.inr h2)) htake
      · exact Or.inl h3
      · exact Or.inr h4
    rcases hq2 with rfl | rfl
    · exact (hframe _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans (horig _ hq)
    · exact (hframe _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans (horig _ hq)

theorem rawAddLoan_760_run_eq (d : Nat) (hd : d ≤ 44) (s : State) (m : List Bool)
    (hready : P1Life.OddRawReady L760 s.basis)
    (hlow : s.basis L760.lower = false)
    (hcar : ∀ q ∈ L760.carry, s.basis q = false) :
    ∃ n, run (rawAddLoan d L760) m s = run (P1Life.rawAdd (base 760) L760) n s := by
  let a := L760.ylow.getD 0 0
  let b := L760.low.getD 0 0
  let cs := (Q6Structural.q6Carry L760).take 255
  let c := cs.getD 0 0
  let clear : Program := [.CX L760.parity b, .CX a b, .X b]
  let Pre := signComplement L760.sign L760.y ++ orMajor a b c ++ clear
  let Post := clear.reverse ++ orErase a b c ++ [.CX a b, .X b] ++ signComplement L760.sign L760.y
  let MidP := Q6LifetimeResearch.move (base 760) b
    (StairLoan.addPrefixLoan d StairLoan.retiredRoles (L760.ylow.drop 1) (L760.low.drop 1)
      (cs.drop 1) L760.ymsb L760.rmsb L760.one c)
  let MidQ := Q6LifetimeResearch.move (base 760) b
    (StairLoan.addPrefixLoan 0 StairLoan.retiredRoles (L760.ylow.drop 1) (L760.low.drop 1)
      (cs.drop 1) L760.ymsb L760.rmsb L760.one c)
  have hshapeP : rawAddLoan d L760 = Pre ++ (MidP ++ Post) := by
    delta rawAddLoan; simp only [Pre, MidP, Post, a, b, cs, c, clear, List.append_assoc]
  have hshapeQ : P1Life.rawAdd (base 760) L760 = Pre ++ (MidQ ++ Post) := by
    delta P1Life.rawAdd; dsimp only
    rw [show CoherentTail.addPrefix (L760.ylow.drop 1) (L760.low.drop 1) (cs.drop 1)
        L760.ymsb L760.rmsb L760.one c =
        StairLoan.addPrefixLoan 0 StairLoan.retiredRoles (L760.ylow.drop 1) (L760.low.drop 1)
          (cs.drop 1) L760.ymsb L760.rmsb L760.one c from (StairLoan.addPrefixLoan_zero _ _ _ _ _ _ _ _).symm]
    simp only [Pre, MidQ, Post, a, b, cs, c, clear, orMajor, orErase, P1Life.orMajor, P1Life.orErase, List.append_assoc]
  rw [hshapeP, hshapeQ]
  apply replace_mid Pre MidP MidQ Post s m
  intro x
  refine ⟨[], ?_⟩
  let u := run Pre (m.take (measurementCount Pre)) s
  have hPreM : measurementCount Pre = 0 := by
    have hsc : measurementCount (signComplement L760.sign L760.y) = 0 := (signComplement_counts _ _).2
    have hom : measurementCount (orMajor a b c) = 0 := by decide +kernel
    have hcl : measurementCount clear = 0 := by decide +kernel
    simp only [Pre, measurementCount_append, hsc, hom, hcl]
  have huEq : u = run clear [] (run (orMajor a b c) [] (run (signComplement L760.sign L760.y) [] s)) := by
    dsimp only [u]
    rw [run_zero_meas Pre hPreM _ [], show Pre = signComplement L760.sign L760.y ++ orMajor a b c ++ clear from rfl,
        run_append, run_append]
    simp [List.take_nil, List.drop_nil]
  have hyND : L760.y.Nodup := PeakNodup.nodup_of_mask _ (by decide +kernel)
  have hsignY : L760.sign ∉ L760.y := by decide +kernel
  let s1 := run (signComplement L760.sign L760.y) [] s
  have hs1 (q : Wire) : s1.basis q = if q ∈ L760.y then s.basis q ^^ s.basis L760.sign else s.basis q :=
    GuardCompression.complement_bit L760.sign L760.y hyND hsignY s [] q
  have hnotY : ∀ (q : Nat), q ∈ [L760.one, L760.rmsb, L760.parity, L760.lower, b] ++ L760.carry → s1.basis q = s.basis q := by
    intro q hq
    have hny : q ∉ L760.y := by
      rw [mem_L760_y_iff]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_L760_carry_iff] at hq
      rcases hq with (rfl | rfl | rfl | rfl | rfl) | hc
      · decide
      · decide
      · decide
      · decide
      · decide
      · omega
    rw [hs1, if_neg hny]
  have haY : a ∈ L760.y := by decide +kernel
  have hs1a : s1.basis a = (s.basis a ^^ s.basis L760.sign) := by rw [hs1, if_pos haY]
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
    have hpb : L760.parity ≠ b := by decide +kernel
    have hab : a ≠ b := by decide +kernel
    have hpc : L760.parity ≠ c := by decide +kernel
    have hac : a ≠ c := by decide +kernel
    have hbc : b ≠ c := by decide +kernel
    have h1 : (run clear [] (run (orMajor a b c) [] s1)).basis b =
        !(((run (orMajor a b c) [] s1).basis b ^^ (run (orMajor a b c) [] s1).basis L760.parity) ^^
          (run (orMajor a b c) [] s1).basis a) := by
      simp [clear, run, writeBit, hpb, hab]
    rw [h1, habc_away b hbc, habc_away L760.parity hpc, habc_away a hac,
        hnotY b (by simp), hnotY L760.parity (by simp), hs1a]
    have hpar : s.basis L760.parity = (s.basis b ^^ s.basis a ^^ (s.basis L760.sign ^^ true)) := hready.2
    rw [hpar]
    cases s.basis b <;> cases s.basis a <;> cases s.basis L760.sign <;> rfl
  have hu_keep : ∀ q ∈ [L760.one, L760.rmsb, L760.lower] ++ L760.carry.drop 1, u.basis q = s.basis q := by
    have hchk : ([L760.one, L760.rmsb, L760.lower] ++ L760.carry.drop 1).all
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
  apply move_run_eq (base 760) b _ _ u x []
  apply addPrefixLoan_760_run_eq d (by omega) (pullState (Equiv.swap (base 760) b) u) x []
  · simp only [pullState,
      Equiv.swap_apply_of_ne_of_ne (by decide : L760.one ≠ base 760) (by decide : L760.one ≠ b),
      Equiv.swap_apply_of_ne_of_ne (by decide : L760.rmsb ≠ base 760) (by decide : L760.rmsb ≠ b)]
    rw [hu_keep L760.one (by simp), hu_keep L760.rmsb (by simp)]
    exact hready.1
  · intro q hq
    by_cases hq760 : q = base 760
    · subst hq760; simp only [pullState, Equiv.swap_apply_left]; exact hu_b
    · have hqb : q ≠ b := by
        have hchk : (cs.drop 1 ++ [L760.carry.getD 255 0]).all (fun z => decide (z ≠ b)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hchk q hq)
      simp only [pullState, Equiv.swap_apply_of_ne_of_ne hq760 hqb]
      have hmem : q = L760.lower ∨ q ∈ L760.carry.drop 1 := by
        have hchk : (cs.drop 1 ++ [L760.carry.getD 255 0]).all
            (fun z => decide (z = L760.lower ∨ z ∈ L760.carry.drop 1)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hchk q hq)
      rcases hmem with rfl | hcd
      · rw [hu_keep L760.lower (by simp)]; exact hlow
      · rw [hu_keep q (List.mem_append_right _ hcd)]; exact hcar q (List.mem_of_mem_drop hcd)

theorem foldLoan_760_run_eq (d : Nat) (hd : d ≤ 44) (s : State) (m : List Bool)
    (hlow : s.basis L760.lower = s.basis L760.rmsb)
    (hcar : ∀ q ∈ L760.carry, s.basis q = false) :
    ∃ n, run (foldLoan d L760) m s = run (P1Life.fold (base 760) L760) n s := by
  let Pre : Program := [.CCX L760.parity L760.lower L760.one, .CX L760.lower L760.rmsb]
  let Post : Program := [.CX L760.lower L760.rmsb, .CX L760.parity L760.rmsb, .X L760.rmsb,
    .CX L760.parity L760.lower, .CX L760.rmsb L760.lower, .X L760.lower,
    .measureX L760.one [] [.CZ L760.parity L760.rmsb]]
  let MidP := Q6LifetimeResearch.move (base 760) L760.rmsb
    (FoldLoanTop.choose d L760 false)
  let MidQ := Q6LifetimeResearch.move (base 760) L760.rmsb
    (StairLoan.mappedAddLoan 0 StairLoan.retiredRoles (ShortBiasedFold.lowBits L760) L760.low (L760.carry.take 254) L760.one)
  have hP : foldLoan d L760 = Pre ++ (MidP ++ Post) := by
    delta foldLoan; simp only [Pre, MidP, Post, List.append_assoc]
  have hQ : P1Life.fold (base 760) L760 = Pre ++ (MidQ ++ Post) := by
    delta P1Life.fold
    rw [show mappedAdd (ShortBiasedFold.lowBits L760) L760.low (L760.carry.take 254) L760.one =
        StairLoan.mappedAddLoan 0 StairLoan.retiredRoles (ShortBiasedFold.lowBits L760) L760.low (L760.carry.take 254) L760.one from
        (StairLoan.mappedAddLoan_zero _ _ _ _ _).symm]
    simp only [Pre, MidQ, Post, List.append_assoc]
  rw [hP, hQ]
  apply replace_mid Pre MidP MidQ Post s m
  intro x
  refine ⟨[], ?_⟩
  let u := run Pre (m.take (measurementCount Pre)) s
  have huEq : u = run Pre [] s := run_zero_meas Pre (by decide +kernel) _ [] s
  have hurmsb : u.basis L760.rmsb = false := by
    rw [huEq]
    have h1 : L760.lower ≠ L760.one := by decide +kernel
    have h2 : L760.rmsb ≠ L760.one := by decide +kernel
    simp [Pre, run, writeBit, h1, h2, hlow]
  apply move_run_eq (base 760) L760.rmsb _ _ u x []
  have clean : ∀ q ∈ L760.carry.take 254, (pullState (Equiv.swap (base 760) L760.rmsb) u).basis q = false := by
    intro q hq
    by_cases hq760 : q = base 760
    · subst hq760; simp only [pullState, Equiv.swap_apply_left]; exact hurmsb
    · have hqAway : q ≠ L760.rmsb ∧ q ≠ L760.one := by
        have hchk : (L760.carry.take 254).all (fun z => decide (z ≠ L760.rmsb ∧ z ≠ L760.one)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hchk q hq)
      simp only [pullState, Equiv.swap_apply_of_ne_of_ne hq760 hqAway.1]
      rw [huEq]
      simp only [Pre, run, writeBit, Function.update_of_ne hqAway.1, Function.update_of_ne hqAway.2]
      exact hcar q (List.mem_of_mem_take hq)
  exact FoldLoanTop.choose_run d false _ x [] clean (mappedAddLoan_760_run_eq d (by omega) _ x [] clean)

theorem unfoldLoan_760_run_eq (d : Nat) (hd : d ≤ 44) (s : State) (m : List Bool)
    (hlow : s.basis L760.lower = false)
    (hcar : ∀ q ∈ L760.carry, s.basis q = false) :
    ∃ n, run (unfoldLoan d L760) m s = run (P1Life.unfoldStep (base 760) L760) n s := by
  let Pre : Program := [.CX L760.parity L760.lower, .CX L760.rmsb L760.lower, .X L760.lower,
    .CCX L760.parity L760.lower L760.one, .CX L760.lower L760.rmsb,
    .CX L760.parity L760.rmsb, .X L760.rmsb]
  let Post : Program := [.CX L760.lower L760.rmsb, .CX L760.rmsb L760.lower,
    .measureX L760.one [] [.CZ L760.parity L760.rmsb]]
  let MidP := Q6LifetimeResearch.move (base 760) L760.rmsb
    (FoldLoanTop.choose d L760 true)
  let MidQ := Q6LifetimeResearch.move (base 760) L760.rmsb
    (StairLoan.mappedSubLoan 0 StairLoan.retiredRoles (ShortBiasedFold.lowBits L760) L760.low (L760.carry.take 254) L760.one)
  have hP : unfoldLoan d L760 = Pre ++ (MidP ++ Post) := by
    delta unfoldLoan; simp only [Pre, MidP, Post, List.append_assoc]
  have hQ : P1Life.unfoldStep (base 760) L760 = Pre ++ (MidQ ++ Post) := by
    delta P1Life.unfoldStep
    rw [show mappedSub (ShortBiasedFold.lowBits L760) L760.low (L760.carry.take 254) L760.one =
        StairLoan.mappedSubLoan 0 StairLoan.retiredRoles (ShortBiasedFold.lowBits L760) L760.low (L760.carry.take 254) L760.one from
        (StairLoan.mappedSubLoan_zero _ _ _ _ _).symm]
    simp only [Pre, MidQ, Post, List.append_assoc]
  rw [hP, hQ]
  apply replace_mid Pre MidP MidQ Post s m
  intro x
  refine ⟨[], ?_⟩
  let u := run Pre (m.take (measurementCount Pre)) s
  have huEq : u = run Pre [] s := run_zero_meas Pre (by decide +kernel) _ [] s
  have hurmsb : u.basis L760.rmsb = false := by
    rw [huEq]
    have h1 : L760.parity ≠ L760.lower := by decide +kernel
    have h2 : L760.parity ≠ L760.one := by decide +kernel
    have h3 : L760.parity ≠ L760.rmsb := by decide +kernel
    have h4 : L760.rmsb ≠ L760.lower := by decide +kernel
    have h5 : L760.rmsb ≠ L760.one := by decide +kernel
    have h6 : L760.lower ≠ L760.one := by decide +kernel
    simp only [Pre, run, writeBit, Function.update_self,
      Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
      Function.update_of_ne h4, Function.update_of_ne h5, Function.update_of_ne h6,
      Function.update_of_ne h1.symm, Function.update_of_ne h2.symm, Function.update_of_ne h3.symm,
      Function.update_of_ne h4.symm, Function.update_of_ne h5.symm, Function.update_of_ne h6.symm, hlow]
    cases s.basis L760.parity <;> cases s.basis L760.rmsb <;> rfl
  apply move_run_eq (base 760) L760.rmsb _ _ u x []
  have clean : ∀ q ∈ L760.carry.take 254, (pullState (Equiv.swap (base 760) L760.rmsb) u).basis q = false := by
    intro q hq
    by_cases hq760 : q = base 760
    · subst hq760; simp only [pullState, Equiv.swap_apply_left]; exact hurmsb
    · have hqAway : q ≠ L760.rmsb ∧ q ≠ L760.one ∧ q ≠ L760.lower := by
        have hchk : (L760.carry.take 254).all (fun z => decide (z ≠ L760.rmsb ∧ z ≠ L760.one ∧ z ≠ L760.lower)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hchk q hq)
      simp only [pullState, Equiv.swap_apply_of_ne_of_ne hq760 hqAway.1]
      rw [huEq]
      simp only [Pre, run, writeBit, Function.update_of_ne hqAway.1, Function.update_of_ne hqAway.2.1,
        Function.update_of_ne hqAway.2.2]
      exact hcar q (List.mem_of_mem_take hq)
  exact FoldLoanTop.choose_run d true _ x [] clean (mappedSubLoan_760_run_eq d (by omega) _ x [] clean)

theorem shortConstAddLoan_760_move_run_eq (d : Nat) (hd : d ≤ 44)
    (k : Nat) (hk : k / 8 < 2 ^ 252) (s : State) (m : List Bool)
    (hrmsb : s.basis L760.rmsb = false) (hone : s.basis L760.one = false)
    (hpar : s.basis L760.parity = false) (hcar : ∀ q ∈ L760.carry, s.basis q = false) :
    ∃ n, run (Q6LifetimeResearch.move (base 760) L760.rmsb (shortConstAddLoan d L760 k)) m s =
      run (Q6LifetimeResearch.move (base 760) L760.rmsb (P1Life.shortConstAdd L760 k)) n s := by
  refine ⟨[], ?_⟩
  have h0 : P1Life.shortConstAdd L760 k = shortConstAddLoan 0 L760 k := by
    rw [short_zero]
    delta P1Life.shortConstAdd previousShort
    simp [StairLoan.literalConstAddLoan]
  rw [h0]
  apply move_run_eq (base 760) L760.rmsb _ _ s m []
  apply shortConstAddLoan_run_eq d hd k hk (pullState (Equiv.swap (base 760) L760.rmsb) s) m []
  · intro q hq
    by_cases hq760 : q = base 760
    · subst hq760; simp only [pullState, Equiv.swap_apply_left]; exact hrmsb
    · have hqne : q ≠ L760.rmsb := by
        have hchk : L760.carry.all (fun z => decide (z ≠ L760.rmsb)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hchk q hq)
      simp only [pullState, Equiv.swap_apply_of_ne_of_ne hq760 hqne]
      exact hcar q hq
  · simp only [pullState, Equiv.swap_apply_of_ne_of_ne (by decide : L760.one ≠ base 760) (by decide : L760.one ≠ L760.rmsb)]; exact hone
  · simp only [pullState, Equiv.swap_apply_of_ne_of_ne (by decide : L760.parity ≠ base 760) (by decide : L760.parity ≠ L760.rmsb)]; exact hpar

theorem compareBlockLoan_760_eq_p1 (d : Nat) (hd : d ≤ 44) (fwd : Bool)
    (s : State) (m : List Bool)
    (oneZero : s.basis L760.one = false)
    (carryZero : ∀ q ∈ L760.carry, s.basis q = false)
    (lowerZero : s.basis L760.lower = false)
    (flag : fwd = true → s.basis L760.parity = decide (regValue L760.r s.basis < regValue L760.y s.basis)) :
    ∃ n, run (compareBlockLoan d fwd L760) m s = run (P1Life.compare (base 760) fwd L760) n s := by
  refine ⟨[], ?_⟩
  have h0 : P1Life.compare (base 760) fwd L760 = compareBlockLoan 0 fwd L760 := by
    delta P1Life.compare compareBlockLoan; dsimp only
    rw [StairLoan.compareLoan_zero]
  rw [h0]
  exact compareBlockLoan_760_run_eq d (by omega) fwd s m [] oneZero carryZero lowerZero flag

theorem rawSubLoan_760_run_eq (d : Nat) (hd : d ≤ 44)
    (origin : BasisState) (B : Bool) (R Y : Int)
    (hr : P1Life.OddDomain R) (hy : P1Life.OddDomain Y) (hsign : origin L760.sign = B)
    (s : State) (m : List Bool)
    (hraw : DirectPass.AfterRaw DirectPass.standardEncoding L760 (base 760) origin (P1Life.oddSum B R Y) Y s.basis)
    (hcar : ∀ q ∈ L760.carry, s.basis q = false) :
    ∃ n, run (rawSubLoan d L760) m s = run (P1Life.rawSub (base 760) L760) n s := by
  let xs := GuardCompression.source L760
  let ys := BalancedCircuit.rawTarget L760
  let cs := (Q6Structural.q6Carry L760).take 255
  let a := xs.getD 0 0
  let b := ys.getD 0 0
  let c := cs.getD 0 0
  let Pre := signComplement L760.sign L760.y ++ notRegister ys ++ orMajor a b c ++ [.X b, .CX L760.parity b]
  let Post := [.CX L760.parity b, .X b] ++ orErase a b c ++ [.CX a b, .X b] ++
    notRegister ys ++ signComplement L760.sign L760.y ++
    [.CX b L760.parity, .CX (L760.ylow.getD 0 0) L760.parity, .CX L760.sign L760.parity,
     .X L760.parity, .CX L760.rmsb L760.one]
  let MidP := Q6LifetimeResearch.move (base 760) b
    (StairLoan.addTopLoan d StairLoan.retiredRoles (xs.drop 1) (ys.drop 1) (cs.drop 1) c)
  let MidQ := Q6LifetimeResearch.move (base 760) b
    (StairLoan.addTopLoan 0 StairLoan.retiredRoles (xs.drop 1) (ys.drop 1) (cs.drop 1) c)
  have hP : rawSubLoan d L760 = Pre ++ (MidP ++ Post) := by
    delta rawSubLoan; simp only [Pre, MidP, Post, xs, ys, cs, a, b, c, List.append_assoc]
  have hQ : P1Life.rawSub (base 760) L760 = Pre ++ (MidQ ++ Post) := by
    delta P1Life.rawSub; dsimp only
    rw [show Q6LifetimeResearch.addTop (xs.drop 1) (ys.drop 1) (cs.drop 1) c =
        StairLoan.addTopLoan 0 StairLoan.retiredRoles (xs.drop 1) (ys.drop 1) (cs.drop 1) c from
        (StairLoan.addTopLoan_zero _ _ _ _ _).symm]
    simp only [Pre, MidQ, Post, xs, ys, cs, a, b, c, orMajor, orErase, P1Life.orMajor, P1Life.orErase, List.append_assoc]
  rw [hP, hQ]
  apply replace_mid Pre MidP MidQ Post s m
  intro x
  refine ⟨[], ?_⟩
  let u := run Pre (m.take (measurementCount Pre)) s
  have hPreM : measurementCount Pre = 0 := by
    have h1 := (signComplement_counts L760.sign L760.y).2
    have h2 := (notRegister_counts ys).2
    have h3 : measurementCount (orMajor a b c) = 0 := by decide +kernel
    have h4 : measurementCount [.X b, .CX L760.parity b] = 0 := by decide +kernel
    simp only [Pre, measurementCount_append, h1, h2, h3, h4]
  have huEq : u = run [.X b, .CX L760.parity b] []
      (run (orMajor a b c) [] (run (notRegister ys) [] (run (signComplement L760.sign L760.y) [] s))) := by
    dsimp only [u]
    rw [run_zero_meas Pre hPreM _ [],
        show Pre = signComplement L760.sign L760.y ++ notRegister ys ++ orMajor a b c ++ [.X b, .CX L760.parity b] from rfl,
        run_append, run_append, run_append]
    simp [List.take_nil, List.drop_nil]
  have hyND : L760.y.Nodup := PeakNodup.nodup_of_mask _ (by decide +kernel)
  have hysND : ys.Nodup := PeakNodup.nodup_of_mask _ (by decide +kernel)
  have hsignY : L760.sign ∉ L760.y := by decide +kernel
  let st1 := run (signComplement L760.sign L760.y) [] s
  let st2 := run (notRegister ys) [] st1
  let st3 := run (orMajor a b c) [] st2
  have hst1 (q : Wire) : st1.basis q = if q ∈ L760.y then s.basis q ^^ s.basis L760.sign else s.basis q :=
    GuardCompression.complement_bit L760.sign L760.y hyND hsignY s [] q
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
  have hpar_eq_b : s.basis L760.parity = s.basis b := by
    have tlen : ys.length = 257 := by decide +kernel
    have htd : signedRegValue ys s.basis = P1Life.oddSum B R Y := by
      unfold signedRegValue; rw [tlen, hraw.1]
      have ht := P1Life.oddSum_signed B R Y hr hy
      exact decode_encodeWord 257 (by decide) _ ht
    have hbit : s.basis L760.r0 = originalParity (P1Life.oddSum B R Y) := by
      apply word_parity L760.r0 (L760.rtail ++ [L760.rmsb, L760.one]) s.basis _
      simpa only [ys, BalancedCircuit.rawTarget, BalancedCleanup.Layout.r, BalancedCleanup.Layout.low,
        List.cons_append, List.append_assoc, List.singleton_append] using htd
    exact hraw.2.2.1.trans hbit.symm
  have hu_b : u.basis b = false := by
    rw [huEq]
    have hpb : L760.parity ≠ b := by decide +kernel
    have hpc : L760.parity ≠ c := by decide +kernel
    have hbc : b ≠ c := by decide +kernel
    have hbYs : b ∈ ys := by decide +kernel
    have hpYs : L760.parity ∉ ys := by decide +kernel
    have hbY : b ∉ L760.y := by decide +kernel
    have hpY : L760.parity ∉ L760.y := by decide +kernel
    change (run [.X b, .CX L760.parity b] [] st3).basis b = false
    simp only [run, writeBit, Function.update_self, Function.update_of_ne hpb]
    rw [hst3_away b hbc, hst3_away L760.parity hpc, hst2 b, hst2 L760.parity,
        if_pos hbYs, if_neg hpYs, hst1 b, hst1 L760.parity, if_neg hbY, if_neg hpY, hpar_eq_b]
    cases s.basis b <;> rfl
  have hclean_u : ∀ (q : Nat), q ∈ cs.drop 1 ++ [L760.carry.getD 255 0] →
      (pullState (Equiv.swap (base 760) b) u).basis q = false := by
    intro q hq
    have hlast : (L760.carry.getD 255 0 : Nat) = 1042 := by decide +kernel
    have hq_rng : (529 ≤ q ∧ q < 781) ∨ q = 1556 ∨ q = 1813 ∨ q = 1042 := by
      simp only [List.mem_append, List.mem_singleton, hlast] at hq
      rcases hq with h1 | rfl
      · have h1' := (mem_q6Carry255_drop1_iff q).mp h1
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
      have hqy : q ∉ L760.y := by rw [mem_L760_y_iff]; omega
      have hqys : q ∉ ys := by
        simp only [ys, BalancedCircuit.rawTarget, List.mem_append, List.mem_singleton, mem_L760_r_iff]
        have ho_val : (L760.one : Nat) = 1043 := rfl
        rw [ho_val]; omega
      simp only [pullState, Equiv.swap_apply_of_ne_of_ne hq760 hqb]
      rw [hu_away q hqb, hst3_away q hqc, hst2 q, if_neg hqys, hst1 q, if_neg hqy]
      by_cases hlo : q = L760.lower
      · rw [hlo]; exact hraw.2.2.2.1
      · have hlo_val : (L760.lower : Nat) = 1813 := rfl
        rw [hlo_val] at hlo
        exact hcar q ((mem_L760_carry_iff q).mpr (by omega))
  apply move_run_eq (base 760) b _ _ u x []
  apply addTopLoan_760_run_eq d (by omega) (pullState (Equiv.swap (base 760) b) u) x [] hclean_u
  -- Post-condition: after `addInPlace` on `v0 = pullState (swap (base 760) b) u`, `L760.one = L760.rmsb`.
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
  have hnd_add : (c :: ((L760.low.drop 1 ++ [L760.rmsb, L760.one]) ++
      (cs.drop 1 ++ [L760.carry.getD 255 0]))).Nodup :=
    PeakNodup.nodup_of_mask _ (by decide +kernel)
  have haway_add : ∀ (q : Nat), q ∈ mappedWires (mappedRead (L760.ylow.drop 1 ++ [L760.ymsb, L760.ymsb]) false) →
      q ∉ c :: ((L760.low.drop 1 ++ [L760.rmsb, L760.one]) ++ (cs.drop 1 ++ [L760.carry.getD 255 0])) := by
    intro q hq
    have hw := mem_mappedWires_read _ q hq
    have hqy_rng : 786 ≤ q ∧ q < 1042 := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hdrop | rfl | rfl
      · exact (mem_L760_y_iff q).mp (List.mem_append_left _ (List.mem_of_mem_drop hdrop))
      · have hy_val : (L760.ymsb : Nat) = 1041 := rfl; rw [hy_val]; omega
      · have hy_val : (L760.ymsb : Nat) = 1041 := rfl; rw [hy_val]; omega
    have hlast : (L760.carry.getD 255 0 : Nat) = 1042 := by decide +kernel
    have hc_val : (c : Nat) = 528 := by decide +kernel
    have hrm_val : (L760.rmsb : Nat) = 2327 := rfl
    have ho_val : (L760.one : Nat) = 1043 := rfl
    rw [hlast]
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]
    rintro (rfl | ((hlow | rfl | rfl) | (hcar | rfl)))
    · rw [hc_val] at hqy_rng; omega
    · have hrr := (mem_L760_r_iff q).mp (List.mem_append_left _ (List.mem_of_mem_drop hlow)); omega
    · rw [hrm_val] at hqy_rng; omega
    · rw [ho_val] at hqy_rng; omega
    · have hcar' := (mem_q6Carry255_drop1_iff q).mp hcar; omega
    · omega
  have hmc := mappedAdd_correct (mappedRead (L760.ylow.drop 1 ++ [L760.ymsb, L760.ymsb]) false)
    (L760.low.drop 1 ++ [L760.rmsb, L760.one]) (cs.drop 1 ++ [L760.carry.getD 255 0]) c
    hnd_add haway_add (by decide +kernel) (by decide +kernel) v0 [] hclean_u
  rw [hadd_eq _ _ _ _ (by decide +kernel) (by decide +kernel)]
  have hrv : regValue (L760.low.drop 1 ++ [L760.rmsb, L760.one])
      (run (mappedAdd (mappedRead (L760.ylow.drop 1 ++ [L760.ymsb, L760.ymsb]) false)
        (L760.low.drop 1 ++ [L760.rmsb, L760.one]) (cs.drop 1 ++ [L760.carry.getD 255 0]) c) [] v0).basis =
      (regValue (L760.ylow.drop 1 ++ [L760.ymsb, L760.ymsb]) v0.basis +
       regValue (L760.low.drop 1 ++ [L760.rmsb, L760.one]) v0.basis + (v0.basis c).toNat) % 2 ^ 256 := by
    rw [hmc.2.2, hmv]; rfl
  apply DirectPass.extended_bits (L760.low.drop 1) L760.rmsb L760.one _
  rw [show (L760.low.drop 1).length = 254 by decide +kernel, hrv]
  -- Relate v0 on xs.drop 1, ys.drop 1, c back to st2
  have hv0_xs : regValue (L760.ylow.drop 1 ++ [L760.ymsb, L760.ymsb]) v0.basis =
      regValue (L760.ylow.drop 1 ++ [L760.ymsb, L760.ymsb]) st2.basis := by
    apply regValue_congr; intro q hq
    have hchk : (L760.ylow.drop 1 ++ [L760.ymsb, L760.ymsb]).all
        (fun z => decide (z ≠ base 760 ∧ z ≠ b ∧ z ≠ c)) = true := by decide +kernel
    have hf := of_decide_eq_true (List.all_eq_true.mp hchk q hq)
    simp only [v0, pullState, Equiv.swap_apply_of_ne_of_ne hf.1 hf.2.1]
    rw [hu_away q hf.2.1, hst3_away q hf.2.2]
  have hv0_ys : regValue (L760.low.drop 1 ++ [L760.rmsb, L760.one]) v0.basis =
      regValue (L760.low.drop 1 ++ [L760.rmsb, L760.one]) st2.basis := by
    apply regValue_congr; intro q hq
    have hchk : (L760.low.drop 1 ++ [L760.rmsb, L760.one]).all
        (fun z => decide (z ≠ base 760 ∧ z ≠ b ∧ z ≠ c)) = true := by decide +kernel
    have hf := of_decide_eq_true (List.all_eq_true.mp hchk q hq)
    simp only [v0, pullState, Equiv.swap_apply_of_ne_of_ne hf.1 hf.2.1]
    rw [hu_away q hf.2.1, hst3_away q hf.2.2]
  have hv0_c : v0.basis c = carryBit (st2.basis a) (st2.basis b) true := by
    have hcb : c ≠ b := by decide +kernel
    have hc760 : c ≠ base 760 := by decide +kernel
    have hcYs : c ∉ ys := by decide +kernel
    have hcY : c ∉ L760.y := by decide +kernel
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
  have hxs_split : xs = a :: (L760.ylow.drop 1 ++ [L760.ymsb, L760.ymsb]) := by decide +kernel
  have hys_split : ys = b :: (L760.low.drop 1 ++ [L760.rmsb, L760.one]) := by decide +kernel
  have hsum_st2 : (regValue xs st2.basis + regValue ys st2.basis + 1) % 2 ^ 257 =
      2 ^ 257 - 1 - encodeWord 257 R := by
    have hsign_s : s.basis L760.sign = B := by
      have haway : L760.sign ∉ ys ∧ L760.sign ≠ L760.parity ∧ L760.sign ≠ L760.lower ∧ L760.sign ≠ L760.one := by
        decide +kernel
      have hnr : L760.sign ∉ L760.r := by decide +kernel
      exact (hraw.2.2.2.2.2 L760.sign hnr haway.2.1 haway.2.2.1 haway.2.2.2).trans hsign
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
        have hny : q ∉ L760.y := by
          simp only [ys, BalancedCircuit.rawTarget, List.mem_append, List.mem_singleton, mem_L760_r_iff] at hq
          rw [mem_L760_y_iff]
          rcases hq with hr | rfl
          · omega
          · have ho_val : (L760.one : Nat) = 1043 := rfl; rw [ho_val]; omega
        rw [hst1 q, if_neg hny]
      have hflip := hgen ys st2.basis st1.basis (fun q hq => by rw [hst2 q, if_pos hq])
      have hlen_ys : ys.length = 257 := by decide +kernel
      rw [hflip, hlen_ys, hst1_ys, hraw.1]; rfl
    have hst2_xs : regValue xs st2.basis =
        if B then 2 ^ 257 - 1 - encodeWord 257 Y else encodeWord 257 Y := by
      have hxs_in_y : ∀ (q : Nat), q ∈ xs → q ∈ L760.y := by
        intro q hq
        have hxs_def : xs = L760.y ++ [L760.ymsb] := rfl
        rw [hxs_def, List.mem_append, List.mem_singleton] at hq
        rcases hq with hqy | hlast
        · exact hqy
        · rw [hlast, mem_L760_y_iff]; have hy_val : (L760.ymsb : Nat) = 1041 := rfl; rw [hy_val]; omega
      have hst2_eq_st1 : regValue xs st2.basis = regValue xs st1.basis := by
        apply regValue_congr; intro (q : Nat) hq
        have hnys : q ∉ ys := by
          have hy := (mem_L760_y_iff q).mp (hxs_in_y q hq)
          simp only [ys, BalancedCircuit.rawTarget, List.mem_append, List.mem_singleton, mem_L760_r_iff]
          rintro (hr | rfl)
          · omega
          · have ho_val : (L760.one : Nat) = 1043 := rfl; rw [ho_val] at hy; omega
        rw [hst2 q, if_neg hnys]
      rw [hst2_eq_st1]
      have hsrc_s : regValue xs s.basis = encodeWord 257 Y := by
        have widths := BalancedCleanup.widths L760.toLayout hw760
        have yd : signedRegValue L760.y s.basis = Y := by
          unfold signedRegValue; rw [widths.2.2.1, hraw.2.1]
          exact decode_encodeWord 256 (by decide) Y (P1Life.oddDomain_signed Y hy)
        have sd : signedRegValue xs s.basis = Y :=
          (signed_extension L760.ylow L760.ymsb L760.ymsb s.basis rfl).trans yd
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
    (regValue (L760.ylow.drop 1 ++ [L760.ymsb, L760.ymsb]) st2.basis)
    (regValue (L760.low.drop 1 ++ [L760.rmsb, L760.one]) st2.basis) 254
  have hcons : ∀ (bs : BasisState) (w : Wire) (ws : List Wire),
      regValue (w :: ws) bs = (bs w).toNat + 2 * regValue ws bs := by
    intro bs w ws; simp [regValue, Bool.toNat]
  have hxs_val : regValue xs st2.basis =
      (st2.basis a).toNat + 2 * regValue (L760.ylow.drop 1 ++ [L760.ymsb, L760.ymsb]) st2.basis := by
    rw [hxs_split]; exact hcons _ _ _
  have hys_val : regValue ys st2.basis =
      (st2.basis b).toNat + 2 * regValue (L760.low.drop 1 ++ [L760.rmsb, L760.one]) st2.basis := by
    rw [hys_split]; exact hcons _ _ _
  simpa only [← hxs_val, ← hys_val, Bool.toNat_true, hsum_st2] using hext_comp

theorem carry_all_zero_of_afterHalf (origin : BasisState)
    (horig : ∀ q ∈ L760.carry, origin q = false) (b : BasisState)
    (hclean : DirectPass.CleanExcept (L760.carry.take 254) (base 760) b)
    (hframe : DirectPass.HalfOutside L760 origin b) :
    ∀ q ∈ L760.carry, b q = false :=
  carry_all_zero_of_outside origin horig b hclean hframe
    ((hframe (base 760) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
      (horig (base 760) (by decide +kernel)))

theorem compare_after_prepare_run_eq (d : Nat) (hd : d ≤ 44) (fwd : Bool)
    (U Y : Int) (B Neg : Bool)
    (hu_b : -((2 ^ 254 : Nat) : Int) ≤ U ∧ U < ((2 ^ 254 : Nat) : Int))
    (hy_b : -((2 ^ 255 : Nat) : Int) ≤ Y ∧ Y < ((2 ^ 255 : Nat) : Int))
    (u0 : State) (m x : List Bool)
    (hrv : regValue L760.r u0.basis = encodeWord 255 U)
    (hyu : regValue L760.y u0.basis = encodeWord 256 Y)
    (hsign : u0.basis L760.sign = B)
    (hlower : u0.basis L760.lower = Neg)
    (hone : u0.basis L760.one = false)
    (hcar0 : ∀ q ∈ L760.carry, u0.basis q = false)
    (hpar : fwd = true → u0.basis L760.parity =
      DirectPass.comparisonPredicate true B Neg U Y) :
    ∃ y, run (compareBlockLoan d fwd L760) x
        (run (P1Life.prepareCompare L760 ++ P1Life.exposure L760) m u0) =
      run (P1Life.compare (base 760) fwd L760) y
        (run (P1Life.prepareCompare L760 ++ P1Life.exposure L760) m u0) := by
  let n0 : L760.toLayout.wires.Nodup := (List.nodup_append'.mp hn760).2.1
  have hpc_eq : P1Life.prepareCompare L760 = DirectPass.comparePrepareMode true L760.toLayout := rfl
  have hex_eq : P1Life.exposure L760 = DirectPass.compareExposeMode true L760 := rfl
  have hp0 : measurementCount (P1Life.prepareCompare L760) = 0 :=
    properProgram_measurementCount _ (DirectPass.prepare_compare_proper_mode true L760.toLayout n0)
  have he0 : measurementCount (P1Life.exposure L760) = 0 := by decide +kernel
  rw [run_append, run_zero_meas (P1Life.prepareCompare L760) hp0 _ [],
      run_zero_meas (P1Life.exposure L760) he0 _ []]
  have hvals := DirectPass.prepare_compare_value_mode true L760.toLayout hw760 n0
    U Y B Neg hu_b hy_b u0 [] hrv hyu hsign hlower
  have hrel := DirectPass.prepare_compare_low_mode true L760.toLayout hw760 n0
    U Y B Neg hu_b hy_b u0 [] hrv hyu hsign hlower
  rw [← hpc_eq] at hvals hrel
  generalize hu1_def : run (P1Life.prepareCompare L760) [] u0 = u1
  rw [hu1_def] at hvals hrel
  have hu1_sign : u1.basis L760.sign = B :=
    (hvals.2.2 L760.sign (not_mem_L760_r_of_eq 2425 rfl (by omega))
      (not_mem_L760_y_of_eq 2425 rfl (by omega))).trans hsign
  have hu1_low : u1.basis L760.lower = Neg :=
    (hvals.2.2 L760.lower (not_mem_L760_r_of_eq 1813 rfl (by omega))
      (not_mem_L760_y_of_eq 1813 rfl (by omega))).trans hlower
  have hexp := DirectPass.expose_correct_mode true L760 (by decide +kernel) (by decide +kernel)
    u1 [] B Neg hu1_sign hu1_low hrel
  rw [← hex_eq] at hexp
  generalize hu2_def : run (P1Life.exposure L760) [] u1 = u2
  rw [hu2_def] at hexp
  have hu2_one : u2.basis L760.one = false :=
    (hexp.2.2 L760.one L760_one_ne_lower).trans
      ((hvals.2.2 L760.one (not_mem_L760_r_of_eq 1043 rfl (by omega))
        (not_mem_L760_y_of_eq 1043 rfl (by omega))).trans hone)
  have hu2_car : ∀ q ∈ L760.carry, u2.basis q = false := by
    intro q hq
    have hf := L760_carry_away q hq
    exact (hexp.2.2 q hf.1).trans ((hvals.2.2 q hf.2.1 hf.2.2).trans (hcar0 q hq))
  refine compareBlockLoan_760_eq_p1 d hd fwd u2 x hu2_one hu2_car hexp.2.1 ?_
  intro hfwd
  have hp_keep : u2.basis L760.parity = DirectPass.comparisonPredicate true B Neg U Y :=
    (hexp.2.2 L760.parity L760_parity_ne_lower).trans
      ((hvals.2.2 L760.parity (not_mem_L760_r_of_eq 784 rfl (by omega))
        (not_mem_L760_y_of_eq 784 rfl (by omega))).trans (hpar hfwd))
  have hvr : (regValue L760.r u2.basis : Int) =
      DirectPass.compareLeftValue true B Neg U + ((2 ^ 255 : Nat) : Int) := by
    rw [regValue_congr L760.r u2.basis u1.basis (fun q hq =>
      hexp.2.2 q (fun heq => by
        have h := (mem_L760_r_iff q).mp hq
        have hl : (L760.lower : Nat) = 1813 := rfl
        rw [heq, hl] at h; omega))]
    exact hvals.1
  have hvy : (regValue L760.y u2.basis : Int) =
      DirectPass.compareViewedValue B Neg Y + ((2 ^ 255 : Nat) : Int) := by
    rw [regValue_congr L760.y u2.basis u1.basis (fun q hq =>
      hexp.2.2 q (fun heq => by
        have h := (mem_L760_y_iff q).mp hq
        have hl : (L760.lower : Nat) = 1813 := rfl
        rw [heq, hl] at h; omega))]
    exact hvals.2.1
  have hiff : regValue L760.r u2.basis < regValue L760.y u2.basis ↔
      DirectPass.compareLeftValue true B Neg U < DirectPass.compareViewedValue B Neg Y := by
    rw [← Int.ofNat_lt, hvr, hvy]
    exact Int.add_lt_add_iff_right _
  rw [hp_keep]
  simp only [DirectPass.comparisonPredicate, if_true]
  exact (decide_eq_decide.mpr hiff).symm

theorem forwardLoan_760_run_eq (d : Nat) (hd : d ≤ 44)
    (origin : BasisState) (horig : ∀ q ∈ L760.carry, origin q = false)
    (R Y : Int) (hr : P1Life.OddDomain R) (hy : P1Life.OddDomain Y)
    (s : State) (m : List Bool)
    (hs : DirectPass.AfterHalf L760 (base 760) origin R Y s.basis) :
    ∃ n, run (forwardLoan d L760) m s = run (P1Life.forward (base 760) L760) n s := by
  let T := P1Life.oddSum (origin L760.sign) R Y
  have ht := P1Life.oddSum_bounds (origin L760.sign) R Y hr hy
  have hf := P1Life.oddFold_bounds T ht
  have mt : base 760 ∈ L760.carry.take 254 := List.mem_of_mem_drop mem760
  have hshapeP : forwardLoan d L760 =
      P1Life.p1Seed L760 ++ (rawAddLoan d L760 ++
        (OneReuse.newPrepare L760 ++ rotateRight (BalancedCircuit.rawTarget L760) ++
          (foldLoan d L760 ++
            (BalancedCleanup.prepareSign L760.toLayout ++ BiasedCircuit.flipBias L760 ++
              P1Life.prepareCompare L760 ++ P1Life.exposure L760 ++
              (compareBlockLoan d true L760 ++
                ((P1Life.exposure L760).reverse ++ (P1Life.prepareCompare L760).reverse ++
                  (Q6LifetimeResearch.move (base 760) L760.rmsb (shortConstAddLoan d L760 h.toNat) ++
                    (BalancedCleanup.prepareSign L760.toLayout).reverse))))))) := by
    delta forwardLoan; simp only [p1Seed_eq, prepareCompare_eq, exposure_eq, List.append_assoc]
  rw [hshapeP]
  -- Step 1: replace `rawAddLoan d L760` with `P1Life.rawAdd (base 760) L760`
  have h1 : ∃ n1, run (P1Life.p1Seed L760 ++ (rawAddLoan d L760 ++
        (OneReuse.newPrepare L760 ++ rotateRight (BalancedCircuit.rawTarget L760) ++
          (foldLoan d L760 ++
            (BalancedCleanup.prepareSign L760.toLayout ++ BiasedCircuit.flipBias L760 ++
              P1Life.prepareCompare L760 ++ P1Life.exposure L760 ++
              (compareBlockLoan d true L760 ++
                ((P1Life.exposure L760).reverse ++ (P1Life.prepareCompare L760).reverse ++
                  (Q6LifetimeResearch.move (base 760) L760.rmsb (shortConstAddLoan d L760 h.toNat) ++
                    (BalancedCleanup.prepareSign L760.toLayout).reverse)))))))) m s =
      run (P1Life.p1Seed L760 ++ (P1Life.rawAdd (base 760) L760 ++
        (OneReuse.newPrepare L760 ++ rotateRight (BalancedCircuit.rawTarget L760) ++
          (foldLoan d L760 ++
            (BalancedCleanup.prepareSign L760.toLayout ++ BiasedCircuit.flipBias L760 ++
              P1Life.prepareCompare L760 ++ P1Life.exposure L760 ++
              (compareBlockLoan d true L760 ++
                ((P1Life.exposure L760).reverse ++ (P1Life.prepareCompare L760).reverse ++
                  (Q6LifetimeResearch.move (base 760) L760.rmsb (shortConstAddLoan d L760 h.toNat) ++
                    (BalancedCleanup.prepareSign L760.toLayout).reverse)))))))) n1 s := by
    apply replace_mid
    intro x
    have hsp := DirectPass.seed_prepare true (base 760) L760 hw760 hn760 mem760 origin R Y
      (P1Life.oddDomain_signed R hr) (P1Life.oddDomain_signed Y hy) s
      (m.take (measurementCount (P1Life.p1Seed L760))) hs
    rcases hsp with ⟨_, htop, hpv, _, _, _, _, hcleanQ, hframe⟩
    have hlow : (run (P1Life.p1Seed L760) (m.take (measurementCount (P1Life.p1Seed L760))) s).basis L760.lower = false :=
      hcleanQ L760.lower (by decide +kernel) (by decide +kernel)
    have hclean254 : DirectPass.CleanExcept (L760.carry.take 254) (base 760)
        (run (P1Life.p1Seed L760) (m.take (measurementCount (P1Life.p1Seed L760))) s).basis := by
      intro q hq hne
      exact hcleanQ q (by rw [DirectPass.active_carry_shape L760 hw760]; exact List.mem_append_left _ hq) hne
    have hcar := carry_all_zero_of_afterHalf origin horig _ hclean254 hframe
    exact rawAddLoan_760_run_eq d hd _ x ⟨htop, hpv⟩ hlow hcar
  obtain ⟨n1, hn1⟩ := h1; rw [hn1]
  -- Step 2: replace `foldLoan d L760` with `P1Life.fold (base 760) L760`
  let A2 := (P1Life.p1Seed L760 ++ P1Life.rawAdd (base 760) L760) ++
    (OneReuse.newPrepare L760 ++ rotateRight (BalancedCircuit.rawTarget L760))
  let B2 := BalancedCleanup.prepareSign L760.toLayout ++ BiasedCircuit.flipBias L760 ++
    P1Life.prepareCompare L760 ++ P1Life.exposure L760 ++
    (compareBlockLoan d true L760 ++
      ((P1Life.exposure L760).reverse ++ (P1Life.prepareCompare L760).reverse ++
        (Q6LifetimeResearch.move (base 760) L760.rmsb (shortConstAddLoan d L760 h.toNat) ++
          (BalancedCleanup.prepareSign L760.toLayout).reverse)))
  have h2re : P1Life.p1Seed L760 ++ (P1Life.rawAdd (base 760) L760 ++
        (OneReuse.newPrepare L760 ++ rotateRight (BalancedCircuit.rawTarget L760) ++
          (foldLoan d L760 ++ B2))) = A2 ++ (foldLoan d L760 ++ B2) := by
    simp only [A2, List.append_assoc]
  rw [h2re]
  have htr2 : Triple (DirectPass.AfterHalf L760 (base 760) origin R Y) A2
      (DirectPass.AfterShift L760 (base 760) origin T Y) := by
    have hrng : -((2 ^ 256 : Nat) : Int) ≤ T ∧ T < ((2 ^ 256 : Nat) : Int) := by
      have hp_lt : (p : Int) < ((2 ^ 256 : Nat) : Int) := by decide
      omega
    exact Triple.seq (P1Life.seed_to_raw (base 760) L760 hw760 hn760 mem760 origin R Y hr hy)
      (DirectPass.shift_boundary_full (base 760) L760 hw760 hn760 origin T Y hrng)
  have h2 : ∃ n2, run (A2 ++ (foldLoan d L760 ++ B2)) n1 s =
      run (A2 ++ (P1Life.fold (base 760) L760 ++ B2)) n2 s := by
    apply replace_mid
    intro x
    have hsh := (htr2 s (n1.take (measurementCount A2)) hs).2
    rcases hsh with ⟨_, _, ⟨_, hlow, _⟩, hrmsb, hclean, hframe⟩
    exact foldLoan_760_run_eq d hd _ x (hlow.trans hrmsb.symm)
      (carry_all_zero_of_afterHalf origin horig _ hclean hframe)
  obtain ⟨n2, hn2⟩ := h2; rw [hn2]
  -- Step 3: replace `compareBlockLoan d true L760` with `P1Life.compare (base 760) true L760`
  let A3f := (P1Life.p1Seed L760 ++ P1Life.rawAdd (base 760) L760) ++
    (OneReuse.newPrepare L760 ++ rotateRight (BalancedCircuit.rawTarget L760) ++ P1Life.fold (base 760) L760) ++
    (BalancedCleanup.prepareSign L760.toLayout ++ BiasedCircuit.flipBias L760)
  let Front3 := P1Life.prepareCompare L760 ++ P1Life.exposure L760
  let A3 := A3f ++ Front3
  let B3 := (P1Life.exposure L760).reverse ++ (P1Life.prepareCompare L760).reverse ++
    (Q6LifetimeResearch.move (base 760) L760.rmsb (shortConstAddLoan d L760 h.toNat) ++
      (BalancedCleanup.prepareSign L760.toLayout).reverse)
  have h3re : A2 ++ (P1Life.fold (base 760) L760 ++ B2) = A3 ++ (compareBlockLoan d true L760 ++ B3) := by
    simp only [A2, B2, A3, A3f, Front3, B3, List.append_assoc]
  rw [h3re]
  have htr3f : Triple (DirectPass.AfterHalf L760 (base 760) origin R Y) A3f
      (DirectPass.InverseComparison DirectPass.oddEncoding L760 (base 760) origin T (P1Life.oddFold T) Y) :=
    Triple.seq (Triple.seq (P1Life.seed_to_raw (base 760) L760 hw760 hn760 mem760 origin R Y hr hy)
      (P1Life.raw_to_fold (base 760) L760 hw760 hn760 mt origin T Y ht))
      (P1Life.fold_view (base 760) L760 hw760 hn760 origin T (P1Life.oddFold T) Y hf)
  have h3 : ∃ n3, run (A3 ++ (compareBlockLoan d true L760 ++ B3)) n2 s =
      run (A3 ++ (P1Life.compare (base 760) true L760 ++ B3)) n3 s := by
    apply replace_mid
    intro x
    rw [show A3 = A3f ++ (P1Life.prepareCompare L760 ++ P1Life.exposure L760) from rfl, run_append]
    have hinv := (htr3f s ((n2.take (measurementCount A3)).take (measurementCount A3f)) hs).2
    generalize hu0_def : run A3f ((n2.take (measurementCount A3)).take (measurementCount A3f)) s = u0
    rw [hu0_def] at hinv
    rcases hinv with ⟨hlow, hrmsb, hyu, ⟨hpar, hlower, hone⟩, hclean, hframe⟩
    have hrv : regValue L760.r u0.basis = encodeWord 255 (P1Life.oddNormalized (P1Life.oddFold T)) := by
      change regValue (L760.low ++ [L760.rmsb]) u0.basis = _
      rw [regValue_append, hlow, oddEncoding_norm, regValue_singleton_false _ _ hrmsb, Nat.mul_zero, Nat.add_zero]
    have hsign : u0.basis L760.sign = origin L760.sign :=
      hframe L760.sign (not_mem_L760_r_of_eq 2425 rfl (by omega))
        L760_sign_ne_parity L760_sign_ne_lower L760_sign_ne_one
    have hu_b : -((2 ^ 254 : Nat) : Int) ≤ P1Life.oddNormalized (P1Life.oddFold T) ∧
        P1Life.oddNormalized (P1Life.oddFold T) < ((2 ^ 254 : Nat) : Int) := by
      have hb := P1Life.oddNormalized_bounds (P1Life.oddFold T) hf
      have hc := constants; omega
    have hpar_eq : true = true → u0.basis L760.parity =
        DirectPass.comparisonPredicate true (origin L760.sign) (negative (P1Life.oddFold T))
          (P1Life.oddNormalized (P1Life.oddFold T)) Y := fun _ => by
      rw [hpar, P1Life.odd_comparison_predicate]
      exact P1Life.oddComparison_parity (origin L760.sign) R Y hr hy
    exact compare_after_prepare_run_eq d hd true (P1Life.oddNormalized (P1Life.oddFold T)) Y
      (origin L760.sign) (negative (P1Life.oddFold T)) hu_b (P1Life.oddDomain_signed Y hy)
      u0 _ x hrv hyu hsign hlower hone (carry_all_zero_of_afterHalf origin horig u0.basis hclean hframe) hpar_eq
  obtain ⟨n3, hn3⟩ := h3; rw [hn3]
  -- Step 4: replace `shortConstAddLoan d L760 h.toNat` with `P1Life.shortConstAdd L760 h.toNat`
  let A4 := (P1Life.p1Seed L760 ++ P1Life.rawAdd (base 760) L760) ++
    (OneReuse.newPrepare L760 ++ rotateRight (BalancedCircuit.rawTarget L760) ++ P1Life.fold (base 760) L760) ++
    (BalancedCleanup.prepareSign L760.toLayout ++ BiasedCircuit.flipBias L760 ++
      P1Life.prepareCompare L760 ++ P1Life.exposure L760 ++ P1Life.compare (base 760) true L760 ++
      (P1Life.exposure L760).reverse ++ (P1Life.prepareCompare L760).reverse)
  let B4 := (BalancedCleanup.prepareSign L760.toLayout).reverse
  have h4re : A3 ++ (P1Life.compare (base 760) true L760 ++ B3) =
      A4 ++ (Q6LifetimeResearch.move (base 760) L760.rmsb (shortConstAddLoan d L760 h.toNat) ++ B4) := by
    simp only [A3, A3f, Front3, B3, A4, B4, List.append_assoc]
  rw [h4re]
  have htr4 : Triple (DirectPass.AfterHalf L760 (base 760) origin R Y) A4
      (DirectPass.AfterComparison DirectPass.oddEncoding L760 (base 760) origin (P1Life.oddFold T) Y) :=
    Triple.seq (Triple.seq (P1Life.seed_to_raw (base 760) L760 hw760 hn760 mem760 origin R Y hr hy)
      (P1Life.raw_to_fold (base 760) L760 hw760 hn760 mt origin T Y ht))
      (P1Life.fold_to_comparison (base 760) L760 hw760 hn760 mem760 origin R Y hr hy)
  have h4 : ∃ n4, run (A4 ++ (Q6LifetimeResearch.move (base 760) L760.rmsb (shortConstAddLoan d L760 h.toNat) ++ B4)) n3 s =
      run (A4 ++ (Q6LifetimeResearch.move (base 760) L760.rmsb (P1Life.shortConstAdd L760 h.toNat) ++ B4)) n4 s := by
    apply replace_mid
    intro x
    have hc := (htr4 s (n3.take (measurementCount A4)) hs).2
    rcases hc with ⟨_, hrmsb, _, ⟨hpar, _, hone⟩, hclean, hframe⟩
    exact shortConstAddLoan_760_move_run_eq d hd h.toNat (by decide +kernel) _ x hrmsb hone hpar
      (carry_all_zero_of_afterHalf origin horig _ hclean hframe)
  obtain ⟨n4, hn4⟩ := h4
  refine ⟨n4, hn4.trans ?_⟩
  have hQ : A4 ++ (Q6LifetimeResearch.move (base 760) L760.rmsb (P1Life.shortConstAdd L760 h.toNat) ++ B4) =
      P1Life.forward (base 760) L760 := by
    rw [P1Life.forward_chunks]; simp only [A4, B4, List.append_assoc]
  rw [hQ]

theorem inverseLoan_760_run_eq (d : Nat) (hd : d ≤ 44)
    (origin : BasisState) (horig : ∀ q ∈ L760.carry, origin q = false)
    (F Y : Int) (hf : P1Life.OddDomain F) (hy : P1Life.OddDomain Y)
    (s : State) (m : List Bool)
    (hs : DirectPass.AfterHalf L760 (base 760) origin F Y s.basis) :
    ∃ n, run (inverseLoan d L760) m s = run (P1Life.inverse (base 760) L760) n s := by
  let B := origin L760.sign
  let R := P1Life.oddInverse B F Y
  let T := P1Life.oddSum B R Y
  have hr : P1Life.OddDomain R := P1Life.oddRep_bounds _
  have ht := P1Life.oddSum_bounds B R Y hr hy
  have hres : P1Life.oddFold T = F := P1Life.oddForward_inverse B F Y hf hy
  have hival : originalParity T = decide (P1Life.oddComparisonLeft F < P1Life.oddComparisonY B F Y) := by
    have h0 := P1Life.oddComparison_parity B R Y hr hy
    rwa [hres] at h0
  have mt : base 760 ∈ L760.carry.take 254 := List.mem_of_mem_drop mem760
  have hshapeP : inverseLoan d L760 =
      BalancedCleanup.prepareSign L760.toLayout ++
        (Q6LifetimeResearch.move (base 760) L760.rmsb (shortConstAddLoan d L760 (encodeWord 255 (-h))) ++
          (P1Life.prepareCompare L760 ++ P1Life.exposure L760 ++
            (compareBlockLoan d false L760 ++
              ((P1Life.exposure L760).reverse ++ (P1Life.prepareCompare L760).reverse ++
                BiasedInverse.unbiasView L760 ++
                (unfoldLoan d L760 ++
                  (rotateLeft (BalancedCircuit.rawTarget L760) ++ [.CX L760.parity L760.r0] ++
                    rawSubLoan d L760)))))) := by
    delta inverseLoan; simp only [prepareCompare_eq, exposure_eq, List.append_assoc]
  rw [hshapeP]
  -- Step 1: shortConstAddLoan
  have h1 : ∃ n1, run (BalancedCleanup.prepareSign L760.toLayout ++
        (Q6LifetimeResearch.move (base 760) L760.rmsb (shortConstAddLoan d L760 (encodeWord 255 (-h))) ++
          (P1Life.prepareCompare L760 ++ P1Life.exposure L760 ++
            (compareBlockLoan d false L760 ++
              ((P1Life.exposure L760).reverse ++ (P1Life.prepareCompare L760).reverse ++
                BiasedInverse.unbiasView L760 ++
                (unfoldLoan d L760 ++
                  (rotateLeft (BalancedCircuit.rawTarget L760) ++ [.CX L760.parity L760.r0] ++
                    rawSubLoan d L760))))))) m s =
      run (BalancedCleanup.prepareSign L760.toLayout ++
        (Q6LifetimeResearch.move (base 760) L760.rmsb (P1Life.shortConstAdd L760 (encodeWord 255 (-h))) ++
          (P1Life.prepareCompare L760 ++ P1Life.exposure L760 ++
            (compareBlockLoan d false L760 ++
              ((P1Life.exposure L760).reverse ++ (P1Life.prepareCompare L760).reverse ++
                BiasedInverse.unbiasView L760 ++
                (unfoldLoan d L760 ++
                  (rotateLeft (BalancedCircuit.rawTarget L760) ++ [.CX L760.parity L760.r0] ++
                    rawSubLoan d L760))))))) n1 s := by
    apply replace_mid
    intro x
    have hu := (P1Life.prepare_sign_odd (base 760) L760 hw760 hn760 origin F Y hf s
      (m.take (measurementCount (BalancedCleanup.prepareSign L760.toLayout))) hs).2
    rcases hu with ⟨_, hrmsb, _, ⟨hpar, _, hone⟩, hclean, hframe⟩
    exact shortConstAddLoan_760_move_run_eq d hd (encodeWord 255 (-h)) (by decide +kernel) _ x hrmsb hone hpar
      (carry_all_zero_of_afterHalf origin horig _ hclean hframe)
  obtain ⟨n1, hn1⟩ := h1; rw [hn1]
  -- Step 2: compareBlockLoan d false L760
  let A2f := BalancedCleanup.prepareSign L760.toLayout ++
    Q6LifetimeResearch.move (base 760) L760.rmsb (P1Life.shortConstAdd L760 (encodeWord 255 (-h)))
  let A2 := A2f ++ (P1Life.prepareCompare L760 ++ P1Life.exposure L760)
  let B2 := (P1Life.exposure L760).reverse ++ (P1Life.prepareCompare L760).reverse ++
    BiasedInverse.unbiasView L760 ++
    (unfoldLoan d L760 ++
      (rotateLeft (BalancedCircuit.rawTarget L760) ++ [.CX L760.parity L760.r0] ++ rawSubLoan d L760))
  have h2re : BalancedCleanup.prepareSign L760.toLayout ++
        (Q6LifetimeResearch.move (base 760) L760.rmsb (P1Life.shortConstAdd L760 (encodeWord 255 (-h))) ++
          (P1Life.prepareCompare L760 ++ P1Life.exposure L760 ++ (compareBlockLoan d false L760 ++ B2))) =
      A2 ++ (compareBlockLoan d false L760 ++ B2) := by
    simp only [A2, A2f, List.append_assoc]
  rw [h2re]
  have htr2f : Triple (DirectPass.AfterHalf L760 (base 760) origin F Y) A2f
      (DirectPass.AfterComparison DirectPass.oddEncoding L760 (base 760) origin F Y) :=
    Triple.seq (P1Life.prepare_sign_odd (base 760) L760 hw760 hn760 origin F Y hf)
      (P1Life.normalize_boundary (base 760) L760 hw760 hn760 mem760 origin F Y)
  have h2 : ∃ n2, run (A2 ++ (compareBlockLoan d false L760 ++ B2)) n1 s =
      run (A2 ++ (P1Life.compare (base 760) false L760 ++ B2)) n2 s := by
    apply replace_mid
    intro x
    rw [show A2 = A2f ++ (P1Life.prepareCompare L760 ++ P1Life.exposure L760) from rfl, run_append]
    have hcomp := (htr2f s ((n1.take (measurementCount A2)).take (measurementCount A2f)) hs).2
    generalize hu0_def : run A2f ((n1.take (measurementCount A2)).take (measurementCount A2f)) s = u0
    rw [hu0_def] at hcomp
    rcases hcomp with ⟨hlow, hrmsb, hyu, ⟨_, hlower, hone⟩, hclean, hframe⟩
    have hrv : regValue L760.r u0.basis = encodeWord 255 (P1Life.oddNormalized F) := by
      change regValue (L760.low ++ [L760.rmsb]) u0.basis = _
      rw [regValue_append, hlow, oddEncoding_norm, regValue_singleton_false _ _ hrmsb, Nat.mul_zero, Nat.add_zero]
    have hsign : u0.basis L760.sign = B :=
      hframe L760.sign (not_mem_L760_r_of_eq 2425 rfl (by omega))
        L760_sign_ne_parity L760_sign_ne_lower L760_sign_ne_one
    have hu_b : -((2 ^ 254 : Nat) : Int) ≤ P1Life.oddNormalized F ∧ P1Life.oddNormalized F < ((2 ^ 254 : Nat) : Int) := by
      have hb := P1Life.oddNormalized_bounds F hf; have hc := constants; omega
    exact compare_after_prepare_run_eq d hd false (P1Life.oddNormalized F) Y B (negative F)
      hu_b (P1Life.oddDomain_signed Y hy) u0 _ x hrv hyu hsign hlower hone
      (carry_all_zero_of_afterHalf origin horig u0.basis hclean hframe)
      (fun e => absurd e Bool.false_ne_true)
  obtain ⟨n2, hn2⟩ := h2; rw [hn2]
  -- Step 3: unfoldLoan
  let A3 := A2f ++ (P1Life.prepareCompare L760 ++ P1Life.exposure L760 ++
    P1Life.compare (base 760) false L760 ++ (P1Life.exposure L760).reverse ++
    (P1Life.prepareCompare L760).reverse ++ BiasedInverse.unbiasView L760)
  let B3 := rotateLeft (BalancedCircuit.rawTarget L760) ++ [.CX L760.parity L760.r0] ++ rawSubLoan d L760
  have h3re : A2 ++ (P1Life.compare (base 760) false L760 ++ B2) = A3 ++ (unfoldLoan d L760 ++ B3) := by
    simp only [A2, B2, A3, B3, List.append_assoc]
  rw [h3re]
  have htr3 : Triple (DirectPass.AfterHalf L760 (base 760) origin F Y) A3
      (DirectPass.AfterFold DirectPass.oddEncoding L760 (base 760) origin T F Y) :=
    Triple.seq htr2f (P1Life.comparison_to_fold (base 760) L760 hw760 hn760 mem760 origin T F Y hf hy hival)
  have h3 : ∃ n3, run (A3 ++ (unfoldLoan d L760 ++ B3)) n2 s =
      run (A3 ++ (P1Life.unfoldStep (base 760) L760 ++ B3)) n3 s := by
    apply replace_mid
    intro x
    have haf := (htr3 s (n2.take (measurementCount A3)) hs).2
    rcases haf with ⟨_, _, ⟨_, hlow, _⟩, hclean, hframe⟩
    exact unfoldLoan_760_run_eq d hd _ x hlow (carry_all_zero_of_afterHalf origin horig _ hclean hframe)
  obtain ⟨n3, hn3⟩ := h3; rw [hn3]
  -- Step 4: rawSubLoan
  let A4 := A3 ++ (P1Life.unfoldStep (base 760) L760 ++ rotateLeft (BalancedCircuit.rawTarget L760) ++ [.CX L760.parity L760.r0])
  have h4re : A3 ++ (P1Life.unfoldStep (base 760) L760 ++ B3) = A4 ++ rawSubLoan d L760 := by
    simp only [A4, B3, List.append_assoc]
  rw [h4re]
  have htr4 : Triple (DirectPass.AfterHalf L760 (base 760) origin F Y) A4
      (DirectPass.AfterRaw DirectPass.standardEncoding L760 (base 760) origin T Y) := by
    have hfr := P1Life.fold_to_raw (base 760) L760 hw760 hn760 mt origin T Y ht
    rw [hres] at hfr
    exact Triple.seq htr3 hfr
  have h4 : ∃ n4, run (A4 ++ rawSubLoan d L760) n3 s =
      run (A4 ++ P1Life.rawSub (base 760) L760) n4 s := by
    apply replace_last
    intro x
    have hraw := (htr4 s (n3.take (measurementCount A4)) hs).2
    have hcar := carry_all_zero_of_afterHalf origin horig _ hraw.2.2.2.2.1 hraw.2.2.2.2.2
    exact rawSubLoan_760_run_eq d hd origin B R Y hr hy rfl _ x hraw hcar
  obtain ⟨n4, hn4⟩ := h4
  refine ⟨n4, hn4.trans ?_⟩
  have hQ : A4 ++ P1Life.rawSub (base 760) L760 = P1Life.inverse (base 760) L760 := by
    rw [P1Life.inverse_chunks]; simp only [A4, A3, A2f, List.append_assoc]
  rw [hQ]

theorem half760OddLoan_law (d : Nat) (divide : Bool) (hd : d ≤ 44) :
    RouteA.Rolling1588.HalfLaw (half760OddLoan d divide) divide P1Life.oddWord P1Life.oddWord := by
  intro origin clean X Y s m input
  let bodyP := if divide then forwardLoan d L760 else inverseLoan d L760
  let bodyQ := if divide then P1Life.forward (base 760) L760 else P1Life.inverse (base 760) L760
  have hP : half760OddLoan d divide = [.X (base 2409)] ++ (bodyP ++ [.X (base 2409)]) := by
    delta half760OddLoan; cases divide <;> simp [bodyP, L760, List.append_assoc]
  have hQ : P1Life.half (base 760) divide base (base 2409) = [.X (base 2409)] ++ (bodyQ ++ [.X (base 2409)]) := by
    delta P1Life.half; cases divide <;> simp [bodyQ, L760, List.append_assoc]
  have horig : ∀ q ∈ L760.carry, origin q = false := by
    intro q hq
    exact Q6EndpointCell.clean_work base (base 2409) origin clean q (by simp [BalancedCircuit.work, hq])
  have hstep : ∃ n, run (half760OddLoan d divide) m s =
      run (P1Life.half (base 760) divide base (base 2409)) n s := by
    rw [hP, hQ]
    apply replace_mid
    intro x
    let u := run [.X (base 2409)] (m.take (measurementCount [.X (base 2409)])) s
    have hcl := Q6EndpointCell.clean_work base (base 2409) origin clean
    have hsr : base 2409 ∉ L760.r := by decide +kernel
    have hsy : base 2409 ∉ L760.y := by decide +kernel
    have hu_eq : u = run [.X (base 2409)] [] s := run_zero_meas [.X (base 2409)] (meas_X (base 2409)) _ [] s
    have huf : ∀ q, q ≠ base 2409 → u.basis q = s.basis q := fun q hq => by simp [hu_eq, run, writeBit, hq]
    have huc : ∀ q ∈ BalancedCircuit.work L760, u.basis q = false := by
      intro q hq
      have ha := DirectPass.work_outside L760 hn760 q hq
      exact (huf q ha.2.2).trans ((input.2.2 q ha.1 ha.2.1).trans (hcl q hq))
    have hah : DirectPass.AfterHalf L760 (base 760) u.basis (P1Life.oddRep X) (P1Life.oddRep Y) u.basis := by
      refine ⟨?_, ?_, ⟨huc _ (by simp [BalancedCircuit.work]), huc _ (by simp [BalancedCircuit.work]),
        huc _ (by simp [BalancedCircuit.work])⟩, ?_, fun _ _ _ _ _ => rfl⟩
      · exact (regValue_congr _ _ _ (fun q hq => huf q (fun e => hsr (e ▸ hq)))).trans input.1
      · exact (regValue_congr _ _ _ (fun q hq => huf q (fun e => hsy (e ▸ hq)))).trans input.2.1
      · intro q hq _; exact huc q (by simp [BalancedCircuit.work, List.mem_of_mem_take hq])
    have hu_car : ∀ q ∈ L760.carry, u.basis q = false := fun q hq => huc q (by simp [BalancedCircuit.work, hq])
    cases divide
    · exact inverseLoan_760_run_eq d hd u.basis hu_car (P1Life.oddRep X) (P1Life.oddRep Y)
        (P1Life.oddRep_bounds X) (P1Life.oddRep_bounds Y) u x hah
    · exact forwardLoan_760_run_eq d hd u.basis hu_car (P1Life.oddRep X) (P1Life.oddRep Y)
        (P1Life.oddRep_bounds X) (P1Life.oddRep_bounds Y) u x hah
  obtain ⟨n, hn⟩ := hstep
  rw [hn]
  exact P1Life.half_frame (base 760) divide base (base 2409) hn760 mem760 origin clean X Y s n input

theorem mem_jp760_iff (q : Nat) :
    q ∈ P1Life.junctionFootprint L760 ↔
      q = 2425 ∨ q = 784 ∨ q = 1813 ∨ q = 1043 ∨
      (2072 ≤ q ∧ q < 2328) ∨ (786 ≤ q ∧ q < 1042) ∨ (528 ≤ q ∧ q < 781) ∨ q = 1556 := by
  unfold P1Life.junctionFootprint
  rw [List.mem_toFinset]
  simp only [List.mem_cons, List.mem_append, mem_L760_r_iff, mem_L760_y_iff, mem_L760_carry254_iff]
  have hs : (L760.sign : Nat) = 2425 := rfl
  have hp : (L760.parity : Nat) = 784 := rfl
  have hl : (L760.lower : Nat) = 1813 := rfl
  have ho : (L760.one : Nat) = 1043 := rfl
  rw [hs, hp, hl, ho]
  tauto

theorem retiredRoles_in_jp (q : Nat) (hq : q ∈ StairLoan.retiredRoles) :
    q ∈ P1Life.junctionFootprint L760 := by
  have hchk : StairLoan.retiredRoleIndices.all (fun i => decide (512 ≤ i ∧ i < 765)) = true := by decide +kernel
  simp only [StairLoan.retiredRoles, List.mem_map, base_eq_add] at hq
  rcases hq with ⟨i, hi, rfl⟩
  have hb := of_decide_eq_true (List.all_eq_true.mp hchk i hi)
  rw [mem_jp760_iff]; omega

theorem shortFreeHosts_in_jp (d : Nat) (q : Nat) (hq : q ∈ OddFullPass.P1LifeLoan.shortFreeHosts d) :
    q ∈ P1Life.junctionFootprint L760 := by
  rw [mem_jp760_iff]
  unfold OddFullPass.P1LifeLoan.shortFreeHosts at hq
  split_ifs at hq <;>
    (simp only [List.mem_cons, List.not_mem_nil, or_false, base_eq_add] at hq; omega)

theorem mem_jp760_of_eq {q : Wire} (n : Nat) (heq : n = q)
    (hn : n = 2425 ∨ n = 784 ∨ n = 1813 ∨ n = 1043 ∨
      (2072 ≤ n ∧ n < 2328) ∨ (786 ≤ n ∧ n < 1042) ∨ (528 ≤ n ∧ n < 781) ∨ n = 1556) :
    q ∈ P1Life.junctionFootprint L760 := by
  rw [← heq, mem_jp760_iff]; exact hn

theorem mem_jp760_of_r (q : Nat) (hq : q ∈ L760.r) : q ∈ P1Life.junctionFootprint L760 := by
  rw [mem_jp760_iff]; have hr := (mem_L760_r_iff q).mp hq; omega

theorem jp_swap760 {host q : Wire}
    (hh : host ∈ P1Life.junctionFootprint L760) (hq : q ∈ P1Life.junctionFootprint L760) :
    Equiv.swap (base 760) host q ∈ P1Life.junctionFootprint L760 := by
  have h760 : base 760 ∈ P1Life.junctionFootprint L760 := mem_jp760_of_eq 776 rfl (by omega)
  by_cases h1 : q = base 760
  · rw [h1, Equiv.swap_apply_left]; exact hh
  · by_cases h2 : q = host
    · rw [h2, Equiv.swap_apply_right]; exact h760
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hq

theorem move_in_jp {host : Wire} {P : Program}
    (hh : host ∈ P1Life.junctionFootprint L760) (hP : wires P ⊆ P1Life.junctionFootprint L760) :
    wires (Q6LifetimeResearch.move (base 760) host P) ⊆ P1Life.junctionFootprint L760 := by
  intro q hq
  rw [Q6LifetimeResearch.move, renameProgram_support, Finset.mem_image] at hq
  rcases hq with ⟨v, hv, rfl⟩
  exact jp_swap760 hh (hP hv)

theorem layerHosts_take_in_jp {ls : List StairLoan.CarryLayer} {d : Nat}
    (hls : ∀ l ∈ ls, l.host ∈ P1Life.junctionFootprint L760) :
    (StairLoan.layerHosts (ls.take d)).toFinset ⊆ P1Life.junctionFootprint L760 := by
  intro q hq
  rw [List.mem_toFinset] at hq
  simp only [StairLoan.layerHosts, List.mem_map] at hq
  rcases hq with ⟨l, hl, rfl⟩
  exact hls l (List.mem_of_mem_take hl)

theorem mappedLayers_hosts (bits : List MappedBit) (ys cs : List Wire) (cin : Wire)
    (hcs : ∀ q ∈ cs, q ∈ P1Life.junctionFootprint L760) :
    ∀ l ∈ StairLoan.mappedLayers bits ys cs cin, l.host ∈ P1Life.junctionFootprint L760 := by
  induction bits generalizing ys cs cin with
  | nil => intro l hl; simp [StairLoan.mappedLayers] at hl
  | cons b bs ih =>
    cases bs with
    | nil => intro l hl; simp [StairLoan.mappedLayers] at hl
    | cons b2 bs2 =>
      cases ys with
      | nil => intro l hl; simp [StairLoan.mappedLayers] at hl
      | cons y ys =>
        cases ys with
        | nil => intro l hl; simp [StairLoan.mappedLayers] at hl
        | cons y2 ys2 =>
          cases cs with
          | nil => intro l hl; simp [StairLoan.mappedLayers] at hl
          | cons c cs =>
            intro l hl
            simp only [StairLoan.mappedLayers, List.mem_cons] at hl
            rcases hl with rfl | hrest
            · exact hcs c (List.mem_cons_self ..)
            · exact ih (y2 :: ys2) cs c (fun q hq => hcs q (List.mem_cons_of_mem _ hq)) l hrest

theorem compareLayers_hosts (fwd : Bool) (as bs cs : List Wire) (cin tgt : Wire)
    (hcs : ∀ q ∈ cs, q ∈ P1Life.junctionFootprint L760) :
    ∀ l ∈ StairLoan.compareLayers fwd as bs cs cin tgt, l.host ∈ P1Life.junctionFootprint L760 := by
  induction as generalizing bs cs cin with
  | nil => intro l hl; simp [StairLoan.compareLayers] at hl
  | cons a as ih =>
    cases bs with
    | nil => intro l hl; simp [StairLoan.compareLayers] at hl
    | cons b bs =>
      cases as with
      | nil => intro l hl; simp [StairLoan.compareLayers] at hl
      | cons a2 as2 =>
        cases bs with
        | nil => intro l hl; simp [StairLoan.compareLayers] at hl
        | cons b2 bs2 =>
          cases cs with
          | nil => intro l hl; simp [StairLoan.compareLayers] at hl
          | cons c cs =>
            intro l hl
            simp only [StairLoan.compareLayers, List.mem_cons] at hl
            rcases hl with rfl | hrest
            · exact hcs c (List.mem_cons_self ..)
            · exact ih (b2 :: bs2) cs c (fun q hq => hcs q (List.mem_cons_of_mem _ hq)) l hrest

theorem prefixLayers_hosts (xs ys cs : List Wire) (a t z cin : Wire)
    (hcs : ∀ q ∈ cs, q ∈ P1Life.junctionFootprint L760) :
    ∀ l ∈ StairLoan.prefixLayers xs ys cs a t z cin, l.host ∈ P1Life.junctionFootprint L760 := by
  induction xs generalizing ys cs cin with
  | nil => intro l hl; simp [StairLoan.prefixLayers] at hl
  | cons x xs ih =>
    cases ys with
    | nil => intro l hl; simp [StairLoan.prefixLayers] at hl
    | cons y ys =>
      cases cs with
      | nil => intro l hl; simp [StairLoan.prefixLayers] at hl
      | cons c cs =>
        intro l hl
        simp only [StairLoan.prefixLayers, List.mem_cons] at hl
        rcases hl with rfl | hrest
        · exact hcs c (List.mem_cons_self ..)
        · exact ih ys cs c (fun q hq => hcs q (List.mem_cons_of_mem _ hq)) l hrest

theorem addTopLayers_hosts (as bs cs : List Wire) (cin : Wire)
    (hcs : ∀ q ∈ cs, q ∈ P1Life.junctionFootprint L760) :
    ∀ l ∈ StairLoan.addTopLayers as bs cs cin, l.host ∈ P1Life.junctionFootprint L760 := by
  match as, bs, cs with
  | [_, _], [_, _], _ => intro l hl; simp [StairLoan.addTopLayers] at hl
  | a :: a' :: as', b :: b' :: bs', c :: cs' =>
    cases as' with
    | nil =>
      cases bs' with
      | nil => intro l hl; simp [StairLoan.addTopLayers] at hl
      | cons b2 bs2 =>
        intro l hl
        have hstep : StairLoan.addTopLayers [a, a'] (b :: b' :: b2 :: bs2) (c :: cs') cin =
            { host := c, up := majority a b cin c, erase := eraseCarry a b cin c,
              finish := [.CX a b, .CX cin b] } :: StairLoan.addTopLayers [a'] (b' :: b2 :: bs2) cs' c := rfl
        rw [hstep, List.mem_cons] at hl
        rcases hl with rfl | hrest
        · exact hcs c (List.mem_cons_self ..)
        · exact addTopLayers_hosts [a'] (b' :: b2 :: bs2) cs' c
            (fun q hq => hcs q (List.mem_cons_of_mem _ hq)) l hrest
    | cons a2 as2 =>
      intro l hl
      have hstep : StairLoan.addTopLayers (a :: a' :: a2 :: as2) (b :: b' :: bs') (c :: cs') cin =
          { host := c, up := majority a b cin c, erase := eraseCarry a b cin c,
            finish := [.CX a b, .CX cin b] } :: StairLoan.addTopLayers (a' :: a2 :: as2) (b' :: bs') cs' c := rfl
      rw [hstep, List.mem_cons] at hl
      rcases hl with rfl | hrest
      · exact hcs c (List.mem_cons_self ..)
      · exact addTopLayers_hosts (a' :: a2 :: as2) (b' :: bs') cs' c
          (fun q hq => hcs q (List.mem_cons_of_mem _ hq)) l hrest
  | [], _, _ => intro l hl; simp [StairLoan.addTopLayers] at hl
  | [_], _, _ => intro l hl; simp [StairLoan.addTopLayers] at hl
  | _, [], _ => intro l hl; simp [StairLoan.addTopLayers] at hl
  | _, [_], _ => intro l hl; simp [StairLoan.addTopLayers] at hl
  | a', b', [] =>
    intro l hl
    rcases a' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rcases b' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;>
      simp [StairLoan.addTopLayers] at hl

theorem wires_append_sub {A B : Program} {S : Finset Wire}
    (hA : wires A ⊆ S) (hB : wires B ⊆ S) : wires (A ++ B) ⊆ S := by
  rw [wires_append]; exact Finset.union_subset hA hB

theorem wires_append_un {A B : Program} {S : Finset Wire}
    (h : wires (A ++ B) ⊆ S) : wires A ⊆ S ∧ wires B ⊆ S := by
  rw [wires_append] at h; exact Finset.union_subset_iff.mp h

theorem wires_X_sub {a : Wire} {S : Finset Wire} (ha : a ∈ S) :
    wires ([Instr.X a] : Program) ⊆ S := by
  intro q hq
  have hqa : q = a := by simp [wires, Instr.wires] at hq; exact hq
  exact hqa ▸ ha

theorem emitLoan_in_jp (d : Nat) (ls : List StairLoan.CarryLayer) (top : Program)
    (hsw : wires (StairLoan.emitSweep ls top) ⊆ P1Life.junctionFootprint L760)
    (hls : ∀ l ∈ ls, l.host ∈ P1Life.junctionFootprint L760) :
    wires (StairLoan.emitLoan d StairLoan.retiredRoles ls top) ⊆ P1Life.junctionFootprint L760 := by
  have h1 := StairLoanSupport.emitLoan_support_envelope d StairLoan.retiredRoles ls top
  refine h1.trans (Finset.union_subset (Finset.union_subset hsw ?_) (layerHosts_take_in_jp hls))
  intro q hq
  exact retiredRoles_in_jp q (List.mem_of_mem_take (List.mem_toFinset.mp hq))

theorem q6Tail_in_jp : ∀ q ∈ ((Q6Structural.q6Carry L760).take 255).drop 1,
    q ∈ P1Life.junctionFootprint L760 := by
  intro q hq; rw [mem_q6Carry255_drop1_iff] at hq; rw [mem_jp760_iff]; omega

theorem carry254_in_jp : ∀ q ∈ L760.carry.take 254,
    q ∈ P1Life.junctionFootprint L760 := by
  intro q hq; rw [mem_L760_carry254_iff] at hq; rw [mem_jp760_iff]; omega

theorem carry251_in_jp : ∀ q ∈ L760.carry.take 251, q ∈ P1Life.junctionFootprint L760 := by
  intro q hq
  have h254 : q ∈ L760.carry.take 254 := by
    have ht : L760.carry.take 251 = (L760.carry.take 254).take 251 := by rw [List.take_take]; rfl
    rw [ht] at hq; exact List.mem_of_mem_take hq
  rw [mem_L760_carry254_iff] at h254; rw [mem_jp760_iff]; omega

theorem jp_of_p1half (divide : Bool) :
    wires (P1Life.half (base 760) divide base (base 2409)) ⊆ P1Life.junctionFootprint L760 :=
  (RouteA.Rolling1588.half_support divide).trans (Finset.erase_subset _ _)

theorem previousShort_in_jp (d k : Nat)
    (h0 : wires (P1Life.shortConstAdd L760 k) ⊆ P1Life.junctionFootprint L760) :
    wires (previousShort d L760 k) ⊆ P1Life.junctionFootprint L760 := by
  have hx2 : L760.low.getD 2 0 ∈ P1Life.junctionFootprint L760 := mem_jp760_of_eq 2074 rfl (by omega)
  have hlit : ∀ d', wires (StairLoan.literalConstAddLoan d' StairLoan.retiredRoles
      (L760.low.drop 3) (L760.carry.take 251) (L760.low.getD 2 0) L760.one (k / 8)) ⊆
      P1Life.junctionFootprint L760 := by
    intro d'
    have h0lit : wires (literalConstAdd (L760.low.drop 3) (L760.carry.take 251)
        (L760.low.getD 2 0) L760.one (k / 8)) ⊆ P1Life.junctionFootprint L760 := by
      delta P1Life.shortConstAdd at h0
      exact (wires_append_un h0).1
    cases d' with
    | zero => simpa [StairLoan.literalConstAddLoan] using h0lit
    | succ d' =>
      simp only [StairLoan.literalConstAddLoan, Nat.succ_ne_zero, if_false, StairLoan.mappedAddLoan]
      apply emitLoan_in_jp
      · rw [← StairLoan.mappedAdd_as_sweep]
        intro q hq
        have maw := mappedAdd_wires_subset _ _ _ _ hq
        simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at maw
        rcases maw with ((h1 | h2) | h3) | rfl
        · exact absurd (mappedConstant_wires none _ _ q h1) (by simp)
        · exact mem_jp760_of_r q (List.mem_append_left _ (List.mem_of_mem_drop h2))
        · exact carry251_in_jp q h3
        · exact hx2
      · exact mappedLayers_hosts _ _ _ _ carry251_in_jp
  unfold previousShort
  split_ifs
  · exact wires_append_sub (hlit d) (wires_X_sub hx2)
  · refine wires_append_sub ?_ (wires_X_sub hx2)
    refine (OddFullPass.rebindMany_wires_sub _ _ _).trans (Finset.union_subset (Finset.union_subset (hlit _) ?_) ?_)
    · intro q hq
      exact retiredRoles_in_jp q (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_toFinset.mp hq)))
    · intro q hq
      exact shortFreeHosts_in_jp d q (List.mem_toFinset.mp hq)

theorem shortConstAddLoan_in_jp (d k : Nat)
    (h0 : wires (P1Life.shortConstAdd L760 k) ⊆ P1Life.junctionFootprint L760) :
    wires (shortConstAddLoan d L760 k) ⊆ P1Life.junctionFootprint L760 := by
  apply short_cases d L760 k (fun p => wires p ⊆ P1Life.junctionFootprint L760) (previousShort_in_jp d k h0)
  intro dir _ lo hi q hit
  rcases LiteralTop.support d lo hi dir q hit with hl | ho | hp | hc
  · exact mem_jp760_of_r q (List.mem_append_left _ hl)
  · rw [ho]; exact mem_jp760_of_eq 1043 rfl (by omega)
  · rw [hp]; exact mem_jp760_of_eq 784 rfl (by omega)
  · exact carry254_in_jp q hc.1

theorem half760OddLoan_in_jp (d : Nat) (divide : Bool) :
    wires (half760OddLoan d divide) ⊆ P1Life.junctionFootprint L760 := by
  have hp1 := jp_of_p1half divide
  have h2409 : base 2409 ∈ P1Life.junctionFootprint L760 := mem_jp760_of_eq 2425 rfl (by omega)
  have hrmsb : L760.rmsb ∈ P1Life.junctionFootprint L760 := mem_jp760_of_eq 2327 rfl (by omega)
  have hr0 : L760.r0 ∈ P1Life.junctionFootprint L760 := mem_jp760_of_eq 2072 rfl (by omega)
  have hone : L760.one ∈ P1Life.junctionFootprint L760 := mem_jp760_of_eq 1043 rfl (by omega)
  have hmove_in_jp : ∀ {host : Wire} {P : Program} (Q : Program),
      host ∈ P1Life.junctionFootprint L760 →
      wires (Q6LifetimeResearch.move (base 760) host Q) ⊆ P1Life.junctionFootprint L760 →
      (∀ q ∈ wires P, q ∈ wires Q ∨ q ∈ P1Life.junctionFootprint L760) →
      wires (Q6LifetimeResearch.move (base 760) host P) ⊆ P1Life.junctionFootprint L760 := by
    intro host P Q hh hQ hPQ q hq
    rw [Q6LifetimeResearch.move, renameProgram_support, Finset.mem_image] at hq
    rcases hq with ⟨v, hv, rfl⟩
    rcases hPQ v hv with hvQ | hvJ
    · exact hQ (by rw [Q6LifetimeResearch.move, renameProgram_support]; exact Finset.mem_image.mpr ⟨v, hvQ, rfl⟩)
    · exact jp_swap760 hh hvJ
  have hmove_un : ∀ {host : Wire} {P : Program},
      host ∈ P1Life.junctionFootprint L760 →
      wires (Q6LifetimeResearch.move (base 760) host P) ⊆ P1Life.junctionFootprint L760 →
      wires P ⊆ P1Life.junctionFootprint L760 := by
    intro host P hh hM w hw
    have hm := hM (by rw [Q6LifetimeResearch.move, renameProgram_support]; exact Finset.mem_image.mpr ⟨w, hw, rfl⟩)
    simpa [Equiv.swap_apply_self] using jp_swap760 hh hm
  have hcomp_in : ∀ (fwd : Bool),
      wires (P1Life.compare (base 760) fwd L760) ⊆ P1Life.junctionFootprint L760 →
      wires (compareBlockLoan d fwd L760) ⊆ P1Life.junctionFootprint L760 := by
    intro fwd hP1
    delta compareBlockLoan; delta P1Life.compare at hP1
    dsimp only at hP1 ⊢
    rcases wires_append_un hP1 with ⟨hP1, h7⟩
    rcases wires_append_un hP1 with ⟨hP1, h6⟩
    rcases wires_append_un hP1 with ⟨hP1, h5⟩
    rcases wires_append_un hP1 with ⟨hP1, h4⟩
    rcases wires_append_un hP1 with ⟨hP1, h3⟩
    rcases wires_append_un hP1 with ⟨h1, h2⟩
    refine wires_append_sub (wires_append_sub (wires_append_sub (wires_append_sub
      (wires_append_sub (wires_append_sub h1 h2) h3) ?_) h5) h6) h7
    refine hmove_in_jp (Q6LifetimeResearch.compareChain fwd (L760.r.drop 1) (L760.y.drop 1)
        (((Q6Structural.q6Carry L760).take 255).drop 1)
        (((Q6Structural.q6Carry L760).take 255).getD 0 0) L760.parity) hone h4 ?_
    intro w hw
    have he := StairLoanSupport.emitLoan_support_envelope d StairLoan.retiredRoles
      (StairLoan.compareLayers fwd (L760.r.drop 1) (L760.y.drop 1) (((Q6Structural.q6Carry L760).take 255).drop 1)
        (((Q6Structural.q6Carry L760).take 255).getD 0 0) L760.parity)
      (StairLoan.compareTop fwd (L760.r.drop 1) (L760.y.drop 1) (((Q6Structural.q6Carry L760).take 255).drop 1)
        (((Q6Structural.q6Carry L760).take 255).getD 0 0) L760.parity) hw
    rw [← StairLoan.compareChain_as_sweep] at he
    simp only [Finset.mem_union] at he
    rcases he with (hsw | hret) | hlay
    · exact Or.inl hsw
    · exact Or.inr (retiredRoles_in_jp w (List.mem_of_mem_take (List.mem_toFinset.mp hret)))
    · exact Or.inr (layerHosts_take_in_jp (compareLayers_hosts _ _ _ _ _ _ q6Tail_in_jp) hlay)
  cases divide
  · -- inverse (divide = false)
    have hp1' : wires (P1Life.inverse (base 760) L760) ⊆ P1Life.junctionFootprint L760 := by
      delta P1Life.half at hp1; dsimp only at hp1; simp only [Bool.false_eq_true, if_false] at hp1
      exact (wires_append_un (wires_append_un hp1).1).2
    delta half760OddLoan; dsimp only; simp only [Bool.false_eq_true, if_false]
    refine wires_append_sub (wires_append_sub (wires_X_sub h2409) ?_) (wires_X_sub h2409)
    delta inverseLoan; delta P1Life.inverse at hp1'
    rw [prepareCompare_eq, exposure_eq]
    rcases wires_append_un hp1' with ⟨hp1', h12⟩
    rcases wires_append_un hp1' with ⟨hp1', h11⟩
    rcases wires_append_un hp1' with ⟨hp1', h10⟩
    rcases wires_append_un hp1' with ⟨hp1', h9⟩
    rcases wires_append_un hp1' with ⟨hp1', h8⟩
    rcases wires_append_un hp1' with ⟨hp1', h7⟩
    rcases wires_append_un hp1' with ⟨hp1', h6⟩
    rcases wires_append_un hp1' with ⟨hp1', h5⟩
    rcases wires_append_un hp1' with ⟨hp1', h4⟩
    rcases wires_append_un hp1' with ⟨hp1', h3⟩
    rcases wires_append_un hp1' with ⟨h1, h2⟩
    refine wires_append_sub (wires_append_sub (wires_append_sub (wires_append_sub
      (wires_append_sub (wires_append_sub (wires_append_sub (wires_append_sub
      (wires_append_sub (wires_append_sub (wires_append_sub
        h1 (move_in_jp hrmsb (shortConstAddLoan_in_jp d _ (hmove_un hrmsb h2))))
        h3) h4) (hcomp_in false h5)) h6) h7) h8) ?_) h10) h11) ?_
    · -- unfoldLoan
      delta unfoldLoan; delta P1Life.unfoldStep at h9
      rcases wires_append_un h9 with ⟨h9, hu3⟩
      rcases wires_append_un h9 with ⟨hu1, hu2⟩
      refine wires_append_sub (wires_append_sub hu1 ?_) hu3
      refine hmove_in_jp (mappedSub (ShortBiasedFold.lowBits L760) L760.low (L760.carry.take 254) L760.one)
        hrmsb hu2 ?_
      intro w fresh
      have hw := FoldLoanTop.choose_sites d true fresh
      simp only [FoldLoanTop.stock,Bool.false_eq_true,if_false,if_true] at hw
      simp only [StairLoan.mappedSubLoan, wires_append, Finset.mem_union] at hw
      rcases hw with (hn | hm) | hn
      · exact Or.inl (by simp only [mappedSub, wires_append, Finset.mem_union, hn, true_or, or_true])
      · have he := StairLoanSupport.emitLoan_support_envelope d StairLoan.retiredRoles
          (StairLoan.mappedLayers (ShortBiasedFold.lowBits L760) L760.low (L760.carry.take 254) L760.one)
          (StairLoan.mappedTop (ShortBiasedFold.lowBits L760) L760.low (L760.carry.take 254) L760.one) hm
        rw [← StairLoan.mappedAdd_as_sweep] at he
        simp only [Finset.mem_union] at he
        rcases he with (hsw | hret) | hlay
        · exact Or.inl (by simp only [mappedSub, wires_append, Finset.mem_union, hsw, true_or, or_true])
        · exact Or.inr (retiredRoles_in_jp w (List.mem_of_mem_take (List.mem_toFinset.mp hret)))
        · exact Or.inr (layerHosts_take_in_jp (mappedLayers_hosts _ _ _ _ carry254_in_jp) hlay)
      · exact Or.inl (by simp only [mappedSub, wires_append, Finset.mem_union, hn, true_or, or_true])
    · -- rawSubLoan
      delta rawSubLoan; delta P1Life.rawSub at h12
      dsimp only at h12 ⊢
      rw [orMajor_eq, orErase_eq]
      rcases wires_append_un h12 with ⟨h12, r11⟩
      rcases wires_append_un h12 with ⟨h12, r10⟩
      rcases wires_append_un h12 with ⟨h12, r9⟩
      rcases wires_append_un h12 with ⟨h12, r8⟩
      rcases wires_append_un h12 with ⟨h12, r7⟩
      rcases wires_append_un h12 with ⟨h12, r6⟩
      rcases wires_append_un h12 with ⟨h12, r5⟩
      rcases wires_append_un h12 with ⟨h12, r4⟩
      rcases wires_append_un h12 with ⟨h12, r3⟩
      rcases wires_append_un h12 with ⟨r1, r2⟩
      refine wires_append_sub (wires_append_sub (wires_append_sub (wires_append_sub
        (wires_append_sub (wires_append_sub (wires_append_sub (wires_append_sub
        (wires_append_sub (wires_append_sub r1 r2) r3) r4) ?_) r6) r7) r8) r9) r10) r11
      refine hmove_in_jp (Q6LifetimeResearch.addTop ((GuardCompression.source L760).drop 1)
          ((BalancedCircuit.rawTarget L760).drop 1)
          (((Q6Structural.q6Carry L760).take 255).drop 1)
          (((Q6Structural.q6Carry L760).take 255).getD 0 0)) hr0 r5 ?_
      intro w hw
      have he := StairLoanSupport.emitLoan_support_envelope d StairLoan.retiredRoles
        (StairLoan.addTopLayers ((GuardCompression.source L760).drop 1) ((BalancedCircuit.rawTarget L760).drop 1)
          (((Q6Structural.q6Carry L760).take 255).drop 1) (((Q6Structural.q6Carry L760).take 255).getD 0 0))
        (StairLoan.addTopTop ((GuardCompression.source L760).drop 1) ((BalancedCircuit.rawTarget L760).drop 1)
          (((Q6Structural.q6Carry L760).take 255).drop 1) (((Q6Structural.q6Carry L760).take 255).getD 0 0)) hw
      rw [← StairLoan.addTop_as_sweep] at he
      simp only [Finset.mem_union] at he
      rcases he with (hsw | hret) | hlay
      · exact Or.inl hsw
      · exact Or.inr (retiredRoles_in_jp w (List.mem_of_mem_take (List.mem_toFinset.mp hret)))
      · exact Or.inr (layerHosts_take_in_jp (addTopLayers_hosts _ _ _ _ q6Tail_in_jp) hlay)
  · -- forward (divide = true)
    have hp1' : wires (P1Life.forward (base 760) L760) ⊆ P1Life.junctionFootprint L760 := by
      delta P1Life.half at hp1; dsimp only at hp1; simp only [if_true] at hp1
      exact (wires_append_un (wires_append_un hp1).1).2
    delta half760OddLoan; dsimp only; simp only [if_true]
    refine wires_append_sub (wires_append_sub (wires_X_sub h2409) ?_) (wires_X_sub h2409)
    delta forwardLoan; delta P1Life.forward at hp1'
    rw [p1Seed_eq, prepareCompare_eq, exposure_eq]
    rcases wires_append_un hp1' with ⟨hp1', h14⟩
    rcases wires_append_un hp1' with ⟨hp1', h13⟩
    rcases wires_append_un hp1' with ⟨hp1', h12⟩
    rcases wires_append_un hp1' with ⟨hp1', h11⟩
    rcases wires_append_un hp1' with ⟨hp1', h10⟩
    rcases wires_append_un hp1' with ⟨hp1', h9⟩
    rcases wires_append_un hp1' with ⟨hp1', h8⟩
    rcases wires_append_un hp1' with ⟨hp1', h7⟩
    rcases wires_append_un hp1' with ⟨hp1', h6⟩
    rcases wires_append_un hp1' with ⟨hp1', h5⟩
    rcases wires_append_un hp1' with ⟨hp1', h4⟩
    rcases wires_append_un hp1' with ⟨hp1', h3⟩
    rcases wires_append_un hp1' with ⟨h1, h2⟩
    refine wires_append_sub (wires_append_sub (wires_append_sub (wires_append_sub
      (wires_append_sub (wires_append_sub (wires_append_sub (wires_append_sub
      (wires_append_sub (wires_append_sub (wires_append_sub (wires_append_sub (wires_append_sub
        h1 ?_) h3) h4) ?_) h6) h7) h8) h9) (hcomp_in true h10)) h11) h12)
        (move_in_jp hrmsb (shortConstAddLoan_in_jp d _ (hmove_un hrmsb h13)))) h14
    · -- rawAddLoan
      delta rawAddLoan; delta P1Life.rawAdd at h2
      dsimp only at h2 ⊢
      rw [orMajor_eq, orErase_eq]
      rcases wires_append_un h2 with ⟨h2, r8⟩
      rcases wires_append_un h2 with ⟨h2, r7⟩
      rcases wires_append_un h2 with ⟨h2, r6⟩
      rcases wires_append_un h2 with ⟨h2, r5⟩
      rcases wires_append_un h2 with ⟨h2, r4⟩
      rcases wires_append_un h2 with ⟨h2, r3⟩
      rcases wires_append_un h2 with ⟨r1, r2⟩
      refine wires_append_sub (wires_append_sub (wires_append_sub (wires_append_sub
        (wires_append_sub (wires_append_sub (wires_append_sub r1 r2) r3) ?_) r5) r6) r7) r8
      refine hmove_in_jp (CoherentTail.addPrefix (L760.ylow.drop 1) (L760.low.drop 1)
          (((Q6Structural.q6Carry L760).take 255).drop 1)
          L760.ymsb L760.rmsb L760.one (((Q6Structural.q6Carry L760).take 255).getD 0 0)) hr0 r4 ?_
      intro w hw
      have he := StairLoanSupport.emitLoan_support_envelope d StairLoan.retiredRoles
        (StairLoan.prefixLayers (L760.ylow.drop 1) (L760.low.drop 1) (((Q6Structural.q6Carry L760).take 255).drop 1)
          L760.ymsb L760.rmsb L760.one (((Q6Structural.q6Carry L760).take 255).getD 0 0))
        (StairLoan.prefixTop (L760.ylow.drop 1) (L760.low.drop 1) (((Q6Structural.q6Carry L760).take 255).drop 1)
          L760.ymsb L760.rmsb L760.one (((Q6Structural.q6Carry L760).take 255).getD 0 0)) hw
      rw [← StairLoan.addPrefix_as_sweep] at he
      simp only [Finset.mem_union] at he
      rcases he with (hsw | hret) | hlay
      · exact Or.inl hsw
      · exact Or.inr (retiredRoles_in_jp w (List.mem_of_mem_take (List.mem_toFinset.mp hret)))
      · exact Or.inr (layerHosts_take_in_jp (prefixLayers_hosts _ _ _ _ _ _ _ q6Tail_in_jp) hlay)
    · -- foldLoan
      delta foldLoan; delta P1Life.fold at h5
      rcases wires_append_un h5 with ⟨h5, f3⟩
      rcases wires_append_un h5 with ⟨f1, f2⟩
      refine wires_append_sub (wires_append_sub f1 ?_) f3
      refine hmove_in_jp (mappedAdd (ShortBiasedFold.lowBits L760) L760.low (L760.carry.take 254) L760.one)
        hrmsb f2 ?_
      intro w fresh
      have hw := FoldLoanTop.choose_sites d false fresh
      simp only [FoldLoanTop.stock,Bool.false_eq_true,if_false,if_true] at hw
      have he := StairLoanSupport.emitLoan_support_envelope d StairLoan.retiredRoles
        (StairLoan.mappedLayers (ShortBiasedFold.lowBits L760) L760.low (L760.carry.take 254) L760.one)
        (StairLoan.mappedTop (ShortBiasedFold.lowBits L760) L760.low (L760.carry.take 254) L760.one) hw
      rw [← StairLoan.mappedAdd_as_sweep] at he
      simp only [Finset.mem_union] at he
      rcases he with (hsw | hret) | hlay
      · exact Or.inl hsw
      · exact Or.inr (retiredRoles_in_jp w (List.mem_of_mem_take (List.mem_toFinset.mp hret)))
      · exact Or.inr (layerHosts_take_in_jp (mappedLayers_hosts _ _ _ _ carry254_in_jp) hlay)

theorem half760OddLoan_support (d : Nat) (divide : Bool) (hd : d ≤ 44) :
    RouteA.Rolling1588.HalfSupport (half760OddLoan d divide) := by
  have h1 := OddFullPass.P1LifeLoan.half760OddLoan_wires_sub d divide hd
  have h2 := StairLoanSupport.half760Loan_support760 d divide (by omega)
  have hnot760 : base 760 ∉ wires (half760OddLoan d divide) := by
    intro hmem
    have hs := (Finset.sdiff_subset (h2 (h1 hmem)))
    rw [StairLoan.half760Loan_zero] at hs
    exact R2Life760.half760_free divide hs
  intro q hq
  exact Finset.mem_erase.mpr ⟨fun e => hnot760 (e ▸ hq), half760OddLoan_in_jp d divide hq⟩

def basePacketWith (divide : Bool) (P : Program) (j : Nat) : Program :=
  ECDSAAdd.Entrant.Rolling1588.onPacket j (ECDSAAdd.Entrant.Rolling1588.dp ++ ParityCodec5New.untwist) ++
    (if divide then
      RouteA.Rolling1588.cellWith true P j 3 2 ++ RouteA.Rolling1588.cellWith true P j 4 2 ++
      ECDSAAdd.Entrant.Rolling1588.onPacket j ECDSAAdd.Entrant.Rolling1588.bridge7 ++
      RouteA.Rolling1588.cellWith true P j 4 2 ++ RouteA.Rolling1588.cellWith true P j 3 2 ++
      ECDSAAdd.Entrant.Rolling1588.onPacket j ECDSAAdd.Entrant.Rolling1588.bridge5 ++
      RouteA.Rolling1588.cellWith true P j 4 2
    else
      RouteA.Rolling1588.cellWith false P j 4 2 ++
      ECDSAAdd.Entrant.Rolling1588.onPacket j ECDSAAdd.Entrant.Rolling1588.bridge5 ++
      RouteA.Rolling1588.cellWith false P j 3 2 ++ RouteA.Rolling1588.cellWith false P j 4 2 ++
      ECDSAAdd.Entrant.Rolling1588.onPacket j ECDSAAdd.Entrant.Rolling1588.bridge7inv ++
      RouteA.Rolling1588.cellWith false P j 4 2 ++ RouteA.Rolling1588.cellWith false P j 3 2) ++
    ECDSAAdd.Entrant.Rolling1588.onPacket j (ParityCodec5New.twist ++ ECDSAAdd.Entrant.Rolling1588.ep)

theorem cell_eq_cellWith (divide : Bool) (d j active hole : Nat) :
    OddFullPass.P1LifeLoan.cell divide d j active hole =
      RouteA.Rolling1588.cellWith divide (half760OddLoan d divide) j active hole := by
  unfold OddFullPass.P1LifeLoan.cell OddFullPass.P1LifeLoan.halfWindow
    RouteA.Rolling1588.cellWith RouteA.Rolling1588.halfWindowWith
  cases divide <;> rfl

theorem basePacket_eq_with (divide : Bool) (d k : Nat) :
    OddFullPass.P1LifeLoan.basePacket divide d k = basePacketWith divide (half760OddLoan d divide) k := by
  unfold OddFullPass.P1LifeLoan.basePacket basePacketWith
  cases divide <;> simp only [if_true, if_false, Bool.false_eq_true, cell_eq_cellWith]

theorem packet_with_cut_frame (P : Program) (divide : Bool)
    (hlaw : RouteA.Rolling1588.HalfLaw P divide P1Life.oddWord P1Life.oddWord)
    (hsup : RouteA.Rolling1588.HalfSupport P)
    (k : Nat) (lo : 1 ≤ k) (hi : k < 102)
    (hsub : wires (basePacketWith divide P k) ⊆ wires (ECDSAAdd.Entrant.Rolling1588.basePacket divide k))
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400) = true) (X Y : Fp) :
    ECDSAAdd.Entrant.Rolling1588.StateTriple
      (RouteA.Rolling1588.CutFrame P1Life.oddWord P1Life.oddWord (if divide then k else k + 1) origin X Y)
      (renameProgram (shifted (Placement5.pi k)) (basePacketWith divide P k))
      (fun state => let V := CompressedFieldSupport.directionalPayload (!divide) (mixedTranscriptControls origin (base 2400) (Replay5.letters k)) (X, Y)
        RouteA.Rolling1588.CutFrame P1Life.oddWord P1Life.oddWord (if divide then k + 1 else k) origin V.1 V.2 state) := by
  intro state records input
  have hk0 : k ≠ 0 := by omega
  have hkk : k ≤ k := le_rfl
  have hk1 : ¬ (k + 1 ≤ k) := by omega
  let Vout := CompressedFieldSupport.directionalPayload (!divide) (mixedTranscriptControls origin (base 2400) (Replay5.letters k)) (X, Y)
  have raw := RouteA.Rolling1588.cut_window_frame P1Life.oddWord P1Life.oddWord P1Life.oddWord P1Life.oddWord
    (if divide then k else k + 1) (if divide then k + 1 else k) k hi origin X Y Vout.1 Vout.2
    (basePacketWith divide P k)
    (by cases divide
        · exact (ECDSAAdd.Entrant.Rolling1588.otherEncodeCut_step base k 102).symm
        · exact ECDSAAdd.Entrant.Rolling1588.otherEncodeCut_step base k 102)
    (ECDSAAdd.Entrant.Rolling1588.otherEncodeCut_body_disjoint (if divide then k else k + 1) k hi origin ctx _
      (hsub.trans (ECDSAAdd.Entrant.Rolling1588.basePacket_read_support divide k hi)))
    (fun current tape frame => by
      have normalized : RouteA.Rolling1588.CodeFrame P1Life.oddWord P1Life.oddWord
          (ECDSAAdd.Entrant.Rolling1588.codeEncodeAt divide (History5.historyMap base (5 * k))) origin X Y current := by
        cases divide <;> simpa only [ECDSAAdd.Entrant.Rolling1588.encodeGroup,
          ECDSAAdd.Entrant.Rolling1588.encodeAt, hk0, hkk, hk1, Bool.false_eq_true,
          if_true, if_false, decide_true, decide_false] using frame
      let Frame (sIdx : Nat) (V : Fp × Fp) :=
        RouteA.Rolling1588.CodeFrame P1Life.oddWord P1Life.oddWord
          (ECDSAAdd.Entrant.Rolling1588.stageCodeAt divide sIdx (History5.historyMap base (5 * k))) origin V.1 V.2
      have opening (V : Fp × Fp) : ECDSAAdd.Entrant.Rolling1588.StateTriple
          (RouteA.Rolling1588.CodeFrame P1Life.oddWord P1Life.oddWord
            (ECDSAAdd.Entrant.Rolling1588.codeEncodeAt divide (History5.historyMap base (5 * k))) origin V.1 V.2)
          (ECDSAAdd.Entrant.Rolling1588.onPacket k ECDSAAdd.Entrant.Rolling1588.stageOpen) (Frame 0 V) :=
        fun s r h => RouteA.Rolling1588.regular_open_frame P1Life.oddWord P1Life.oddWord divide k hi origin ctx V.1 V.2 s r h
      have step (sIdx lIdx pIdx : Nat) (hs : sIdx < 3)
          (hl : (lIdx, pIdx) ∈ ECDSAAdd.Entrant.Rolling1588.activeSlots divide sIdx) (V : Fp × Fp) :
          ECDSAAdd.Entrant.Rolling1588.StateTriple (Frame sIdx V)
            (RouteA.Rolling1588.cellWith divide P k pIdx 2)
            (Frame sIdx (ECDSAAdd.Entrant.Rolling1588.regularStep divide k origin lIdx V)) :=
        fun s r h => RouteA.Rolling1588.regular_cellWith_frame P divide P1Life.oddWord P1Life.oddWord
          hlaw hsup k sIdx lIdx pIdx hi hs hl origin ctx enabled V.1 V.2 s r h
      have transfer (sIdx : Nat) (hs : sIdx < 2) (V : Fp × Fp) :
          ECDSAAdd.Entrant.Rolling1588.StateTriple (Frame sIdx V)
            (ECDSAAdd.Entrant.Rolling1588.onPacket k (ECDSAAdd.Entrant.Rolling1588.stageTransition divide sIdx)) (Frame (sIdx + 1) V) :=
        fun s r h => RouteA.Rolling1588.regular_transition_frame P1Life.oddWord P1Life.oddWord divide k sIdx hi hs origin ctx V.1 V.2 s r h
      have closing (V : Fp × Fp) : ECDSAAdd.Entrant.Rolling1588.StateTriple (Frame 2 V)
          (ECDSAAdd.Entrant.Rolling1588.onPacket k ECDSAAdd.Entrant.Rolling1588.stageClose)
          (RouteA.Rolling1588.CodeFrame P1Life.oddWord P1Life.oddWord
            (ECDSAAdd.Entrant.Rolling1588.codeEncodeAt (!divide) (History5.historyMap base (5 * k))) origin V.1 V.2) :=
        fun s r h => RouteA.Rolling1588.regular_close_frame P1Life.oddWord P1Life.oddWord divide k hi origin ctx V.1 V.2 s r h
      have h10 : (1 : Nat) ≠ 0 := by decide
      cases divide
      · let V1 := ECDSAAdd.Entrant.Rolling1588.regularStep false k origin 4 (X, Y)
        let V2 := ECDSAAdd.Entrant.Rolling1588.regularStep false k origin 3 V1
        let V3 := ECDSAAdd.Entrant.Rolling1588.regularStep false k origin 2 V2
        let V4 := ECDSAAdd.Entrant.Rolling1588.regularStep false k origin 1 V3
        let V5 := ECDSAAdd.Entrant.Rolling1588.regularStep false k origin 0 V4
        have hres := (opening (X, Y)).seq
          ((step 0 4 4 (by decide) (by decide) (X, Y)).seq
          ((transfer 0 (by decide) V1).seq
          ((step 1 3 3 (by decide) (by decide) V1).seq
          ((step 1 2 4 (by decide) (by decide) V2).seq
          ((transfer 1 (by decide) V3).seq
          ((step 2 1 4 (by decide) (by decide) V3).seq
          ((step 2 0 3 (by decide) (by decide) V4).seq (closing V5))))))))
        have hstep := hres current tape normalized
        rw [show V5 = ECDSAAdd.Entrant.Rolling1588.regularPayload false k origin (X, Y) from by
              simp only [V5, V4, V3, V2, V1, ECDSAAdd.Entrant.Rolling1588.regularPayload, Bool.false_eq_true, if_false],
            ECDSAAdd.Entrant.Rolling1588.regularPayload_eq false k hi origin enabled] at hstep
        simpa only [basePacketWith, Vout, ECDSAAdd.Entrant.Rolling1588.stageOpen,
          ECDSAAdd.Entrant.Rolling1588.stageClose, ECDSAAdd.Entrant.Rolling1588.stageTransition,
          ECDSAAdd.Entrant.Rolling1588.encodeGroup, ECDSAAdd.Entrant.Rolling1588.encodeAt,
          hk0, hkk, hk1, h10, Bool.false_eq_true, Bool.not_false, if_true, if_false,
          decide_true, decide_false, List.append_assoc] using hstep
      · let V1 := ECDSAAdd.Entrant.Rolling1588.regularStep true k origin 0 (X, Y)
        let V2 := ECDSAAdd.Entrant.Rolling1588.regularStep true k origin 1 V1
        let V3 := ECDSAAdd.Entrant.Rolling1588.regularStep true k origin 2 V2
        let V4 := ECDSAAdd.Entrant.Rolling1588.regularStep true k origin 3 V3
        let V5 := ECDSAAdd.Entrant.Rolling1588.regularStep true k origin 4 V4
        have hres := (opening (X, Y)).seq
          ((step 0 0 3 (by decide) (by decide) (X, Y)).seq
          ((step 0 1 4 (by decide) (by decide) V1).seq
          ((transfer 0 (by decide) V2).seq
          ((step 1 2 4 (by decide) (by decide) V2).seq
          ((step 1 3 3 (by decide) (by decide) V3).seq
          ((transfer 1 (by decide) V4).seq
          ((step 2 4 4 (by decide) (by decide) V4).seq (closing V5))))))))
        have hstep := hres current tape normalized
        rw [show V5 = ECDSAAdd.Entrant.Rolling1588.regularPayload true k origin (X, Y) from by
              simp only [V5, V4, V3, V2, V1, ECDSAAdd.Entrant.Rolling1588.regularPayload, if_true],
            ECDSAAdd.Entrant.Rolling1588.regularPayload_eq true k hi origin enabled] at hstep
        simpa only [basePacketWith, Vout, ECDSAAdd.Entrant.Rolling1588.stageOpen,
          ECDSAAdd.Entrant.Rolling1588.stageClose, ECDSAAdd.Entrant.Rolling1588.stageTransition,
          ECDSAAdd.Entrant.Rolling1588.encodeGroup, ECDSAAdd.Entrant.Rolling1588.encodeAt,
          hk0, hkk, hk1, h10, Bool.false_eq_true, Bool.not_true, if_true, if_false,
          decide_true, decide_false, List.append_assoc] using hstep)
    state records input
  have same := Replay5.placed_eq (Placement5.pi k) (basePacketWith divide P k)
    (fun q hq => Placement5.pi_outside k q hi hq) state records
    (RouteA.Rolling1588.cutFrame_zero_region P1Life.oddWord P1Life.oddWord _ origin ctx X Y state input)
    (RouteA.Rolling1588.cutFrame_zero_region P1Life.oddWord P1Life.oddWord _ origin ctx _ _ _ raw.2)
  rw [same]; exact raw

theorem packet_oddLoan_cut_frame (d : Nat) (divide : Bool) (hd : d ≤ 44)
    (k : Nat) (lo : 1 ≤ k) (hi : k < 102)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400) = true) (X Y : Fp) :
    ECDSAAdd.Entrant.Rolling1588.StateTriple
      (RouteA.Rolling1588.CutFrame P1Life.oddWord P1Life.oddWord (if divide then k else k + 1) origin X Y)
      (OddFullPass.P1LifeLoan.packet divide d k)
      (fun state => let V := CompressedFieldSupport.directionalPayload (!divide) (mixedTranscriptControls origin (base 2400) (Replay5.letters k)) (X, Y)
        RouteA.Rolling1588.CutFrame P1Life.oddWord P1Life.oddWord (if divide then k + 1 else k) origin V.1 V.2 state) := by
  have hsub : wires (OddFullPass.P1LifeLoan.basePacket divide d k) ⊆
      wires (ECDSAAdd.Entrant.Rolling1588.basePacket divide k) := by
    have hp := OddFullPass.P1LifeLoan.packet_wires_sub divide d k hd
    have hps := StairLoanGroupSupport.packet_sub divide d k (by omega)
    have hcomb := hp.trans hps
    rw [OddFullPass.P1LifeLoan.packet, StairGroups.packet_zero, ECDSAAdd.Entrant.Rolling1588.packet,
        renameProgram_support, renameProgram_support] at hcomb
    intro q hq
    obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp (hcomb (Finset.mem_image.mpr ⟨q, hq, rfl⟩))
    exact (Equiv.injective _ eq) ▸ hv
  have hpeq : OddFullPass.P1LifeLoan.packet divide d k =
      renameProgram (shifted (Placement5.pi k)) (basePacketWith divide (half760OddLoan d divide) k) := by
    rw [OddFullPass.P1LifeLoan.packet, basePacket_eq_with]
  rw [hpeq]
  exact packet_with_cut_frame (half760OddLoan d divide) divide
    (half760OddLoan_law d divide hd) (half760OddLoan_support d divide hd)
    k lo hi (basePacket_eq_with divide d k ▸ hsub) origin ctx enabled X Y

theorem groups_oddLoan_cut_frame (d : Nat) (divide : Bool) (hd : d ≤ 44)
    (j n : Nat) (lo : 1 ≤ j) (hi : j + n ≤ 102)
    (origin : BasisState) (ctx : FrontierReplay1591.Context origin)
    (enabled : origin (base 2400) = true) (X Y : Fp) :
    ECDSAAdd.Entrant.Rolling1588.StateTriple
      (RouteA.Rolling1588.CutFrame P1Life.oddWord P1Life.oddWord (if divide then j else j + n) origin X Y)
      (OddFullPass.P1LifeLoan.groups divide d j n)
      (fun state => let V := Replay5.groupsPayload divide origin j n (X, Y)
        RouteA.Rolling1588.CutFrame P1Life.oddWord P1Life.oddWord (if divide then j + n else j) origin V.1 V.2 state) :=
  RouteA.Rolling1588.route_cut_sequence_frame divide (OddFullPass.P1LifeLoan.packet divide d)
    (fun k V => CompressedFieldSupport.directionalPayload (!divide) (mixedTranscriptControls origin (base 2400) (Replay5.letters k)) V)
    (fun k (V : Fp × Fp) => RouteA.Rolling1588.CutFrame P1Life.oddWord P1Life.oddWord k origin V.1 V.2) 102
    (fun k hk kb V => packet_oddLoan_cut_frame d divide hd k hk kb origin ctx enabled V.1 V.2)
    j n lo hi (X, Y)

theorem oddFirstHalf_law (divide : Bool) :
    JointOdd1588.OddHalfLaw (StairPacket.WindowCallerCosts.oddFirstHalf divide) divide :=
  fun origin clean X Y =>
    P1Life.half_frame (base 760) divide base (base 2409) hn760 mem760 origin clean X Y

end ECDSAAdd.Entrant.OddFullPassBridge
end

end
-- ==== end OddTailPart1 ====

-- ==== begin OddLockstepBase ====
section

/-!
# Odd-word stock lockstep bridge (Division + Multiplication)

Couples the stock odd-word kernel heads (`stockOddDivHead`, `stockOddMulHead`,
using `WindowFieldCosts.ogroup`, `OddFullPass.P1LifeLoan.hostedGroup`,
`JointOdd1588.hostedFirstPacketOdd`, `OddFullPass.CompareDecoderOdd`,
`OddFullPass.InverseTailCOdd`, and `OddFullPass.HalfConvertOdd`) directly
against the existing stock heads (`oldDivHead`, `oldMulHead`) step by step
along `StairField13V3Clean`'s 25-piece decomposition.

Produces the four clean deliverables consumed by the window replay tail:
1. `stockOddDiv_cut3`: cut-3 `OCut 1` + `Loan` + `AgreeRY` against `ExteriorEntryCut.stockPrefix`.
2. `stockOddDivHead_eq_oldDivHead`: exact state equality `run stockOddDivHead m tOdd = run oldDivHead n tStd`.
3. `stockOddMul_cut21`: cut-21 `OCut 85` + `Loan` + `AgreeRY` against `WindowExitFrame.stockPrefix k`.
4. `stockOddMulHead_agree_oldMulHead`: `AgreeOutsideR` + `regValue fieldR = oddWord (Y * x / 2)`
   against `oldMulHead`, plus `mulRawTail_disjoint_fieldR` and `outMap_fix_fieldR`.
-/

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

/-! ## Section 1: Wire regions, `AgreeRY`, `AgreeOutsideR`, `OddRel`, fixed-point lemmas -/

abbrev fieldR : List Wire := wireBlock base 2056 256
abbrev fieldY : List Wire := wireBlock base 770 256
abbrev ryWires : List Wire := fieldR ++ fieldY

theorem ryWires_eq : ryWires = fieldR ++ fieldY := rfl

theorem mem_ryWires_iff (q : Wire) : q ∈ ryWires ↔ q ∈ fieldR ∨ q ∈ fieldY := by
  rw [ryWires_eq, List.mem_append]

theorem mem_fieldR_iff (q : Wire) : q ∈ fieldR ↔ 2072 ≤ q ∧ q < 2328 := by
  simp only [fieldR, wireBlock, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; change 2072 ≤ i + 16 ∧ i + 16 < 2328; omega
  · rintro ⟨h1, h2⟩
    have h16 : 16 ≤ q := Nat.le_trans (by decide) h1
    exact ⟨q - 16, ⟨Nat.le_sub_of_add_le h1, Nat.sub_lt_left_of_lt_add h16 h2⟩,
      Nat.sub_add_cancel h16⟩

theorem mem_fieldY_iff (q : Wire) : q ∈ fieldY ↔ 786 ≤ q ∧ q < 1042 := by
  simp only [fieldY, wireBlock, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩; change 786 ≤ i + 16 ∧ i + 16 < 1042; omega
  · rintro ⟨h1, h2⟩
    have h16 : 16 ≤ q := Nat.le_trans (by decide) h1
    exact ⟨q - 16, ⟨Nat.le_sub_of_add_le h1, Nat.sub_lt_left_of_lt_add h16 h2⟩,
      Nat.sub_add_cancel h16⟩

def notFieldR (q : Wire) : Bool := !(decide (2072 ≤ q ∧ q < 2328))
def notRY (q : Wire) : Bool := notFieldR q && !(decide (786 ≤ q ∧ q < 1042))

theorem notFieldR_iff (q : Wire) : notFieldR q = true ↔ q ∉ fieldR := by
  simp only [notFieldR, Bool.not_eq_true', decide_eq_false_iff_not, mem_fieldR_iff]

theorem notRY_iff (q : Wire) : notRY q = true ↔ q ∉ ryWires := by
  simp only [notRY, Bool.and_eq_true, notFieldR_iff, Bool.not_eq_true',
    decide_eq_false_iff_not, mem_ryWires_iff, mem_fieldY_iff, not_or]

/-- Two states agree on phase and on every wire outside `ryWires = fieldR ++ fieldY`. -/
def AgreeRY (a b : State) : Prop :=
  a.phase = b.phase ∧ ∀ q, q ∉ ryWires → a.basis q = b.basis q

/-- Two states agree on phase and on every wire outside `fieldR`. -/
def AgreeOutsideR (a b : State) : Prop :=
  a.phase = b.phase ∧ ∀ q, q ∉ fieldR → a.basis q = b.basis q

/-- Binary state relation carrying the odd-word vs center-word register correspondence
without threading explicit `(X, Y)` parameters across disjoint segments. -/
def OddRel (wR wY : Fp → Nat) (a b : State) : Prop :=
  AgreeRY a b ∧
  (∀ X : Fp, regValue fieldR b.basis = centerWord X → regValue fieldR a.basis = wR X) ∧
  (∀ Y : Fp, regValue fieldY b.basis = centerWord Y → regValue fieldY a.basis = wY Y)

theorem agreeRY_refl (a : State) : AgreeRY a a := ⟨rfl, fun _ _ => rfl⟩

theorem agreeRY_symm {a b : State} (h : AgreeRY a b) : AgreeRY b a :=
  ⟨h.1.symm, fun q hq => (h.2 q hq).symm⟩

theorem agreeRY_trans {a b c : State} (h1 : AgreeRY a b) (h2 : AgreeRY b c) : AgreeRY a c :=
  ⟨h1.1.trans h2.1, fun q hq => (h1.2 q hq).trans (h2.2 q hq)⟩

theorem agreeOutsideR_refl (a : State) : AgreeOutsideR a a := ⟨rfl, fun _ _ => rfl⟩

theorem agreeOutsideR_symm {a b : State} (h : AgreeOutsideR a b) : AgreeOutsideR b a :=
  ⟨h.1.symm, fun q hq => (h.2 q hq).symm⟩

theorem agreeOutsideR_trans {a b c : State} (h1 : AgreeOutsideR a b) (h2 : AgreeOutsideR b c) :
    AgreeOutsideR a c :=
  ⟨h1.1.trans h2.1, fun q hq => (h1.2 q hq).trans (h2.2 q hq)⟩

theorem agreeRY_of_agreeOutsideR {a b : State} (h : AgreeOutsideR a b) : AgreeRY a b :=
  ⟨h.1, fun q hq => h.2 q (fun hr => hq ((mem_ryWires_iff q).mpr (Or.inl hr)))⟩

theorem agreeOutsideR_of_agreeRY {a b : State} (h : AgreeRY a b)
    (hy : ∀ q ∈ fieldY, a.basis q = b.basis q) : AgreeOutsideR a b := by
  refine ⟨h.1, fun q hq => ?_⟩
  by_cases hfy : q ∈ fieldY
  · exact hy q hfy
  · exact h.2 q (fun hry => ((mem_ryWires_iff q).mp hry).elim hq hfy)

theorem basis_eq_of_regValue_eq (r : List Wire) (a b : BasisState)
    (h : regValue r a = regValue r b) : ∀ q ∈ r, a q = b q := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
  have hb : (a (r.getD i 0)).toNat = (b (r.getD i 0)).toNat := by
    rw [Arithmetic.regValue_bit r i 0 a hi, Arithmetic.regValue_bit r i 0 b hi, h]
  rw [List.getD_eq_getElem _ _ hi] at hb
  cases h1 : a r[i] <;> cases h2 : b r[i] <;> simp_all

theorem state_eq_of_agreeOutsideR {a b : State} (h : AgreeOutsideR a b)
    (hr : regValue fieldR a.basis = regValue fieldR b.basis) : a = b := by
  apply State.extensionality _ _ h.1
  funext q
  by_cases hfr : q ∈ fieldR
  · exact basis_eq_of_regValue_eq fieldR a.basis b.basis hr q hfr
  · exact h.2 q hfr

theorem centerWord_injective {x y : Fp} (h : centerWord x = centerWord y) : x = y := by
  have hd : centerFp x = centerFp y := by
    rw [← BalancedField.centerWord_decode x, ← BalancedField.centerWord_decode y, h]
  have hx := BalancedField.centerFp_cast x
  have hy := BalancedField.centerFp_cast y
  rw [← hx, ← hy, hd]

theorem oddRel_of_agreeRY_values {wR wY : Fp → Nat} {a b : State} (X Y : Fp)
    (hag : AgreeRY a b)
    (hRb : regValue fieldR b.basis = centerWord X)
    (hYb : regValue fieldY b.basis = centerWord Y)
    (hRa : regValue fieldR a.basis = wR X)
    (hYa : regValue fieldY a.basis = wY Y) :
    OddRel wR wY a b := by
  refine ⟨hag, ?_, ?_⟩
  · intro X' hX'
    have eq := centerWord_injective (hRb.symm.trans hX')
    subst eq; exact hRa
  · intro Y' hY'
    have eq := centerWord_injective (hYb.symm.trans hY')
    subst eq; exact hYa

theorem agreeRY_disjoint (P : Program) (hP : ∀ q ∈ wires P, q ∉ ryWires)
    {a b : State} (h : AgreeRY a b) (m : List Bool) :
    AgreeRY (run P m a) (run P m b) := by
  have inc := Arithmetic.run_local_increment P a b m (fun q hq => h.2 q (hP q hq))
  have hp : (run P m a).phase = (run P m b).phase := by
    have h1 := inc.1; rw [h.1] at h1
    revert h1
    generalize (run P m a).phase = x
    generalize (run P m b).phase = y
    generalize b.phase = z
    cases x <;> cases y <;> cases z <;> decide
  refine ⟨hp, fun q hq => ?_⟩
  by_cases hp' : q ∈ wires P
  · exact inc.2 q hp'
  · rw [run_preserves_outside P m a q hp', run_preserves_outside P m b q hp']
    exact h.2 q hq

theorem oddRel_disjoint {wR wY : Fp → Nat} (P : Program) (hP : ∀ q ∈ wires P, q ∉ ryWires)
    {a b : State} (h : OddRel wR wY a b) (m : List Bool) :
    OddRel wR wY (run P m a) (run P m b) := by
  have keepR (s : State) : regValue fieldR (run P m s).basis = regValue fieldR s.basis :=
    regValue_congr _ _ _ (fun q hq => run_preserves_outside P m s q
      (fun hw => hP q hw ((mem_ryWires_iff q).mpr (Or.inl hq))))
  have keepY (s : State) : regValue fieldY (run P m s).basis = regValue fieldY s.basis :=
    regValue_congr _ _ _ (fun q hq => run_preserves_outside P m s q
      (fun hw => hP q hw ((mem_ryWires_iff q).mpr (Or.inr hq))))
  refine ⟨agreeRY_disjoint P hP h.1 m, ?_, ?_⟩
  · intro X hX; rw [keepR a]; exact h.2.1 X (by rwa [keepR b] at hX)
  · intro Y hY; rw [keepY a]; exact h.2.2 Y (by rwa [keepY b] at hY)

theorem agreeOutsideR_disjoint (P : Program) (hP : ∀ q ∈ wires P, q ∉ fieldR)
    {a b : State} (h : AgreeOutsideR a b) (m : List Bool) :
    AgreeOutsideR (run P m a) (run P m b) := by
  have inc := Arithmetic.run_local_increment P a b m (fun q hq => h.2 q (hP q hq))
  have hp : (run P m a).phase = (run P m b).phase := by
    have h1 := inc.1; rw [h.1] at h1
    revert h1
    generalize (run P m a).phase = x
    generalize (run P m b).phase = y
    generalize b.phase = z
    cases x <;> cases y <;> cases z <;> decide
  refine ⟨hp, fun q hq => ?_⟩
  by_cases hp' : q ∈ wires P
  · exact inc.2 q hp'
  · rw [run_preserves_outside P m a q hp', run_preserves_outside P m b q hp']
    exact h.2 q hq

theorem regValue_fieldR_disjoint (P : Program) (hP : ∀ q ∈ wires P, q ∉ fieldR)
    (a : State) (m : List Bool) :
    regValue fieldR (run P m a).basis = regValue fieldR a.basis :=
  regValue_congr _ _ _ (fun q hq => run_preserves_outside P m a q (fun hw => hP q hw hq))

/-! ### Fixed-point & disjointness checks (`decide +kernel`) -/

theorem fieldPlace_fix_ryWires : ∀ q ∈ ryWires, fieldPlace q = q := by
  have h : ryWires.all (fun q => decide (fieldPlace q = q)) = true := by decide +kernel
  intro q hq; exact of_decide_eq_true (List.all_eq_true.mp h q hq)

theorem fieldPlaceInv_fix_ryWires : ∀ q ∈ ryWires, fieldPlaceInv q = q := by
  intro q hq
  have h := congrArg fieldPlaceInv (fieldPlace_fix_ryWires q hq)
  rw [inv_fieldPlace] at h
  exact h.symm

theorem fieldMap_fix_ryWires : ∀ q ∈ ryWires, fieldMap q = q := by
  have h : ryWires.all (fun q => decide (fieldMap q = q)) = true := by decide +kernel
  intro q hq; exact of_decide_eq_true (List.all_eq_true.mp h q hq)

theorem lowMap_fix_ryWires : ∀ q ∈ ryWires, lowMap q = q := by
  have h : ryWires.all (fun q => decide (lowMap q = q)) = true := by decide +kernel
  intro q hq; exact of_decide_eq_true (List.all_eq_true.mp h q hq)

theorem sig511_fix_ryWires : ∀ q ∈ ryWires, OB5.sig 511 q = q := by
  have h : ryWires.all (fun q => decide (OB5.sig 511 q = q)) = true := by decide +kernel
  intro q hq; exact of_decide_eq_true (List.all_eq_true.mp h q hq)

theorem borrow_fix_ryWires : ∀ q ∈ ryWires, Prefix1590.borrow q = q := by
  have h : ryWires.all (fun q => decide (Prefix1590.borrow q = q)) = true := by decide +kernel
  intro q hq; exact of_decide_eq_true (List.all_eq_true.mp h q hq)

theorem phaseHost_fix_fieldR : ∀ q ∈ fieldR, Rolling1588Lifetime.phaseHost q = q := by
  have h : fieldR.all (fun q => decide (Rolling1588Lifetime.phaseHost q = q)) = true := by decide +kernel
  intro q hq; exact of_decide_eq_true (List.all_eq_true.mp h q hq)

theorem outMap_fix_fieldR : ∀ q ∈ fieldR, Stair44Kernel.outMap q = q := by
  have h : fieldR.all (fun q => decide (Stair44Kernel.outMap q = q)) = true := by decide +kernel
  intro q hq; exact of_decide_eq_true (List.all_eq_true.mp h q hq)

theorem fieldR_disjoint_pool : ∀ q ∈ skywalkPoolWires base, q ∉ fieldR := by
  have h : (skywalkPoolWires base).all notFieldR = true := by decide +kernel
  intro q hq; exact (notFieldR_iff q).mp (List.all_eq_true.mp h q hq)

theorem ryWires_off : ∀ q ∈ ryWires, Off q := by
  have h : ryWires.all (fun q => decide (q ∉ EP)) = true := by decide +kernel
  intro q hq
  exact off_of_not_EP q (of_decide_eq_true (List.all_eq_true.mp h q hq))

theorem futurePayload_not_ryWires : ∀ B ∈ budgets, ∀ q ∈ futurePayload B, q ∉ ryWires := by
  have h : budgets.all (fun B => (futurePayload B).all notRY) = true := by decide +kernel
  intro B hB q hq
  exact (notRY_iff q).mp (List.all_eq_true.mp (List.all_eq_true.mp h B hB) q hq)

theorem exclusiveRoles_not_ryWires : ∀ q ∈ StairSchedule.exclusiveRoles, q ∉ ryWires := by
  have h : StairSchedule.exclusiveRoles.all notRY = true := by decide +kernel
  intro q hq; exact (notRY_iff q).mp (List.all_eq_true.mp h q hq)

theorem hosts_not_ryWires : ∀ B ∈ budgets, ∀ q ∈ hosts B, q ∉ ryWires := by
  have h : budgets.all (fun B => (hosts B).all notRY) = true := by decide +kernel
  intro B hB q hq
  exact (notRY_iff q).mp (List.all_eq_true.mp (List.all_eq_true.mp h B hB) q hq)

theorem poolHosts_not_ryWires : ∀ q ∈ StairV3Primitives.poolHosts, q ∉ ryWires := by
  have h : StairV3Primitives.poolHosts.all notRY = true := by decide +kernel
  intro q hq; exact (notRY_iff q).mp (List.all_eq_true.mp h q hq)

theorem archives_not_fieldR : ∀ (b : StockArchiveBanks.Bank) (i : Fin 16),
    StockArchiveBanks.siteAt b i ∉ fieldR := by
  have h : ∀ (b : StockArchiveBanks.Bank) (i : Fin 16),
      notFieldR (StockArchiveBanks.siteAt b i) = true := by decide +kernel
  intro b i; exact (notFieldR_iff _).mp (h b i)

theorem fieldR_disjoint_fieldY : ∀ q ∈ fieldR, q ∉ fieldY := by
  intro q hq hy
  have h1 := (mem_fieldR_iff q).mp hq
  have h2 := (mem_fieldY_iff q).mp hy
  simp only [Wire] at *; omega

theorem pullIn_agreeRY {a b : State} (h : AgreeRY a b) :
    AgreeRY (pullIn a) (pullIn b) := by
  refine ⟨h.1, fun q hq => ?_⟩
  change a.basis (fieldPlace q) = b.basis (fieldPlace q)
  apply h.2
  intro hmem
  have eq := fieldPlaceInv_fix_ryWires _ hmem
  rw [inv_fieldPlace] at eq
  exact hq (eq ▸ hmem)

theorem pullOut_agreeRY {a b : State} (h : AgreeRY a b) :
    AgreeRY (pullOut a) (pullOut b) := by
  refine ⟨h.1, fun q hq => ?_⟩
  change a.basis (fieldPlaceInv q) = b.basis (fieldPlaceInv q)
  apply h.2
  intro hmem
  have eq := fieldPlace_fix_ryWires _ hmem
  rw [fieldPlace_inv] at eq
  exact hq (eq ▸ hmem)

theorem pullIn_regValue_R (a : State) : regValue fieldR (pullIn a).basis = regValue fieldR a.basis :=
  regValue_congr _ _ _ (fun q hq => by
    change a.basis (fieldPlace q) = a.basis q
    rw [fieldPlace_fix_ryWires q ((mem_ryWires_iff q).mpr (Or.inl hq))])

theorem pullIn_regValue_Y (a : State) : regValue fieldY (pullIn a).basis = regValue fieldY a.basis :=
  regValue_congr _ _ _ (fun q hq => by
    change a.basis (fieldPlace q) = a.basis q
    rw [fieldPlace_fix_ryWires q ((mem_ryWires_iff q).mpr (Or.inr hq))])

theorem pullIn_oddRel {wR wY : Fp → Nat} {a b : State} (h : OddRel wR wY a b) :
    OddRel wR wY (pullIn a) (pullIn b) := by
  refine ⟨pullIn_agreeRY h.1, ?_, ?_⟩
  · intro X hX; rw [pullIn_regValue_R]; exact h.2.1 X (by rwa [pullIn_regValue_R] at hX)
  · intro Y hY; rw [pullIn_regValue_Y]; exact h.2.2 Y (by rwa [pullIn_regValue_Y] at hY)

theorem pullOut_oddRel {wR wY : Fp → Nat} {a b : State} (h : OddRel wR wY a b) :
    OddRel wR wY (pullOut a) (pullOut b) := by
  have rEq (s : State) : regValue fieldR (pullOut s).basis = regValue fieldR s.basis :=
    regValue_congr _ _ _ (fun q hq => by
      change s.basis (fieldPlaceInv q) = s.basis q
      rw [fieldPlaceInv_fix_ryWires q ((mem_ryWires_iff q).mpr (Or.inl hq))])
  have yEq (s : State) : regValue fieldY (pullOut s).basis = regValue fieldY s.basis :=
    regValue_congr _ _ _ (fun q hq => by
      change s.basis (fieldPlaceInv q) = s.basis q
      rw [fieldPlaceInv_fix_ryWires q ((mem_ryWires_iff q).mpr (Or.inr hq))])
  refine ⟨pullOut_agreeRY h.1, ?_, ?_⟩
  · intro X hX; rw [rEq]; exact h.2.1 X (by rwa [rEq] at hX)
  · intro Y hY; rw [yEq]; exact h.2.2 Y (by rwa [yEq] at hY)

theorem pullState_sig511_agreeRY {a b : State} (h : AgreeRY a b) :
    AgreeRY (pullState (OB5.sig 511) a) (pullState (OB5.sig 511) b) := by
  refine ⟨h.1, fun q hq => ?_⟩
  change a.basis (OB5.sig 511 q) = b.basis (OB5.sig 511 q)
  apply h.2
  intro hmem
  have eq := sig511_fix_ryWires _ hmem
  rw [OB5.sig_invol 511 (by decide)] at eq
  exact hq (eq ▸ hmem)

theorem pullState_sig511_regValue_R (a : State) :
    regValue fieldR (pullState (OB5.sig 511) a).basis = regValue fieldR a.basis :=
  regValue_congr _ _ _ (fun q hq => by
    change a.basis (OB5.sig 511 q) = a.basis q
    rw [sig511_fix_ryWires q ((mem_ryWires_iff q).mpr (Or.inl hq))])

theorem pullState_sig511_regValue_Y (a : State) :
    regValue fieldY (pullState (OB5.sig 511) a).basis = regValue fieldY a.basis :=
  regValue_congr _ _ _ (fun q hq => by
    change a.basis (OB5.sig 511 q) = a.basis q
    rw [sig511_fix_ryWires q ((mem_ryWires_iff q).mpr (Or.inr hq))])

theorem pullState_fieldMap_agreeRY {a b : State} (h : AgreeRY a b) :
    AgreeRY (pullState fieldMap a) (pullState fieldMap b) := by
  refine ⟨h.1, fun q hq => ?_⟩
  change a.basis (fieldMap q) = b.basis (fieldMap q)
  apply h.2
  intro hmem
  have eq := fieldMap_fix_ryWires _ hmem
  have qeq : fieldMap q = fieldMap (fieldMap q) := eq.symm
  exact hq ((fieldMap_injective qeq).symm ▸ hmem)

theorem pullState_fieldMap_regValue_R (a : State) :
    regValue fieldR (pullState fieldMap a).basis = regValue fieldR a.basis :=
  regValue_congr _ _ _ (fun q hq => by
    change a.basis (fieldMap q) = a.basis q
    rw [fieldMap_fix_ryWires q ((mem_ryWires_iff q).mpr (Or.inl hq))])

theorem pullState_fieldMap_regValue_Y (a : State) :
    regValue fieldY (pullState fieldMap a).basis = regValue fieldY a.basis :=
  regValue_congr _ _ _ (fun q hq => by
    change a.basis (fieldMap q) = a.basis q
    rw [fieldMap_fix_ryWires q ((mem_ryWires_iff q).mpr (Or.inr hq))])

/-! ### `ryWires`-disjointness of all shared / segment / glue programs -/

theorem disjoint_ryWires_of_allSites {P : Program} (h : StairWireCheck.allSites notRY P = true) :
    ∀ q ∈ wires P, q ∉ ryWires :=
  fun q hq => (notRY_iff q).mp (StairWireCheck.allSites_sound notRY P h q hq)

theorem disjoint_ryWires_append {A B : Program}
    (hA : ∀ q ∈ wires A, q ∉ ryWires) (hB : ∀ q ∈ wires B, q ∉ ryWires) :
    ∀ q ∈ wires (A ++ B), q ∉ ryWires := by
  intro q hq
  rw [wires_append, Finset.mem_union] at hq
  exact hq.elim (hA q) (hB q)

theorem disjoint_ryWires_rename {f : Wire → Wire} (inj : Function.Injective f)
    (fix : ∀ q ∈ ryWires, f q = q) {P : Program} (hP : ∀ q ∈ wires P, q ∉ ryWires) :
    ∀ q ∈ wires (renameProgram f P), q ∉ ryWires := by
  intro q hq hmem
  rw [renameProgram_support] at hq
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
  have eq : f (f r) = f r := fix (f r) hmem
  exact hP r hr ((inj eq) ▸ hmem)

theorem disjoint_ryWires_liftF {P : Program} (hP : ∀ q ∈ wires P, q ∉ ryWires) :
    ∀ q ∈ wires (liftF P), q ∉ ryWires := by
  rw [show liftF P = renameProgram ExteriorPorts.fieldEquiv P from ExteriorPorts.placedShape P]
  exact disjoint_ryWires_rename ExteriorPorts.fieldEquiv.injective fieldPlace_fix_ryWires hP

theorem disjoint_ryWires_fieldRename {P : Program} (hP : ∀ q ∈ wires P, q ∉ ryWires) :
    ∀ q ∈ wires (StairSchedule.fieldRename P), q ∉ ryWires := by
  rw [fieldRename_eq]
  exact disjoint_ryWires_rename fieldMap_injective fieldMap_fix_ryWires hP

theorem rowSitesL_notRY (B : Nat) (hB : B ∈ budgets) :
    ∀ q ∈ StairPhysicalPrimitives.rowSitesL B, q ∉ ryWires := by
  have ok : budgets.all (fun B => (StairPhysicalPrimitives.rowSitesL B).all notRY) = true := by
    decide +kernel
  intro q hq
  exact (notRY_iff q).mp (List.all_eq_true.mp (List.all_eq_true.mp ok B hB) q hq)

theorem of_rowSitesL {B : Nat} (hB : B ∈ budgets) {P : Program}
    (sub : ∀ q ∈ wires P, q ∈ StairPhysicalPrimitives.rowSitesL B) :
    ∀ q ∈ wires P, q ∉ ryWires :=
  fun q hq => rowSitesL_notRY B hB q (sub q hq)

theorem clearProgram_notRY : ∀ q ∈ wires FourScratchWindow.clearProgram, q ∉ ryWires :=
  disjoint_ryWires_of_allSites (by decide +kernel)

theorem unprefix_notRY : ∀ q ∈ wires FourScratchWindow.unprefix, q ∉ ryWires :=
  disjoint_ryWires_of_allSites (by decide +kernel)

theorem paritySetup_notRY : ∀ q ∈ wires StairSchedule.paritySetup, q ∉ ryWires :=
  disjoint_ryWires_of_allSites (by decide +kernel)

theorem hostedX_notRY : ∀ q ∈ wires StairSchedule.hostedX, q ∉ ryWires :=
  disjoint_ryWires_of_allSites (by decide +kernel)

theorem forwardSites_notRY : ∀ q ∈ StairTerminalV3.forwardSites, q ∉ ryWires := by
  have h : StairTerminalV3.forwardSites.all notRY = true := by decide +kernel
  intro q hq; exact (notRY_iff q).mp (List.all_eq_true.mp h q hq)

theorem reverseSites_notRY : ∀ q ∈ StairTerminalV3.reverseSites, q ∉ ryWires := by
  have h : StairTerminalV3.reverseSites.all notRY = true := by decide +kernel
  intro q hq; exact (notRY_iff q).mp (List.all_eq_true.mp h q hq)

theorem forwardSeg_notRY (B B' a b : Nat) (hB : B ∈ budgets) (hB' : B' ∈ budgets)
    (ha : a = startFor B) (hb : b = endFor B)
    (ho : ∀ q ∈ wires (checkpointPrimitives.orient b), q ∉ ryWires)
    (hp : ∀ q ∈ wires (renameProgram (OB5.sig b) (Rolling1588.Integer.packFirst base true b)), q ∉ ryWires) :
    ∀ q ∈ wires (StairSchedule.forwardSegment checkpointPrimitives B B' a b), q ∉ ryWires := by
  subst ha; subst hb
  exact disjoint_ryWires_append
    (disjoint_ryWires_append
      (disjoint_ryWires_append
        (disjoint_ryWires_append
          (disjoint_ryWires_append
            (of_rowSitesL hB (StairPhysicalPrimitives.unpack_rows B hB))
            (of_rowSitesL hB (StairPhysicalPrimitives.tickForward_rows B hB)))
          (of_rowSitesL hB (StairPhysicalPrimitives.middleForward_rows B hB)))
        ho)
      hp)
    (of_rowSitesL hB' (StairPhysicalPrimitives.pack_rows B' hB'))

theorem reverseSeg_notRY (B B' a b : Nat) (hB : B ∈ budgets) (hB' : B' ∈ budgets)
    (ha : a = startFor B) (hb : b = endFor B)
    (hrev : StairPhysicalPrimitivesFix505.reverseEnd B = b)
    (ho : ∀ q ∈ wires (checkpointPrimitives.orientR b), q ∉ ryWires)
    (hu : ∀ q ∈ wires (renameProgram (OB5.sig b) (Rolling1588.unpackAtTick true b)), q ∉ ryWires) :
    ∀ q ∈ wires (StairSchedule.reverseSegment checkpointPrimitives B B' a b), q ∉ ryWires := by
  subst ha; subst hb
  exact disjoint_ryWires_append
    (disjoint_ryWires_append
      (disjoint_ryWires_append
        (disjoint_ryWires_append
          (disjoint_ryWires_append
            (of_rowSitesL hB' (StairPhysicalPrimitives.unpack_rows B' hB'))
            hu)
          ho)
        (of_rowSitesL hB (hrev ▸ StairPhysicalPrimitivesFix505.middleReverseFix_rows B hB)))
      (of_rowSitesL hB (StairPhysicalPrimitives.tickReverse_rows B hB)))
    (of_rowSitesL hB (StairPhysicalPrimitives.pack_rows B hB))

theorem forward425_notRY : ∀ q ∈ wires (StairSchedule.forwardSegment cp 87 62 425 450), q ∉ ryWires :=
  forwardSeg_notRY 87 62 425 450 (by decide) (by decide) rfl rfl
    (disjoint_ryWires_of_allSites (by decide +kernel)) (disjoint_ryWires_of_allSites (by decide +kernel))

theorem forward450_notRY : ∀ q ∈ wires (StairSchedule.forwardSegment cp 62 47 450 465), q ∉ ryWires :=
  forwardSeg_notRY 62 47 450 465 (by decide) (by decide) rfl rfl
    (disjoint_ryWires_of_allSites (by decide +kernel)) (disjoint_ryWires_of_allSites (by decide +kernel))

theorem forward465_notRY : ∀ q ∈ wires (StairSchedule.forwardSegment cp 47 32 465 480), q ∉ ryWires :=
  forwardSeg_notRY 47 32 465 480 (by decide) (by decide) rfl rfl
    (disjoint_ryWires_of_allSites (by decide +kernel)) (disjoint_ryWires_of_allSites (by decide +kernel))

theorem forward480_notRY : ∀ q ∈ wires (StairSchedule.forwardSegment cp 32 22 480 490), q ∉ ryWires :=
  forwardSeg_notRY 32 22 480 490 (by decide) (by decide) rfl rfl
    (disjoint_ryWires_of_allSites (by decide +kernel)) (disjoint_ryWires_of_allSites (by decide +kernel))

theorem forward490_notRY : ∀ q ∈ wires (StairSchedule.forwardSegment cp 22 12 490 500), q ∉ ryWires :=
  forwardSeg_notRY 22 12 490 500 (by decide) (by decide) rfl rfl
    (disjoint_ryWires_of_allSites (by decide +kernel)) (disjoint_ryWires_of_allSites (by decide +kernel))

theorem reverse425_notRY : ∀ q ∈ wires (StairSchedule.reverseSegment cp 87 62 425 450), q ∉ ryWires :=
  reverseSeg_notRY 87 62 425 450 (by decide) (by decide) rfl rfl rfl
    (disjoint_ryWires_of_allSites (by decide +kernel)) (disjoint_ryWires_of_allSites (by decide +kernel))

theorem reverse450_notRY : ∀ q ∈ wires (StairSchedule.reverseSegment cp 62 47 450 465), q ∉ ryWires :=
  reverseSeg_notRY 62 47 450 465 (by decide) (by decide) rfl rfl rfl
    (disjoint_ryWires_of_allSites (by decide +kernel)) (disjoint_ryWires_of_allSites (by decide +kernel))

theorem reverse465_notRY : ∀ q ∈ wires (StairSchedule.reverseSegment cp 47 32 465 480), q ∉ ryWires :=
  reverseSeg_notRY 47 32 465 480 (by decide) (by decide) rfl rfl rfl
    (disjoint_ryWires_of_allSites (by decide +kernel)) (disjoint_ryWires_of_allSites (by decide +kernel))

theorem reverse480_notRY : ∀ q ∈ wires (StairSchedule.reverseSegment cp 32 22 480 490), q ∉ ryWires :=
  reverseSeg_notRY 32 22 480 490 (by decide) (by decide) rfl rfl rfl
    (disjoint_ryWires_of_allSites (by decide +kernel)) (disjoint_ryWires_of_allSites (by decide +kernel))

theorem reverse490_notRY : ∀ q ∈ wires (StairSchedule.reverseSegment cp 22 12 490 500), q ∉ ryWires :=
  reverseSeg_notRY 22 12 490 500 (by decide) (by decide) rfl rfl rfl
    (disjoint_ryWires_of_allSites (by decide +kernel)) (disjoint_ryWires_of_allSites (by decide +kernel))

theorem forwardLast_notRY : ∀ q ∈ wires (StairSchedule.forwardLast cp), q ∉ ryWires := by
  have term : ∀ q ∈ wires cp.forwardTerminal, q ∉ ryWires := fun q hq =>
    forwardSites_notRY q (List.mem_toFinset.mp (StairTerminalV3.forwardTerminalV3_wires hq))
  exact disjoint_ryWires_append
    (disjoint_ryWires_append
      (disjoint_ryWires_append
        (of_rowSitesL (B := 12) (by decide) (StairPhysicalPrimitives.unpack_rows 12 (by decide)))
        (of_rowSitesL (B := 12) (by decide) (StairPhysicalPrimitives.tickForward_rows 12 (by decide))))
      (of_rowSitesL (B := 12) (by decide) (StairPhysicalPrimitives.middleForward_rows 12 (by decide))))
    term

theorem reverseLast_notRY : ∀ q ∈ wires (StairSchedule.reverseLast cp), q ∉ ryWires := by
  have term : ∀ q ∈ wires cp.reverseTerminal, q ∉ ryWires := fun q hq =>
    reverseSites_notRY q (List.mem_toFinset.mp (StairTerminalV3.reverseTerminalV3_wires hq))
  exact disjoint_ryWires_append
    (disjoint_ryWires_append
      (disjoint_ryWires_append
        term
        (of_rowSitesL (B := 12) (by decide) (StairPhysicalPrimitivesFix505.middleReverseFix_rows 12 (by decide))))
      (of_rowSitesL (B := 12) (by decide) (StairPhysicalPrimitives.tickReverse_rows 12 (by decide))))
    (of_rowSitesL (B := 12) (by decide) (StairPhysicalPrimitives.pack_rows 12 (by decide)))

theorem firstUnpack_notFieldR :
    ∀ q ∈ wires (renameProgram Rolling1588Lifetime.phaseHost cp.firstUnpack), q ∉ fieldR := by
  have raw : ∀ q ∈ wires cp.firstUnpack, q ∉ fieldR := by
    have h4 : (StairPhysicalPrimitives.rowSitesL 87).all (fun q => notFieldR (phaseRelabel q)) = true := by decide +kernel
    have hrows : ∀ q ∈ wires (renameProgram phaseRelabel (StairPhysicalPrimitives.unpack 87)), q ∉ fieldR := by
      intro q hq
      rw [renameProgram_support] at hq
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      exact (notFieldR_iff _).mp (List.all_eq_true.mp h4 w (StairPhysicalPrimitives.unpack_rows 87 (by decide) w hw))
    have hrest : ∀ q ∈ wires StairPhysicalPhase.phaseBReturn, q ∉ fieldR := by
      have h : StairWireCheck.allSites notFieldR StairPhysicalPhase.phaseBReturn = true := by decide +kernel
      exact fun q hq => (notFieldR_iff q).mp (StairWireCheck.allSites_sound notFieldR _ h q hq)
    have hunp : ∀ q ∈ wires (renameProgram (OB5.sig 425) (Rolling1588.unpackAtTick true 425)), q ∉ fieldR := by
      have h : StairWireCheck.allSites notFieldR (renameProgram (OB5.sig 425) (Rolling1588.unpackAtTick true 425)) = true := by decide +kernel
      exact fun q hq => (notFieldR_iff q).mp (StairWireCheck.allSites_sound notFieldR _ h q hq)
    have hori : ∀ q ∈ wires (renameProgram StairV3Primitives.xRelabel (StairV3Primitives.orient 425)), q ∉ fieldR := by
      have h : StairWireCheck.allSites notFieldR (renameProgram StairV3Primitives.xRelabel (StairV3Primitives.orient 425)) = true := by decide +kernel
      exact fun q hq => (notFieldR_iff q).mp (StairWireCheck.allSites_sound notFieldR _ h q hq)
    intro q hq
    simp only [cp, checkpointPrimitives, StairV3Primitives.primitives, StairV3Primitives.firstUnpack,
      wires_append, Finset.mem_union] at hq
    rcases hq with ((h | h) | h) | h
    · exact hrows q h
    · exact hrest q h
    · exact hunp q h
    · exact hori q h
  intro q hq hfr
  rw [renameProgram_support] at hq
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
  have eq : Rolling1588Lifetime.phaseHost (Rolling1588Lifetime.phaseHost w) =
      Rolling1588Lifetime.phaseHost w := phaseHost_fix_fieldR _ hfr
  exact raw w hw ((Rolling1588Lifetime.phaseHost.injective eq) ▸ hfr)

theorem reverse_notFieldR (d : Bool) (n i : Nat) (lo : 1 ≤ i) (hi : i + n ≤ 506)
    (q : Wire) (hq : q ∈ wires (Rolling1588.reverse d i n)) : q ∉ fieldR :=
  fieldR_disjoint_pool q (List.mem_toFinset.mp (StairPacket.PartialSites.pool_old d i n lo (by omega) hq))

theorem mulRawTail_notFieldR (k : Nat) :
    ∀ q ∈ wires (renameProgram Rolling1588Lifetime.phaseHost (Stair44Kernel.mulRawTail k)), q ∉ fieldR := by
  have first_fix : ∀ q ∈ fieldR, Stair44WalkMap.first q = q := by
    have h : fieldR.all (fun q => decide (Stair44WalkMap.first q = q)) = true := by decide +kernel
    intro q hq; exact of_decide_eq_true (List.all_eq_true.mp h q hq)
  have rest_fix : ∀ q ∈ fieldR, Stair44WalkMap.rest q = q := by
    have h : fieldR.all (fun q => decide (Stair44WalkMap.rest q = q)) = true := by decide +kernel
    intro q hq; exact of_decide_eq_true (List.all_eq_true.mp h q hq)
  have rawX_x1N : ∀ q ∈ wires (renameProgram Stair44Kernel.rawX (ParityXExitInverse23Kernel.x1N k)), q ∉ fieldR := by
    have pi_fix : ∀ q ∈ fieldR, ParityXExitInverse23Kernel.pi q = q := fun q hq =>
      ParityXExitInverse23Kernel.pi_out q (fun hp => fieldR_disjoint_pool q hp hq)
    have rawX_fix : ∀ q ∈ fieldR, Stair44Kernel.rawX q = q := by
      have h : fieldR.all (fun q => decide (Stair44Kernel.rawX q = q)) = true := by decide +kernel
      intro q hq; exact of_decide_eq_true (List.all_eq_true.mp h q hq)
    have tSites_notR : ∀ w ∈ StairSiteEasy.tSites base (base 2400), w ∉ fieldR := by
      have h : (StairSiteEasy.tSites base (base 2400)).all notFieldR = true := by decide +kernel
      intro w hw; exact (notFieldR_iff w).mp (List.all_eq_true.mp h w hw)
    intro q hq hfr
    rw [renameProgram_support] at hq
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hq
    have hv_fr : v ∈ fieldR := (Stair44Kernel.rawX.injective (rawX_fix _ hfr)) ▸ hfr
    have hv1 := ParityXExitInverse23Kernel.x1N_sub k hv
    rw [ParityXExitInverse23Kernel.x1, renameProgram_support] at hv1
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv1
    have hw_fr : w ∈ fieldR := (ParityXExitInverse23Kernel.pi.injective (pi_fix _ hv_fr)) ▸ hv_fr
    have hw1 := StairSiteEasy.exitMerge_tight base (base 2400) k (ParityXExit.programAll_wires base (base 2400) k hw)
    exact tSites_notR w (List.mem_toFinset.mp hw1) hw_fr
  have bwd : ∀ q ∈ wires (Stair44WalkRun.backward true 409), q ∉ fieldR := by
    intro q hq hfr
    unfold Stair44WalkRun.backward at hq
    rw [wires_append, Finset.mem_union] at hq
    rcases hq with h1 | h2
    · rw [renameProgram_support] at h1
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h1
      have eq := rest_fix _ hfr
      exact reverse_notFieldR true 409 16 (by decide) (by decide) w hw
        ((Stair44WalkMap.rest.injective eq) ▸ hfr)
    · rw [renameProgram_support] at h2
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h2
      have eq := first_fix _ hfr
      exact reverse_notFieldR true 15 1 (by decide) (by decide) w hw
        ((Stair44WalkMap.first.injective eq) ▸ hfr)
  intro q hq hfr
  rw [renameProgram_support] at hq
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
  have hw_fr : w ∈ fieldR := (Rolling1588Lifetime.phaseHost.injective (phaseHost_fix_fieldR _ hfr)) ▸ hfr
  unfold Stair44Kernel.mulRawTail at hw
  rw [wires_append, Finset.mem_union] at hw
  exact hw.elim (fun h => bwd w h hw_fr) (fun h => rawX_x1N w h hw_fr)

/-! ## Section 2: `spliceRY`, `CutFrame`, `EncodedFieldFrame`, and boundary helpers -/

/-- Replace `s`'s bits on `ryWires = fieldR ++ fieldY` with `a`'s bits (keeping `s`'s phase and outside bits). -/
def spliceRY (a s : State) : State :=
  ⟨s.phase, fun q => if q ∈ ryWires then a.basis q else s.basis q⟩

theorem spliceRY_agreeRY (a s : State) (hph : a.phase = s.phase) : AgreeRY (spliceRY a s) s :=
  ⟨rfl, fun q hq => by simp only [spliceRY, hq, if_false]⟩

theorem spliceRY_regValue_R (a s : State) :
    regValue fieldR (spliceRY a s).basis = regValue fieldR a.basis :=
  regValue_congr _ _ _ (fun q hq => by
    simp only [spliceRY, (mem_ryWires_iff q).mpr (Or.inl hq), if_true])

theorem spliceRY_regValue_Y (a s : State) :
    regValue fieldY (spliceRY a s).basis = regValue fieldY a.basis :=
  regValue_congr _ _ _ (fun q hq => by
    simp only [spliceRY, (mem_ryWires_iff q).mpr (Or.inr hq), if_true])

theorem pullState_sig511_spliceRY (a s : State) :
    pullState (OB5.sig 511) (spliceRY a s) = spliceRY (pullState (OB5.sig 511) a) (pullState (OB5.sig 511) s) := by
  apply State.extensionality
  · rfl
  funext q
  change (if OB5.sig 511 q ∈ ryWires then a.basis (OB5.sig 511 q) else s.basis (OB5.sig 511 q)) =
    (if q ∈ ryWires then a.basis (OB5.sig 511 q) else s.basis (OB5.sig 511 q))
  by_cases hq : q ∈ ryWires
  · rw [if_pos hq, sig511_fix_ryWires q hq, if_pos hq]
  · have hq' : OB5.sig 511 q ∉ ryWires := fun hm => by
      have eq := sig511_fix_ryWires _ hm
      rw [OB5.sig_invol 511 (by decide)] at eq
      exact hq (eq ▸ hm)
    rw [if_neg hq, if_neg hq']

theorem allEncode_notRY (isA : Bool) :
    ∀ q ∈ wires (Rolling1588.allEncode base isA 102), q ∉ ryWires := by
  have h : (wireBlock base 0 512 ++ wireBlock base 1028 512).all notRY = true := by decide +kernel
  intro q hq
  have hm := List.mem_toFinset.mp (Rolling1588.allEncode_history_support base isA 102 (by decide) hq)
  exact (notRY_iff q).mp (List.all_eq_true.mp h q hm)

theorem allEncodeCut_notRY (c : Nat) :
    ∀ q ∈ wires (Rolling1588.allEncodeCut base c 102), q ∉ ryWires := by
  intro q hq
  rw [Rolling1588.allEncodeCut_support_eq, ← Rolling1588.allEncode_support_eq base true 102] at hq
  exact allEncode_notRY true q hq

theorem run_disjoint_spliceRY (P : Program) (hP : ∀ q ∈ wires P, q ∉ ryWires)
    (a s : State) (m : List Bool) :
    run P m (spliceRY a s) = spliceRY a (run P m s) := by
  have inc := Arithmetic.run_local_increment P (spliceRY a s) s m
    (fun q hq => by simp only [spliceRY, hP q hq, if_false])
  have hph : (run P m (spliceRY a s)).phase = (spliceRY a (run P m s)).phase := by
    have h1 := inc.1
    change ((run P m (spliceRY a s)).phase ^^ s.phase) = ((run P m s).phase ^^ s.phase) at h1
    change (run P m (spliceRY a s)).phase = (run P m s).phase
    revert h1
    generalize (run P m (spliceRY a s)).phase = x
    generalize (run P m s).phase = y
    generalize s.phase = z
    cases x <;> cases y <;> cases z <;> decide
  apply State.extensionality _ _ hph
  funext q
  by_cases hmem : q ∈ ryWires
  · have hnot : q ∉ wires P := fun hw => hP q hw hmem
    rw [run_preserves_outside P m (spliceRY a s) q hnot]
    simp only [spliceRY, hmem, if_true]
  · change (run P m (spliceRY a s)).basis q = (if q ∈ ryWires then a.basis q else (run P m s).basis q)
    rw [if_neg hmem]
    by_cases hp : q ∈ wires P
    · exact inc.2 q hp
    · rw [run_preserves_outside P m (spliceRY a s) q hp, run_preserves_outside P m s q hp]
      simp only [spliceRY, hmem, if_false]

theorem cutFrame_spliceRY (wR wY : Fp → Nat) (c : Nat) (origin : BasisState) (X Y : Fp)
    (a s : State) (hcut : Rolling1588.CutFrame c origin X Y (pullState (OB5.sig 511) s))
    (hRa : regValue fieldR a.basis = wR X) (hYa : regValue fieldY a.basis = wY Y) :
    RouteA.Rolling1588.CutFrame wR wY c origin X Y (pullState (OB5.sig 511) (spliceRY a s)) := by
  obtain ⟨raw, hph, hpair, henc⟩ := hcut
  refine ⟨spliceRY (pullState (OB5.sig 511) a) raw, hph, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · change regValue fieldR (spliceRY (pullState (OB5.sig 511) a) raw).basis = wR X
      rw [spliceRY_regValue_R, pullState_sig511_regValue_R]; exact hRa
    · change regValue fieldY (spliceRY (pullState (OB5.sig 511) a) raw).basis = wY Y
      rw [spliceRY_regValue_Y, pullState_sig511_regValue_Y]; exact hYa
    · intro q hnr hny
      have hnot : q ∉ ryWires := fun hm => ((mem_ryWires_iff q).mp hm).elim hnr hny
      simp only [spliceRY, hnot, if_false]
      exact hpair.2.2 q hnr hny
  · rw [pullState_sig511_spliceRY, henc, run_disjoint_spliceRY _ (allEncodeCut_notRY c)]

theorem cutFrame_values (wR wY : Fp → Nat) (c : Nat) (origin : BasisState) (X Y : Fp) (t : State)
    (hcut : RouteA.Rolling1588.CutFrame wR wY c origin X Y t) :
    regValue fieldR t.basis = wR X ∧ regValue fieldY t.basis = wY Y := by
  obtain ⟨raw, _, hpair, henc⟩ := hcut
  rw [henc]
  constructor
  · exact (regValue_congr _ _ _ (fun q hq => run_preserves_outside _ [] raw q
      (fun hw => allEncodeCut_notRY c q hw ((mem_ryWires_iff q).mpr (Or.inl hq))))).trans hpair.1
  · exact (regValue_congr _ _ _ (fun q hq => run_preserves_outside _ [] raw q
      (fun hw => allEncodeCut_notRY c q hw ((mem_ryWires_iff q).mpr (Or.inr hq))))).trans hpair.2.1

theorem cutFrame_std_values (c : Nat) (origin : BasisState) (X Y : Fp) (t : State)
    (hcut : Rolling1588.CutFrame c origin X Y t) :
    regValue fieldR t.basis = centerWord X ∧ regValue fieldY t.basis = centerWord Y :=
  cutFrame_values centerWord centerWord c origin X Y t hcut

theorem cutFrame_agreeRY (wR wY : Fp → Nat) (c : Nat) (origin : BasisState) (X1 Y1 X2 Y2 : Fp)
    (t1 t2 : State) (hph : t1.phase = t2.phase)
    (h1 : RouteA.Rolling1588.CutFrame wR wY c origin X1 Y1 t1)
    (h2 : Rolling1588.CutFrame c origin X2 Y2 t2) :
    AgreeRY t1 t2 := by
  obtain ⟨raw1, hp1, hf1, he1⟩ := h1
  obtain ⟨raw2, hp2, hf2, he2⟩ := h2
  have hraw : AgreeRY raw1 raw2 := by
    refine ⟨hp1.trans (hph.trans hp2.symm), fun q hq => ?_⟩
    have hnr : q ∉ fieldR := fun h => hq ((mem_ryWires_iff q).mpr (Or.inl h))
    have hny : q ∉ fieldY := fun h => hq ((mem_ryWires_iff q).mpr (Or.inr h))
    exact (hf1.2.2 q hnr hny).trans (hf2.2.2 q hnr hny).symm
  rw [he1, he2]
  exact agreeRY_disjoint _ (allEncodeCut_notRY c) hraw []

theorem encodedFieldFrame_spliceRY (wR wY : Fp → Nat) (isA : Bool) (origin : BasisState)
    (X Y : Fp) (a s : State)
    (hin : Rolling1588Frame.EncodedFieldFrame isA origin X Y s)
    (hRa : regValue fieldR a.basis = wR X) (hYa : regValue fieldY a.basis = wY Y) :
    JointOdd1588.EncodedFieldFrameOdd wR wY isA origin X Y (spliceRY a s) := by
  obtain ⟨raw, hph, hpair, henc⟩ := hin
  refine ⟨spliceRY (pullState (OB5.sig 511) a) raw, hph, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · change regValue fieldR (spliceRY (pullState (OB5.sig 511) a) raw).basis = wR X
      rw [spliceRY_regValue_R, pullState_sig511_regValue_R]; exact hRa
    · change regValue fieldY (spliceRY (pullState (OB5.sig 511) a) raw).basis = wY Y
      rw [spliceRY_regValue_Y, pullState_sig511_regValue_Y]; exact hYa
    · intro q hnr hny
      have hnot : q ∉ ryWires := fun hm => ((mem_ryWires_iff q).mp hm).elim hnr hny
      simp only [spliceRY, hnot, if_false]
      exact hpair.2.2 q hnr hny
  · rw [pullState_sig511_spliceRY, henc, run_disjoint_spliceRY _ (allEncode_notRY isA)]

theorem encodedFieldFrameOdd_values (wR wY : Fp → Nat) (isA : Bool) (origin : BasisState)
    (X Y : Fp) (s : State) (h : JointOdd1588.EncodedFieldFrameOdd wR wY isA origin X Y s) :
    regValue fieldR s.basis = wR X ∧ regValue fieldY s.basis = wY Y := by
  obtain ⟨raw, _, hpair, henc⟩ := h
  constructor
  · rw [← pullState_sig511_regValue_R, henc]
    exact (regValue_congr _ _ _ (fun q hq => run_preserves_outside _ [] raw q
      (fun hw => allEncode_notRY isA q hw ((mem_ryWires_iff q).mpr (Or.inl hq))))).trans hpair.1
  · rw [← pullState_sig511_regValue_Y, henc]
    exact (regValue_congr _ _ _ (fun q hq => run_preserves_outside _ [] raw q
      (fun hw => allEncode_notRY isA q hw ((mem_ryWires_iff q).mpr (Or.inr hq))))).trans hpair.2.1

theorem encodedFieldFrame_values (isA : Bool) (origin : BasisState)
    (X Y : Fp) (s : State) (h : Rolling1588Frame.EncodedFieldFrame isA origin X Y s) :
    regValue fieldR s.basis = centerWord X ∧ regValue fieldY s.basis = centerWord Y :=
  encodedFieldFrameOdd_values centerWord centerWord isA origin X Y s h

theorem encodedFieldFrame_agreeRY (wR wY : Fp → Nat) (isA : Bool) (origin : BasisState)
    (X1 Y1 X2 Y2 : Fp) (s1 s2 : State) (hph : s1.phase = s2.phase)
    (h1 : JointOdd1588.EncodedFieldFrameOdd wR wY isA origin X1 Y1 s1)
    (h2 : Rolling1588Frame.EncodedFieldFrame isA origin X2 Y2 s2) :
    AgreeRY s1 s2 := by
  obtain ⟨raw1, hp1, hf1, he1⟩ := h1
  obtain ⟨raw2, hp2, hf2, he2⟩ := h2
  have hraw : AgreeRY raw1 raw2 := by
    refine ⟨hp1.trans (hph.trans hp2.symm), fun q hq => ?_⟩
    have hnr : q ∉ fieldR := fun h => hq ((mem_ryWires_iff q).mpr (Or.inl h))
    have hny : q ∉ fieldY := fun h => hq ((mem_ryWires_iff q).mpr (Or.inr h))
    exact (hf1.2.2 q hnr hny).trans (hf2.2.2 q hnr hny).symm
  have hp : AgreeRY (pullState (OB5.sig 511) s1) (pullState (OB5.sig 511) s2) := by
    rw [he1, he2]
    exact agreeRY_disjoint _ (allEncode_notRY isA) hraw []
  have hu := pullState_sig511_agreeRY hp
  rwa [StairReplay.pullState_involutive (OB5.sig 511) (OB5.sig_invol 511 (by decide)),
       StairReplay.pullState_involutive (OB5.sig 511) (OB5.sig_invol 511 (by decide))] at hu


end ECDSAAdd.Entrant.OddStockLockstep

end

end
-- ==== end OddLockstepBase ====

-- ==== begin OddLockstepSteps ====
section

set_option autoImplicit false

section
