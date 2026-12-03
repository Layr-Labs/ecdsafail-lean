import ECDSAAdd.Submission.Entrant.MainW2A

namespace ECDSAAdd.Entrant.StairPacket.PrefixCache
open ECDSAAdd Arithmetic Challenge Baselines MappedCompressed Secp256k1 BalancedField DirectSkywalk OB5
open ECDSAAdd.Entrant StairConcreteAssembly Stair44Resources StairHostsSchedule Stair44Outer
open WindowParityCaller WindowFieldCosts SignLoanCore SignLoanCore_h31 W2A_Peephole W2A_Cert
open HeldAnd (Go Gk Gt Go_app Gk_app ren_app fr_app Sim)
open OneCtl (mrg)
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

def field (p : Program) := Gk (RFrb p)

theorem field_append (a b : Program) : field (a ++ b) = field a ++ field b := by
  simp only [field, RFrb, Gk_app, fr_app, ren_app]

/-- Extend the original decoder placement by four borrowed ports. -/
def decoderPort (i : Wire) : Wire :=
  match i with
  | 13 => 1046 | 14 => 1048 | 15 => 530 | 16 => 1556
  | _ => if i = 12 then signHost else prefixLoanPort i

def loanPort : Wire → Wire
  | 0 => 13 | 5 => 14 | 9 => 15 | 10 => 16 | q => q

def productPort (w : Wire) := [0, 5, 9, 10].contains w

def keepGate (i : Instr) : Program :=
  match i with
  | .measureX t _ _ =>
    if t == 10 then [.CX 2 (loanPort t)]
    else if productPort t then [] else [renameInstr loanPort i]
  | _ => [renameInstr loanPort i]

def reuseGate (i : Instr) : Program :=
  match i with
  | .CCX _ _ t => if productPort t then [] else [renameInstr loanPort i]
  | _ => [renameInstr loanPort i]

def keep := (prefixSignMode false).flatMap keepGate
def reuse := (prefixSignMode true).flatMap reuseGate

def producer := field (renameProgram decoderPort keep)
def consumer := field (renameProgram decoderPort reuse)
def oldProducer := field prefixParity
def oldConsumer := field (placedPrefix true)

def physPort (i : Wire) : Wire :=
  [4909,4887,4116,4888,4117,4911,4118,4890,4119,4914,4916,4919,4625,
   4889,4891,4629,5399][i]?.getD i

theorem decoder_map : ∀ i : Fin 17, HeldAnd.Fk (gFrb (decoderPort i)) = physPort i := by
  decide +kernel

theorem field_decoder (p : Program) (h : wires p ⊆ Finset.range 17) :
    field (renameProgram decoderPort p) = normalizeProgram (renameProgram physPort p) := by
  unfold field RFrb StairSchedule.fieldRename StairSchedule.parityRename
  rw [HeldAnd.Gk_eq]
  simp only [renameProgram_comp]
  apply congrArg normalizeProgram
  exact RouteA.Rolling1588.renameProgram_congr_on _ _ _ (fun q hq =>
    decoder_map ⟨q, Finset.mem_range.mp (h hq)⟩)

def physLoans : Finset Wire := {4889,4891,4629,5399}

theorem placed_decoders :
    producer = renameProgram physPort keep ∧ consumer = renameProgram physPort reuse ∧
    oldProducer = renameProgram physPort (prefixSignMode false) ∧
    oldConsumer = renameProgram physPort (prefixSignMode true) := by
  have e (b : Bool) : placedPrefix b = renameProgram decoderPort (prefixSignMode b) := by
    unfold placedPrefix
    apply RouteA.Rolling1588.renameProgram_congr_on
    have h : wires (prefixSignMode b) ⊆ Finset.range 13 := by cases b <;> decide +kernel
    intro q hq
    have hq' := Finset.mem_range.mp (h hq)
    interval_cases q <;> rfl
  change _ ∧ _ ∧ field (placedPrefix false) = _ ∧ _
  unfold producer consumer oldConsumer
  rw [e false, e true, field_decoder keep (by decide +kernel), field_decoder reuse (by decide +kernel),
    field_decoder _ (by decide +kernel), field_decoder _ (by decide +kernel)]
  decide +kernel

/-- The arithmetic program between the sign erase and sign bracket in a division row. -/
def dBody (N d first c : Nat) : Program :=
  StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop d)
    ((hostPlanSign N).group true d first (c + 1))
    (renameProgram (OB5.sig 511) (renameProgram (shifted (Placement5.pi first))
      (oddBasePacketTailSign d first)) ++
     renameProgram (OB5.sig 511) (groupsSign true d (first + 1) c))

def dBody0 : Program :=
  StairLoan.rebindMany (StairSchedule.exclusiveRoles.drop 13)
    ((hostPlanSign 62).group true 13 85 5)
    (renameProgram (OB5.sig 511) (renameProgram (shifted (Placement5.pi 85)) (oddBasePacketTailSign 13 85))) ++
  (oten1542Sign 86 true ++ oten1542Sign 88 true)

def dStart : Program :=
  TailB2.ArchiveSeg88.loadP ++ checkpointPrimitives.pack 62 ++
    renameProgram (MeasuredCodec5.label (History5.historyMap
      (StairPhysicalPrimitives.midSegmentMap (StairPhysicalPrimitives.segmentOf 426)) 425)) PackCutTrip.E138 ++
    signErasePay pay0Open ++ dBody0

def intoPay := CheckpointSignLoan.into signHost

def dMid (outPay : List Wire) (B N s f first hi : Nat) : Program :=
  intoPay outPay ++ cutRowOddPre B N s f first ++ intoPay (payRowOpen first hi)

def mMid (B N s f first hi : Nat) (inPay : List Wire) : Program :=
  intoPay (payRowOpen first hi) ++ cutRowOddPkPost B N s f first ++ intoPay inPay

/-- Each pair contains the prefix before a producer and the transition up to its consumer. -/
def divPairs : List (Program × Program) :=
  [(dStart, dMid pay0Closed 62 47 450 465 90 92),
   (dBody 47 22 90 2, dMid (payRowClosed 92) 47 32 465 480 93 95),
   (dBody 32 30 93 2, dMid (payRowClosed 95) 32 22 480 490 96 97),
   (dBody 22 36 96 1, dMid (payRowClosed 97) 22 12 490 500 98 99)]

def divEnd := dBody 12 41 98 1 ++ signBracketPay (payRowClosed 99)

def mulPairs : List (Program × Program) :=
  [(signErasePay (payRowClosed 99) ++ AhOddSign 12 41 98 1, mMid 22 12 490 500 98 99 (payRowClosed 97)),
   (AhOddSign 22 36 96 1, mMid 32 22 480 490 96 97 (payRowClosed 95)),
   (AhOddSign 32 30 93 2, mMid 47 32 465 480 93 95 (payRowClosed 92)),
   (AhOddSign 47 22 90 2, mMid 62 47 450 465 90 92 pay0Closed)]

def mulEnd := (oten1542Sign 88 false ++ (oten1542Sign 86 false ++ AhOddSign 62 13 85 0)) ++
  signBracketPay pay0Open ++ checkpointPrimitives.unpack 62 ++ TailB2.ArchiveSeg88.restoreP

def chain (prod cons : Program) : List (Program × Program) → Program → Program
  | [], tail => field tail
  | (before, middle) :: rest, tail =>
      field before ++ (prod ++ (field middle ++ (cons ++ chain prod cons rest tail)))

def divC8 := chain producer consumer divPairs divEnd
def mulC8 := chain producer consumer mulPairs mulEnd

theorem division_original : Gk YDfB_Sign = chain oldProducer oldConsumer divPairs divEnd := by
  rw [YDfB_Sign_unfold]
  change field _ = _
  simp only [chain, divPairs, divEnd, dStart, dMid, dBody, dBody0, oldProducer,
    oldConsumer, cutRowOddSign, row0Field_Sign, rowTailDiv_Sign, signErasePay, signBracketPay,
    intoPay, field_append, List.append_assoc]

theorem multiplication_original : Gk XMf0_Sign = chain oldProducer oldConsumer mulPairs mulEnd := by
  rw [XMf0_Sign_unfold]
  change field _ = _
  simp only [chain, mulPairs, mulEnd, mMid, oldProducer, oldConsumer, cutRowOddPkSign,
    rowHeadMul_Sign, row0FieldMul_Sign, signErasePay, signBracketPay, intoPay, field_append, List.append_assoc]

def W1 (D : Program) (C : Point) (cx cy : Fp) :=
  Gt (HeldAnd.encA C) ++ Go (HeldAnd.preG cx cy) ++
    (Gk PortalCut.XDf_P4 ++ (mrg (KDp_h31.take 2429) 81 RKD_h31 ++ (PortalCut.A2.sdEdits SDa_h31 ++ D))) ++
    HeldAnd.Gd.take 1921

def Z2 (M : Program) (C : Point) (cx cy : Fp) :=
  HeldAnd.GR.drop (1194 + 1) ++
    (M ++ (PortalCut.A2.smEdits SMn_h31 ++ (mrg (KMHp_h31.drop 541) 2341 RKM_h31 ++ (PortalCut.A2.ktEdits ++ Gk OneCtl.YMf)))) ++
    Go (HeldAnd.postG cx cy) ++ Gt (HeldAnd.encB C)

def entryE44 : Entry := fun C => match C with
  | .zero => []
  | @WeierstrassCurve.Affine.Point.some _ _ _ cx cy hc =>
      W1 divC8 (.some hc) cx cy ++ (HeldAnd.M1 ++ (W2_Final cx ++ (HeldAnd.M2 ++ Z2 mulC8 (.some hc) cx cy)))

def boundsE44 : Bounds := ⟨2003695, 1444842, 1542, 72900000⟩

/-- The only extra wires allowed locally are the four loans. The caller discharges
their membership once, outside the decoder. -/
structure Delta (p q : Program) (t m g : Nat) : Prop where
  tof : toffoliCount p + t = toffoliCount q
  mcount : measurementCount p + m = measurementCount q
  slots : gateSlots p + g = gateSlots q
  valid : ∀ i ∈ p, i ∈ q ∨ instructionValid i
  scope : wires p ⊆ wires q ∪ physLoans

theorem Delta.refl (p : Program) : Delta p p 0 0 0 :=
  ⟨rfl, rfl, rfl, fun _ hi => Or.inl hi, Finset.subset_union_left⟩

theorem Delta.append {a a' b b' : Program} {ta ma ga tb mb gb : Nat}
    (A : Delta a a' ta ma ga) (B : Delta b b' tb mb gb) :
    Delta (a ++ b) (a' ++ b') (ta + tb) (ma + mb) (ga + gb) where
  tof := by have := A.tof; have := B.tof; simp only [toffoliCount_append]; omega
  mcount := by have := A.mcount; have := B.mcount; simp only [measurementCount_append]; omega
  slots := by have := A.slots; have := B.slots; simp only [gateSlots_append]; omega
  valid := by
    intro i h
    rcases List.mem_append.mp h with h | h
    · exact (A.valid i h).imp_left (List.mem_append_left _)
    · exact (B.valid i h).imp_left (List.mem_append_right _)
  scope := by
    rw [wires_append, wires_append]
    intro w hw
    rcases Finset.mem_union.mp hw with h | h
    · exact Finset.mem_union.mpr ((Finset.mem_union.mp (A.scope h)).imp_left (fun x => Finset.mem_union.mpr (Or.inl x)))
    · exact Finset.mem_union.mpr ((Finset.mem_union.mp (B.scope h)).imp_left (fun x => Finset.mem_union.mpr (Or.inr x)))

private instance (c : Correction) : Decidable (correctionValid c) := by
  cases c <;> unfold correctionValid <;> infer_instance

private instance (i : Instr) : Decidable (instructionValid i) := by
  cases i <;> unfold instructionValid <;> infer_instance

theorem decoder_delta : Delta producer oldProducer 0 4 8 ∧ Delta consumer oldConsumer 4 0 4 := by
  obtain ⟨kp, ru, op, oc⟩ := placed_decoders
  rw [kp, ru, op, oc]
  constructor <;> constructor <;> decide +kernel

theorem chain_delta (xs : List (Program × Program)) (tail : Program) :
    Delta (chain producer consumer xs tail) (chain oldProducer oldConsumer xs tail)
      (4 * xs.length) (4 * xs.length) (12 * xs.length) := by
  induction xs with
  | nil => exact Delta.refl _
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    have h := (Delta.refl (field a)).append
      (decoder_delta.1.append ((Delta.refl (field b)).append (decoder_delta.2.append ih)))
    simp only [chain, List.length_cons, Nat.mul_succ]
    convert h using 1 <;> omega

theorem div_delta : Delta divC8 (Gk YDfB_Sign) 16 16 48 :=
  division_original ▸ chain_delta divPairs divEnd

theorem mul_delta : Delta mulC8 (Gk XMf0_Sign) 16 16 48 :=
  multiplication_original ▸ chain_delta mulPairs mulEnd

theorem entry_delta {cx cy : Fp} (hc : curve.toAffine.Nonsingular cx cy) :
    Delta (entryE44 (.some hc)) (PortalCut.A2.entryP12 (.some hc)) 32 32 96 := by
  have r := Delta.refl
  have d : Delta (W1 divC8 (.some hc) cx cy) (PortalCut.A2.W1_P12 (.some hc) cx cy) 16 16 48 :=
    ((((r _).append (r _)).append ((r _).append ((r _).append ((r _).append div_delta)))).append (r _))
  have m : Delta (Z2 mulC8 (.some hc) cx cy) (PortalCut.A2.Z2_P12 (.some hc) cx cy) 16 16 48 :=
    ((((r _).append (mul_delta.append (r _))).append (r _)).append (r _))
  exact d.append ((r _).append ((r _).append ((r _).append m)))

theorem toffoli_bound (C : Point) : toffoliCount (entryE44 C) ≤ boundsE44.toffoli := by
  cases C with
  | zero => exact Nat.zero_le _
  | @some cx cy hc =>
    have h := (entry_delta hc).tof
    have b := PortalCut.A2.certificateP12.toffoli_le (.some hc)
    change _ ≤ 2003695
    change _ ≤ 2003727 at b
    omega

theorem measurement_bound (C : Point) : measurementCount (entryE44 C) ≤ boundsE44.measurements := by
  cases C with
  | zero => exact Nat.zero_le _
  | @some cx cy hc =>
    have h := (entry_delta hc).mcount
    have b := PortalCut.A2.certificateP12.measurements_le (.some hc)
    change _ ≤ 1444842
    change _ ≤ 1444874 at b
    omega

theorem slot_bound (C : Point) : gateSlots (entryE44 C) ≤ boundsE44.gateSlots := by
  cases C with
  | zero => exact Nat.zero_le _
  | @some cx cy hc =>
    have h := (entry_delta hc).slots
    have b := PortalCut.A2.certificateP12.gateSlots_le (.some hc)
    change _ ≤ 72900000 at b ⊢
    omega

theorem physical (C : Point) (i : Instr) (hi : i ∈ entryE44 C) : instructionValid i := by
  cases C with
  | zero => simp [entryE44] at hi
  | @some cx cy hc =>
    exact ((entry_delta hc).valid i hi).elim (PortalCut.A2.certificateP12.physical _ i) id

theorem rawWidthWitness :
    let p := AhOddSign 12 41 98 1
    p[1062]? = some (.CX 2077 530) ∧ p[1065]? = some (.CX 2078 1046) ∧
    p[1068]? = some (.CX 2079 1048) ∧ p[1349]? = some (.CCX 2321 1561 1556) := by decide +kernel

attribute [local irreducible] AhOddSign wires

theorem loan_support : physLoans ⊆ wires (field (AhOddSign 12 41 98 1)) := by
  obtain ⟨a,b,c,d⟩ := rawWidthWitness
  have lift (q : Wire) (hq : q ∈ wires (AhOddSign 12 41 98 1)) :
      HeldAnd.Fk (gFrb q) ∈ wires (field (AhOddSign 12 41 98 1)) := by
    rw [field, HeldAnd.wires_Gk, RFrb, StairSchedule.fieldRename, StairSchedule.parityRename]
    simp only [renameProgram_support]
    unfold gFrb
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
      (Finset.mem_image_of_mem _ hq)))
  intro w hw
  simp only [physLoans, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · rw [show (4889 : Wire) = HeldAnd.Fk (gFrb 1046) from (decoder_map 13).symm]
    exact lift 1046 (HeldAnd.mem_wires_of_mem (List.mem_of_getElem? b) (by decide))
  · rw [show (4891 : Wire) = HeldAnd.Fk (gFrb 1048) from (decoder_map 14).symm]
    exact lift 1048 (HeldAnd.mem_wires_of_mem (List.mem_of_getElem? c) (by decide))
  · rw [show (4629 : Wire) = HeldAnd.Fk (gFrb 530) from (decoder_map 15).symm]
    exact lift 530 (HeldAnd.mem_wires_of_mem (List.mem_of_getElem? a) (by decide))
  · rw [show (5399 : Wire) = HeldAnd.Fk (gFrb 1556) from (decoder_map 16).symm]
    exact lift 1556 (HeldAnd.mem_wires_of_mem (List.mem_of_getElem? d) (by decide))

theorem qubit_bound (C : Point) : qubits (entryE44 C) ≤ boundsE44.qubits := by
  cases C with
  | zero => exact PortalCut.A2.certificateP12.qubits_le .zero
  | @some cx cy hc =>
    let C : Point := .some hc
    have sub : wires (field (AhOddSign 12 41 98 1)) ⊆ wires (PortalCut.A2.entryP12 C) := by
      intro w hw
      change w ∈ wires (_ ++ (_ ++ (_ ++ (_ ++ PortalCut.A2.Z2_P12 _ _ _))))
      rw [PortalCut.A2.Z2_P12, multiplication_original]
      simp only [mulPairs, chain, field_append, wires_append, Finset.mem_union, hw, or_true, true_or]
    have h := (entry_delta hc).scope.trans (Finset.union_subset (Finset.Subset.refl _) (loan_support.trans sub))
    exact (Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl _) h)).trans
      (PortalCut.A2.certificateP12.qubits_le (.some hc))

section DecoderSemantics
open _root_.ECDSAAdd.Entrant.CodecBitSliceVerify (Cols get step corr target)

abbrev PhaseCols := List (Nat × Nat)

def profile (mask : Nat) : Program → Cols → PhaseCols × Cols
  | [], s => ([], s)
  | i :: p, s =>
    let next := step mask i s
    let (ph, out) := profile mask p next
    match i with
    | .measureX t c d => ((corr c next, get s t ^^^ corr d next) :: ph, out)
    | _ => (ph, out)

def readCols (s : Cols) (row : Nat) : BasisState := fun q => (get s q).testBit row

def phaseOut (row : Nat) : PhaseCols → List Bool → Bool → Bool
  | [], _, ph => ph
  | (a,b) :: ts, m, ph =>
    phaseOut row ts m.tail (ph ^^ (if m.headD false then b else a).testBit row)

theorem read_set (s : Cols) (t v row : Nat) (ht : t < s.length) :
    readCols (s.set t v) row = writeBit (readCols s row) t (v.testBit row) := by
  funext q
  rw [readCols, CodecBitSliceVerify.get_set _ _ _ ht]
  by_cases h : q = t
  · subst q; simp [writeBit]
  · simp [h, writeBit, readCols, Function.update_of_ne]

theorem read_corr (cs : List Correction) (s : Cols) (row : Nat) (ph : Bool) :
    correct cs ⟨ph, readCols s row⟩ =
      ⟨ph ^^ (corr cs s).testBit row, readCols s row⟩ := by
  induction cs generalizing ph with
  | nil => simp [correct, corr]
  | cons i cs ih =>
    cases i <;> simp only [correct, corr, ih, readCols, Nat.testBit_xor, Nat.testBit_and, Bool.xor_assoc]

theorem profile_run (mask row : Nat) (hm : mask.testBit row = true) (p : Program) (c : Cols)
    (ht : ∀ i ∈ p, target i < c.length) (m : List Bool) (ph : Bool) :
    run p m ⟨ph, readCols c row⟩ =
      ⟨phaseOut row (profile mask p c).1 m ph, readCols (profile mask p c).2 row⟩ := by
  induction p generalizing c m ph with
  | nil => rfl
  | cons i p ih =>
    have hi := ht i (.head _)
    have hb : ∀ j ∈ p, target j < (step mask i c).length := by
      intro j hj
      rw [CodecBitSliceVerify.length_step]
      exact ht j (.tail _ hj)
    cases i with
    | X t =>
      have h := ih (step mask (.X t) c) hb m ph
      simp only [step, read_set c t _ row hi, Nat.testBit_xor, hm, Bool.xor_true] at h
      exact h
    | CX a t =>
      have h := ih (step mask (.CX a t) c) hb m ph
      simp only [step, read_set c t _ row hi, Nat.testBit_xor] at h
      exact h
    | CCX a b t =>
      have h := ih (step mask (.CCX a b t) c) hb m ph
      simp only [step, read_set c t _ row hi, Nat.testBit_xor, Nat.testBit_and] at h
      exact h
    | measureX t c0 c1 =>
      simp only [run, measureAndCorrect, profile, step, phaseOut]
      have h := read_set c t 0 row hi
      rw [Nat.zero_testBit] at h
      rw [← h, read_corr]
      cases e : m.headD false <;>
        simp only [e, if_true, if_false, Bool.false_eq_true, Bool.false_and, Bool.true_and,
          Bool.xor_false, Nat.testBit_xor, ← Bool.xor_assoc, readCols] <;> apply ih _ hb

def dataPorts : List Wire := [1,2,3,4,6,7,8]
def scratchPorts : List Wire := [0,5,9,10]
def loanIndices : List Wire := [13,14,15,16]
def mask := CertificateBits.mask 7
def seed (sign idle : Bool) : Cols :=
  let v := CertificateBits.input 7
  [0,v 0,v 1,v 2,v 3,0,v 4,v 5,v 6,0,0,if idle then mask else 0,if sign then mask else 0,0,0,0,0]

def cacheCols := ((profile mask keep (seed false false)).2).drop 13
def fill (c : Cols) := (List.range 17).map fun i => if i < 13 then get c i else get cacheCols (i - 13)

/-- The seven data bits determine all four loan values. Port 11 and the sign may
change independently before the consuming decoder. -/
theorem decoder_truth (sign idle : Bool) :
    let c := seed sign idle
    let op := profile mask (prefixSignMode false) c
    let kp := profile mask keep c
    let oc := profile mask (prefixSignMode true) c
    let ru := profile mask reuse (fill c)
    kp.1 = [] ∧ op.1 = List.replicate 4 (0,0) ∧ kp.2 = fill op.2 ∧
    (∀ i ∈ dataPorts, get op.2 i = get c i) ∧
    (∀ i ∈ loanIndices, get op.2 i = 0) ∧ ru = oc := by
  cases sign <;> cases idle <;> decide +kernel

def word (s : State) := regValue dataPorts (s.basis ∘ physPort)
def input (s : State) := seed (s.basis (physPort 12)) (s.basis (physPort 11))

def Model (c : Cols) (r : Nat) (s : State) : Prop :=
  ∀ i : Fin 17, s.basis (physPort i) = readCols c r i

def Clean (ports : List Wire) (s : State) := ∀ i ∈ ports, s.basis (physPort i) = false

theorem word_lt (s : State) : word s < 128 := regValue_lt dataPorts _

theorem input_model (s : State) (hc : Clean scratchPorts s) (hl : Clean loanIndices s) :
    Model (input s) (word s) s := by
  have data (k : Fin 7) := StairCodec.regValue_getD_testBit dataPorts k 0
    (s.basis ∘ physPort) k.isLt
  have bit (k : Nat) := CertificateBits.input_bit 7 k (word s) (word_lt s)
  have one : mask.testBit (word s) = true := CertificateBits.mask_bit 7 _ (word_lt s)
  have cover : ∀ i : Fin 17, (∃ k : Fin 7, dataPorts.getD k 0 = i.val) ∨
      i.val ∈ scratchPorts ∨ i.val ∈ loanIndices ∨ i.val = 11 ∨ i.val = 12 := by decide
  have view (sg idl : Bool) :
      (∀ k : Fin 7, get (seed sg idl) (dataPorts.getD k 0) = CertificateBits.input 7 k) ∧
      (∀ q ∈ scratchPorts ++ loanIndices, get (seed sg idl) q = 0) ∧
      get (seed sg idl) 11 = (if idl then mask else 0) ∧
      get (seed sg idl) 12 = (if sg then mask else 0) := by
    cases sg <;> cases idl <;> decide +kernel
  have v := view (s.basis (physPort 12)) (s.basis (physPort 11))
  intro i
  unfold readCols input
  rcases cover i with ⟨k,hk⟩ | hs | hl' | he | he
  · rw [← hk, v.1, bit]; exact data k
  · rw [v.2.1 _ (List.mem_append_left _ hs), Nat.zero_testBit]; exact hc _ hs
  · rw [v.2.1 _ (List.mem_append_right _ hl'), Nat.zero_testBit]; exact hl _ hl'
  · rw [he, v.2.2.1]; cases s.basis (physPort 11) <;> simp [one]
  · rw [he, v.2.2.2]; cases s.basis (physPort 12) <;> simp [one]

theorem local_run (p : Program) (c : Cols) (r : Nat) (s : State) (m : List Bool)
    (hr : r < 128) (h : Model c r s) (hs : wires p ⊆ Finset.range 17)
    (ht : ∀ i ∈ p, target i < c.length) :
    let t := run (renameProgram physPort p) m s
    t.phase = phaseOut r (profile mask p c).1 m s.phase ∧
      Model (profile mask p c).2 r t := by
  have inj : ∀ a b : Fin 17, physPort a = physPort b → a = b := by decide +kernel
  have e := run_rename_pool physPort (Finset.range 17)
    (fun a ha b hb eq => congrArg Fin.val (inj ⟨a, Finset.mem_range.mp ha⟩ ⟨b, Finset.mem_range.mp hb⟩ eq))
    p hs m ⟨s.phase, readCols c r⟩ s rfl (fun q hq => (h ⟨q, Finset.mem_range.mp hq⟩).symm)
  rw [profile_run mask r (CertificateBits.mask_bit 7 r hr) p c ht] at e
  exact ⟨e.1, fun i => e.2 i (Finset.mem_range.mpr i.isLt)⟩

theorem get_fill (c : Cols) (i : Fin 17) : get (fill c) i =
    if i.val < 13 then get c i else get cacheCols (i.val - 13) := by
  simp [fill, _root_.ECDSAAdd.Entrant.CodecBitSliceVerify.get, i.isLt]

private theorem smallScope :
    wires keep ⊆ Finset.range 17 ∧ wires reuse ⊆ Finset.range 17 ∧
    wires (prefixSignMode false) ⊆ Finset.range 17 ∧ wires (prefixSignMode true) ⊆ Finset.range 17 := by decide +kernel

private theorem smallTarget :
    (∀ i ∈ keep, target i < 17) ∧ (∀ i ∈ reuse, target i < 17) ∧
    (∀ i ∈ prefixSignMode false, target i < 17) ∧ (∀ i ∈ prefixSignMode true, target i < 17) := by decide +kernel

def pool := (Finset.range 17).image physPort

private theorem loan_iff : ∀ i : Fin 17, physPort i ∈ physLoans ↔ 13 ≤ i.val := by decide +kernel

private theorem loan_in_pool : physLoans ⊆ pool := by decide +kernel

structure Parked (r : Nat) (new old : State) : Prop where
  ph : new.phase = old.phase
  off : ∀ w, w ∉ physLoans → new.basis w = old.basis w
  onLoan : ∀ i : Fin 17, 13 ≤ i.val → new.basis (physPort i) = readCols cacheCols r (i.val - 13)

theorem producer_run (s : State) (m : List Bool) (sc : Clean scratchPorts s) (lo : Clean loanIndices s) :
    let a := run producer m s
    let b := run oldProducer [] s
    Parked (word s) a b ∧ word b = word s ∧ Clean loanIndices b := by
  obtain ⟨kp, _, op, _⟩ := placed_decoders
  rw [kp,op]
  let c := input s
  let r := word s
  have truth := decoder_truth (s.basis (physPort 12)) (s.basis (physPort 11))
  have h := input_model s sc lo
  have K := local_run keep c r s m (word_lt s) h smallScope.1 smallTarget.1
  have O := local_run (prefixSignMode false) c r s [] (word_lt s) h smallScope.2.2.1 smallTarget.2.2.1
  obtain ⟨kph, ko⟩ := K
  obtain ⟨oph, oo⟩ := O
  change (profile mask keep c).1 = [] ∧ (profile mask (prefixSignMode false) c).1 = _ ∧
    (profile mask keep c).2 = fill (profile mask (prefixSignMode false) c).2 ∧ _ at truth
  rw [truth.1] at kph
  rw [truth.2.1] at oph
  simp [phaseOut,List.replicate_succ] at kph oph
  rw [truth.2.2.1] at ko
  have low (i : Fin 17) (hi : i.val < 13) := by
    have a := ko i
    rw [readCols, get_fill, if_pos hi] at a
    exact a.trans (oo i).symm
  refine ⟨⟨kph.trans oph.symm, ?_, ?_⟩, ?_, ?_⟩
  · intro w hw
    by_cases hp : w ∈ pool
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      exact low ⟨i,Finset.mem_range.mp hi⟩ (by
        have := (loan_iff ⟨i,Finset.mem_range.mp hi⟩).2
        by_contra! h'; exact hw (this h'))
    · exact (run_rename_pool_outside _ _ _ smallScope.1 _ _ _ hp).trans
        (run_rename_pool_outside _ _ _ smallScope.2.2.1 _ _ _ hp).symm
  · intro i hi
    have a := ko i
    simpa only [readCols, get_fill, if_neg (Nat.not_lt.mpr hi)] using a
  · apply regValue_congr
    intro q hq
    have bound : ∀ j ∈ dataPorts, j < 17 := by decide
    let i : Fin 17 := ⟨q,bound q hq⟩
    exact (oo i).trans ((congrArg (fun x : Nat => x.testBit r) (truth.2.2.2.1 q hq)).trans (h i).symm)
  · intro q hq
    have bound : ∀ j ∈ loanIndices, j < 17 := by decide
    exact (oo ⟨q,bound q hq⟩).trans ((congrArg (fun x : Nat => x.testBit r) (truth.2.2.2.2.1 q hq)).trans
      (Nat.zero_testBit _))

theorem Parked.across {r : Nat} {a b : State} (h : Parked r a b) (p : Program)
    (avoid : Disjoint (wires p) physLoans) (m : List Bool) :
    Parked r (run p m a) (run p m b) := by
  have localEq := run_measured_locality p (wires p) (Finset.Subset.refl _) a b m h.ph
    (fun w hw => h.off w (Finset.disjoint_left.mp avoid hw))
  refine ⟨localEq.1, ?_, ?_⟩
  · intro w hw
    by_cases inner : w ∈ wires p
    · exact localEq.2 w inner
    · rw [run_preserves_outside _ _ _ _ inner, run_preserves_outside _ _ _ _ inner, h.off w hw]
  · intro i hi
    rw [run_preserves_outside _ _ _ _ (Finset.disjoint_right.mp avoid ((loan_iff i).2 hi))]
    exact h.onLoan i hi

theorem consumer_run (a b : State) (m : List Bool) (h : Parked (word b) a b)
    (sc : Clean scratchPorts b) (lo : Clean loanIndices b) : run consumer m a = run oldConsumer m b := by
  rw [placed_decoders.2.1, placed_decoders.2.2.2]
  let c := input b
  let r := word b
  have seedB := input_model b sc lo
  have seedA : Model (fill c) r a := by
    intro i
    rw [readCols, get_fill]
    by_cases low : i.val < 13
    · rw [if_pos low, h.off _ (fun hm => (Nat.not_le.mpr low) ((loan_iff i).1 hm))]
      exact seedB i
    · rw [if_neg low]; exact h.onLoan i (Nat.le_of_not_lt low)
  have O := local_run (prefixSignMode true) c r b m (word_lt b) seedB smallScope.2.2.2 smallTarget.2.2.2
  have K := local_run reuse (fill c) r a m (word_lt b) seedA smallScope.2.1 (by
    simpa only [fill,List.length_map,List.length_range] using smallTarget.2.1)
  have truth := (decoder_truth (b.basis (physPort 12)) (b.basis (physPort 11))).2.2.2.2.2
  change profile mask reuse (fill c) = profile mask (prefixSignMode true) c at truth
  rw [truth, h.ph] at K
  apply State.extensionality
  · exact K.1.trans O.1.symm
  · funext w
    by_cases hp : w ∈ pool
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      exact (K.2 ⟨i,Finset.mem_range.mp hi⟩).trans (O.2 ⟨i,Finset.mem_range.mp hi⟩).symm
    · rw [run_rename_pool_outside _ _ _ smallScope.2.1 _ _ _ hp,
        run_rename_pool_outside _ _ _ smallScope.2.2.2 _ _ _ hp]
      exact h.off _ (fun hh => hp (loan_in_pool hh))

/-- Site obligations on unmodified programs. The last two concern the transition,
and can be proved independently of both decoder implementations. -/
structure Site (before middle : Program) : Prop where
  ready : ∀ s m, Clean scratchPorts (run before m s) ∧ Clean loanIndices (run before m s)
  away : Disjoint (wires middle) physLoans
  data : ∀ i ∈ dataPorts, physPort i ∉ HeldAnd.writes middle
  scratch : ∀ s m, Clean scratchPorts (run middle m s)

theorem site_run {before middle : Program} (site : Site before middle) :
    Sim (before ++ (producer ++ (middle ++ consumer)))
      (before ++ (oldProducer ++ (middle ++ oldConsumer))) := by
  intro s m
  let nb := measurementCount before
  let nm := measurementCount middle
  let r := m.drop nb
  let s₀ := run before (m.take nb) s
  let a := run producer [] s₀
  let b := run oldProducer [] s₀
  obtain ⟨ready, loans⟩ := site.ready s (m.take nb)
  obtain ⟨held, same, clean⟩ := producer_run s₀ [] ready loans
  let x := run middle (r.take nm) a
  let y := run middle (r.take nm) b
  have yd : word y = word s₀ := by
    apply Eq.trans _ same
    apply regValue_congr
    intro q hq
    exact HeldAnd.run_keep middle _ (site.data q hq) _ _
  have yh : Parked (word y) x y := yd.symm ▸ held.across middle site.away (r.take nm)
  have yl : Clean loanIndices y := by
    intro i hi
    have incl : ∀ j ∈ loanIndices, physPort j ∈ physLoans := by decide
    exact (run_preserves_outside _ _ _ _ (Finset.disjoint_right.mp site.away (incl i hi))).trans (clean i hi)
  have e := consumer_run x y (r.drop nm) yh (site.scratch _ _) yl
  have cOld : measurementCount oldProducer = 4 := by rw [placed_decoders.2.2.1]; decide +kernel
  have cNew : measurementCount producer = 0 := by rw [placed_decoders.1]; decide +kernel
  let head := m.take nb ++ List.replicate (nb - m.length) false
  have len : head.length = nb := by simp only [head,List.length_append,List.length_take,List.length_replicate]; omega
  have pre : run before head s = s₀ := HeldAnd.run_pad _ _ _ _
  refine ⟨head ++ (List.replicate 4 false ++ r), ?_⟩
  rw [run_append, run_append before, List.take_left' len, List.drop_left' len, pre]
  change run (producer ++ _) r s₀ = run (oldProducer ++ _) (List.replicate 4 false ++ r) s₀
  rw [run_append, run_append oldProducer, cNew, cOld, List.take_zero, List.drop_zero,
    List.take_left' (List.length_replicate ..), List.drop_left' (List.length_replicate ..)]
  rw [show run oldProducer (List.replicate 4 false) s₀ = b from HeldAnd.run_pad oldProducer [] 4 s₀]
  simpa only [run_append] using e

theorem chain_sim (xs : List (Program × Program)) (tail : Program)
    (sites : ∀ x ∈ xs, Site (field x.1) (field x.2)) :
    Sim (chain producer consumer xs tail) (chain oldProducer oldConsumer xs tail) := by
  induction xs with
  | nil => exact Sim.refl _
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    have h := (site_run (sites (a,b) (.head _))).append (ih (fun x hx => sites x (.tail _ hx)))
    simpa only [chain,List.append_assoc] using h

end DecoderSemantics

end ECDSAAdd.Entrant.StairPacket.PrefixCache

namespace ECDSAAdd.Entrant.StairPacket.PrefixCache
open ECDSAAdd Arithmetic Challenge Baselines MappedCompressed Secp256k1 BalancedField DirectSkywalk OB5
open ECDSAAdd.Entrant StairConcreteAssembly Stair44Resources StairHostsSchedule Stair44Outer
open WindowParityCaller WindowFieldCosts SignLoanCore SignLoanCore_h31 W2A_Peephole W2A_Cert
open HeldAnd (Go Gk Gt Go_app Gk_app ren_app fr_app Sim)
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000

def Ready (ws : List Wire) (p : Program) :=
  ∀ s m, ∀ w ∈ ws, (run p m s).basis w = false

def untouched (ws : List Wire) (p : Program) := ∀ w ∈ ws, w ∉ wires p

theorem Ready.prepend {ws : List Wire} {p : Program} (h : Ready ws p) (a : Program) :
    Ready ws (a ++ p) := by
  intro s m q hq; rw [run_append]; exact h _ _ _ hq

theorem Ready.preserve {ws : List Wire} {p u : Program} (h : Ready ws p)
    (fr : ∀ w ∈ ws, w ∉ HeldAnd.writes u) : Ready ws (p ++ u) := by
  intro s m w hw; rw [run_append, HeldAnd.run_keep u _ (fr w hw)]
  exact h s _ _ hw

theorem Ready.map {ws : List Wire} {p : Program} (h : Ready ws p) (f : Wire → Wire) (hf : Function.Injective f) :
    Ready (ws.map f) (renameProgram f p) := by
  intro s m q hq
  obtain ⟨q,member,rfl⟩ := List.mem_map.mp hq
  have e := congrArg (fun t : State => t.basis q) (run_rename f hf p m s)
  exact e.trans (h _ _ _ member)

def rawScratch : List Wire := [1066,1068,1071,1073]
def rawLoans : List Wire := [1046,1048,530,1556]
def rawData : List Wire := [1044,17,1045,18,19,1047,20]
def rawClean := rawScratch ++ rawLoans
def rawFrame := rawData ++ rawLoans
def FieldOK (p : Program) := wires (RFrb p) ⊆ StairSemanticFinal.callerDomain

theorem rfrb_eq (p : Program) : RFrb p = renameProgram gFrb p := by
  simp only [RFrb, StairSchedule.fieldRename, StairSchedule.parityRename, renameProgram_comp]; rfl

theorem field_eq (p : Program) : field p = normalizeProgram (renameProgram (HeldAnd.Fk ∘ gFrb) p) := by
  rw [field, HeldAnd.Gk_eq, rfrb_eq, renameProgram_comp]

theorem gFrb_injective : Function.Injective gFrb :=
  (Equiv.injective _).comp (HostOB5.hostSwap_injective.comp (Equiv.injective _))

def fieldMap := HeldAnd.Fk ∘ gFrb

theorem fieldOK_mem {p : Program} (ok : FieldOK p) {q : Wire} (h : q ∈ wires p) :
    gFrb q ∈ StairSemanticFinal.callerDomain := by
  apply ok; rw [rfrb_eq, renameProgram_support]; exact Finset.mem_image_of_mem _ h

private theorem rename_read (f : Wire → Wire) (p : Program) (w : Wire)
    (inj : ∀ a ∈ insert w (wires p), ∀ b ∈ insert w (wires p), f a = f b → a = b)
    (s : State) (m : List Bool) :
    (run (renameProgram f p) m s).basis (f w) = (run p m (pullState f s)).basis w :=
  (run_rename_pool f (insert w (wires p)) inj p (Finset.subset_insert _ _)
    m (pullState f s) s rfl (fun _ _ => rfl)).2 w (Finset.mem_insert_self ..)

private theorem field_inj {a b : Wire} (ha : gFrb a ∈ StairSemanticFinal.callerDomain)
    (hb : gFrb b ∈ StairSemanticFinal.callerDomain) (eq : fieldMap a = fieldMap b) : a = b :=
  gFrb_injective (HeldAnd.Fk_injOn (gFrb a) ha (gFrb b) hb eq)

private theorem field_mapped (p : Program) :
    field p = normalizeProgram (renameProgram fieldMap p) := field_eq p

section
attribute [local irreducible] field fieldMap gFrb HeldAnd.Fk StairSemanticFinal.callerDomain
  renameProgram wires normalizeProgram run

theorem field_lift (p : Program) (ok : FieldOK p) (s : State) (m : List Bool) (w : Wire)
    (hw : gFrb w ∈ StairSemanticFinal.callerDomain) :
    (run (field p) m s).basis (fieldMap w) = (run p m (pullState fieldMap s)).basis w := by
  have dom {q : Wire} (hq : q ∈ insert w (wires p)) : gFrb q ∈ StairSemanticFinal.callerDomain := by
    rcases Finset.mem_insert.mp hq with rfl | h
    · exact hw
    · exact fieldOK_mem ok h
  rw [field_mapped,normalize_run]
  exact rename_read fieldMap p w (fun a ha b hb e => field_inj (a := a) (b := b) (dom ha) (dom hb) e) s m
end

theorem field_absent {p : Program} (ok : FieldOK p) {w : Wire} (h : w ∉ wires p)
    (hw : gFrb w ∈ StairSemanticFinal.callerDomain) : fieldMap w ∉ wires (field p) := by
  rw [field_eq, normalize_wires, renameProgram_support]
  intro hm
  obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hm
  have := gFrb_injective (HeldAnd.Fk_injOn _ (fieldOK_mem ok hq) _ hw eq)
  exact h (this ▸ hq)

private theorem portLists :
    scratchPorts.map decoderPort = rawScratch ∧ loanIndices.map decoderPort = rawLoans ∧
    dataPorts.map decoderPort = rawData ∧ physLoans = (loanIndices.map physPort).toFinset := by decide +kernel

private theorem indices_lt : ∀ i ∈ scratchPorts ++ loanIndices ++ dataPorts, i < 17 := by decide

private theorem field_images : ∀ i ∈ scratchPorts ++ loanIndices ++ dataPorts,
    16 ≤ gFrb (decoderPort i) ∧ gFrb (decoderPort i) < 2330 := by decide +kernel

theorem site_of_raw {a b : Program} (oa : FieldOK a) (ob : FieldOK b)
    (ca : Ready rawClean a) (cb : Ready rawScratch b) (frame : untouched rawFrame b) :
    Site (field a) (field b) := by
  have dom i (hi : i ∈ scratchPorts ++ loanIndices ++ dataPorts) :=
    SwapPair.caller_of_range (field_images i hi).1 (field_images i hi).2
  have img i (hi : i ∈ scratchPorts ++ loanIndices ++ dataPorts) :
      fieldMap (decoderPort i) = physPort i := decoder_map ⟨i,indices_lt i hi⟩
  have absent i (hi : i ∈ dataPorts ++ loanIndices) : physPort i ∉ wires (field b) := by
    have incl : ∀ j ∈ dataPorts ++ loanIndices, j ∈ scratchPorts ++ loanIndices ++ dataPorts := by decide
    rw [← img _ (incl _ hi)]
    apply field_absent ob _ (dom _ (incl _ hi))
    apply frame
    rw [rawFrame, ← portLists.2.2.1, ← portLists.2.1, ← List.map_append]; exact List.mem_map_of_mem hi
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s m
    have r (i : Wire) (hi : i ∈ scratchPorts ++ loanIndices) : (run (field a) m s).basis (physPort i) = false := by
      have hh := List.mem_append_left dataPorts hi
      rw [← img _ hh, field_lift a oa _ _ _ (dom _ hh)]
      apply ca; rw [rawClean, ← portLists.1, ← portLists.2.1, ← List.map_append]; exact List.mem_map_of_mem hi
    exact ⟨fun i hi => r i (List.mem_append_left _ hi), fun i hi => r i (List.mem_append_right _ hi)⟩
  · apply Finset.disjoint_right.mpr
    rw [portLists.2.2.2]
    intro w hw; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    exact absent i (List.mem_append_right _ hi)
  · intro i hi useI; exact absent i (List.mem_append_left _ hi) (HeldAnd.writes_sub useI)
  · intro s m i hi
    have hh := List.mem_append_left dataPorts (List.mem_append_left loanIndices hi)
    rw [← img _ hh, field_lift b ob _ _ _ (dom _ hh)]
    apply cb; rw [← portLists.1]; exact List.mem_map_of_mem hi

def rawChain : List (Program × Program) → Program → Program
  | [], tail => tail
  | (a,b) :: rest, tail => a ++ (prefixParity ++ (b ++ (placedPrefix true ++ rawChain rest tail)))

theorem raw_div : RFrb (rawChain divPairs divEnd) = YDfB_Sign := by
  rw [YDfB_Sign_unfold]
  apply congrArg RFrb
  simp only [rawChain, divPairs, divEnd, dStart, dMid, dBody, dBody0, cutRowOddSign,
    row0Field_Sign, rowTailDiv_Sign, signErasePay, signBracketPay, intoPay, List.append_assoc]

theorem raw_mul : RFrb (rawChain mulPairs mulEnd) = XMf0_Sign := by
  rw [XMf0_Sign_unfold]
  apply congrArg RFrb
  simp only [rawChain, mulPairs, mulEnd, mMid, cutRowOddPkSign, rowHeadMul_Sign,
    row0FieldMul_Sign, signErasePay, signBracketPay, intoPay, List.append_assoc]

section
attribute [local irreducible] wires YDfB_Sign XMf0_Sign XDf_h31 KDf_h31 SwapPair.YDfA SwapPair.XMfT2 KMHf_h31 KMTf_h31 OneCtl.YMf HeldAnd.Pd HeldAnd.Rm

theorem fieldOK_div : FieldOK (rawChain divPairs divEnd) := by
  intro q hq; rw [raw_div] at hq
  apply divSitesSign_h31
  simp only [divisionSign_h31, divBeforeSign_h31, entryFieldHostedCutNCSign_h31,
    PREd_W2A_split, Ad_W2A, wires_append, Finset.mem_union, hq, true_or, or_true]

theorem fieldOK_mul : FieldOK (rawChain mulPairs mulEnd) := by
  intro q hq; rw [raw_mul] at hq
  apply mulSitesSign_h31 0
  simp only [multiplicationSign_h31, mulBeforeSign_h31, exitFieldHostedNCSign_h31,
    SUFm_W2A_split, Bm_W2A, wires_append, Finset.mem_union, hq, true_or, or_true]

end

theorem FieldOK.parts {a b : Program} (h : FieldOK (a ++ b)) : FieldOK a ∧ FieldOK b := by
  have he : RFrb (a ++ b) = RFrb a ++ RFrb b := by simp only [RFrb, fr_app, ren_app]
  unfold FieldOK at *; rw [he, wires_append, Finset.union_subset_iff] at h; exact h

theorem fieldOK_pair (xs : List (Program × Program)) (tail : Program) (ok : FieldOK (rawChain xs tail))
    (x : Program × Program) (h : x ∈ xs) : FieldOK x.1 ∧ FieldOK x.2 := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    obtain ⟨a,b⟩ := y
    have parts := ok.parts
    rcases List.mem_cons.mp ‹x ∈ _› with rfl | hx
    · exact ⟨parts.1,parts.2.parts.2.parts.1⟩
    · exact ih parts.2.parts.2.parts.2.parts.2 hx

def RowFacts (x : Program × Program) := Ready rawClean x.1 ∧ Ready rawScratch x.2 ∧ untouched rawFrame x.2

theorem field_chain_sim (xs : List (Program × Program)) (tail : Program) (ok : FieldOK (rawChain xs tail))
    (facts : ∀ x ∈ xs, RowFacts x) :
    Sim (chain producer consumer xs tail) (chain oldProducer oldConsumer xs tail) := by
  apply chain_sim
  intro x hx
  obtain ⟨ha,hb⟩ := fieldOK_pair xs tail ok x hx
  obtain ⟨ca,cb,f⟩ := facts x hx
  exact site_of_raw ha hb ca cb f

private theorem sim_cast_ref {a b c : Program} (e : c = b) (rel : Sim a b) : Sim a c := e ▸ rel

attribute [local irreducible] HeldAnd.Sim HeldAnd.Gk HeldAnd.Go HeldAnd.Gt field chain
  W2_Final HeldAnd.M1 HeldAnd.M2 SDa_h31 SMn_h31

theorem certificate_of_rows (d : ∀ x ∈ divPairs, RowFacts x) (m : ∀ x ∈ mulPairs, RowFacts x) :
    Certificate entryE44 boundsE44 where
  correct C b R := by
    cases C with
    | zero => exact PortalCut.A2.certificateP12.correct .zero b R
    | @some cx cy hc =>
      have r := Sim.refl
      have D : Sim divC8 (Gk YDfB_Sign) := sim_cast_ref division_original (field_chain_sim divPairs divEnd fieldOK_div d)
      have M : Sim mulC8 (Gk XMf0_Sign) := sim_cast_ref multiplication_original (field_chain_sim mulPairs mulEnd fieldOK_mul m)
      have h1 : Sim (W1 divC8 (.some hc) cx cy) (PortalCut.A2.W1_P12 (.some hc) cx cy) :=
        ((((r _).append (r _)).append ((r _).append ((r _).append ((r _).append D)))).append (r _))
      have h2 : Sim (Z2 mulC8 (.some hc) cx cy) (PortalCut.A2.Z2_P12 (.some hc) cx cy) :=
        ((((r _).append (M.append (r _))).append (r _)).append (r _))
      have whole : Sim (entryE44 (.some hc)) (PortalCut.A2.entryP12 (.some hc)) :=
        h1.append ((r _).append ((r _).append ((r _).append h2)))
      exact whole.triple (PortalCut.A2.certificateP12.correct (.some hc) b R)
  toffoli_le := toffoli_bound
  measurements_le := measurement_bound
  qubits_le := qubit_bound
  gateSlots_le := slot_bound
  physical := physical

end ECDSAAdd.Entrant.StairPacket.PrefixCache

namespace ECDSAAdd.Entrant.StairPacket.PrefixCache
open ECDSAAdd Arithmetic Challenge Baselines MappedCompressed Secp256k1 BalancedField DirectSkywalk OB5
open ECDSAAdd.Entrant StairConcreteAssembly WindowFieldCosts SignLoanCore
open StairPhysicalLayout StairPhysicalPrimitives StairPhysicalPrimitivesFix505
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

theorem untouched_app {ws : List Wire} {p q : Program} :
    untouched ws (p ++ q) ↔ untouched ws p ∧ untouched ws q := by
  unfold untouched; simp only [wires_append, Finset.mem_union, not_or, forall_and]

theorem untouched_small {ws : List Wire} {p : Program}
    (check : p.all (fun i => (HeldAnd.iW i).all (fun w => !ws.contains w)) = true) : untouched ws p := by
  intro w hw hp
  obtain ⟨i,hi,wi⟩ := ((SW.mem_wires_iff _ _).mp hp)
  have e := List.all_eq_true.mp (List.all_eq_true.mp check _ hi) _ (HeldAnd.iW_mem _ _ wi)
  exact (by simpa using e : _ ∉ _) hw

def budgets8 : List Nat := [12,22,32,47,62]
def rowBudgets : List (Nat × Nat) := [(22,12),(32,22),(47,32),(62,47)]
def transitions : List (Nat × Nat × Nat × Nat × Nat) :=
  [(22,12,490,500,98),(32,22,480,490,96),(47,32,465,480,93),(62,47,450,465,90)]

theorem frame_rows (B : Nat) (hB : B ∈ budgets8) (p : Program) (s : ∀ q ∈ wires p, q ∈ rowSitesL B) :
    untouched rawFrame p := by
  have dis : ∀ n ∈ budgets8, ∀ w ∈ rawFrame, w ∉ rowSitesL n := by decide +kernel
  exact fun q hq h => dis B hB q hq (s q h)

def checkSmall (p : Program) := p.all (fun i => (HeldAnd.iW i).all (fun w => !rawFrame.contains w))

private theorem primitive_checks : ∀ bn ∈ rowBudgets, let (B,N) := bn
    (B ∈ budgets8 ∧ B ∈ budgets ∧ N ∈ budgets8 ∧ N ∈ budgets) ∧
    endFor B = reverseEnd B ∧
    checkSmall (checkpointPrimitives.orient (endFor B)) = true ∧
    checkSmall (checkpointPrimitives.orientR (endFor B)) = true ∧
    checkSmall (renameProgram (OB5.sig (endFor B)) (Rolling1588.Integer.packFirst base true (endFor B))) = true ∧
    checkSmall (renameProgram (OB5.sig (endFor B)) (Rolling1588.unpackAtTick true (endFor B))) = true := by decide +kernel

theorem segment_frames (B N : Nat) (hb : (B,N) ∈ rowBudgets) :
    untouched rawFrame (StairSchedule.forwardSegment checkpointPrimitives B N (startFor B) (endFor B)) ∧
    untouched rawFrame (StairSchedule.reverseSegment checkpointPrimitives B N (startFor B) (endFor B)) := by
  obtain ⟨⟨b8,b0,n8,n0⟩,e,ofr,orr,pk,up⟩ := primitive_checks _ hb
  have rev := frame_rows B b8 _ (middleReverseFix_rows B b0)
  rw [← e] at rev
  simp only [StairSchedule.forwardSegment,StairSchedule.reverseSegment,untouched_app]
  exact ⟨⟨⟨⟨⟨⟨frame_rows B b8 _ (unpack_rows B b0), frame_rows B b8 _ (tickForward_rows B b0)⟩,
    frame_rows B b8 _ (middleForward_rows B b0)⟩,untouched_small ofr⟩,untouched_small pk⟩,
    frame_rows N n8 _ (pack_rows N n0)⟩,
    ⟨⟨⟨⟨⟨frame_rows N n8 _ (unpack_rows N n0),untouched_small up⟩,untouched_small orr⟩,rev⟩,
      frame_rows B b8 _ (tickReverse_rows B b0)⟩,frame_rows B b8 _ (pack_rows B b0)⟩⟩

theorem without_middle {x y z : Program} {ws : List Wire} (h : untouched ws (x ++ y ++ z)) :
    untouched ws (x ++ z) :=
  untouched_app.mpr ⟨(untouched_app.mp (untouched_app.mp h).1).1,(untouched_app.mp h).2⟩

theorem div_frame (B N s f j : Nat) (hr : (B,N,s,f,j) ∈ transitions) :
    untouched rawFrame (cutRowOddPre B N s f j) := by
  have rowInfo : ∀ t ∈ transitions, let (B,N,s,f,j) := t
      (B,N) ∈ rowBudgets ∧ startFor B = s ∧ endFor B = f ∧
      s+1 ≤ 5*j+5 ∧ 5*j+5+1 ≤ f ∧ 5*j+5 ≠ 5 ∧ History5.packDue (5*j+5) = true ∧ j ≠ 0 := by decide
  obtain ⟨br,eq1,eq2,h1,h2,h5,due,nz⟩ := rowInfo _ hr
  have h := (segment_frames B N br).1
  rw [eq1,eq2,PackCutShape.forwardSegment_row B N s f j h1 h2 h5 due nz] at h
  exact without_middle h

theorem mul_frame (B N s f j : Nat) (hr : (B,N,s,f,j) ∈ transitions) :
    untouched rawFrame (cutRowOddPkPost B N s f j) := by
  have rowInfo : ∀ t ∈ transitions, let (B,N,s,f,_) := t
      (B,N) ∈ rowBudgets ∧ startFor B = s ∧ endFor B = f := by decide
  obtain ⟨br,eq1,eq2⟩ := rowInfo _ hr
  have h := (segment_frames B N br).2
  rw [eq1,eq2] at h
  simp only [transitions,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hr
  rcases hr with h' | h' | h' | h' <;> rcases h' with ⟨rfl,rfl,rfl,rfl,rfl⟩
  · rw [PackCutExitRows.seg4] at h; exact without_middle h
  · rw [PackCutExitRows.seg3] at h; exact without_middle h
  · rw [PackCutExitRows.seg2] at h; exact without_middle h
  · rw [PackCutExitRows.seg1] at h; exact without_middle h

def packInputs (n : Nat) : List Wire :=
  [(physicalLayout n).S 3,1068,(physicalLayout n).S 4,1073]
def packRead (n w : Nat) : List Wire :=
  if w = 1066 then [w,(physicalLayout n).S 3,w] else
  if w = 1071 then [w,(physicalLayout n).S 4,w] else [w]

private theorem packFacts : ∀ n ∈ budgets8,
    let p := StairCodec.pack (physicalLayout n) n
    (∀ w ∈ packInputs n, 0 ≤ w ∧ w < 0 + 1074) ∧
    StairField13V3Clean.ztAll 0 1074 false (packInputs n) p = true ∧
    ∀ w ∈ rawScratch, PortalCut.pullS (relocate n).reverse false [w] = some (false,packRead n w) := by
  decide +kernel

private theorem relocate_zero (B : Nat) (s : State) (m : List Bool)
    (clean : ∀ i ∈ packInputs B, s.basis i = false)
    (pull : ∀ w ∈ rawScratch, PortalCut.pullS (relocate B).reverse false [w] = some (false,packRead B w))
    (w : Wire) (hw : w ∈ rawScratch) : (run (relocate B) m s).basis w = false := by
  have pr := pull w hw
  rw [PortalCut.pullS_rev] at pr
  have val := PortalCut.pullP_sound _ _ _ pr m s
  have a := clean _ (show (physicalLayout B).S 3 ∈ packInputs B by simp [packInputs])
  have b := clean _ (show 1068 ∈ packInputs B by simp [packInputs])
  have c := clean _ (show (physicalLayout B).S 4 ∈ packInputs B by simp [packInputs])
  have d := clean _ (show 1073 ∈ packInputs B by simp [packInputs])
  simp only [rawScratch,List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;>
    simpa [PortalCut.Aff.eval,PortalCut.parity,packRead,a,b,c,d,Bool.xor_assoc] using val

theorem pack_ready (B : Nat) (hb : B ∈ budgets8) : Ready rawScratch (checkpointPrimitives.pack B) := by
  obtain ⟨bounds, bits, pull⟩ := packFacts B hb
  have zeros := StairField13V3Clean.zt_of_ztAll _ _ _ _ _ bounds bits
  change Ready rawScratch (signExt B ++ StairCodec.pack (physicalLayout B) B ++ relocate B)
  rw [List.append_assoc]
  apply Ready.prepend
  intro s m w hw
  rw [run_append]
  exact relocate_zero B _ _ (fun i hi => StairField13V3Clean.zt_sound i _ false _ _ (zeros _ hi) (by simp)) pull w hw

def pays := [pay0Closed,payRowOpen 90 92,payRowClosed 92,payRowOpen 93 95,payRowClosed 95,
  payRowOpen 96 97,payRowClosed 97,payRowOpen 98 99]

def closedExtra (hi : Nat) := (List.range' 85 (hi - 84)).flatMap tailPkSitesOf
def openExtra (j hi : Nat) :=
  closedExtra (j - 1) ++ e138SitesOf j ++ (List.range' (j + 1) (hi - j)).flatMap tailPkSitesOf

def extras := [closedExtra 89, openExtra 90 92, closedExtra 92, openExtra 93 95,
  closedExtra 95, openExtra 96 97, closedExtra 97, openExtra 98 99]

theorem pay_frame (p : List Wire) (hp : p ∈ pays) : untouched rawFrame (intoPay p) := by
  have shape : pays = extras.map (signPayload ++ ·) := by
    simp only [pays, extras, openExtra, closedExtra, pay0Closed, payRowOpen, payRowClosed,
      closedPay, List.map_cons, List.map_nil, List.append_assoc]
  have extraCheck : ∀ t ∈ extras, t.all (fun w => !rawFrame.contains w) = true := by decide +kernel
  have apart : ∀ w ∈ rawFrame, ¬signPayloadBand w ∧ w ≠ signHost := by
    unfold signPayloadBand
    decide
  rw [shape] at hp
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hp
  intro w hw uses
  obtain ⟨i,hi,wi⟩ := (SW.mem_wires_iff _ _).mp uses
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hi
  simp only [Instr.wires,Finset.mem_insert,Finset.mem_singleton] at wi
  rcases wi with rfl | rfl
  · rcases List.mem_append.mp hq with h | h
    · exact (apart _ hw).1 (signPayload_band _ h)
    · have bad := List.all_eq_true.mp (extraCheck t ht) _ h
      exact (by simpa using bad : _ ∉ rawFrame) hw
  · exact (apart _ hw).2 rfl

theorem into_preserves (p : List Wire) : ∀ w ∈ rawScratch, w ∉ HeldAnd.writes (intoPay p) := by
  intro w hw h
  obtain ⟨i,hi,tar⟩ := List.mem_map.mp h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hi
  have dis : ∀ w ∈ rawScratch, w ≠ signHost := by decide
  exact dis _ hw tar.symm

theorem div_middle (outPay : List Wire) (B N s f j hi : Nat) (hr : (B,N,s,f,j) ∈ transitions)
    (hp : outPay ∈ pays) (hq : payRowOpen j hi ∈ pays) :
    Ready rawScratch (dMid outPay B N s f j hi) ∧ untouched rawFrame (dMid outPay B N s f j hi) := by
  have hs : N ∈ budgets8 := by
    have h : ∀ t ∈ transitions, t.2.1 ∈ budgets8 := by decide
    exact h _ hr
  refine ⟨?_,untouched_app.mpr ⟨untouched_app.mpr ⟨pay_frame _ hp,div_frame B N s f j hr⟩,pay_frame _ hq⟩⟩
  simp only [dMid,cutRowOddPre,← List.append_assoc]
  exact ((pack_ready N hs).prepend _).preserve (into_preserves _)

theorem mul_middle (inPay : List Wire) (B N s f j hi : Nat) (hr : (B,N,s,f,j) ∈ transitions)
    (hp : payRowOpen j hi ∈ pays) (hq : inPay ∈ pays) :
    Ready rawScratch (mMid B N s f j hi inPay) ∧ untouched rawFrame (mMid B N s f j hi inPay) := by
  have hs : B ∈ budgets8 := by
    have h : ∀ t ∈ transitions, t.1 ∈ budgets8 := by decide
    exact h _ hr
  refine ⟨?_,untouched_app.mpr ⟨untouched_app.mpr ⟨pay_frame _ hp,mul_frame B N s f j hr⟩,pay_frame _ hq⟩⟩
  simp only [mMid,cutRowOddPkPost,← List.append_assoc]
  exact ((pack_ready B hs).prepend _).preserve (into_preserves _)

end ECDSAAdd.Entrant.StairPacket.PrefixCache

namespace ECDSAAdd.Entrant.StairPacket.PrefixCache
open ECDSAAdd Arithmetic Challenge Baselines MappedCompressed Secp256k1 BalancedField DirectSkywalk OB5
open ECDSAAdd.Entrant StairConcreteAssembly WindowFieldCosts SignLoanCore Rolling1588 StairLoan
open OddFullPass.P1LifeLoan StairField13V3Clean
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

def lay := Q6EndpointCell.ports base (base 2409)
def coreLo : List Wire := [539,540,541,542,531,532,530]
def coreAll := coreLo ++ [1556]
def mDepths := [41,36,30,22]
def subLs := addTopLayers ((GuardCompression.source lay).drop 1) ((BalancedCircuit.rawTarget lay).drop 1)
   (((Q6Structural.q6Carry lay).take 255).drop 1) (((Q6Structural.q6Carry lay).take 255).getD 0 0)
def lower (d : Nat) := emitUps (subLs.take d) ++ emitDowns (subLs.take (d+1))
def upper (d : Nat) := emitDowns (subLs.drop (d+1))
def subMove := Equiv.swap (base 760) ((BalancedCircuit.rawTarget lay).getD 0 0)
def bankMove (d : Nat) := StairArchiveInactive.rebinder (retiredRoles.take d) (layerHosts (subLs.take d))

def subEpilogue :=
  let a := (GuardCompression.source lay).getD 0 0
  let b := (BalancedCircuit.rawTarget lay).getD 0 0
  let c := ((Q6Structural.q6Carry lay).take 255).getD 0 0
  [.CX lay.parity b, .X b] ++ orErase a b c ++ [.CX a b, .X b] ++
    notRegister (BalancedCircuit.rawTarget lay) ++ signComplement lay.sign lay.y ++
    [.CX b lay.parity, .CX (lay.ylow.getD 0 0) lay.parity, .CX lay.sign lay.parity,
     .X lay.parity, .CX lay.rmsb lay.one]

def suffixM (d : Nat) :=
  renameProgram subMove (renameProgram (bankMove d) (upper d) ++ lower d) ++ subEpilogue

theorem suffix_sub (d : Nat) : suffixM d <:+ rawSubLoan d lay := by
  unfold rawSubLoan addTopLoan emitLoan emitSweep
  simp only [Q6LifetimeResearch.move, StairArchiveInactive.hosts_eq, HeldAnd.ren_app]
  simp only [suffixM, subMove, bankMove, subEpilogue, upper, lower, subLs, HeldAnd.ren_app, List.append_assoc]
  repeat first | with_reducible exact List.suffix_refl _ | with_reducible refine List.IsSuffix.trans ?_ (List.suffix_append _ _)

theorem Ready.of_suffix {p q : Program} {ws : List Wire} (h : Ready ws p) (hp : p <:+ q) : Ready ws q := by
  obtain ⟨x,rfl⟩ := hp; exact h.prepend x

theorem zReady {p : Program} {ws : List Wire} (h : ∀ w ∈ ws, zt w false p = true) : Ready ws p :=
  fun s m w hw => zt_sound w p false m s (h w hw) (by simp)

theorem writes_check {p : Program} {ws : List Wire}
    (h : p.all (fun i => !ws.contains (HeldAnd.tgtOf i)) = true) : ∀ w ∈ ws, w ∉ HeldAnd.writes p := by
  intro w hw hmem
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hmem
  have e := List.all_eq_true.mp h g hg
  exact (by simpa using e : _ ∉ _) hw

theorem downs_reverse (xs : List CarryLayer) :
    emitDowns xs = xs.reverse.flatMap CarryLayer.down := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [emitDowns,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,ih]

private theorem sub_facts : ∀ d ∈ mDepths,
    zt 1556 false (upper d) = true ∧ bankMove d 1556 = 1556 ∧
    (lower d).all (fun i => !([1556] : List Wire).contains (HeldAnd.tgtOf i)) = true ∧
    ztAll 530 13 false coreLo (lower d) = true := by
  simp only [upper,lower,downs_reverse]
  decide +kernel

theorem raw_sub_ready (d : Nat) (hd : d ∈ mDepths) : Ready coreAll (rawSubLoan d lay) := by
  obtain ⟨up,fix,unt,lw⟩ := sub_facts d hd
  have hh : Ready [1556] (renameProgram (bankMove d) (upper d)) := by
    have a : Ready [1556] (upper d) := zReady (by simpa using up)
    simpa only [List.map_cons,List.map_nil,fix] using a.map (bankMove d) (bankMove d).injective
  have hHi := hh.preserve (writes_check unt)
  have hLo : Ready coreLo (lower d) := zReady (zt_of_ztAll 530 13 false coreLo _ (by decide) lw)
  have both : Ready coreAll (renameProgram (bankMove d) (upper d) ++ lower d) := by
    intro s m w hw
    rcases List.mem_append.mp hw with h | h
    · exact hLo.prepend _ s m w h
    · exact hHi s m w h
  have moved := both.map subMove subMove.injective
  rw [show coreAll.map subMove = coreAll from by decide +kernel] at moved
  exact (moved.preserve (writes_check (by decide +kernel : subEpilogue.all (fun i => !coreAll.contains (HeldAnd.tgtOf i)) = true))).of_suffix (suffix_sub d)

def packetFn (N d j : Nat) := (StairArchiveInactive.rebinder (StairSchedule.exclusiveRoles.drop d)
    (signHost :: StairPhysicalLayout.hosts N)) ∘ OB5.sig 511 ∘ shifted (Placement5.pi j)
def halfFn (j : Nat) := (Equiv.swap (packetCarry j) (g j 3)) ∘ (Equiv.swap (base 719) (s j 2))
def mAfter (j : Nat) : Program :=
  [.CX (base 2409) (g j 3), .measureX (base 2409) [] [.Z (g j 3)]] ++ onPacket j ParityCodec5New.twist
def mPiece (d j : Nat) := renameProgram (halfFn j) (rawSubLoan d lay ++ [.X (base 2409)]) ++ mAfter j

theorem suffix_packet (d j : Nat) : mPiece d j <:+ oddHeadFSign d j := by
  simp only [oddHeadFSign, cellSign, RouteA.Rolling1588.cellWith, Bool.false_eq_true, if_false,
    RouteA.Rolling1588.halfWindowWith, ControlLoan1589.loanWindow, half760OddLoanSign,
    inverseLoanSign, HeldAnd.ren_app, renameProgram_comp]
  simp only [mPiece, mAfter, lay, halfFn, HeldAnd.ren_app, List.append_assoc]
  repeat first | with_reducible exact List.suffix_refl _ | with_reducible refine List.IsSuffix.trans ?_ (List.suffix_append _ _)

theorem suffix_row (N d j n : Nat) : renameProgram (packetFn N d j) (mPiece d j) <:+ AhOddSign N d j n := by
  obtain ⟨x,e⟩ := suffix_packet d j
  simp only [AhOddSign, StairArchiveInactive.hosts_eq, ← e, HeldAnd.ren_app, renameProgram_comp]
  simp only [packetFn, List.append_assoc, Function.comp_assoc]
  repeat first | with_reducible exact List.suffix_refl _ | with_reducible refine List.IsSuffix.trans ?_ (List.suffix_append _ _)

def mRows := [(12,41,98), (22,36,96), (32,30,93), (47,22,90)]

private theorem placements : ∀ t ∈ mRows, let (N,d,j) := t
    d ∈ mDepths ∧ coreAll.map (halfFn j) = coreAll ∧ coreAll.map (packetFn N d j) = rawClean ∧
    (mAfter j).all (fun i => !coreAll.contains (HeldAnd.tgtOf i)) = true := by decide +kernel

theorem mready (N d j n : Nat) (row : (N,d,j) ∈ mRows) : Ready rawClean (AhOddSign N d j n) := by
  obtain ⟨depth,H,F,rest⟩ := placements _ row
  have h := (raw_sub_ready d depth).preserve (u := [.X (base 2409)]) (writes_check (by decide +kernel))
  have a := h.map (halfFn j) ((Equiv.injective _).comp (Equiv.injective _))
  rw [H] at a
  have b : Ready coreAll (mPiece d j) := a.preserve (writes_check rest)
  have k := b.map (packetFn N d j) ((Equiv.injective _).comp ((OB5.sig_injective 511 (by decide)).comp (Equiv.injective _)))
  rw [F] at k
  exact k.of_suffix (suffix_row N d j n)

end ECDSAAdd.Entrant.StairPacket.PrefixCache

namespace ECDSAAdd.Entrant.StairPacket.PrefixCache
open ECDSAAdd Arithmetic Challenge Baselines MappedCompressed Secp256k1 BalancedField DirectSkywalk OB5
open ECDSAAdd.Entrant StairConcreteAssembly WindowFieldCosts SignLoanCore Rolling1588 StairLoan
open OddFullPass.P1LifeLoan StairField13V3Clean
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

def dDepths := [14,22,30,36]
def literalLs := (mappedLayers (LiteralTop.input true) (lay.low.drop 3) (lay.carry.take 251) (lay.low.getD 2 0)).take 250
def litDepth := LiteralTop.Bank.depth
def litOut (d : Nat) := StairArchiveInactive.rebinder (LiteralTop.Bank.moved d) (LiteralTop.Bank.hosts d)
def litIn (d : Nat) := StairArchiveInactive.rebinder (retiredRoles.take (litDepth d))
    (layerHosts (literalLs.take (litDepth d)))
def litNeeds (d : Nat) := coreAll.map (litOut d).symm
def lowHosts (d : Nat) := layerHosts (literalLs.take (litDepth d + 1))
def loNeed (d : Nat) := (litNeeds d).filter ((lowHosts d).contains ·)
def hiNeed (d : Nat) := (litNeeds d).filter (fun w => !(lowHosts d).contains w)
def litUp (d : Nat) := emitDowns (literalLs.drop (litDepth d + 1))
def litLo (d : Nat) := emitUps (literalLs.take (litDepth d)) ++ emitDowns (literalLs.take (litDepth d + 1))
def shortTail (d : Nat) :=
  renameProgram (litOut d) (renameProgram (litIn d) (litUp d) ++ litLo d) ++ [.X (lay.low.getD 2 0)]

open private ECDSAAdd.Entrant.LiteralTop.rows from ECDSAAdd.Submission.Entrant.OddField in
theorem short_suffix (d : Nat) (hd : d ∈ dDepths) :
    shortTail d <:+ shortConstAddLoan d lay h.toNat := by
  have lim : 6 ≤ d ∧ d ≤ 44 := by
    simp only [dDepths,List.mem_cons,List.not_mem_nil,or_false] at hd; omega
  rw [shortConstAddLoan, if_pos lim, if_pos (show h.toNat = LiteralTop.constant true from rfl)]
  unfold LiteralTop.program emitLoan emitSweep
  simp only [StairArchiveInactive.hosts_eq, HeldAnd.ren_app]
  simp only [shortTail, litIn, litOut, litUp, litLo, litDepth, literalLs, ECDSAAdd.Entrant.LiteralTop.rows, HeldAnd.ren_app, List.append_assoc]
  repeat first | with_reducible exact List.suffix_refl _ | with_reducible refine List.IsSuffix.trans ?_ (List.suffix_append _ _)

private theorem literal_checks : ∀ d ∈ dDepths,
    let hs := (hiNeed d).map (litIn d).symm
    let ls := loNeed d
    (∀ w ∈ hs, 0 ≤ w ∧ w < 0+2500) ∧ (∀ w ∈ ls, 0 ≤ w ∧ w < 0+2500) ∧
    ztAll 0 2500 false hs (litUp d) = true ∧ ztAll 0 2500 false ls (litLo d) = true ∧
    (litLo d).all (fun i => !(hiNeed d).contains (HeldAnd.tgtOf i)) = true := by
  simp only [litUp,litLo,downs_reverse]
  decide +kernel

theorem lit_ready (d : Nat) (hd : d ∈ dDepths) : Ready coreAll (shortConstAddLoan d lay h.toNat) := by
  obtain ⟨hb,lb,hu,lu,uf⟩ := literal_checks d hd
  have high := (zReady (zt_of_ztAll _ _ _ _ _ hb hu)).map (litIn d) (litIn d).injective
  simp only [List.map_map, Function.comp_def, Equiv.apply_symm_apply, List.map_id_fun', id_eq] at high
  have low := zReady (zt_of_ztAll _ _ _ _ _ lb lu)
  have both : Ready (litNeeds d) (renameProgram (litIn d) (litUp d) ++ litLo d) := by
    intro s m w hw
    by_cases h : (lowHosts d).contains w = true
    · exact low.prepend _ s m w (List.mem_filter.mpr ⟨hw,h⟩)
    · have miss : (lowHosts d).contains w = false := Bool.eq_false_iff.mpr h
      exact high.preserve (writes_check uf) s m w (List.mem_filter.mpr ⟨hw,show (!(lowHosts d).contains w) = true by simp only [miss, Bool.not_false]⟩)
  have ext := both.map (litOut d) (litOut d).injective
  simp only [litNeeds, List.map_map, Function.comp_def, Equiv.apply_symm_apply, List.map_id_fun', id_eq] at ext
  apply Ready.of_suffix _ (short_suffix d hd)
  exact ext.preserve (writes_check (by decide +kernel : [Instr.X (lay.low.getD 2 0)].all (fun i => !coreAll.contains (HeldAnd.tgtOf i)) = true))

def forwardEnd := (BalancedCleanup.prepareSign lay.toLayout).reverse ++ [.X (base 2409)]
def forwardBlock (d : Nat) :=
  Q6LifetimeResearch.move (base 760) lay.rmsb (shortConstAddLoan d lay h.toNat) ++ forwardEnd

theorem forward_ready (d : Nat) (hd : d ∈ dDepths) : Ready coreAll (forwardBlock d) := by
  have a := (lit_ready d hd).map (Equiv.swap (base 760) lay.rmsb) (Equiv.injective _)
  rw [show coreAll.map (Equiv.swap (base 760) lay.rmsb) = coreAll from by decide +kernel] at a
  exact a.preserve (writes_check (by decide +kernel : forwardEnd.all (fun i => !coreAll.contains (HeldAnd.tgtOf i)) = true))

theorem fwd_suffix (d : Nat) : forwardBlock d <:+ half760OddLoanSign d true := by
  simp only [half760OddLoanSign,forwardLoanSign,if_true]
  simp only [forwardBlock,forwardEnd,lay,List.append_assoc]
  repeat first | with_reducible exact List.suffix_refl _ | with_reducible refine List.IsSuffix.trans ?_ (List.suffix_append _ _)

theorem old_fwd_suffix (d : Nat) : forwardBlock d <:+ half760OddLoan d true := by
  simp only [half760OddLoan,OddFullPass.P1LifeLoan.forwardLoan,if_true]
  simp only [forwardBlock,forwardEnd,lay,List.append_assoc]
  repeat first | with_reducible exact List.suffix_refl _ | with_reducible refine List.IsSuffix.trans ?_ (List.suffix_append _ _)

def dHalfFn (j : Nat) := (Equiv.swap (packetCarry j) (g j 4)) ∘ (Equiv.swap (base 719) (s j 2))
def dAfter (j : Nat) : Program :=
  [.CX (base 2409) (g j 4), .measureX (base 2409) [] [.Z (g j 4)]] ++
    (SW.selW (s j 4) (base 2409) FrontierSW1591.swapBody ++ onPacket j (ParityCodec5New.twist ++ ep))
def dPacketTail (P : Program) (j : Nat) := renameProgram (dHalfFn j) P ++ dAfter j

theorem packet_suffixD (d j : Nat) : dPacketTail (half760OddLoanSign d true) j <:+ basePacketSign true d j := by
  simp only [basePacketSign, cellSign, RouteA.Rolling1588.cellWith, if_true,
    RouteA.Rolling1588.halfWindowWith, ControlLoan1589.loanWindow, HeldAnd.ren_app, renameProgram_comp]
  simp only [dPacketTail,dAfter,dHalfFn,List.append_assoc]
  repeat first | with_reducible exact List.suffix_refl _ | with_reducible refine List.IsSuffix.trans ?_ (List.suffix_append _ _)

theorem old_packet_suffixD (d j : Nat) : dPacketTail (half760OddLoan d true) j <:+ OddFullPass.P1LifeLoan.basePacket true d j := by
  simp only [OddFullPass.P1LifeLoan.basePacket, OddFullPass.P1LifeLoan.cell, if_true,
    OddFullPass.P1LifeLoan.halfWindow, ControlLoan1589.loanWindow, HeldAnd.ren_app, renameProgram_comp]
  simp only [dPacketTail,dAfter,dHalfFn,List.append_assoc]
  repeat first | with_reducible exact List.suffix_refl _ | with_reducible refine List.IsSuffix.trans ?_ (List.suffix_append _ _)

def dRows := [(22,36,97),(32,30,95),(47,22,92)]
def dJs := [89,92,95,97]
private theorem endFrame :
    ∀ j ∈ dJs, coreAll.map (dHalfFn j) = coreAll ∧
      (dAfter j).all (fun i => !coreAll.contains (HeldAnd.tgtOf i)) = true := by decide +kernel

theorem tail_ready {j : Nat} {P : Program} (hj : j ∈ dJs) (hp : Ready coreAll P) :
    Ready coreAll (dPacketTail P j) := by
  have a := hp.map (dHalfFn j) ((Equiv.injective _).comp (Equiv.injective _))
  rw [(endFrame _ hj).1] at a
  exact a.preserve (writes_check (endFrame _ hj).2)

theorem packet_ready (N d j : Nat) (t : (N,d,j) ∈ dRows) :
    Ready rawClean (renameProgram (packetFn N d j) (basePacketSign true d j)) := by
  have rowInfo : ∀ t ∈ dRows, let (N,d,j) := t
      d ∈ dDepths ∧ j ∈ dJs ∧ coreAll.map (packetFn N d j) = rawClean := by decide +kernel
  obtain ⟨hd,hj,place⟩ := rowInfo _ t
  have a := (tail_ready hj ((forward_ready d hd).of_suffix (fwd_suffix d))).of_suffix (packet_suffixD d j)
  have b := a.map (packetFn N d j) ((Equiv.injective _).comp ((OB5.sig_injective 511 (by decide)).comp (Equiv.injective _)))
  rwa [place] at b

def dBodyRows := [(47,22,90,2,92),(32,30,93,2,95),(22,36,96,1,97)]

theorem body_ready (N d first c j : Nat) (row : (N,d,first,c,j) ∈ dBodyRows) :
    Ready rawClean (dBody N d first c) := by
  have incl : ∀ t ∈ dBodyRows, (t.1,t.2.1,t.2.2.2.2) ∈ dRows := by decide
  apply Ready.of_suffix (packet_ready N d j (incl _ row))
  simp only [dBodyRows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  rcases row with r | r | r <;> rcases r with ⟨rfl,rfl,rfl,rfl,rfl⟩ <;>
    simp only [dBody,StairArchiveInactive.hosts_eq,groupsSign,PacketSequence.program,if_true,
      List.append_nil,packetSign,HeldAnd.ren_app,renameProgram_comp,packetFn,hostPlanSign,
      Function.comp_assoc,← List.append_assoc] <;> exact List.suffix_append _ _

def specialMap := (StairArchiveInactive.rebinder (StairSchedule.exclusiveRoles.drop 14)
    (signHost :: (StairPhysicalLayout.hosts 62).tail)) ∘ OB5.sig 511 ∘ shifted (Placement5.pi 89)
def leave88 := FieldBank86_1542.fieldHook 88 (StairArchiveNativeCut.leave false)

theorem special_ready : Ready rawLoans (hostedGroup hostPlanSign_d14 true 14 89 1) := by
  have hp := ((forward_ready 14 (by decide)).of_suffix (old_fwd_suffix 14))
  have hb := (tail_ready (show 89 ∈ dJs from by decide) hp).of_suffix (old_packet_suffixD 14 89)
  have placed := hb.map specialMap ((Equiv.injective _).comp ((OB5.sig_injective 511 (by decide)).comp (Equiv.injective _)))
  have eq : hostedGroup hostPlanSign_d14 true 14 89 1 = renameProgram specialMap (OddFullPass.P1LifeLoan.basePacket true 14 89) := by
    simp only [hostedGroup,StairArchiveInactive.hosts_eq,hostPlanSign_d14,OddFullPass.P1LifeLoan.placedGroups,OddFullPass.P1LifeLoan.groups,PacketSequence.program,
      if_true,List.append_nil,OddFullPass.P1LifeLoan.packet,renameProgram_comp,specialMap,Function.comp_assoc]
  rw [eq]
  have incl : ∀ w ∈ rawLoans, w ∈ coreAll.map specialMap := by decide +kernel
  exact fun s m w hw => placed s m w (incl w hw)

theorem leave_ready : Ready rawScratch leave88 := by
  exact zReady (zt_of_ztAll 1066 8 false rawScratch _ (by decide) (by decide +kernel))

theorem start_ready : Ready rawClean dStart := by
  have h := special_ready.preserve (u := leave88) (writes_check (by decide +kernel))
  have pair : Ready rawClean (hostedGroup hostPlanSign_d14 true 14 89 1 ++ leave88) := by
    intro s m w hw
    rcases List.mem_append.mp hw with a | a
    · exact leave_ready.prepend _ s m w a
    · exact h s m w a
  apply Ready.of_suffix pair
  unfold dStart dBody0 oten1542Sign
  simp only [if_true,← List.append_assoc]
  simp only [leave88,List.append_assoc]
  repeat first | with_reducible exact List.suffix_refl _ | with_reducible refine List.IsSuffix.trans ?_ (List.suffix_append _ _)

end ECDSAAdd.Entrant.StairPacket.PrefixCache

namespace ECDSAAdd.Entrant.StairPacket.PrefixCache
open ECDSAAdd Arithmetic Challenge Baselines MappedCompressed Secp256k1 BalancedField DirectSkywalk OB5
open ECDSAAdd.Entrant StairConcreteAssembly WindowFieldCosts SignLoanCore
set_option maxRecDepth 30000
set_option maxHeartbeats 1000000
set_option linter.all false
set_option linter.unusedSimpArgs false
set_option linter.constructorNameAsVariable false

theorem div_facts : ∀ x ∈ divPairs, RowFacts x := by
  intro x hx
  simp only [divPairs,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨start_ready, div_middle pay0Closed 62 47 450 465 90 92 (by decide) (List.get_mem pays ⟨0,by decide⟩) (List.get_mem pays ⟨1,by decide⟩)⟩
  · exact ⟨body_ready 47 22 90 2 92 (by decide), div_middle (payRowClosed 92) 47 32 465 480 93 95 (by decide) (List.get_mem pays ⟨2,by decide⟩) (List.get_mem pays ⟨3,by decide⟩)⟩
  · exact ⟨body_ready 32 30 93 2 95 (by decide), div_middle (payRowClosed 95) 32 22 480 490 96 97 (by decide) (List.get_mem pays ⟨4,by decide⟩) (List.get_mem pays ⟨5,by decide⟩)⟩
  · exact ⟨body_ready 22 36 96 1 97 (by decide), div_middle (payRowClosed 97) 22 12 490 500 98 99 (by decide) (List.get_mem pays ⟨6,by decide⟩) (List.get_mem pays ⟨7,by decide⟩)⟩

theorem mul_facts : ∀ x ∈ mulPairs, RowFacts x := by
  intro x hx
  simp only [mulPairs,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact ⟨(mready 12 41 98 1 (by decide)).prepend _, mul_middle (payRowClosed 97) 22 12 490 500 98 99  (by decide) (List.get_mem pays ⟨7,by decide⟩) (List.get_mem pays ⟨6,by decide⟩)⟩
  · exact ⟨mready 22 36 96 1 (by decide), mul_middle (payRowClosed 95) 32 22 480 490 96 97  (by decide) (List.get_mem pays ⟨5,by decide⟩) (List.get_mem pays ⟨4,by decide⟩)⟩
  · exact ⟨mready 32 30 93 2 (by decide), mul_middle (payRowClosed 92) 47 32 465 480 93 95  (by decide) (List.get_mem pays ⟨3,by decide⟩) (List.get_mem pays ⟨2,by decide⟩)⟩
  · exact ⟨mready 47 22 90 2 (by decide), mul_middle pay0Closed 62 47 450 465 90 92  (by decide) (List.get_mem pays ⟨1,by decide⟩) (List.get_mem pays ⟨0,by decide⟩)⟩

theorem certificateE44 : Certificate entryE44 boundsE44 := certificate_of_rows div_facts mul_facts

end ECDSAAdd.Entrant.StairPacket.PrefixCache

namespace ECDSAAdd.Entrant
def entry : Challenge.Entry := StairPacket.PrefixCache.entryE44
def bounds : Challenge.Bounds := StairPacket.PrefixCache.boundsE44
theorem certificate : Challenge.Certificate entry bounds := StairPacket.PrefixCache.certificateE44
end ECDSAAdd.Entrant
