import ECDSAAdd.Submission.Entrant.MainA

/-!
# `MainH31`: the `h31` e4/e5 frame (`hE5 34 → 31`, `hEnterE5 29 → 26`)

Derived from kaankolcu's accepted submission `7d2e9d93` (Dec 2, `Main.lean` lines 12968–27451:
`LateResidue10E_440_h31`, `ArchiveE5_h31`, `Shadow10End_h31`, `E4_h31`, `NativeJE5_h31`, `LeaveCutE5_h31`,
`MixedWindow450_h31`, `MergeCut_h31`, `WindowWalkCosts_h31`, `TailB2_h31`, `TailB3_h31`; and lines 27453–28748:
`MixedChain425_h31`, `MixedOrd425_h31`), which is licensed
under the Apache License 2.0 as part of ECDSAAdd. Changes by terrapinelf: moved into this module on top of the
current tree (it imports `MainA`; `Wave3Initial` and `Main` import it); `open private ... from
MainA` retargeted to `MainW3` (where the W3 restructure moved those lemmas);
three now-public lemmas dropped from the private-open lists.
-/

-- ===== MERGED W2A_CRT =====
section Merge_W2A_CRT

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairPacket.LateResidue10E_440_h31

open ECDSAAdd CRTBarrel CRTBarrel.Matrix CRTBarrel.Placement

def prep (tags taps : List Wire) (a b : Wire) : Program :=
  CRTBarrel.toggles tags a ++ CRTBarrel.toggles taps b

def coherentStep (tags taps : List Wire) (a b target : Wire) : Program :=
  prep tags taps a b ++ ([Instr.CCX a b target] ++ (prep tags taps a b).reverse)

private theorem xorAt_agree (u v : BasisState) (xs : List Wire)
    (h : ∀ q ∈ xs, u q = v q) : CRTBarrel.xorAt u xs = CRTBarrel.xorAt v xs := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    rw [CRTBarrel.xorAt, CRTBarrel.xorAt, h q (by simp), ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]

private theorem toggles_proper (xs : List Wire) (q : Wire) (fresh : q ∉ xs) :
    ProperProgram (CRTBarrel.toggles xs q) := by
  intro i hi
  change i ∈ xs.map (fun p => Instr.CX p q) at hi
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
  exact fun eq => fresh (eq ▸ hp)

private def prepared (tags taps : List Wire) (a b : Wire) (bits : BasisState) : BasisState :=
  writeBit (writeBit bits a (bits a ^^ CRTBarrel.xorAt bits tags)) b (bits b ^^ CRTBarrel.xorAt bits taps)

private theorem prep_run (tags taps : List Wire) (a b : Wire)
    (ab : a ≠ b) (atags : a ∉ tags) (btaps : b ∉ taps) (ataps : a ∉ taps)
    (s : State) (m : List Bool) :
    run (prep tags taps a b) m s = ⟨s.phase, prepared tags taps a b s.basis⟩ := by
  cases s with
  | mk ph bits =>
    rw [prep, run_append, CRTBarrel.run_toggles _ _ atags, CRTBarrel.run_toggles _ _ btaps]
    have keep : CRTBarrel.xorAt (writeBit bits a (bits a ^^ CRTBarrel.xorAt bits tags)) taps = CRTBarrel.xorAt bits taps :=
      xorAt_agree _ _ _ (fun q hq => by
        have ne : q ≠ a := fun e => ataps (e ▸ hq)
        simp [writeBit, Function.update_of_ne ne])
    have pivotKeep : writeBit bits a (bits a ^^ CRTBarrel.xorAt bits tags) b = bits b := by
      simp [writeBit, Function.update_of_ne ab.symm]
    simp only [prepared, pivotKeep, keep]

/-- Compute the two parities, use a single Toffoli, and undo the preparation. -/
theorem coherent_run (tags taps : List Wire) (a b target : Wire)
    (ab : a ≠ b) (ta : target ≠ a) (tb : target ≠ b)
    (atags : a ∉ tags) (btaps : b ∉ taps) (ataps : a ∉ taps)
    (ttags : target ∉ tags) (ttaps : target ∉ taps) (s : State) (m : List Bool) :
    run (coherentStep tags taps a b target) m s =
      ⟨s.phase, writeBit s.basis target
        (s.basis target ^^ ((s.basis a ^^ CRTBarrel.xorAt s.basis tags) &&
          (s.basis b ^^ CRTBarrel.xorAt s.basis taps)))⟩ := by
  let selector := s.basis a ^^ CRTBarrel.xorAt s.basis tags
  let parity := s.basis b ^^ CRTBarrel.xorAt s.basis taps
  let value := s.basis target ^^ (selector && parity)
  let next : State := ⟨s.phase, writeBit s.basis target value⟩
  let ready : State := ⟨s.phase, prepared tags taps a b s.basis⟩
  let toggled : State := ⟨s.phase, writeBit ready.basis target value⟩
  have first (tape : List Bool) : run (prep tags taps a b) tape s = ready :=
    prep_run tags taps a b ab atags btaps ataps s tape
  have middle (tape : List Bool) : run [Instr.CCX a b target] tape ready = toggled := by
    have ha : ready.basis a = selector := by
      simp only [ready, prepared, writeBit, Function.update_of_ne ab, Function.update_self, selector]
    have hb : ready.basis b = parity := by
      simp only [ready, prepared, writeBit, Function.update_self, parity]
    have ht : ready.basis target = s.basis target := by
      simp only [ready, prepared, writeBit, Function.update_of_ne ta, Function.update_of_ne tb]
    change (⟨ready.phase, writeBit ready.basis target
      (ready.basis target ^^ (ready.basis a && ready.basis b))⟩ : State) = toggled
    rw [ha, hb, ht]
  have move : run (prep tags taps a b) [] next = toggled := by
    rw [prep_run tags taps a b ab atags btaps ataps]
    have same (xs : List Wire) (h : target ∉ xs) :
        CRTBarrel.xorAt next.basis xs = CRTBarrel.xorAt s.basis xs := by
      apply xorAt_agree
      intro q hq
      have ne : q ≠ target := fun e => h (e ▸ hq)
      simp [next, writeBit, Function.update_of_ne ne]
    rw [show next.phase = s.phase from rfl]
    apply congrArg (State.mk s.phase)
    unfold prepared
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
  have proper : ProperProgram (prep tags taps a b) :=
    (properProgram_append _ _).mpr ⟨toggles_proper _ _ atags, toggles_proper _ _ btaps⟩
  have undo (tape : List Bool) : run (prep tags taps a b).reverse tape toggled = next := by
    rw [← move]
    exact run_reverse_proper _ proper next [] tape
  change run (coherentStep tags taps a b target) m s = next
  rw [coherentStep, run_append, run_append, first, middle, undo]

/-! The data below is the selected option for window 380 in `shared.json`. -/

def factors : List (Nat × Nat) :=
  [(21,1), (31,1), (11,1), (13,1), (73,1), (257,1)]

def mask (i : Fin 3) : Nat :=
  if i.val = 0 then 216330225
  else if i.val = 1 then 146382562
  else 253967829

def taps (i : Fin 3) : List Wire := selected 28 (mask i)
def tags (i : Fin 3) : List Wire := List.range' (32 + i.val) (15 - i.val)
def pivot (i : Fin 3) : Wire := (taps i).headD 0
def dest (i : Fin 3) : Wire := 28 + i.val

def correction (i : Fin 3) : Program := coherentStep (tags i) (taps i).tail 55 (pivot i) (dest i)

set_option maxRecDepth 4000 in
private theorem separate : ∀ i : Fin 3,
    (55 : Wire) ≠ pivot i ∧ dest i ≠ 55 ∧ dest i ≠ pivot i ∧
    55 ∉ tags i ∧ pivot i ∉ (taps i).tail ∧ 55 ∉ (taps i).tail ∧
    dest i ∉ tags i ∧ dest i ∉ (taps i).tail := by decide +kernel

set_option maxRecDepth 4000 in
private theorem correction_tags : ∀ (slot : Fin 17) (i : Fin 3),
    CRTBarrel.xorAt (CRTBarrel.flags 31 slot.val) (tags i) = decide (i.val < slot.val - 1) := by decide +kernel

def Flags (slot : Fin 17) (s : State) : Prop :=
  ∀ q, 31 ≤ q → s.basis q = CRTBarrel.flags 31 slot.val q

def corrected (slot : Fin 17) (i : Fin 3) (s : State) : State :=
  ⟨s.phase, writeBit s.basis (dest i)
    (s.basis (dest i) ^^ (decide (i.val < slot.val - 1) && CRTBarrel.xorAt s.basis (taps i)))⟩

theorem correction_run (slot : Fin 17) (i : Fin 3) (s : State) (m : List Bool)
    (h : Flags slot s) : run (correction i) m s = corrected slot i s := by
  obtain ⟨ab, ta, tb, atags, btaps, ataps, ttags, ttaps⟩ := separate i
  have hot : CRTBarrel.xorAt s.basis (tags i) = decide (i.val < slot.val - 1) := by
    rw [← correction_tags slot i]
    apply xorAt_agree
    intro q hq
    change q ∈ List.range' (32 + i.val) (15 - i.val) at hq
    have lower : 32 + i.val ≤ q := (List.mem_range'_1.mp hq).1
    exact h q (le_trans (le_trans (by decide : 31 ≤ 32) (Nat.le_add_right 32 i.val)) lower)
  have size : ∀ j : Fin 3, taps j = pivot j :: (taps j).tail := by decide +kernel
  rw [correction, coherent_run _ _ _ _ _ ab ta tb atags btaps ataps ttags ttaps,
    h 55 (by decide), hot]
  have zero : CRTBarrel.flags 31 slot.val 55 = false := by simp [CRTBarrel.flags]
  have parity : CRTBarrel.xorAt s.basis (taps i) = (s.basis (pivot i) ^^ CRTBarrel.xorAt s.basis (taps i).tail) := by
    exact congrArg (CRTBarrel.xorAt s.basis) (size i)
  simp only [corrected, zero, Bool.false_xor, parity]

private theorem factors_used : ∀ pair ∈ factors, UsedField pair.1 := by
  intro pair hp
  unfold UsedField
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem factors_extent : extent factors = 28 := by decide +kernel

theorem scalar_run (r : Rows) (size : r.size = 31) (mirror : Bool) (slot : Fin 17)
    (x : Nat → Bool) (dim : Nat) (ph : Bool) (m : List Bool) :
    run (components 31 mirror 0 factors) m (CRTBarrel.frame r x dim slot.val ph) =
      CRTBarrel.frame (componentRows mirror slot.val 0 factors r) x dim slot.val ph := by
  rw [← size]
  exact frame_components r mirror 0 slot.val dim factors
    (lt_trans slot.isLt (by decide)) (by simp [size, factors_extent]) factors_used x ph m

def shiftPort (q : Wire) : Wire := [28,29,30,32,33,55][q]?.getD 0

def shiftProgram (mirror : Bool) : Program :=
  renameProgram shiftPort (LateQuotientShift.program false mirror)

abbrev QuotientFrame (mirror : Bool) (slot : Fin 17) (word : Fin 16) (s : State) : Prop :=
  LateQuotientShift.Frame false mirror shiftPort (LateQuotientShift.capShift (slot.val-1)) word s

private theorem shift_fit : ∀ a ∈ LateQuotientShift.ports false,
    ∀ b ∈ LateQuotientShift.ports false, shiftPort a = shiftPort b → a = b := by
  have finite : ∀ a b : Fin 6, shiftPort a.val = shiftPort b.val → a = b := by decide +kernel
  intro a ha b hb eq
  exact congrArg Fin.val (finite ⟨a, Finset.mem_range.mp ha⟩ ⟨b, Finset.mem_range.mp hb⟩ eq)

theorem shift_run (mirror : Bool) (slot : Fin 17) (word : Fin 16) (s : State) (m : List Bool)
    (input : QuotientFrame mirror slot word s) :
    let out := run (shiftProgram mirror) m s
    out.phase = s.phase ∧ QuotientFrame (!mirror) slot word out ∧
    ∀ q, q ∉ (LateQuotientShift.ports false).image shiftPort → out.basis q = s.basis q :=
  LateQuotientShift.placed_run false mirror shiftPort shift_fit _ _ s m input


theorem shift_eq_of_frames (mirror : Bool) (slot : Fin 17) (word : Fin 16)
    (s t : State) (m : List Bool) (input : QuotientFrame mirror slot word s)
    (out : QuotientFrame (!mirror) slot word t) (phase : t.phase = s.phase)
    (agree : ∀ q, q ∉ (LateQuotientShift.ports false).image shiftPort → t.basis q = s.basis q) :
    run (shiftProgram mirror) m s = t := by
  obtain ⟨hp, result, outside⟩ := shift_run mirror slot word s m input
  apply State.extensionality
  · exact hp.trans phase.symm
  · funext q
    by_cases inside : q ∈ (LateQuotientShift.ports false).image shiftPort
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp inside
      exact (result i hi).trans (out i hi).symm
    · exact (outside q inside).trans (agree q inside).symm

def order (mirror : Bool) : List (Fin 3) := if mirror then [2,1,0] else [0,1,2]
def corrections (mirror : Bool) : Program := (order mirror).flatMap correction



private theorem corrected_flags (slot : Fin 17) (i : Fin 3) (s : State) (h : Flags slot s) :
    Flags slot (corrected slot i s) := by
  intro q hq
  have below : dest i < (31 : Nat) := by
    change 28 + i.val < 31
    exact Nat.add_lt_add_left i.isLt 28
  have ne : q ≠ dest i := Nat.ne_of_gt (lt_of_lt_of_le below hq)
  simpa [corrected, writeBit, Function.update_of_ne ne] using h q hq

private theorem correction_list (xs : List (Fin 3)) (slot : Fin 17) (s : State) (m : List Bool)
    (flags : Flags slot s) : run (xs.flatMap correction) m s =
      xs.foldl (fun u i => corrected slot i u) s := by
  induction xs generalizing s m with
  | nil => rfl
  | cons i tail ih =>
    rw [List.flatMap_cons, run_append, correction_run slot i s _ flags]
    exact ih _ _ (corrected_flags slot i s flags)

theorem corrections_run (mirror : Bool) (slot : Fin 17) (s : State) (m : List Bool)
    (flags : Flags slot s) : run (corrections mirror) m s =
      (order mirror).foldl (fun u i => corrected slot i u) s :=
  correction_list _ slot s m flags

/-- The middle omits only the outer basis changes. The inverse uses the existing inverse scalar emitter. -/
def middle (mirror : Bool) : Program :=
  if mirror then corrections true ++ (shiftProgram true ++ components 31 true 0 factors)
  else components 31 false 0 factors ++ (shiftProgram false ++ corrections false)

end ECDSAAdd.Entrant.StairPacket.LateResidue10E_440_h31

namespace ECDSAAdd.Entrant.StairPacket.LateResidue10E_440_h31.Caller

open ECDSAAdd CRTBarrel CRTBarrel.Matrix CRTBarrel.Placement

/-- Exact coordinate rows of the fixed 2,319-CNOT window-380 plan. -/
def outerRows : Rows := #[
  1363481681, 579479714, 340870420, 681740840, 1662567985, 623462994,
  692736660, 831283992, 490370281, 659463482, 1318926964, 388914361,
  777828722, 1268199004, 151290433, 302580866, 605161732, 1092653128,
  37822608, 75645216, 2147483647, 715827882, 1288490188, 143165576,
  1894838512, 547397792, 1086374080, 8421504, 268435456, 536870912,
  1073741824
]

def pivotPlan : List (Nat × Nat) := [(14,1067280), (1,3183136), (2,5317696), (20,15870848), (18,21322404), (19,52202754), (17,88882177), (27,243745046), (19,190757414), (21,56939815), (14,3131396), (16,13754370), (20,178692911), (25,41026578), (23,246623286), (15,75892435), (23,229672643), (20,199236365), (22,130647746), (19,230848313), (20,120089648), (21,140369121), (25,152200486), (23,20385195), (24,69978025), (26,143545226), (27,51022471), (27,129865509), (28,60276025), (29,120552050), (30,241104100)]

private def reversePivot (row : Nat × Nat) (i : Nat) : List (Wire × Wire) :=
  (if row.1 = i then [] else [(i,row.1),(row.1,i),(i,row.1)]) ++
    (selected 31 row.2).map (fun q => (i,q))

def outerOps : List (Wire × Wire) :=
  (pivotPlan.zipIdx.flatMap (fun (row,i) => reversePivot row i)).reverse

/-- Supply this equality from a packed receipt for the same gate order. -/
abbrev BasisCertificate : Prop := applyOps outerOps (units 31) = outerRows

abbrev BasisBounds : Prop :=
  ∀ pair ∈ outerOps, pair.1 < 31 ∧ pair.2 < 31 ∧ pair.1 ≠ pair.2

private abbrev shift (slot : Fin 17) : Nat := slot.val - 1
private abbrev dim (slot : Fin 17) : Nat := 31 - shift slot
private abbrev clip (slot : Fin 17) (k q : Nat) : Nat :=
  clipShift (dim slot) k (read outerRows q)

private def coded (slot : Fin 17) (k : Nat) : Rows :=
  outerRows.map (clipShift (dim slot) k)

private def scalarFrame (slot : Fin 17) : Rows :=
  Array.ofFn (fun q : Fin 31 => clip slot (if q.val < 28 then shift slot else 0) q.val)

/-- The shared wide primary action supplies these exact row equalities. -/
abbrev ScalarAction : Prop := ∀ slot : Fin 17,
  componentRows false slot.val 0 factors (coded slot 0) = scalarFrame slot ∧
  componentRows true slot.val 0 factors (scalarFrame slot) = coded slot 0

def logical (mirror : Bool) : Program :=
  cnotProgram outerOps ++ middle mirror ++ (cnotProgram outerOps).reverse



/-- The old caller supplies all four fields immediately before the barrel. -/
structure Admitted (mirror : Bool) (slot : Fin 17) (v : Nat) (s : State) : Prop where
  small : v < 2 ^ (31 - (slot.val - 1))
  bank : HighBankBarrel.holds (Shadow7.bankW 380) 31 (v <<< entryShift mirror slot.val) s
  tags : ∀ k < 16, s.basis (Partial.tagsP.getD k 1560) = decide (slot.val = k + 1)
  scratch : ∀ k < 10, s.basis (Shadow7.poolW 380 (17 + k)) = false



private def packedRowsWord : Nat := 0x40000000000000000000000000000000000020000000000000000000000000000000000010000000000000000000000000000000000000808080000000000000000000000000000040c0c0c0000000000000000000000000000020a0a0a0000000000000000000000000000070f0f0f000000000000000000000000000000888888800000000000000000000000000004ccccccc00000000000000000000000000002aaaaaaa00000000000000000000000000007fffffff00000000000000000000000000000482412000000000000000000000000000000241209000000000000000000000000000004120904800000000000000000000000000002412090400000000000000000000000000001209048200000000000000000000000000000904824100000000000000000000000000004b972e5c00000000000000000000000000002e5cb9720000000000000000000000000000172e5cb900000000000000000000000000004e9d3a740000000000000000000000000000274e9d3a00000000000000000000000000001d3a74e90000000000000000000000000000318c63180000000000000000000000000000294a5294000000000000000000000000000025294a5200000000000000000000000000006318c631000000000000000000000000000028a28a280000000000000000000000000000145145140000000000000000000000000000228a28a2000000000000000000000000000051451451

set_option maxRecDepth 5000 in
private theorem pivot_bounds : ∀ v ∈ pivotPlan.zipIdx,
    v.1.1 < 31 ∧ v.2 < 31 ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

namespace PackedBasis

open CRTBarrel.Packed

/-- One spill followed by the three CNOTs of the original swap, if required. -/
private def steps (n : Nat) (v : (Nat × Nat) × Nat) : List ((Nat × Nat) × Nat) :=
  let ((j,mask),i) := v
  [((n,mask),i)] ++ (if i = j then [] else [((i,0),j),((j,0),i),((i,0),j)])

private def emit (n : Nat) (v : (Nat × Nat) × Nat) : List (Wire × Wire) :=
  (CRTBarrel.elimStep n v.2 v.1).reverse

private def rowSteps : List ((Nat × Nat) × Nat) := pivotPlan.zipIdx.reverse.flatMap (steps 31)

private theorem emit_pivot (j mask i : Nat) (hj : j < 31) (hi : i < 31) :
    (steps 31 ((j,mask),i)).flatMap (emit 31) = (reversePivot (j,mask) i).reverse := by
  by_cases h : i = j
  · subst j
    simp [steps,emit,reversePivot,CRTBarrel.elimStep,CRTBarrel.selected]
  · simp [steps,emit,reversePivot,CRTBarrel.elimStep,CRTBarrel.selected,
      h,Ne.symm h,hj,hi,List.append_assoc]

private theorem emit_rows : rowSteps.flatMap (emit 31) = outerOps := by
  have fold (xs : List ((Nat × Nat) × Nat))
      (bounds : ∀ v ∈ xs, v.1.1 < 31 ∧ v.2 < 31) :
      (xs.flatMap (steps 31)).flatMap (emit 31) =
        xs.flatMap (fun (row,i) => (reversePivot row i).reverse) := by
    induction xs with
    | nil => rfl
    | cons v tail ih =>
      obtain ⟨⟨j,mask⟩,i⟩ := v
      obtain ⟨hj,hi⟩ := bounds ((j,mask),i) (List.mem_cons_self ..)
      rw [List.flatMap_cons,List.flatMap_append,List.flatMap_cons,emit_pivot j mask i hj hi]
      rw [ih (fun v hv => bounds v (List.mem_cons_of_mem _ hv))]
  unfold rowSteps outerOps
  rw [fold _ (fun v hv => ⟨(pivot_bounds v (List.mem_reverse.mp hv)).1,
    (pivot_bounds v (List.mem_reverse.mp hv)).2.1⟩)]
  exact (List.reverse_flatMap ..).symm

/-- The grouped packed reflection, generalized from a zip-indexed plan to exact row steps. -/
private theorem coordinates_steps (n : Nat) (xs : List ((Nat × Nat) × Nat))
    (good : ∀ v ∈ xs, v.2 < n ∧ v.1.2.testBit v.2 = false)
    (target : CRTBarrel.Matrix.Rows) (size : target.size = n) (narrow : n ≤ width) (word : Nat)
    (receipt : xs.foldl (step n) (identityWord width n) = word)
    (rows : ∀ j : Fin n, digit width word j.val = CRTBarrel.Matrix.read target j.val) :
    CRTBarrel.Matrix.applyOps (xs.flatMap (emit n)) (CRTBarrel.Matrix.units n) = target := by
  have carry (xs : List ((Nat × Nat) × Nat)) (x : Nat) (r : CRTBarrel.Matrix.Rows)
      (size : r.size = n) (agree : Matches x r)
      (good : ∀ v ∈ xs, v.2 < n ∧ v.1.2.testBit v.2 = false) :
      Matches (xs.foldl (step n) x) (CRTBarrel.Matrix.applyOps (xs.flatMap (emit n)) r) := by
    induction xs generalizing x r with
    | nil => exact agree
    | cons v xs ih =>
      obtain ⟨⟨donor,mask⟩,i⟩ := v
      have use := good ((donor,mask),i) (by simp)
      rw [List.foldl_cons,List.flatMap_cons]
      unfold CRTBarrel.Matrix.applyOps
      rw [List.foldl_append]
      change Matches (xs.foldl _ _) (CRTBarrel.Matrix.applyOps _
        (CRTBarrel.Matrix.applyOps (CRTBarrel.elimStep n i (donor,mask)).reverse r))
      rw [ECDSAAdd.Entrant.StairPacket.Late15EHelpers.backward_row n i donor mask r size use.2]
      apply ih _ _ ((pivotBack_size ..).trans size) _
        (fun v hv => good v (List.mem_cons_of_mem _ hv))
      exact matches_step n x r ((donor,mask),i) size use.1 agree
  have base : Matches (identityWord width n) (CRTBarrel.Matrix.units n) := by
    intro q hq
    have sq : q < n := by simpa [CRTBarrel.Matrix.units] using hq
    simpa [CRTBarrel.Matrix.units,CRTBarrel.Matrix.read,sq,identityWord] using
      (digit_units width n 0 q (by simpa using narrow) sq).symm
  have matched := carry xs (identityWord width n) (CRTBarrel.Matrix.units n)
    (by simp [CRTBarrel.Matrix.units]) base good
  rw [receipt] at matched
  have os : (CRTBarrel.Matrix.applyOps (xs.flatMap (emit n)) (CRTBarrel.Matrix.units n)).size = n := by
    simp [CRTBarrel.Matrix.units]
  apply Array.ext (os.trans size.symm)
  intro q ho ht
  have eq := (matched q ho).trans (rows ⟨q,os ▸ ho⟩)
  simpa only [CRTBarrel.Matrix.read,Array.getElem?_eq_getElem ho,Array.getElem?_eq_getElem ht,
    Option.getD_some] using eq

set_option maxRecDepth 5000 in
private theorem step_shape : ∀ v ∈ rowSteps, v.2 < 31 ∧ v.1.2.testBit v.2 = false := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem packed_receipt : rowSteps.foldl (step 31) (identityWord width 31) = packedRowsWord := by
  decide +kernel

set_option maxRecDepth 8000 in
private theorem packed_digits : ∀ q : Fin 31,
    digit width packedRowsWord q.val = CRTBarrel.Matrix.read outerRows q.val := by
  decide +kernel

end PackedBasis

/-- Exact coordinates of the original swap and spill basis tape. -/
theorem basis_certificate : BasisCertificate := by
  have proved := PackedBasis.coordinates_steps 31 PackedBasis.rowSteps PackedBasis.step_shape outerRows
    (by rfl) (by decide) packedRowsWord PackedBasis.packed_receipt PackedBasis.packed_digits
  rw [PackedBasis.emit_rows] at proved
  exact proved

namespace ScalarPremise

open CRTBarrel.Packed

private theorem outer_size : outerRows.size = 31 := rfl

private theorem coded_size (slot : Fin 17) : (coded slot 0).size = 31 := by
  simp [coded,outer_size]

private theorem scalar_size (slot : Fin 17) : (scalarFrame slot).size = 31 := by
  simp [scalarFrame]

private theorem coded_read (slot : Fin 17) (q : Nat) (low : q < 31) :
    read (coded slot 0) q = clip slot 0 q := by
  simp [coded,clip,Matrix.read,outer_size,low]

private theorem scalar_read (slot : Fin 17) (q : Nat) (low : q < 31) :
    read (scalarFrame slot) q = clip slot (if q < 28 then shift slot else 0) q := by
  simp [scalarFrame,Matrix.read,low]

set_option maxRecDepth 5000 in
private theorem prefix_table : residueTable 31 outerRows 0 factors = true := by
  decide +kernel

private theorem extent : extent factors = 28 := by decide +kernel

private theorem scalar_direction (slot : Fin 17) (mirror : Bool) :
    let input := if mirror then scalarFrame slot else coded slot 0
    let output := if mirror then coded slot 0 else scalarFrame slot
    componentRows mirror slot.val 0 factors input = output := by
  intro input output
  have inputSize : input.size = 31 := by cases mirror <;> simp [input,coded_size,scalar_size]
  have outputSize : output.size = 31 := by cases mirror <;> simp [output,coded_size,scalar_size]
  apply componentRows_split 31 28 (dim slot) slot mirror outerRows input output outer_size
    inputSize outputSize (by decide) (Nat.le_refl _) (by decide) factors extent prefix_table
  · intro q hq
    cases mirror
    · simpa [input,entryShift] using coded_read slot q hq
    · exact scalar_read slot q hq
  · intro q hq
    cases mirror
    · exact scalar_read slot q hq
    · simpa [output,exitShift] using coded_read slot q hq

theorem scalar_action : ScalarAction := fun slot =>
  ⟨scalar_direction slot false,scalar_direction slot true⟩

end ScalarPremise

theorem basis_bounds : BasisBounds := by
  intro pair hp
  obtain ⟨⟨⟨j,mask⟩,i⟩,listed,step⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hp)
  have ⟨hj,hi,clear⟩ := pivot_bounds _ listed
  change pair ∈ (if j = i then [] else [(i,j),(j,i),(i,j)]) ++
    (selected 31 mask).map (fun q => (i,q)) at step
  rcases List.mem_append.mp step with swap | spill
  · by_cases same : j = i
    · simp [same] at swap
    · simp only [if_neg same, List.mem_cons, List.not_mem_nil, or_false] at swap
      rcases swap with rfl | rfl | rfl
      · exact ⟨hi,hj,Ne.symm same⟩
      · exact ⟨hj,hi,same⟩
      · exact ⟨hi,hj,Ne.symm same⟩
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp spill
    change q ∈ (List.range 31).filter mask.testBit at hq
    obtain ⟨within,bit⟩ := List.mem_filter.mp hq
    refine ⟨hi,List.mem_range.mp within,?_⟩
    intro eq
    change i = q at eq
    subst q
    change mask.testBit i = false at clear
    simp [clear] at bit




private theorem factors_used : ∀ pair ∈ factors, UsedField pair.1 := by
  intro pair hp
  unfold UsedField
  simp only [factors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel







private def parityRow (i : Fin 3) : Nat := [268435457,536870914,1073741828][i.val]?.getD 0

private def raised (slot : Fin 17) (i : Nat) : Nat :=
  if shift slot ≤ i then clip slot 0 (28 + (i - shift slot)) else 0

private def layer (slot : Fin 17) (done : Nat) : Rows :=
  Array.ofFn (fun q : Fin 31 =>
    if q.val < 28 ∨ q.val - 28 < done then clip slot (shift slot) q.val
    else raised slot (q.val - 28))

private theorem rows_size : outerRows.size = 31 := rfl
@[simp] private theorem coded_size (slot : Fin 17) (k : Nat) : (coded slot k).size = 31 := by
  simp [coded, rows_size]
@[simp] private theorem scalar_size (slot : Fin 17) : (scalarFrame slot).size = 31 := by
  simp [scalarFrame]
@[simp] private theorem layer_size (slot : Fin 17) (done : Nat) : (layer slot done).size = 31 := by
  simp [layer]

private theorem coded_read (slot : Fin 17) (k q : Nat) (h : q < 31) :
    read (coded slot k) q = clip slot k q := by
  simp [coded, clip, Matrix.read, rows_size, h]

private theorem scalar_read (slot : Fin 17) (q : Nat) (h : q < 31) :
    read (scalarFrame slot) q = clip slot (if q < 28 then shift slot else 0) q := by
  simp [scalarFrame, Matrix.read, h]

private theorem layer_read (slot : Fin 17) (done q : Nat) (h : q < 31) :
    read (layer slot done) q =
      if q < 28 ∨ q - 28 < done then clip slot (shift slot) q else raised slot (q - 28) := by
  simp [layer, Matrix.read, h]

private theorem layer_done (slot : Fin 17) : layer slot 3 = coded slot (shift slot) := by
  apply Array.ext (by simp)
  intro q hq hc
  have inBank : q < 31 := by simpa only [layer_size] using hq
  have done : q < 28 ∨ q - 28 < 3 := Or.inr (by omega)
  have eq := (layer_read slot 3 q inBank).trans (by simp only [if_pos done]; exact (coded_read slot _ q inBank).symm)
  simpa only [Matrix.read, Array.getElem?_eq_getElem hq, Array.getElem?_eq_getElem hc, Option.getD_some] using eq

set_option maxRecDepth 5000 in
private theorem parity_certificate : ∀ i : Fin 3,
    (taps i).foldr (fun q z => read outerRows q ^^^ z) 0 = parityRow i := by
  decide +kernel

set_option maxRecDepth 5000 in
private theorem quotient_certificate : ∀ (slot : Fin 17) (i : Fin 3),
    (3 - shift slot ≤ i.val → clip slot 0 (28 + i.val) = 0) ∧
    clip slot (shift slot) (28 + i.val) = raised slot i.val ^^^
      (if i.val < shift slot then clipShift (dim slot) (shift slot) (parityRow i) else 0) := by
  decide +kernel

private theorem flags (rs : Rows) (sz : rs.size = 31) (slot : Fin 17)
    (x : Nat → Bool) (ph : Bool) : Flags slot (CRTBarrel.frame rs x (dim slot) slot.val ph) := by
  intro q hq
  simp [CRTBarrel.frame, Matrix.basis, sz, Nat.not_lt_of_ge hq]

private theorem taps_low (i : Fin 3) (q : Wire) (mem : q ∈ taps i) : q < 28 := by
  change q ∈ (List.range 28).filter (fun q => (mask i).testBit q) at mem
  exact List.mem_range.mp (List.mem_filter.mp mem).1

private theorem layer_parity (slot : Fin 17) (x : Nat → Bool) (ph : Bool) (done : Nat) (i : Fin 3) :
    CRTBarrel.xorAt (CRTBarrel.frame (layer slot done) x (dim slot) slot.val ph).basis (taps i) =
      rowValue x (clipShift (dim slot) (shift slot) (parityRow i)) (dim slot) := by
  have eval (xs : List Wire) (low : ∀ q ∈ xs, q < 28) :
      CRTBarrel.xorAt (CRTBarrel.frame (layer slot done) x (dim slot) slot.val ph).basis xs =
        rowValue x (clipShift (dim slot) (shift slot) (xs.foldr (fun q z => read outerRows q ^^^ z) 0)) (dim slot) := by
    induction xs with
    | nil => simp [CRTBarrel.xorAt, clip_zero, CRTBarrel.Field.rowValue_zero]
    | cons q qs ih =>
      have hlow : q < (28 : Nat) := low q (by simp)
      have hbank : q < (31 : Nat) := Nat.lt_trans hlow (by decide : 28 < 31)
      rw [CRTBarrel.xorAt, List.foldr_cons, clip_xor, rowValue_xor, ih (fun r hr => low r (List.mem_cons_of_mem _ hr))]
      simp only [CRTBarrel.frame, Matrix.basis, layer_size, if_pos hbank, layer_read slot done q hbank,
        if_pos (Or.inl hlow)]
  exact (eval (taps i) (taps_low i)).trans
    (congrArg (fun z => rowValue x (clipShift (dim slot) (shift slot) z) (dim slot)) (parity_certificate i))

private theorem adjacent_layers (q i : Nat) (apart : q ≠ 28 + i) :
    (q < 28 ∨ q - 28 < i) ↔ (q < 28 ∨ q - 28 < i + 1) := by
  omega

private theorem layer_step (mirror : Bool) (slot : Fin 17) (i : Fin 3) (x : Nat → Bool) (ph : Bool) :
    corrected slot i (CRTBarrel.frame (layer slot (if mirror then i.val + 1 else i.val)) x (dim slot) slot.val ph) =
      CRTBarrel.frame (layer slot (if mirror then i.val else i.val + 1)) x (dim slot) slot.val ph := by
  let current := if mirror then i.val + 1 else i.val
  let next := if mirror then i.val else i.val + 1
  have target : dest i = 28 + i.val := rfl
  apply State.extensionality
  · rfl
  · funext q
    by_cases hit : q = dest i
    · subst q
      have bank : dest i < 31 := Nat.add_lt_add_left i.isLt 28
      have low : ¬ dest i < 28 := Nat.not_lt_of_ge (Nat.le_add_right 28 i.val)
      have index : dest i - 28 = i.val := Nat.add_sub_cancel_left 28 i.val
      have bit (done : Nat) : (CRTBarrel.frame (layer slot done) x (dim slot) slot.val ph).basis (dest i) =
          rowValue x (if i.val < done then clip slot (shift slot) (dest i) else raised slot i.val) (dim slot) := by
        simp only [CRTBarrel.frame, Matrix.basis, layer_size, if_pos bank, layer_read slot done _ bank, low,
          false_or, index]
      have row := (quotient_certificate slot i).2
      change writeBit (CRTBarrel.frame (layer slot current) x (dim slot) slot.val ph).basis (dest i) _ (dest i) =
        (CRTBarrel.frame (layer slot next) x (dim slot) slot.val ph).basis (dest i)
      rw [writeBit, Function.update_self, layer_parity, bit current, bit next, target, row]
      by_cases active : i.val < shift slot
      · cases mirror <;>
          simp [current, next, active, rowValue_xor]
      · cases mirror <;>
          simp [current, next, active]
    · change writeBit (CRTBarrel.frame (layer slot current) x (dim slot) slot.val ph).basis (dest i) _ q =
        (CRTBarrel.frame (layer slot next) x (dim slot) slot.val ph).basis q
      rw [writeBit, Function.update_of_ne hit]
      by_cases bank : q < 31
      · have apart : q ≠ 28 + i.val := fun eq => hit (eq.trans target.symm)
        have adjacent := adjacent_layers q i.val apart
        have same : (q < 28 ∨ q - 28 < current) ↔ (q < 28 ∨ q - 28 < next) := by
          cases mirror
          · exact adjacent
          · exact adjacent.symm
        simp only [CRTBarrel.frame, Matrix.basis, layer_size, if_pos bank, layer_read slot current q bank,
          layer_read slot next q bank, same]
      · simp only [CRTBarrel.frame, Matrix.basis, layer_size, if_neg bank]

private theorem layer_step_forward (slot : Fin 17) (i : Fin 3) (x : Nat → Bool) (ph : Bool) :
    corrected slot i (CRTBarrel.frame (layer slot i.val) x (dim slot) slot.val ph) =
      CRTBarrel.frame (layer slot (i.val + 1)) x (dim slot) slot.val ph :=
  layer_step false slot i x ph

private theorem layer_step_inverse (slot : Fin 17) (i : Fin 3) (x : Nat → Bool) (ph : Bool) :
    corrected slot i (CRTBarrel.frame (layer slot (i.val + 1)) x (dim slot) slot.val ph) =
      CRTBarrel.frame (layer slot i.val) x (dim slot) slot.val ph :=
  layer_step true slot i x ph

private theorem correction_forward (slot : Fin 17) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (corrections false) t (CRTBarrel.frame (layer slot 0) x (dim slot) slot.val ph) =
      CRTBarrel.frame (coded slot (shift slot)) x (dim slot) slot.val ph := by
  rw [corrections_run _ _ _ _ (flags _ (layer_size ..) _ _ _)]
  change corrected slot ⟨2, by decide⟩ (corrected slot ⟨1, by decide⟩
    (corrected slot ⟨0, by decide⟩ _)) = _
  rw [layer_step_forward slot ⟨0, by decide⟩ x ph, layer_step_forward slot ⟨1, by decide⟩ x ph,
    layer_step_forward slot ⟨2, by decide⟩ x ph, layer_done]

private theorem correction_inverse (slot : Fin 17) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (corrections true) t (CRTBarrel.frame (coded slot (shift slot)) x (dim slot) slot.val ph) =
      CRTBarrel.frame (layer slot 0) x (dim slot) slot.val ph := by
  rw [← layer_done, corrections_run _ _ _ _ (flags _ (layer_size ..) _ _ _)]
  change corrected slot ⟨0, by decide⟩ (corrected slot ⟨1, by decide⟩
    (corrected slot ⟨2, by decide⟩ _)) = _
  rw [layer_step_inverse slot ⟨2, by decide⟩ x ph, layer_step_inverse slot ⟨1, by decide⟩ x ph,
    layer_step_inverse slot ⟨0, by decide⟩ x ph]

private def quotientWord (slot : Fin 17) (x : Nat → Bool) : Fin 16 :=
  ⟨fieldWord (3 - shift slot) (fun i => rowValue x (clip slot 0 (28 + i)) (dim slot)),
    lt_of_lt_of_le (fieldWord_small ..) (by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 - shift slot ≤ 4 by omega))⟩

private theorem word_small (slot : Fin 17) (x : Nat → Bool) :
    (quotientWord slot x).val < 2 ^ (3 - shift slot) :=
  fieldWord_small ..

private theorem word_bit (slot : Fin 17) (x : Nat → Bool) (i : Nat) (hi : i < 3) :
    (quotientWord slot x).val.testBit i = rowValue x (clip slot 0 (28 + i)) (dim slot) := by
  by_cases low : i < 3 - shift slot
  · exact fieldWord_bit _ _ _ low
  · have high : 3 - shift slot ≤ i := Nat.le_of_not_lt low
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (word_small slot x)
      (Nat.pow_le_pow_right (by decide : 0 < 2) high)), (quotient_certificate slot ⟨i,hi⟩).1 high]
    exact (CRTBarrel.Field.rowValue_zero ..).symm

private theorem word_raised (slot : Fin 17) (x : Nat → Bool) (i : Nat) (hi : i < 3) :
    ((quotientWord slot x).val <<< (LateQuotientShift.capShift (shift slot)).val).testBit i =
      rowValue x (raised slot i) (dim slot) := by
  have uncapped : ((quotientWord slot x).val <<< (LateQuotientShift.capShift (shift slot)).val) =
      (quotientWord slot x).val <<< shift slot := by
    by_cases within : shift slot ≤ 4
    · simp [LateQuotientShift.capShift, Nat.min_eq_left within]
    · have z : 3 - shift slot = 0 := by omega
      have small := word_small slot x
      rw [z, Nat.pow_zero] at small
      rw [show (quotientWord slot x).val = 0 by omega]
      simp
  rw [uncapped, Nat.testBit_shiftLeft]
  by_cases moved : shift slot ≤ i
  · simp only [raised, moved, decide_true, Bool.true_and]
    exact word_bit slot x _ (by omega)
  · simp [raised, moved, CRTBarrel.Field.rowValue_zero]

private theorem shiftPort_low : ∀ i : Fin 3, shiftPort i.val = 28 + i.val := by decide

private theorem selector_projection : ∀ (slot : Fin 17) (q : Fin 6), 3 ≤ q.val →
    31 ≤ shiftPort q.val ∧
    CRTBarrel.flags 31 slot.val (shiftPort q.val) =
      LateQuotientShift.admittedBit false false (LateQuotientShift.capShift (shift slot)) 0 q.val := by
  decide +kernel

private theorem quotient_admission (shifted : Bool) (slot : Fin 17) (rs : Rows) (sz : rs.size = 31)
    (x : Nat → Bool) (ph : Bool)
    (qRows : ∀ i : Fin 3, read rs (28 + i.val) =
      if shifted then raised slot i.val else clip slot 0 (28 + i.val)) :
    QuotientFrame shifted slot (quotientWord slot x) (CRTBarrel.frame rs x (dim slot) slot.val ph) := by
  have small : (quotientWord slot x).val <
      2 ^ (LateQuotientShift.quotientWidth false - (LateQuotientShift.capShift (shift slot)).val) := by
    rw [LateQuotientShift.capShift_width]
    exact word_small ..
  apply (LateQuotientShift.frame_iff false shifted shiftPort _ _ _ small).mpr
  intro q hq
  have bound : q < 6 := Finset.mem_range.mp hq
  by_cases low : q < 3
  · have bank : 28 + q < 31 := Nat.add_lt_add_left low 28
    rw [shiftPort_low ⟨q,low⟩]
    simp only [CRTBarrel.frame, Matrix.basis, sz, if_pos bank, qRows ⟨q,low⟩,
      LateQuotientShift.admittedBit, LateQuotientShift.quotientWidth, Bool.false_eq_true, if_false,
      if_pos low]
    cases shifted
    · exact (word_bit slot x q low).symm
    · exact (word_raised slot x q low).symm
  · have projection := selector_projection slot ⟨q,bound⟩ (Nat.le_of_not_lt low)
    have independent : LateQuotientShift.admittedBit false shifted
        (LateQuotientShift.capShift (shift slot)) (quotientWord slot x) q =
        LateQuotientShift.admittedBit false false (LateQuotientShift.capShift (shift slot)) 0 q := by
      simp only [LateQuotientShift.admittedBit, LateQuotientShift.quotientWidth,
        Bool.false_eq_true, if_false, if_neg low]
    exact (flags rs sz slot x ph (shiftPort q) projection.1).trans
      (projection.2.trans independent.symm)

private theorem shift_pair (slot : Fin 17) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    let left := CRTBarrel.frame (scalarFrame slot) x (dim slot) slot.val ph
    let right := CRTBarrel.frame (layer slot 0) x (dim slot) slot.val ph
    run (shiftProgram false) t left = right ∧ run (shiftProgram true) t right = left := by
  intro left right
  have l : QuotientFrame false slot (quotientWord slot x) left := by
    apply quotient_admission false slot _ (scalar_size slot)
    intro i
    change read (scalarFrame slot) (28 + i.val) = clip slot 0 (28 + i.val)
    rw [scalar_read slot _ (Nat.add_lt_add_left i.isLt 28),
      if_neg (Nat.not_lt_of_ge (Nat.le_add_right 28 i.val))]
  have r : QuotientFrame true slot (quotientWord slot x) right := by
    apply quotient_admission true slot _ (layer_size slot 0)
    intro i
    change read (layer slot 0) (28 + i.val) = raised slot i.val
    have non : ¬ (28 + i.val < 28 ∨ 28 + i.val - 28 < 0) := by omega
    rw [layer_read slot 0 _ (Nat.add_lt_add_left i.isLt 28), if_neg non, Nat.add_sub_cancel_left]
  have agree : ∀ q, q ∉ (LateQuotientShift.ports false).image shiftPort → right.basis q = left.basis q := by
    intro q free
    by_cases known : q < 31
    · have below : q < 28 := by
        by_contra! above
        have eq : 28 + (q - 28) = q := Nat.add_sub_of_le above
        have within : 28 + (q - 28) < 28 + 3 := eq.symm ▸ known
        have high : q - 28 < 3 := Nat.lt_of_add_lt_add_left within
        have port : q - 28 ∈ LateQuotientShift.ports false :=
          Finset.mem_range.mpr (Nat.lt_trans high (by decide : 3 < 6))
        exact free (Finset.mem_image.mpr ⟨q - 28, port, (shiftPort_low ⟨q - 28,high⟩).trans eq⟩)
      simp only [right, left, CRTBarrel.frame, Matrix.basis, layer_size, scalar_size, if_pos known,
        layer_read slot 0 q known, scalar_read slot q known, if_pos below, if_pos (Or.inl below)]
    · have ge := Nat.le_of_not_lt known
      exact (flags _ (layer_size ..) _ _ _ q ge).trans ((flags _ (scalar_size ..) _ _ _ q ge).symm)
  have samePhase : right.phase = left.phase := by
    simp only [right, left, CRTBarrel.frame]
  have forwardOut : QuotientFrame (!false) slot (quotientWord slot x) right := by
    change QuotientFrame true slot (quotientWord slot x) right
    exact r
  have inverseOut : QuotientFrame (!true) slot (quotientWord slot x) left := by
    change QuotientFrame false slot (quotientWord slot x) left
    exact l
  have forward : run (shiftProgram false) t left = right :=
    shift_eq_of_frames false slot (quotientWord slot x) left right t l forwardOut samePhase agree
  have inverse : run (shiftProgram true) t right = left :=
    shift_eq_of_frames true slot (quotientWord slot x) right left t r inverseOut samePhase.symm
      (fun q free => (agree q free).symm)
  exact ⟨forward,inverse⟩

private theorem middle_run (scalar : ScalarAction) (slot : Fin 17) (mirror : Bool)
    (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (middle mirror) t (CRTBarrel.frame (coded slot (entryShift mirror slot.val)) x (dim slot) slot.val ph) =
      CRTBarrel.frame (coded slot (exitShift mirror slot.val)) x (dim slot) slot.val ph := by
  cases mirror
  · simp only [middle, Bool.false_eq_true, if_false, entryShift, exitShift, run_append]
    rw [scalar_run _ (coded_size ..), (scalar slot).1, (shift_pair slot x ph _).1,
      correction_forward]
  · simp only [middle, if_true, entryShift, exitShift, run_append]
    rw [correction_inverse, (shift_pair slot x ph _).2, scalar_run _ (scalar_size _),
      (scalar slot).2]

private theorem encode_run (coordinates : BasisCertificate) (bounds : BasisBounds) (slot : Fin 17)
    (k : Nat) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (cnotProgram outerOps) t (CRTBarrel.frame (CRTBarrel.plain 31 (dim slot) k) x (dim slot) slot.val ph) =
      CRTBarrel.frame (coded slot k) x (dim slot) slot.val ph := by
  have mapped : applyOps outerOps (CRTBarrel.plain 31 (dim slot) k) = coded slot k := by
    rw [CRTBarrel.plain, apply_map outerOps (clipShift (dim slot) k) (clip_zero (dim slot) k)
      (clip_xor (dim slot) k) (units 31), coordinates, coded]
  have step := run_ops outerOps (CRTBarrel.plain 31 (dim slot) k) x (dim slot) (CRTBarrel.flags 31 slot.val) ph t
    (fun pair hp => by simpa only [plain_size] using ⟨(bounds pair hp).1,(bounds pair hp).2.1⟩)
  rw [mapped] at step
  simpa only [CRTBarrel.frame, plain_size, coded_size] using step

private theorem decode_run (coordinates : BasisCertificate) (bounds : BasisBounds) (slot : Fin 17)
    (k : Nat) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (cnotProgram outerOps).reverse t (CRTBarrel.frame (coded slot k) x (dim slot) slot.val ph) =
      CRTBarrel.frame (CRTBarrel.plain 31 (dim slot) k) x (dim slot) slot.val ph := by
  have step := reverse_cnots outerOps (fun pair hp => (bounds pair hp).2.2)
    (CRTBarrel.frame (CRTBarrel.plain 31 (dim slot) k) x (dim slot) slot.val ph) [] t
  rw [show cnotProgram outerOps.reverse = (cnotProgram outerOps).reverse from List.map_reverse,
    encode_run coordinates bounds] at step
  exact step

/-- All measurement outcomes are allowed. The outer basis is the exact original 2,319-gate model. -/
theorem logical_run (coordinates : BasisCertificate) (bounds : BasisBounds) (scalar : ScalarAction)
    (slot : Fin 17) (mirror : Bool) (x : Nat → Bool) (ph : Bool) (t : List Bool) :
    run (logical mirror) t
      (CRTBarrel.frame (CRTBarrel.plain 31 (dim slot) (entryShift mirror slot.val)) x (dim slot) slot.val ph) =
      CRTBarrel.frame (CRTBarrel.plain 31 (dim slot) (exitShift mirror slot.val)) x (dim slot) slot.val ph := by
  rw [logical, run_append, run_append, encode_run coordinates bounds, middle_run scalar,
    decode_run coordinates bounds]


def bounds (mir : Bool) : Nat × Nat × Nat :=
  if mir then (56, 6, 1880) else (56, 6, 1884)

private theorem shift_price (mir : Bool) : CRTBarrel.Resources.count (shiftProgram mir) = ⟨2, 0, 10⟩ := by
  cases mir <;> decide +kernel

private theorem correction_price (mir : Bool) : CRTBarrel.Resources.count (corrections mir) = ⟨3, 0, 181⟩ := by
  cases mir <;> decide +kernel

private theorem basis_prices :
    CRTBarrel.Resources.count (cnotProgram outerOps) = ⟨0, 0, 434⟩ ∧
      CRTBarrel.Resources.count (cnotProgram outerOps).reverse = ⟨0, 0, 434⟩ := by
  have len : outerOps.length = 434 := by decide +kernel
  have h1 := (CRTBarrel.Resources.cxMap outerOps Prod.fst Prod.snd).trans
    (congrArg (fun k => (⟨0, 0, k⟩ : CRTBarrel.Resources.Count)) len)
  have h2 := (CRTBarrel.Resources.reverse (cnotProgram outerOps)).trans h1
  exact ⟨h1, h2⟩

private theorem append_price {p q : Program} {a b : CRTBarrel.Resources.Count}
    (hp : CRTBarrel.Resources.count p = a) (hq : CRTBarrel.Resources.count q = b) :
    CRTBarrel.Resources.count (p ++ q) = CRTBarrel.Resources.add a b :=
  (CRTBarrel.Resources.append p q).trans (congrArg₂ CRTBarrel.Resources.add hp hq)

attribute [local irreducible] CRTBarrel.Resources.count cnotProgram components outerOps in
theorem costs (mir : Bool) :
    CRTBarrel.Resources.count (logical mir) = ⟨(bounds mir).1, (bounds mir).2.1, (bounds mir).2.2⟩ := by
  have b := basis_prices.1
  have r := basis_prices.2
  have f := CRTBarrel.Resources.components_count 31 mir 0 factors
    (fun pair hp => CRTBarrel.field_count pair.1 (factors_used pair hp) mir)
  have s := shift_price mir
  have c := correction_price mir
  cases mir
  · unfold logical middle
    exact (append_price (append_price b (append_price f (append_price s c))) r).trans (by decide +kernel)
  · unfold logical middle
    exact (append_price (append_price b (append_price c (append_price s f))) r).trans (by decide +kernel)

private theorem basis_fits : CRTBarrel.Placement.Fits (· < 57) (cnotProgram outerOps) := by
  intro instr h
  change instr ∈ outerOps.map (fun (a, b) => Instr.CX a b) at h
  obtain ⟨⟨a, b⟩, member, rfl⟩ := List.mem_map.mp h
  obtain ⟨ha, hb, distinct⟩ := basis_bounds (a, b) member
  refine ⟨distinct, ?_⟩
  intro q hq
  simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl <;> (unfold Wire at *; omega)

theorem program_fits (mir : Bool) : CRTBarrel.Placement.Fits (· < 57) (logical mir) := by
  have b := basis_fits
  have r := CRTBarrel.Placement.fits_reverse b
  have s : CRTBarrel.Placement.Fits (· < 57) (shiftProgram mir) := by
    cases mir <;> exact ECDSAAdd.Entrant.StairPacket.Late15EHelpers.coherent_fits (by decide +kernel)
  have c : CRTBarrel.Placement.Fits (· < 57) (corrections mir) := by
    cases mir <;> exact ECDSAAdd.Entrant.StairPacket.Late15EHelpers.coherent_fits (by decide +kernel)
  have f := CRTBarrel.components_fits 31 mir 0 factors (by decide +kernel) factors_used
  cases mir
  · exact CRTBarrel.Placement.fits_append (CRTBarrel.Placement.fits_append b
      (CRTBarrel.Placement.fits_append f (CRTBarrel.Placement.fits_append s c))) r
  · exact CRTBarrel.Placement.fits_append (CRTBarrel.Placement.fits_append b
      (CRTBarrel.Placement.fits_append c (CRTBarrel.Placement.fits_append s f))) r

end ECDSAAdd.Entrant.StairPacket.LateResidue10E_440_h31.Caller
end Merge_W2A_CRT

-- ===== MERGED W2A_E5Defs =====
section Merge_W2A_E5Defs
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairPacket.ArchiveE5_h31
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.StairPacket ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.ArchivePortAction
open ECDSAAdd.Entrant.StairArchiveIntegerHook
open ECDSAAdd.Entrant.CodecBitSliceVerify
open ECDSAAdd.Entrant.StairPacket.Shadow15End

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

/-- Bank 86 at e5 entry: the `archiveLoadP15E` formula (MainM0 5972-5990) at next tick `t = 440`,
`e0 = 1600 = 1603` (e4's leave hands off at 440 with pending cells 1609..1611). -/
def loadPortsE5 : List Wire :=
  cellsLoadP 440 ++ [1600 + 6, 1600 + 7, 1600 + 8] ++
    (List.range 132).map (archScratch15E 440 (1600))

def restorePortsE5 : List Wire :=
  cellsRestoreP 440 ++ (List.range 134).map (archScratch15E 440 (1600))

def archiveLoadE5 (d : Bool) : Program :=
  renameProgram (fun q => loadPortsE5.getD q 0)
    (if d then ReducedWindowArchives.load0 else ReducedWindowArchives.load1) ++ moveLoadP 440

def archiveRestoreE5 (d : Bool) : Program :=
  renameProgram (fun q => restorePortsE5.getD q 0)
    (if d then ReducedWindowArchives.restore0 else ReducedWindowArchives.restore1) ++
    moveRestoreP 440 (1600 + 6)

def rawPortsList : List Wire :=
  [446, 1639, 447, 1638, 448, 1637, 449, 1636, 450, 1635,
   451, 1634, 452, 1633, 453, 1632, 454, 1631, 455, 1630,
   1606, 1607, 1608] ++
  (List.range 44).map (1556 + ·) ++
  (List.range 18).map (1610 + ·) ++
  (List.range 72).map (862 + ·)

def rawPorts (i : Fin 157) : Wire := rawPortsList.getD i 0

def codePortsList : List Wire :=
  [446, 1639, 447, 1638, 448, 449, 1636, 450,
   451, 1634, 452, 1633, 453, 454, 1631, 455] ++
  (List.range 44).map (1556 + ·) ++
  (List.range 18).map (1610 + ·) ++
  (List.range 72).map (862 + ·) ++
  [1637, 1635, 1632, 1630, 1606, 1607, 1608]

def codePorts (i : Fin 157) : Wire := codePortsList.getD i 0

def loadMapList : List Wire :=
  [446, 1639, 447, 1638, 448, 1637, 449, 1636, 450, 1635,
   451, 1634, 452, 1633, 453, 1632, 454, 1631, 455, 1630,
   1606, 1607, 1608] ++
  (List.range 44).map (1556 + ·) ++
  (List.range 18).map (1610 + ·) ++
  (List.range 70).map (862 + ·)

def loadMap (q : Wire) : Wire := loadPortsE5.getD q 0

theorem loadMapList_eq : loadPortsE5 = loadMapList := by decide +kernel
def loadMoves : List (Wire × Wire) := (Partial.moveLoadPairs 440).map Prod.swap
def loadRouteList : List (Fin 157) := ArchiveJ.loadRouteList
def loadRoute (i : Fin 157) : Fin 157 := loadRouteList.getD i 0

def restoreMapList : List Wire :=
  [446, 1639, 447, 1638, 448, 449, 1636, 450,
   451, 1634, 452, 1633, 453, 454, 1631, 455] ++
  (List.range 44).map (1556 + ·) ++
  (List.range 18).map (1610 + ·) ++
  (List.range 72).map (862 + ·)

def restoreMap (q : Wire) : Wire := restorePortsE5.getD q 0

theorem restoreMapList_eq : restorePortsE5 = restoreMapList := by decide +kernel
def restoreMoves : List (Wire × Wire) := (Partial.moveRestorePairs 440 (1600 + 6)).map Prod.swap
def restoreRouteList : List (Fin 157) := ArchiveJ.restoreRouteList
def restoreRoute (i : Fin 157) : Fin 157 := restoreRouteList.getD i 0

theorem load_program (d : Bool) :
    archiveLoadE5 d = StairArchiveIntegerHook.placed loadMap (op true d) ++ moves loadMoves := by
  cases d <;> rfl

theorem restore_program (d : Bool) :
    archiveRestoreE5 d = StairArchiveIntegerHook.placed restoreMap (op false d) ++ moves restoreMoves := by
  cases d <;> rfl

theorem load_unique : Function.Injective rawPorts :=
  injective_list rawPortsList (by decide +kernel) (by decide +kernel)

theorem restore_unique : Function.Injective codePorts :=
  injective_list codePortsList (by decide +kernel) (by decide +kernel)

theorem load_map : ∀ q : Fin 155, loadMap q = rawPorts ⟨q, by omega⟩ := by
  have h1 : (loadMapList.all fun x => decide (x < 2 ^ 11)) = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  have h2 : (rawPortsList.all fun x => decide (x < 2 ^ 11)) = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  intro q
  simp only [loadMap, loadMapList_eq, rawPorts, ECDSAAdd.Entrant.WSlimV3.tget_tpack' 11 _ h1,
    ECDSAAdd.Entrant.WSlimV3.tget_tpack' 11 _ h2]
  revert q
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

theorem load_route : ∀ i, backMap loadMoves (codePorts i) = rawPorts (loadRoute i) := by
  have h1 : (codePortsList.all fun x => decide (x < 2 ^ 11)) = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  have h2 : (rawPortsList.all fun x => decide (x < 2 ^ 11)) = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  have h3 : ((loadRouteList.map Fin.val).all fun x => decide (x < 2 ^ 11)) = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  intro i
  simp only [codePorts, rawPorts, loadRoute, ECDSAAdd.Entrant.WSlimV3.fin_getD_val, Fin.val_zero, Fin.isValue,
    ECDSAAdd.Entrant.WSlimV3.tget_tpack' 11 _ h1, ECDSAAdd.Entrant.WSlimV3.tget_tpack' 11 _ h2,
    ECDSAAdd.Entrant.WSlimV3.tget_tpack' 11 _ h3]
  revert i
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

theorem load_sort : ∀ i, loadRoute i = i ∨ (16 ≤ i.val ∧ 16 ≤ (loadRoute i).val) := by
  have h1 : ((loadRouteList.map Fin.val).all fun x => decide (x < 2 ^ 11)) = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  intro i
  simp only [loadRoute, Fin.ext_iff, ECDSAAdd.Entrant.WSlimV3.fin_getD_val, Fin.val_zero, Fin.isValue,
    ECDSAAdd.Entrant.WSlimV3.tget_tpack' 11 _ h1]
  revert i
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

theorem load_scope : ∀ p ∈ loadMoves, (∃ i, rawPorts i = p.1) ∧ (∃ i, rawPorts i = p.2) := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

theorem load_run (d : Bool) (row : Nat) (hr : row < 63145) (s : State) (m : List Bool)
    (ready : Frame rawPorts (startCols true d) row s) :
    let t := run (archiveLoadE5 d) m s
    t.phase = s.phase ∧ Frame codePorts (endCols true d) row t ∧
    ∀ q, (∀ i, rawPorts i ≠ q) → t.basis q = s.basis q := by
  rw [load_program]
  apply packet true d rawPorts codePorts loadMap loadMoves loadRoute load_unique _
    (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) load_route load_sort load_scope row hr s m ready
  intro q h
  have lim : q < 155 := by cases d <;> exact h
  exact ⟨⟨q, by omega⟩, rfl, load_map ⟨q, lim⟩⟩

theorem restore_map : ∀ q : Fin 150, restoreMap q = codePorts ⟨q, by omega⟩ := by
  have h1 : (restoreMapList.all fun x => decide (x < 2 ^ 11)) = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  have h2 : (codePortsList.all fun x => decide (x < 2 ^ 11)) = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  intro q
  simp only [restoreMap, restoreMapList_eq, codePorts, ECDSAAdd.Entrant.WSlimV3.tget_tpack' 11 _ h1,
    ECDSAAdd.Entrant.WSlimV3.tget_tpack' 11 _ h2]
  revert q
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

theorem restore_route : ∀ i, backMap restoreMoves (rawPorts i) = codePorts (restoreRoute i) := by
  have h1 : (rawPortsList.all fun x => decide (x < 2 ^ 11)) = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  have h2 : (codePortsList.all fun x => decide (x < 2 ^ 11)) = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  have h3 : ((restoreRouteList.map Fin.val).all fun x => decide (x < 2 ^ 11)) = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  intro i
  simp only [codePorts, rawPorts, restoreRoute, ECDSAAdd.Entrant.WSlimV3.fin_getD_val, Fin.val_zero, Fin.isValue,
    ECDSAAdd.Entrant.WSlimV3.tget_tpack' 11 _ h1, ECDSAAdd.Entrant.WSlimV3.tget_tpack' 11 _ h2,
    ECDSAAdd.Entrant.WSlimV3.tget_tpack' 11 _ h3]
  revert i
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

theorem restore_sort : ∀ i, restoreRoute i = i ∨ (23 ≤ i.val ∧ 23 ≤ (restoreRoute i).val) := by
  have h1 : ((restoreRouteList.map Fin.val).all fun x => decide (x < 2 ^ 11)) = true := by
    (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
  intro i
  simp only [restoreRoute, Fin.ext_iff, ECDSAAdd.Entrant.WSlimV3.fin_getD_val, Fin.val_zero, Fin.isValue,
    ECDSAAdd.Entrant.WSlimV3.tget_tpack' 11 _ h1]
  revert i
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

theorem restore_scope : ∀ p ∈ restoreMoves, (∃ i, codePorts i = p.1) ∧ (∃ i, codePorts i = p.2) := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

theorem restore_run (d : Bool) (row : Nat) (hr : row < 63145) (s : State) (m : List Bool)
    (ready : Frame codePorts (startCols false d) row s) :
    let t := run (archiveRestoreE5 d) m s
    t.phase = s.phase ∧ Frame rawPorts (endCols false d) row t ∧
    ∀ q, (∀ i, codePorts i ≠ q) → t.basis q = s.basis q := by
  rw [restore_program]
  apply packet false d codePorts rawPorts restoreMap restoreMoves restoreRoute restore_unique _
    (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)) restore_route restore_sort restore_scope row hr s m ready
  intro q h
  have lim : q < 150 := by cases d <;> exact h
  exact ⟨⟨q, by omega⟩, rfl, restore_map ⟨q, lim⟩⟩

theorem code_from_raw : ∀ i, ∃ j, rawPorts j = codePorts i := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

theorem roundtrip (d : Bool) (row : Nat) (hr : row < 63145) (s : State) (m n : List Bool)
    (ready : Frame rawPorts raw row s) :
    run (archiveRestoreE5 d) n (run (archiveLoadE5 d) m s) = s := by
  have f := load_run d row hr s m ready
  have b := restore_run d row hr _ n f.2.1
  apply state_eq
  · exact b.1.trans f.1
  · intro q
    by_cases h : ∃ i, rawPorts i = q
    · obtain ⟨i, rfl⟩ := h
      exact (b.2.1 i).trans (ready i).symm
    · have no : ∀ i, rawPorts i ≠ q := fun i eq => h ⟨i, eq⟩
      have noc : ∀ i, codePorts i ≠ q := by
        intro i; obtain ⟨j, eq⟩ := code_from_raw i
        exact eq ▸ no j
      exact (b.2.2 q noc).trans (f.2.2 q no)

theorem archiveE5_dom : ∀ i : Fin 157, WindowCovered.domainW (rawPorts i) = true := by
  decide +kernel

attribute [local irreducible] ReducedWindowArchives.load0 ReducedWindowArchives.load1
  ReducedWindowArchives.restore0 ReducedWindowArchives.restore1 in
theorem archiveE5_counts (d : Bool) :
    toffoliCount (archiveLoadE5 d) = 41 ∧
    measurementCount (archiveLoadE5 d) = (if d then 48 else 49) ∧
    toffoliCount (archiveRestoreE5 d) = (if d then 50 else 51) ∧
    measurementCount (archiveRestoreE5 d) = (if d then 43 else 44) := by
  obtain ⟨l1, l2, _, l4, l5, _⟩ := moves_counts 440 (1600 + 6)
  obtain ⟨m1, m2, _, m4, m5, _⟩ := moves240_counts
  have r1 : ∀ (f : Wire → Wire) (p : Program), toffoliCount (renameProgram f p) = toffoliCount p :=
    fun f p => (renameProgram_counts f p).1
  have r2 : ∀ (f : Wire → Wire) (p : Program), measurementCount (renameProgram f p) = measurementCount p :=
    fun f p => (renameProgram_counts f p).2
  have hL : toffoliCount (archiveLoadE5 d) = toffoliCount (archiveLoad240 d) ∧
      measurementCount (archiveLoadE5 d) = measurementCount (archiveLoad240 d) := by
    simp only [archiveLoadE5, archiveLoad240, toffoliCount_append, measurementCount_append,
      r1, r2, l1, l2, m1, m2, and_self]
  have hR : toffoliCount (archiveRestoreE5 d) = toffoliCount (archiveRestore240 d) ∧
      measurementCount (archiveRestoreE5 d) = measurementCount (archiveRestore240 d) := by
    simp only [archiveRestoreE5, archiveRestore240, toffoliCount_append, measurementCount_append,
      r1, r2, l4, l5, m4, m5, and_self]
  cases d
  · exact ⟨hL.1.trans PartialCosts.part9.1, hL.2.trans PartialCosts.part9.2,
      hR.1.trans PartialCosts.part43.1, hR.2.trans PartialCosts.part43.2⟩
  · exact ⟨hL.1.trans PartialCosts.part25.1, hL.2.trans PartialCosts.part25.2,
      hR.1.trans PartialCosts.part57.1, hR.2.trans PartialCosts.part57.2⟩

theorem load_cover (d : Bool) : wires (archiveLoadE5 d) ⊆ rawPortsList.toFinset := by
  rw [load_program, wires_append, Finset.union_subset_iff]
  constructor
  · rw [StairArchiveIntegerHook.placed, renameProgram_support]
    intro q member
    obtain ⟨w, used, rfl⟩ := Finset.mem_image.mp member
    have bound := Finset.mem_range.mp (sub (op true d) used)
    have small : w < 155 := by cases d <;> exact bound
    have inside : ∀ j : Fin 155, loadMap j ∈ rawPortsList := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    exact List.mem_toFinset.mpr (inside ⟨w, small⟩)
  · (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

theorem archiveE5_phys (d : Bool) :
    GatePhysical (archiveLoadE5 d) ∧ GatePhysical (archiveRestoreE5 d) := by
  have hlenL : loadPortsE5.length = 155 := by simp [loadPortsE5, cellsLoadP]
  have hlenR : restorePortsE5.length = 150 := by simp [restorePortsE5, cellsRestoreP]
  have hndL : loadPortsE5.Nodup := by
    rw [loadMapList_eq]; decide +kernel
  have hndR : restorePortsE5.Nodup := by
    rw [restoreMapList_eq]; decide +kernel
  have hmvL : (Partial.moveLoadPairs 440).all (fun p => decide (p.1 ≠ p.2)) = true := by decide +kernel
  have hmvR : (Partial.moveRestorePairs 440 (1600 + 6)).all (fun p => decide (p.1 ≠ p.2)) = true := by
    decide +kernel
  have hpL : GatePhysical (Partial.moveLoadP 440) :=
    (Partial.physical_of_proper _ (Partial.proper_swapsG _ (fun p hp => of_decide_eq_true (List.all_eq_true.mp hmvL p hp)))).1
  have hpR : GatePhysical (Partial.moveRestoreP 440 (1600 + 6)) :=
    (Partial.physical_of_proper _ (Partial.proper_swapsG _ (fun p hp => of_decide_eq_true (List.all_eq_true.mp hmvR p hp)))).1
  exact ⟨WindowPhysicalW.appP (WindowPhysicalW.load_codec_phys _ hndL hlenL.ge d) hpL,
    WindowPhysicalW.appP (WindowPhysicalW.restore_codec_phys _ hndR hlenR.ge d) hpR⟩

theorem restore_cover (d : Bool) : wires (archiveRestoreE5 d) ⊆ codePortsList.toFinset := by
  rw [restore_program, wires_append, Finset.union_subset_iff]
  constructor
  · rw [StairArchiveIntegerHook.placed, renameProgram_support]
    intro q member
    obtain ⟨w, used, rfl⟩ := Finset.mem_image.mp member
    have bound := Finset.mem_range.mp (sub (op false d) used)
    have small : w < 150 := by cases d <;> exact bound
    have inside : ∀ j : Fin 150, restoreMap j ∈ codePortsList := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    exact List.mem_toFinset.mpr (inside ⟨w, small⟩)
  · (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

theorem archiveE5_cov (d : Bool) :
    WindowCovered.CoveredW (archiveLoadE5 d) ∧ WindowCovered.CoveredW (archiveRestoreE5 d) := by
  have hL : WindowCovered.CoveredW (archiveLoadE5 d) := fun q hq => by
    have hm := List.mem_toFinset.mp (load_cover d hq)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    have hlen : rawPortsList.length = 157 := by decide
    have eq : rawPorts ⟨i, hlen ▸ hi⟩ = rawPortsList[i] := by
      simp [rawPorts, List.getD_eq_getElem?_getD, hi]
    exact eq ▸ archiveE5_dom ⟨i, hlen ▸ hi⟩
  have hR_sub : wires (archiveRestoreE5 d) ⊆ codePortsList.toFinset := restore_cover d
  have hR : WindowCovered.CoveredW (archiveRestoreE5 d) := fun q hq => by
    have hm := List.mem_toFinset.mp (hR_sub hq)
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hm
    have hlen : codePortsList.length = 157 := by decide
    have hc_dom : ∀ k : Fin 157, WindowCovered.domainW (codePorts k) = true := fun k => by
      obtain ⟨r, hr⟩ := code_from_raw k
      exact hr ▸ archiveE5_dom r
    have eq : codePorts ⟨i, hlen ▸ hi⟩ = codePortsList[i] := by
      simp [codePorts, List.getD_eq_getElem?_getD, hi]
    exact eq ▸ hc_dom ⟨i, hlen ▸ hi⟩
  exact ⟨hL, hR⟩

theorem archiveE5_slots (d : Bool) :
    Challenge.gateSlots (archiveLoadE5 d) ≤ 16000 ∧ Challenge.gateSlots (archiveRestoreE5 d) ≤ 13000 := by
  obtain ⟨_, _, l3, _, _, l6⟩ := moves_counts 440 (1600 + 6)
  obtain ⟨_, _, m3, _, _, m6⟩ := moves240_counts
  have hL : Challenge.gateSlots (archiveLoadE5 d) = Challenge.gateSlots (archiveLoad240 d) := by
    simp only [archiveLoadE5, archiveLoad240, Challenge.gateSlots_append, Baselines.rename_gateSlots, l3, m3]
  have hR : Challenge.gateSlots (archiveRestoreE5 d) = Challenge.gateSlots (archiveRestore240 d) := by
    simp only [archiveRestoreE5, archiveRestore240, Challenge.gateSlots_append, Baselines.rename_gateSlots, l6, m6]
  rw [hL, hR]
  cases d
  · have a := WindowSlots.part9; have b := WindowSlots.part43; exact ⟨by omega, by omega⟩
  · have a := WindowSlots.part25; have b := WindowSlots.part57; exact ⟨by omega, by omega⟩

/-- `archive_run15E` shape (MainA 11654) for bank 86 at e5 entry. -/
theorem archive_run (d : Bool) (row : Nat) (hr : row < 63145) (s : State) (m : List Bool)
    (raw : Frame rawPorts ArchivePortAction.raw row s) :
    let t := run (archiveLoadE5 d) m s
    t.phase = s.phase ∧ Frame codePorts (code d) row t ∧
    (∀ q, (∀ i, rawPorts i ≠ q) → t.basis q = s.basis q) ∧
    (∀ n, run (archiveRestoreE5 d) n t = s) := by
  have f := load_run d row hr s m raw
  exact ⟨f.1, f.2.1, f.2.2, fun n => roundtrip d row hr s m n raw⟩




end ECDSAAdd.Entrant.StairPacket.ArchiveE5_h31


namespace ECDSAAdd.Entrant.StairPacket.Shadow10End_h31

open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket ECDSAAdd.Entrant.StairPacket.Partial ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Baselines ECDSAAdd.Challenge

set_option maxHeartbeats 2500000
set_option maxRecDepth 25000

/-! ### Section 1: constants, shape, routing -/

/-- Start tick of `e5`. -/
abbrev sE5 : Nat := 440
/-- Native shadow cutoff (`k = 10`). -/
abbrev hE5 : Nat := 31
/-- The 15-frame cutoff of the entry cut (`sb15E 440 = 29`): `far hEnterE5 15 = far hE5 10`. -/
abbrev hEnterE5 : Nat := 26
/-- The stock cutoff at the exit 450 (`Shadow7.sbP 450`). -/
abbrev nextHE5 : Nat := 24

def shapeE5 : IntegerPacket.Shape where
  start := sE5
  length := 10
  mid := hE5 + 10
  rangeEnd := by decide
  extent := by decide
  midBound := by decide

def netE5 (a : Nat) : Wire → Wire := OB5.sig (sE5 + a)

def windowNetE5 : Wire → Wire := OB5.sig (sE5 + 9)

def mappedBasisE5 (s : BasisState) : BasisState := fun q => s (windowNetE5 q)

def routedE5 (a : Nat) : Nat → Program
  | 0 => []
  | n + 1 =>
    renameProgram (netE5 a) (skywalkIntegerTick (IntegerPacket.ports shapeE5 a)) ++ routedE5 (a + 1) n

def unroutedE5 (a : Nat) : Nat → Program
  | 0 => []
  | n + 1 =>
    unroutedE5 (a + 1) n ++
      renameProgram (netE5 a) (ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick
        (IntegerPacket.ports shapeE5 a) (IntegerPacket.ports shapeE5 a).half.length)

def onRailsE5 (i : Nat) (z : SkywalkRails.State) (b : BasisState) : Prop :=
  ready shapeE5 i z (mappedBasisE5 b)

def physicalCellsE5 (s : State) : List (Bool × Bool) :=
  readCells shapeE5 0 10 (mappedBasisE5 s.basis)

namespace TickCutE5
open ECDSAAdd Arithmetic IntegerPacket TickCut.Receiver TickCut.Hosted TickCut.Static TickCut.Tail

def onRailsE5Plus (i : Nat) (z : SkywalkRails.State) (b : BasisState) : Prop :=
  readyPlus shapeE5 i z (mappedBasisE5 b)

end TickCutE5

/-- The high reverse tail (`TickCut15E.unrouted15EHigh`). One name only: `Shadow10End_h31.unroutedE5High`. -/
def unroutedE5High (i n : Nat) : Program :=
  renameProgram windowNetE5 (TickCut.Receiver.backHigh shapeE5 i n)

/-! ### Section 2: physical geometry (L-shifted 15E recipe) and barrel placement -/

def e0E5 : Nat := hE5 + 1569             -- 1603
def a0E5 : Nat := sE5 + hE5 + 27         -- 501
def b0E5 : Nat := hE5 + 787              -- 821
def wpE5 : Nat := railP sE5 - hE5 - 10   -- 29
def adjWE5 : Nat := wpE5 - 1             -- 28
def liveWE5 : Nat := (512 - (sE5 + 10)) - hE5   -- 28
/-- Join columns kept on the A rail: bits `hE5 + i < nextHE5 + 17` (the stock 15-cut at 450). -/
def lowsE5 : Nat := 17 + nextHE5 - hE5   -- 7
/-- `Shadow7.wpP 450`. -/
def nextWpE5 : Nat := railP (sE5 + 10) - nextHE5 - 15   -- 24
/-- `Shadow7.e0P 450`. -/
def nextE0E5 : Nat := 1574 + nextHE5     -- 1598

def poolWE5 (i : Nat) : Wire :=
  if 1593 + i < e0E5 then 1593 + i
  else if 1603 + i + sE5 < 2055 then 1603 + i
  else a0E5 + 12 + (1603 + i + sE5 - 2055)

def bankWE5 (i : Nat) : Wire :=
  if i < 3 then e0E5 + i
  else if i < wpE5 then bTopP sE5 + 1 + i - wpE5
  else poolWE5 (i - wpE5)

/-- 16 tag positions (the CRT barrel's field cores are wired for 16): the 11 live 10-tick tags (`gen10`
`tagsP10`), then five packet-carry wires that no leave gate touches and that read 0 at barrel time. -/
def tagsE5 : List Wire :=
  [1571, 1562, 1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1560, 1580, 1581, 1582, 1583, 1584]

/-- Logical CRT layout (`LateResidue10E_440_h31`, width `liveWE5 + 26 = 54`): bank, 16 tags, 10 scratch. -/
def placeE5 (q : Nat) : Wire :=
  let n := liveWE5
  if q < n then bankWE5 q
  else if q < n + 16 then tagsE5.getD (q - n) 1560
  else poolWE5 (12 + (q - n - 16) % 10)

def logicalE5 (mir : Bool) : Program := LateResidue10E_440_h31.Caller.logical mir
def boundsE5 (mir : Bool) : Nat × Nat × Nat := LateResidue10E_440_h31.Caller.bounds mir

def barrelE5 (mir : Bool) : Program := renameProgram placeE5 (logicalE5 mir)

def barrelE5T (mir : Bool) : Nat := (boundsE5 mir).1
def barrelE5M (mir : Bool) : Nat := (boundsE5 mir).2.1
def barrelE5Slots (mir : Bool) : Nat := (boundsE5 mir).2.2

/-! ### Section 3: the enter (`EnterProof17` at `(440, 29)`, i.e. `EnterJ15E` at a fictitious `start = 440`) -/

namespace EnterJE5

/-- The `EnterProof17` cutoff (`h15E` of the 15E family). -/
def hE : Nat := hEnterE5

def railA : List Wire := [sE5 + hE + 31, sE5 + hE + 32]
def railB : List Wire := [hE + 801, hE + 802]

def gate : Wire := sE5 + 15
def flagN : Wire := hE + 1579
def flagF : Wire := hE + 1577
def flagU : Wire := hE + 1578
def parked : Wire := hE + 803

def clear : List Wire := [hE + 1574, hE + 1575, hE + 1576, 1556]

def ports : List Wire :=
  [sE5 + hE + 31, sE5 + hE + 32, hE + 801, hE + 802, sE5 + 15,
   hE + 1579, hE + 1577, hE + 1578, hE + 803, hE + 1574, hE + 1575, hE + 1576, 1556]

def map (q : Wire) : Wire := ports.getD q 0

def lowerPairs : List (Wire × Wire) :=
  [(sE5 + hE + 31, hE + 801), (sE5 + hE + 32, hE + 802)]

def upperPairs : List (Wire × Wire) :=
  (List.range (wpE5 - 2)).map fun i => (sE5 + hE + 33 + i, hE + 803 + i)

def upperTail : List (Wire × Wire) :=
  (List.range (wpE5 - 3)).map fun i => (sE5 + hE + 34 + i, hE + 804 + i)

def saved : List Wire := [hE + 1574, hE + 1575, hE + 1576] ++ upperTail.map Prod.snd

def pending : List Wire := [hE + 1580, hE + 1581, hE + 1582]

def lowA : List Wire := List.range' (sE5 + 16) (hE + 15)
def lowB : List Wire := List.range' 786 (hE + 15)

def safe (q : Wire) : Prop :=
  (q < sE5 + 16 ∨ sE5 + hE + 31 ≤ q) ∧ (q < 786 ∨ hE + 801 ≤ q)

def lay : SkywalkIntegerLayout := W.compactSkywalkTickLayout base sE5
def pull : Wire → Wire := OB5.sig (sE5 - 1)
def carryPorts : List Wire := ((IntegerPacket.ports shapeE5 0).carry).map windowNetE5
def rest : List Wire := carryPorts.drop 1
def guarded : List Wire := ports ++ [flagN, flagF, flagU] ++ RailPair.sites upperPairs

def zeroSites : List Wire :=
  let p := shapeE5
  let L := IntegerPacket.ports p 0
  (L.a ++ L.b ++ [L.previous] ++ L.carry ++
    ((List.range' 0 10).flatMap fun r => [(IntegerPacket.ports p r).ext, (IntegerPacket.ports p r).history]) ++
    [(IntegerPacket.ports p 0).a0, (IntegerPacket.ports p 0).history]).map windowNetE5

end EnterJE5

def enterE5 : Program := renameProgram EnterJE5.map EnterProof17.forward
def enterInvE5 : Program := renameProgram EnterJE5.map EnterProof17.backward

/-- FredCut forms (`enter15EC` pattern, MainM0 9616); for P3's merges. -/
def enterE5C : Program := enterE5.drop 6
def enterInvE5C : Program := enterInvE5.take (enterInvE5.length - 6)

/-! ### Section 4: the leave (gen10 lists at `h = 34`, 15E composition) -/

def fix0E5 (s h : Nat) : List Gate :=
  [.cx (s+h+37) (h+1574), .cx (h+797) (h+1574)] ++
  ((List.range 12).flatMap fun i =>
    [.cx (s+h+26+i) (h+786+i), .ccx (s+25) (h+786+i) (s+h+26+i), .cx (s+h+26+i) (h+786+i)]) ++
  ((List.range 12).map fun i => .cx (h+1574) (h+786+i))

def leaveFix1E5 (s : Nat) : List Gate := (List.range 10).map fun i => .x (s + 16 + i)

def fix2E5 (s h : Nat) : List Gate :=
  let bs := (List.range 10).map (h + 786 + ·)
  let latchMake := .make (h + 786) (h + 787) 1557 ::
    ((List.range 8).map fun i => .make (1557 + i) (h + 788 + i) (1558 + i))
  let latchPop := ((List.range 8).map fun i => .pop (1557 + i) (h + 788 + i) (1558 + i)).reverse ++
    [.pop (h + 786) (h + 787) 1557]
  let glue : List Gate := [.ccx (h + 1573) 1565 1556, .make (h + 1572) (OB5.sig (s + 9) (s + 1044)) 1566,
    .ccx 1566 1565 1556, .pop (h + 1572) (OB5.sig (s + 9) (s + 1044)) 1566]
  let maskMake := (List.range 9).map fun i => .make (h + 786 + i) (1557 + i) (1558 + i)
  let maskPop := ((List.range 8).map fun i =>
    [.pop (h + 787 + i) (1558 + i) (1559 + i), .cx (1558 + i) (h + 787 + i)]).reverse.flatten
  let erasePop := (List.range 9).map fun i => .pop 1556 (s + h + 27 + i) (h + 787 + i)
  xsG bs ++ latchMake ++ [.cx 1565 1556, .x 1556] ++ glue ++ latchPop ++ xsG bs.reverse ++
  [.x 1557, .cx (s + h + 26) 1557] ++ maskMake ++ [.cx 1566 (h + 795)] ++ maskPop ++ erasePop ++
  [.pop (h + 786) 1557 1558, .cx (s + h + 26) 1557, .x 1557]

def leaveFix3E5 (h : Nat) : List Gate :=
  [.make (h + 1572) (h + 1573) 1559, .cx (h + 1572) 1560, .cx 1559 1560]

def leaveFix4E5 (s : Nat) : List Gate :=
  (List.range 10).flatMap fun i =>
    [.make 1560 (OB5.sig (s + 9) (s + 1044 + i)) (1561 + i), .cx (1561 + i) 1560]

def moveRowsE5 : List MoveChain.Row :=
  (List.range 11).map fun i => (tagsE5.getD i 0, a0E5 - 1 + i)

def leaveFix5PreE5 (s h : Nat) : List Gate :=
  [.cx 1559 (h + 1576), .cx 1559 1571, .cx 1561 1571,
   .make 1562 (s + 18) 1572, .make 1572 (s + 19) 1573, .cx 1563 1573,
   .make 1573 (s + 20) 1574, .make 1574 (s + 21) 1575, .cx 1564 1575,
   .make 1575 (s + 22) 1576, .make 1576 (s + 23) 1577, .cx 1565 1577,
   .make 1577 (s + 24) 1578, .make 1578 (s + 25) 1579]

def leaveFix5PostE5 (h : Nat) : List Gate :=
  [.cx 1579 1591, .cx 1566 1591, .cx 1567 1591, .cx 1568 1591, .cx 1569 1591, .cx 1570 1591,
   .cx 1560 1591, .make (h + 1575) 1591 1592]

def leaveFix5MoveE5 : List Gate :=
  leaveFix5PreE5 sE5 hE5 ++ rowGates (e0E5 + 6) moveRowsE5 ++ leaveFix5PostE5 hE5

def leaveFix11E5 (s h : Nat) : List Gate :=
  [.pop (h + 1575) 1591 1592, .cx 1579 1591, .cx 1566 1591, .cx 1567 1591, .cx 1568 1591,
   .cx 1569 1591, .cx 1570 1591, .cx 1560 1591,
   .pop 1578 (s + 25) 1579, .pop 1577 (s + 24) 1578, .cx 1565 1577,
   .pop 1576 (s + 23) 1577, .pop 1575 (s + 22) 1576, .cx 1564 1575,
   .pop 1574 (s + 21) 1575, .pop 1573 (s + 20) 1574, .cx 1563 1573,
   .pop 1572 (s + 19) 1573, .pop 1562 (s + 18) 1572, .cx 1559 1571, .cx 1561 1571]

def leaveFix12E5 (s : Nat) : List Gate :=
  (List.range 10).reverse.flatMap fun i =>
    [.cx (1561 + i) 1560, .pop 1560 (OB5.sig (s + 9) (s + 1044 + i)) (1561 + i)]

def leaveAdjustCoreE5 : List Gate :=
  adjustG ((List.range adjWE5).map bankWE5) ((List.range (adjWE5 - 1)).map poolWE5) (e0E5 + 3) 1591

def leaveAdjustE5 : List Gate := [.cx (e0E5 + 6) (e0E5 + 3)] ++ leaveAdjustCoreE5

def beforeE5 : List Gate :=
  fix0E5 sE5 hE5 ++ leaveFix1E5 sE5 ++ fix2E5 sE5 hE5 ++ leaveFix3E5 hE5 ++
  leaveFix4E5 sE5 ++ leaveFix5MoveE5 ++ leaveAdjustE5

def columnsE5 : List HighBankJoin.Column :=
  (List.range 12).map fun i =>
    ⟨decide (i < lowsE5), if i < 11 then some (tagsE5.getD i 0) else none, a0E5 - 1 + i, bankWE5 i⟩

def storeWE5 (i : Nat) : Wire :=
  let q := if 1558 + i < 1593 then 1558 + i else 1568 + i
  if q < e0E5 then q else q + 10

def movesE5 : List (Wire × Wire) :=
  ((List.range (nextWpE5 - 2)).map fun i =>
    (bankWE5 (lowsE5 + i), bTopP (sE5 + 10) + 3 + i - nextWpE5)) ++
  [(1557, nextE0E5 + 3), (1558, nextE0E5 + 4),
   (e0E5 + 3, nextE0E5 + 6), (e0E5 + 5, nextE0E5 + 5), (e0E5 + 7, nextE0E5 + 7)]

/-- No early records: bank 88 stores all ten e5 records, so the archived orientation is the one at tick 440
(`afterFlags u []`; settled with P2, Freeze v0.5). -/
def closeRecsE5 : List Wire := []

def closeFlagE5 : List Gate := Shadow7.parityG (e0E5 + 7) (e0E5 + 4) 1556 closeRecsE5

def leaveCloseE5 : List Gate := closeFlagE5 ++ swapsG movesE5

def leaveLowCloseE5 : List Gate :=
  let L := lowsE5
  xsG ((List.range 10).map (sE5 + 16 + ·)) ++
  ((List.range L).map fun i => .cx (e0E5 + 5) (b0E5 - 1 + i)) ++
  ((List.range L).flatMap fun i => cswapG (sE5 + 25) (b0E5 - 1 + i) (a0E5 - 1 + i))

def leaveLowStoreE5 : List Gate :=
  let L := lowsE5 - 1
  let bs := (List.range L).map (b0E5 + ·)
  [.cx (e0E5 + 3) 1560, .cx 1559 1560, .pop (e0E5 + 3) (e0E5 + 4) 1559,
   .cx (a0E5 - 1) 1557, .x 1557, .make (b0E5 - 1) 1557 1558] ++
  ((List.range L).map fun i => .make 1556 (a0E5 + i) (b0E5 + i)) ++ xsG bs ++
  addG bs ((List.range (L - 1)).map (1559 + ·)) 1558 ++ xsG bs ++
  [.pop (b0E5 - 1) 1557 1558, .cx (a0E5 - 1) 1557, .x 1557]

def leaveStoreMappedE5 : List Gate :=
  let L := lowsE5
  let top := a0E5 + L - 2
  let H := liveWE5 - L
  let hi := (List.range H).map fun i => bankWE5 (L + i)
  let seq := fun i => if i = 0 then top else bankWE5 (L + i - 1)
  let seq2 := (List.range (L - 1)).map (b0E5 - 1 + ·)
  [.x 1558, .x top] ++ xsG hi ++
  chainG storeWE5 seq [.cx (storeWE5 (H + 1)) 1557, .x 1557] 0 (H + 1) ++
  xsG hi.reverse ++ [.x top, .x 1558, .make 1556 1557 1558, .x 1558] ++
  xsG seq2 ++ chainG (1558 + ·) (b0E5 - 1 + ·) [.cx (1558 + (L - 1)) 1556, .x 1556] 0 (L - 1) ++
  xsG seq2.reverse ++ [.x 1558]

def scrAE5 : Wire := poolWE5 10
def scrBE5 : Wire := poolWE5 11

def fix8E5 : List Gate :=
  [.cx (e0E5 + 3) scrAE5, .cx 1591 scrAE5, .cx 1592 scrAE5, .cx (e0E5 + 6) (e0E5 + 3)]

def glueG3E5 : List Gate :=
  [.cx (e0E5 + 6) (bankWE5 0), .ccx (tagsE5.getD 0 0) (bankWE5 0) (b0E5 - 1), .cx (e0E5 + 6) (bankWE5 0)]

def fix10E5 : List Gate :=
  [.cx (e0E5 + 3) scrAE5, .cx (e0E5 + 6) scrAE5, .cx 1591 scrAE5, .cx 1592 scrAE5]

def keptE5 : List Gate := keptG (tagsE5.getD · 0) (fun i => a0E5 - 1 + i) scrAE5 0 5

def afterPartE5 : List Gate :=
  fix8E5 ++ glueG3E5 ++ (keptE5 ++ wordGM scrBE5 columnsE5) ++
  fix10E5 ++ leaveFix11E5 sE5 hE5 ++ leaveFix12E5 sE5 ++
  leaveLowStoreE5 ++ leaveStoreMappedE5 ++ leaveLowCloseE5 ++ leaveCloseE5

/-- The e5 leave (v0: unreduced). -/
def leaveE5 : Program :=
  GateMirror.forward beforeE5 ++ barrelE5 false ++ GateMirror.forward afterPartE5

def leaveInvE5 : Program :=
  inverse afterPartE5 ++ barrelE5 true ++ inverse beforeE5

/-- Finite wire domain of every e5 piece (for P4a's kernel-row scope; `e5_scope`). -/
def e5DomList : List Wire :=
  [440] ++ List.range' 441 89 ++ List.range' 786 88 ++ List.range' 1556 89

def leaveBoxE5 (q : Wire) : Prop :=
  (sE5 + 16 ≤ q ∧ q ≤ sE5 + 25) ∨
  (a0E5 - 1 ≤ q ∧ q ≤ a0E5 + 29) ∨
  (b0E5 - 1 ≤ q ∧ q ≤ bTopP sE5) ∨
  (1556 ≤ q ∧ q + sE5 ≤ 2069)

instance (q : Wire) : Decidable (leaveBoxE5 q) := by unfold leaveBoxE5; infer_instance

end ECDSAAdd.Entrant.StairPacket.Shadow10End_h31


namespace ECDSAAdd.Entrant.StairPacket.Shadow10End_h31

open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket ECDSAAdd.Entrant.StairPacket.Partial ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Baselines ECDSAAdd.Challenge

set_option maxHeartbeats 2500000
set_option maxRecDepth 25000

/-! ### Routing (`fixed_route15E` family) -/

theorem netE5_injective : Function.Injective windowNetE5 := OB5.sig_injective _ (by decide)

theorem netE5_invol (q : Wire) : windowNetE5 (windowNetE5 q) = q := OB5.sig_invol _ (by decide) q

theorem shapeE5_start : shapeE5.start = 440 := rfl
theorem shapeE5_length : shapeE5.length = 10 := rfl
theorem shapeE5_mid : shapeE5.mid = 41 := rfl

attribute [local irreducible] shapeE5

theorem stableE5 {a q : Nat} (ha : a < 10)
    (hq : q ∈ (IntegerPacket.ports shapeE5 a).wires) : netE5 a q = windowNetE5 q := by
  simp only [IntegerPacket.ports, shapeE5_start, shapeE5_mid, SkywalkIntegerLayout.wires,
    SkywalkIntegerLayout.ah, SkywalkIntegerLayout.bh, List.mem_append, List.mem_cons,
    List.mem_range'_1, List.not_mem_nil, or_false] at hq
  unfold windowNetE5 netE5 OB5.sig
  simp only [sE5]
  split <;> split
  all_goals try rfl
  all_goals
    repeat' first | cases_type And | cases_type Or
    all_goals try simp only [Wire] at *
    all_goals omega

theorem fixed_routeE5 (a n : Nat) (bound : a + n ≤ 10) :
    routedE5 a n = renameProgram windowNetE5 (IntegerPacket.seq shapeE5 a n) ∧
    unroutedE5 a n = renameProgram windowNetE5 (IntegerPacket.backR shapeE5 a n) := by
  induction n generalizing a with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    have ha : a < 10 := by omega
    have h := skywalkIntegerTick_wires_subset _ (IntegerPacket.ok shapeE5 ⟨a, shapeE5_length ▸ ha⟩)
    have hn : 0 < (IntegerPacket.ports shapeE5 a).half.length := by simp [SkywalkIntegerLayout.half]
    have u := ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick_support (IntegerPacket.ports shapeE5 a) _
      (IntegerPacket.ok shapeE5 ⟨a, shapeE5_length ▸ ha⟩) hn le_rfl
    obtain ⟨f, r⟩ := ih (a + 1) (by omega)
    have app (g : Wire → Wire) (P Q : Program) :
        renameProgram g (P ++ Q) = renameProgram g P ++ renameProgram g Q := List.map_append
    simp only [routedE5, unroutedE5, IntegerPacket.seq, IntegerPacket.backR, app, f, r]
    constructor
    · exact congrArg (fun P => P ++ _) (renameProgram_congr_support _ _ _ (fun q hq =>
        stableE5 ha (List.mem_toFinset.mp (h.1 hq))))
    · exact congrArg (fun P => _ ++ P) (renameProgram_congr_support _ _ _ (fun q hq =>
        stableE5 ha (List.mem_toFinset.mp (u hq))))

theorem routedE5_counts (a n : Nat) (bound : a + n ≤ 10) :
    toffoliCount (routedE5 a n) = n * (2 * (hE5 + 11)) ∧
    measurementCount (routedE5 a n) = n * (hE5 + 11) ∧
    toffoliCount (unroutedE5 a n) = n * (2 * (hE5 + 11) - 1) ∧
    measurementCount (unroutedE5 a n) = n * (hE5 + 11) := by
  obtain ⟨f, r⟩ := fixed_routeE5 a n bound
  have hs := IntegerPacket.metrics shapeE5 a n (shapeE5_length ▸ bound)
  have hr := IntegerPacket.metricsR shapeE5 a n (shapeE5_length ▸ bound)
  have mid : shapeE5.mid + 1 = hE5 + 11 := by rw [shapeE5_mid]
  rw [mid] at hs hr
  rw [f, r, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2,
    (renameProgram_counts _ _).1, (renameProgram_counts _ _).2]
  exact ⟨hs.1, hs.2.1, hr.1, hr.2⟩

private theorem integer_tick_physE5 (L : SkywalkIntegerLayout) (hv : L.Valid) :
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

theorem routedE5_phys (a n : Nat) (bound : a + n ≤ 10) :
    GatePhysical (routedE5 a n) ∧ GatePhysical (unroutedE5 a n) := by
  induction n generalizing a with
  | zero => simp [routedE5, unroutedE5, GatePhysical]
  | succ n ih =>
    have ha : a < 10 := by omega
    have valid := IntegerPacket.ok shapeE5 ⟨a, shapeE5_length ▸ ha⟩
    have tick := integer_tick_physE5 (IntegerPacket.ports shapeE5 a) valid
    have hn : 0 < (IntegerPacket.ports shapeE5 a).half.length := by simp [SkywalkIntegerLayout.half]
    have untick := ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick_physical (IntegerPacket.ports shapeE5 a) _
      valid hn le_rfl
    have inj := OB5.sig_injective (sE5 + a) (by simp only [sE5]; omega)
    have tail := ih (a + 1) (by omega)
    exact ⟨(gatePhysical_append _ _).2 ⟨gatePhysical_rename _ inj _ tick, tail.1⟩,
      (gatePhysical_append _ _).2 ⟨tail.2, gatePhysical_rename _ inj _ untick⟩⟩

theorem portsE5_dom {a q : Nat} (ha : a < 10)
    (hq : q ∈ (IntegerPacket.ports shapeE5 a).wires) : WindowCovered.domainW (netE5 a q) = true := by
  simp only [IntegerPacket.ports, shapeE5_start, shapeE5_mid, SkywalkIntegerLayout.wires,
    SkywalkIntegerLayout.ah, SkywalkIntegerLayout.bh, List.mem_append, List.mem_cons,
    List.mem_range'_1, List.not_mem_nil, or_false] at hq
  rw [WindowCovered.dom_iff]
  unfold netE5 OB5.sig
  simp only [sE5]
  split
  all_goals
    repeat' first | cases_type And | cases_type Or
    all_goals try simp only [Wire] at *
    all_goals omega

theorem routedE5_cov (a n : Nat) (bound : a + n ≤ 10) :
    WindowCovered.CoveredW (routedE5 a n) ∧ WindowCovered.CoveredW (unroutedE5 a n) := by
  induction n generalizing a with
  | zero => constructor <;> intro q h <;> simp [routedE5, unroutedE5, wires] at h
  | succ n ih =>
    have ha : a < 10 := by omega
    have step := skywalkIntegerTick_wires_subset _ (IntegerPacket.ok shapeE5 ⟨a, shapeE5_length ▸ ha⟩)
    have hn : 0 < (IntegerPacket.ports shapeE5 a).half.length := by simp [SkywalkIntegerLayout.half]
    have ustep := ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick_support (IntegerPacket.ports shapeE5 a) _
      (IntegerPacket.ok shapeE5 ⟨a, shapeE5_length ▸ ha⟩) hn le_rfl
    have sub := ih (a + 1) (by omega)
    have ok (P : Program) (hp : wires P ⊆ (IntegerPacket.ports shapeE5 a).wires.toFinset) :
        WindowCovered.CoveredW (renameProgram (netE5 a) P) := by
      intro q hq
      rw [renameProgram_support] at hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      exact portsE5_dom ha (List.mem_toFinset.mp (hp hx))
    exact ⟨WindowCovered.appW (ok _ step.1) sub.1, WindowCovered.appW sub.2 (ok _ ustep)⟩

theorem pull_routedE5 (i n : Nat) (bound : i + n ≤ 10) (m : List Bool) (s : State) :
    pullState windowNetE5 (run (routedE5 i n) m s) =
      run (IntegerPacket.seq shapeE5 i n) m (pullState windowNetE5 s) := by
  rw [(fixed_routeE5 i n bound).1, run_rename _ netE5_injective]

theorem routeE5_frame (i n : Nat) (bound : i + n ≤ 10) (z : SkywalkRails.State)
    (odd : (z.a + z.b) % 2 = 1) :
    Triple (onRailsE5 i z) (routedE5 i n) (onRailsE5 (i + n) (SkywalkTrace.next^[n] z)) := by
  intro s m hready
  have h := IntegerPacket.semantic shapeE5 i n (shapeE5_length ▸ bound) z odd (pullState windowNetE5 s) m hready
  rw [← pull_routedE5 i n bound m s] at h
  exact h

theorem routeE5_records (i n : Nat) (bound : i + n ≤ 10) (z : SkywalkRails.State)
    (odd : (z.a + z.b) % 2 = 1) (s : State) (m : List Bool) (h : onRailsE5 i z s.basis) :
    readCells shapeE5 i n (mappedBasisE5 (run (routedE5 i n) m s).basis) = SkywalkTrace.trace n z ∧
    ∀ d < i, cell shapeE5 d (mappedBasisE5 (run (routedE5 i n) m s).basis) =
      cell shapeE5 d (mappedBasisE5 s.basis) := by
  have hh := IntegerPacket.records shapeE5 i n (shapeE5_length ▸ bound) z odd (pullState windowNetE5 s) m h
  rw [← pull_routedE5 i n bound m s] at hh
  exact hh

theorem routeE5_undo (i n : Nat) (bound : i + n ≤ 10) (z : SkywalkRails.State)
    (odd : (z.a + z.b) % 2 = 1) :
    Restores (onRailsE5 i z) (routedE5 i n) (unroutedE5 i n) := by
  intro s m t hready
  have forward := pull_routedE5 i n bound m s
  let actual := run (routedE5 i n) m s
  have bk : pullState windowNetE5 (run (unroutedE5 i n) t actual) =
      run (IntegerPacket.backR shapeE5 i n) t (pullState windowNetE5 actual) := by
    rw [(fixed_routeE5 i n bound).2, run_rename _ netE5_injective]
  have fin := IntegerPacket.roundtripR shapeE5 i n (shapeE5_length ▸ bound) z odd (pullState windowNetE5 s) m t hready
  change pullState windowNetE5 actual = _ at forward
  rw [forward, fin] at bk
  apply congrArg₂ State.mk (congrArg State.phase bk)
  funext q
  have h := congrArg (fun x : State => x.basis (windowNetE5 q)) bk
  change (run (unroutedE5 i n) t actual).basis (windowNetE5 (windowNetE5 q)) =
    s.basis (windowNetE5 (windowNetE5 q)) at h
  rwa [netE5_invol q] at h

namespace TickCutE5
open ECDSAAdd Arithmetic IntegerPacket TickCut.Receiver TickCut.Hosted TickCut.Static TickCut.Tail
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem routeE5FramePlus (i n : Nat) (bound : i + n ≤ 10)
    (z : SkywalkRails.State) (odd : (z.a + z.b) % 2 = 1) :
    Triple (onRailsE5Plus i z) (routedE5 i n) (onRailsE5Plus (i + n) (SkywalkTrace.next^[n] z)) := by
  intro s m ready
  have h := semanticPlus shapeE5 i n (shapeE5_length ▸ bound) z odd (pullState windowNetE5 s) m ready
  rw [← pull_routedE5 i n bound m s] at h
  exact h

theorem routeE5UndoHigh (i n : Nat) (bound : i + n ≤ 10)
    (z : SkywalkRails.State) (odd : (z.a + z.b) % 2 = 1) :
    Restores (onRailsE5Plus i z) (routedE5 i n) (unroutedE5High i n) := by
  intro s m t ready
  have forward := pull_routedE5 i n bound m s
  let actual := run (routedE5 i n) m s
  have bk : pullState windowNetE5 (run (unroutedE5High i n) t actual) =
      run (backHigh shapeE5 i n) t (pullState windowNetE5 actual) := by
    rw [Shadow10End_h31.unroutedE5High, run_rename _ netE5_injective]
  have hm : 1 ≤ shapeE5.mid := by rw [shapeE5_mid]; decide
  have fin := roundtripHigh shapeE5 i n (shapeE5_length ▸ bound) hm z odd (pullState windowNetE5 s) m t ready
  change pullState windowNetE5 actual = _ at forward
  rw [forward, fin] at bk
  apply congrArg₂ State.mk (congrArg State.phase bk)
  funext q
  have h := congrArg (fun x : State => x.basis (windowNetE5 q)) bk
  change (run (unroutedE5High i n) t actual).basis (windowNetE5 (windowNetE5 q)) =
    s.basis (windowNetE5 (windowNetE5 q)) at h
  rwa [netE5_invol q] at h


/-- Shape-generic form (kept symbolic so the kernel does not evaluate the concrete programs). -/
private theorem tail_counts_gen (p : IntegerPacket.Shape) (net : Wire → Wire) (hm : 1 ≤ p.mid)
    (_hl : 1 + 9 ≤ p.length) :
    toffoliCount (renameProgram net (backHigh p 1 9)) + 9 = toffoliCount (renameProgram net (IntegerPacket.backR p 1 9)) ∧
    measurementCount (renameProgram net (backHigh p 1 9)) = measurementCount (renameProgram net (IntegerPacket.backR p 1 9)) + 9 ∧
    Challenge.gateSlots (renameProgram net (backHigh p 1 9)) =
      Challenge.gateSlots (renameProgram net (IntegerPacket.backR p 1 9)) + 63 := by
  have c := backHigh_counts p 1 9 hm (by decide)
  simpa only [(renameProgram_counts _ _).1, (renameProgram_counts _ _).2, Baselines.rename_gateSlots] using c

theorem tailE5_counts :
    toffoliCount (unroutedE5High 1 9) + 9 = toffoliCount (unroutedE5 1 9) ∧
    measurementCount (unroutedE5High 1 9) = measurementCount (unroutedE5 1 9) + 9 ∧
    Challenge.gateSlots (unroutedE5High 1 9) = Challenge.gateSlots (unroutedE5 1 9) + 63 := by
  have hm : 1 ≤ shapeE5.mid := by rw [shapeE5_mid]; decide
  have h := tail_counts_gen shapeE5 windowNetE5 hm (by rw [shapeE5_length])
  have e : renameProgram windowNetE5 (IntegerPacket.backR shapeE5 1 9) = unroutedE5 1 9 :=
    (fixed_routeE5 1 9 (by decide)).2.symm
  have hA : unroutedE5High 1 9 = renameProgram windowNetE5 (backHigh shapeE5 1 9) := rfl
  rw [e] at h
  rw [hA]
  exact h

private theorem untickR_slotsE5 (p : IntegerPacket.Shape) (i : Nat) :
    Challenge.gateSlots (ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick (IntegerPacket.ports p i)
      (IntegerPacket.ports p i).half.length) ≤ 4900 := by
  have ah : (IntegerPacket.ports p i).ah.length = p.mid + 1 := by
    simp [IntegerPacket.ports, SkywalkIntegerLayout.ah]
  have bh : (IntegerPacket.ports p i).bh.length = p.mid + 1 := by
    simp [IntegerPacket.ports, SkywalkIntegerLayout.bh]
  have hh : (IntegerPacket.ports p i).half.length = p.mid + 2 := by simp [SkywalkIntegerLayout.half, ah]
  have hb : (IntegerPacket.ports p i).b.length = p.mid + 2 := by simp [SkywalkIntegerLayout.b, bh]
  have hc : (IntegerPacket.ports p i).carry.length = p.mid + 1 := by simp [IntegerPacket.ports]
  have w := p.midBound
  have hw : (ECDSAAdd.Arithmetic.narrowSkywalkRecordLayout (IntegerPacket.ports p i)
      (IntegerPacket.ports p i).half.length).Widths (IntegerPacket.ports p i).half.length := by
    constructor
    · simp only [ECDSAAdd.Arithmetic.narrowSkywalkRecordLayout, NarrowSignedRecordLayout.xp,
        List.length_append, List.length_singleton, List.length_take]; omega
    · simp only [ECDSAAdd.Arithmetic.narrowSkywalkRecordLayout, NarrowSignedRecordLayout.yp,
        List.length_append, List.length_singleton, List.length_take]; omega
    · simp only [ECDSAAdd.Arithmetic.narrowSkywalkRecordLayout, List.length_take]; omega
  have r := ECDSAAdd.Entrant.StairSlotsLib.narrowReceiver_slots_exact (ECDSAAdd.Arithmetic.narrowSkywalkRecordLayout (IntegerPacket.ports p i)
      (IntegerPacket.ports p i).half.length) (IntegerPacket.ports p i).half.length hw (by omega)
  have ly : (ECDSAAdd.Arithmetic.narrowSkywalkRecordLayout (IntegerPacket.ports p i)
      (IntegerPacket.ports p i).half.length).y.length = p.mid + 2 := by
    simp only [ECDSAAdd.Arithmetic.narrowSkywalkRecordLayout, NarrowSignedRecordLayout.y,
      NarrowSignedRecordLayout.yp, List.length_append, List.length_take, List.length_drop, List.length_singleton, hb, hh]
    omega
  simp only [ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick, skywalkSignedHalf, Challenge.gateSlots_append,
    swapRegisters_gateSlots, gateSlots_cons, gateSlots_nil, Challenge.instructionSlots, ah, bh, Nat.min_self]
  omega

private theorem backHigh_slotsE5 (p : IntegerPacket.Shape) (i n : Nat) (hm : 1 ≤ p.mid) :
    Challenge.gateSlots (backHigh p i n) ≤ 5000 * n := by
  induction n generalizing i with
  | zero => simp [backHigh, Challenge.gateSlots]
  | succ n ih =>
    have tail := ih (i + 1)
    have point : Challenge.gateSlots (receiverSelected p i) ≤ 5000 := by
      unfold receiverSelected
      split
      · exact le_trans (untickR_slotsE5 p i) (by decide)
      · have rc := receiverHigh_counts p i hm
        have ru := untickR_slotsE5 p i
        omega
    simp only [backHigh, Challenge.gateSlots_append, Nat.mul_succ]
    omega

private theorem back_physicalE5 (p : IntegerPacket.Shape) (i n : Nat) (bound : i + n ≤ p.length) (hm : 1 ≤ p.mid) :
    GatePhysical (backHigh p i n) := by
  induction n generalizing i with
  | zero => simp [backHigh, GatePhysical]
  | succ n ih =>
    have h := ih (i + 1) (by omega)
    have hv := IntegerPacket.ok p ⟨i, by omega⟩
    have hn : 0 < (IntegerPacket.ports p i).half.length := by simp [SkywalkIntegerLayout.half]
    have point : GatePhysical (receiverSelected p i) := by
      unfold receiverSelected
      split
      · exact ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick_physical _ _ hv hn le_rfl
      · exact receiverHigh_physical p i (by omega) hm
    exact (gatePhysical_append _ _).mpr ⟨h, point⟩

theorem tailE5_slots : Challenge.gateSlots (unroutedE5High 1 9) ≤ 45000 := by
  have hm : 1 ≤ shapeE5.mid := by rw [shapeE5_mid]; decide
  simpa only [Shadow10End_h31.unroutedE5High, Baselines.rename_gateSlots, show 5000 * 9 = 45000 from rfl] using
    backHigh_slotsE5 shapeE5 1 9 hm

theorem tailE5_physical : GatePhysical (unroutedE5High 1 9) := by
  have hm : 1 ≤ shapeE5.mid := by rw [shapeE5_mid]; decide
  exact gatePhysical_rename _ netE5_injective _ (back_physicalE5 shapeE5 1 9 (by rw [shapeE5_length]; try decide) hm)

theorem tailE5_covered : WindowCovered.CoveredW (unroutedE5High 1 9) := by
  have hm : 1 ≤ shapeE5.mid := by rw [shapeE5_mid]; decide
  have all (a n : Nat) (bound : a + n ≤ 10) :
      WindowCovered.CoveredW (renameProgram windowNetE5 (backHigh shapeE5 a n)) := by
    induction n generalizing a with
    | zero => intro q hq; simp [backHigh, renameProgram, wires] at hq
    | succ n ih =>
      have ha : a < 10 := by omega
      have hv := IntegerPacket.ok shapeE5 ⟨a, shapeE5_length ▸ ha⟩
      have hn : 0 < (IntegerPacket.ports shapeE5 a).half.length := by simp [SkywalkIntegerLayout.half]
      have sub : wires (receiverSelected shapeE5 a) ⊆ (IntegerPacket.ports shapeE5 a).wires.toFinset := by
        unfold receiverSelected
        split
        · exact ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick_support _ _ hv hn le_rfl
        · exact receiverHigh_support shapeE5 a (shapeE5_length ▸ ha) hm
      have point : WindowCovered.CoveredW (renameProgram windowNetE5 (receiverSelected shapeE5 a)) := by
        intro q hq
        rw [renameProgram_support] at hq
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
        have mem := List.mem_toFinset.mp (sub hw)
        have dom := portsE5_dom ha mem
        rwa [stableE5 ha mem] at dom
      have tail := ih (a + 1) (by omega)
      simpa only [backHigh, renameProgram, List.map_append] using WindowCovered.appW tail point
  exact all 1 9 (by decide)

end TickCutE5

/-! ### Geometry and the CRT barrel (`barrel15E_*` family) -/



theorem placeE5_inj : ∀ a b : Fin (liveWE5 + 26), placeE5 a.val = placeE5 b.val → a = b := by
  decide +kernel

theorem placeE5_dom : ∀ a : Fin (liveWE5 + 26), WindowCovered.domainW (placeE5 a.val) = true := by
  decide +kernel

private theorem logicalE5_costs (mir : Bool) :
    CRTBarrel.Resources.count (logicalE5 mir) = ⟨barrelE5T mir, barrelE5M mir, barrelE5Slots mir⟩ :=
  LateResidue10E_440_h31.Caller.costs mir

private theorem logicalE5_fits (mir : Bool) :
    CRTBarrel.Placement.Fits (· < liveWE5 + 26) (logicalE5 mir) :=
  LateResidue10E_440_h31.Caller.program_fits mir

attribute [local irreducible] logicalE5 in
theorem barrelE5_metrics (mir : Bool) :
    toffoliCount (barrelE5 mir) = barrelE5T mir ∧
    measurementCount (barrelE5 mir) = barrelE5M mir ∧
    gateSlots (barrelE5 mir) = barrelE5Slots mir := by
  have hren : CRTBarrel.Resources.count (barrelE5 mir) = ⟨barrelE5T mir, barrelE5M mir, barrelE5Slots mir⟩ :=
    (CRTBarrel.Resources.renamed placeE5 (logicalE5 mir)).trans (logicalE5_costs mir)
  exact ⟨congrArg CRTBarrel.Resources.Count.t hren,
    congrArg CRTBarrel.Resources.Count.m hren,
    congrArg CRTBarrel.Resources.Count.slots hren⟩

theorem barrelE5_phys (mir : Bool) : GatePhysical (barrelE5 mir) := by
  have logicalOK := logicalE5_fits mir
  have physicalOK := CRTBarrel.Placement.fits_rename (T := fun _ => True) placeE5 _ logicalOK
    (fun _ _ => trivial) (fun a ha b hb eq => congrArg Fin.val (placeE5_inj ⟨a, ha⟩ ⟨b, hb⟩ eq))
  exact fun i hit => (physicalOK i hit).1

theorem barrelE5_cov (mir : Bool) : WindowCovered.CoveredW (barrelE5 mir) := by
  have hf := logicalE5_fits mir
  intro q hq
  rw [barrelE5, renameProgram_support] at hq
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
  have hxlt : x < liveWE5 + 26 := CRTBarrel.Placement.support hf x hx
  exact placeE5_dom ⟨x, hxlt⟩

theorem barrelE5_wires (mir : Bool) :
    ∀ q ∈ wires (barrelE5 mir),
      (∃ i, i < liveWE5 ∧ q = bankWE5 i) ∨
      (∃ k, k < 10 ∧ q = poolWE5 (12 + k)) ∨ q ∈ tagsE5 := by
  have htag : ∀ i : Fin 16, tagsE5.getD i.val 1560 ∈ tagsE5 := by decide +kernel
  intro q hq
  rw [barrelE5, renameProgram_support, Finset.mem_image] at hq
  obtain ⟨x, _, rfl⟩ := hq
  unfold placeE5; dsimp only
  split_ifs with h1 h2
  · exact Or.inl ⟨x, h1, rfl⟩
  · exact Or.inr (Or.inr (htag ⟨x - liveWE5, by omega⟩))
  · exact Or.inr (Or.inl ⟨(x - liveWE5 - 16) % 10, Nat.mod_lt _ (by decide), rfl⟩)

private theorem logicalE5_run (mir : Bool) (slot : Fin 17)
    (x : Nat → Bool) (ph : Bool) (tape : List Bool) :
    let n := liveWE5
    let dim := n - (slot.val - 1)
    run (logicalE5 mir) tape
      (CRTBarrel.frame (CRTBarrel.plain n dim (CRTBarrel.entryShift mir slot.val)) x dim slot.val ph) =
    CRTBarrel.frame (CRTBarrel.plain n dim (CRTBarrel.exitShift mir slot.val)) x dim slot.val ph :=
  LateResidue10E_440_h31.Caller.logical_run
    LateResidue10E_440_h31.Caller.basis_certificate LateResidue10E_440_h31.Caller.basis_bounds
    LateResidue10E_440_h31.Caller.ScalarPremise.scalar_action slot mir x ph tape

theorem barrelE5_result (mir : Bool) (slot : Fin 17) (v : Nat) (s : State) (tape : List Bool)
    (small : v < 2 ^ (liveWE5 - (slot.val - 1)))
    (input : HighBankBarrel.holds bankWE5 liveWE5 (v <<< CRTBarrel.entryShift mir slot.val) s)
    (tag : ∀ k : Fin 16, s.basis (tagsE5.getD k.val 1560) = decide (slot.val = k.val + 1))
    (scratch : ∀ k < 10, s.basis (poolWE5 (12 + k)) = false) :
    HighBankBarrel.Result bankWE5 liveWE5 (v <<< CRTBarrel.exitShift mir slot.val) s (run (barrelE5 mir) tape s) := by
  let n := liveWE5
  let dim := n - (slot.val - 1)
  let P := logicalE5 mir
  let f := placeE5
  let S := Finset.range (n + 26)
  let before := CRTBarrel.entryShift mir slot.val
  let after := CRTBarrel.exitShift mir slot.val
  have scope : wires P ⊆ S := fun _ hw =>
    Finset.mem_range.mpr (CRTBarrel.Placement.support (logicalE5_fits mir) _ hw)
  have inj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b := fun a ha b hb eq =>
    congrArg Fin.val (placeE5_inj ⟨a, Finset.mem_range.mp ha⟩ ⟨b, Finset.mem_range.mp hb⟩ eq)
  have bank (k i : Nat) (ik : i < n) :
      (CRTBarrel.frame (CRTBarrel.plain n dim k) v.testBit dim slot.val s.phase).basis i =
        (v <<< k).testBit i := by
    simpa only [CRTBarrel.frame, CRTBarrel.Matrix.basis, CRTBarrel.plain_size, if_pos ik] using
      CRTBarrel.plain_bits n dim k v i small ik
  have placed (q : Nat) (hq : q < n) : f q = bankWE5 q := by
    simp [f, placeE5, n] at hq ⊢; simp [hq]
  have other (k q : Nat) (qn : n ≤ q) (high : q < n + 26) :
      (CRTBarrel.frame (CRTBarrel.plain n dim k) v.testBit dim slot.val s.phase).basis q =
        s.basis (f q) := by
    have outside : ¬ q < n := Nat.not_lt.mpr qn
    simp only [CRTBarrel.frame, CRTBarrel.Matrix.basis, CRTBarrel.plain_size, if_neg outside]
    change CRTBarrel.flags n slot.val q = s.basis (if q < n then bankWE5 q else
      if q < n + 16 then tagsE5.getD (q - n) 1560 else poolWE5 (12 + (q - n - 16) % 10))
    rw [if_neg outside]
    by_cases mid : q < n + 16
    · have k16 : q - n < 16 := by omega
      simpa [CRTBarrel.flags, qn, mid] using (tag ⟨q - n, k16⟩).symm
    · have pos : q - n - 16 < 10 := by omega
      have val := scratch (q - n - 16) pos
      simpa [CRTBarrel.flags, mid, Nat.mod_eq_of_lt pos] using val.symm
  have result := run_rename_pool f S inj P scope tape
    (CRTBarrel.frame (CRTBarrel.plain n dim before) v.testBit dim slot.val s.phase) s rfl (by
      intro q hq
      by_cases low : q < n
      · rw [bank before q low, placed q low]; exact (input q low).symm
      · exact other before q (Nat.le_of_not_lt low) (Finset.mem_range.mp hq))
  have shift := logicalE5_run mir slot v.testBit s.phase tape
  change run P tape (CRTBarrel.frame (CRTBarrel.plain n dim before) _ _ _ _) =
    CRTBarrel.frame (CRTBarrel.plain n dim after) _ _ _ _ at shift
  rw [shift] at result
  change HighBankBarrel.Result bankWE5 n (v <<< after) s (run (renameProgram f P) tape s)
  refine ⟨?_, result.1, ?_⟩
  · intro i bound
    have hi : i ∈ S := Finset.mem_range.mpr (Nat.lt_of_lt_of_le bound (Nat.le_add_right _ _))
    have bit := (result.2 i hi).trans (bank after i bound)
    rwa [placed i bound] at bit
  · intro q free
    by_cases hit : q ∈ S.image f
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hit
      have above : n ≤ a := by
        by_contra! low
        exact free a low (placed a low)
      change (run (renameProgram f P) tape s).basis (f a) = s.basis (f a)
      exact Eq.trans (result.2 a ha) (other after a above (Finset.mem_range.mp ha))
    · exact run_rename_pool_outside f S P scope tape s q hit

/-! ### Enter (`enter15E_counts/_phys/_cov` at `(440, 29)`) -/


theorem enterE5_inc : ∀ a b : Fin EnterProof17.width, EnterJE5.map a = EnterJE5.map b → a = b := by
  decide +kernel

theorem enterE5_counts :
    toffoliCount enterE5 = 6 ∧ toffoliCount enterInvE5 = 6 ∧
    measurementCount enterE5 = 2 ∧ measurementCount enterInvE5 = 3 ∧
    gateSlots enterE5 = 35 ∧ gateSlots enterInvE5 = 36 := by
  have f : toffoliCount EnterProof17.forward = 6 ∧ measurementCount EnterProof17.forward = 2 ∧
      gateSlots EnterProof17.forward = 35 ∧ toffoliCount EnterProof17.backward = 6 ∧
      measurementCount EnterProof17.backward = 3 ∧ gateSlots EnterProof17.backward = 36 := by
    decide +kernel
  simp only [enterE5, enterInvE5, (renameProgram_counts _ _).1, (renameProgram_counts _ _).2,
    Baselines.rename_gateSlots, f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2.1, f.2.2.2.2.2, and_self]

private def instrPhysBE5 : Instr → Bool
  | .X _ => true
  | .CX a t => decide (a ≠ t)
  | .CCX a b t => decide (a ≠ t ∧ b ≠ t)
  | .measureX _ _ _ => true

private theorem instrPhysBE5_sound {i : Instr} (h : instrPhysBE5 i = true) :
    RecordedQuantum.PhysicalInstr (.gate i) := by
  cases i <;> simp [instrPhysBE5, RecordedQuantum.PhysicalInstr, ProperGate] at h ⊢
  all_goals exact h

theorem enterE5_phys : GatePhysical enterE5 ∧ GatePhysical enterInvE5 := by
  have good : enterE5.all instrPhysBE5 = true ∧ enterInvE5.all instrPhysBE5 = true := by
    decide +kernel
  exact ⟨fun i hi => instrPhysBE5_sound (List.all_eq_true.mp good.1 i hi),
    fun i hi => instrPhysBE5_sound (List.all_eq_true.mp good.2 i hi)⟩

private theorem enter17_fwd_subE5 : wires EnterProof17.forward ⊆ Finset.range 13 := by
  rw [EnterProof17.forward_all]; exact Finset.Subset.rfl

private theorem enter17_bwd_subE5 : wires EnterProof17.backward ⊆ Finset.range 13 := by
  have sup : wires EnterProof17.forward = wires EnterProof17.backward := by decide +kernel
  rw [← sup, EnterProof17.forward_all]; exact Finset.Subset.rfl

theorem enterE5_cov : WindowCovered.CoveredW enterE5 ∧ WindowCovered.CoveredW enterInvE5 := by
  have hdom : ∀ q ∈ EnterJE5.ports, WindowCovered.domainW q = true := by decide +kernel
  have mk : ∀ P : Program, wires P ⊆ Finset.range 13 → WindowCovered.CoveredW (renameProgram EnterJE5.map P) := by
    intro P hP q hq
    rw [renameProgram_support] at hq
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
    have lt : w < EnterJE5.ports.length := Finset.mem_range.mp (hP hw)
    rw [EnterJE5.map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]
    exact hdom _ (List.getElem_mem lt)
  exact ⟨mk _ enter17_fwd_subE5, mk _ enter17_bwd_subE5⟩

/-! ### Leave counts, physicality, coverage, frame (`leave15E_*`) -/


private theorem leaveE5_gate_counts :
    beforeE5.countP isCCX + afterPartE5.countP isCCX = 41 ∧
    beforeE5.countP isMake + afterPartE5.countP isMake = 119 ∧
    beforeE5.countP isPop + afterPartE5.countP isPop = 131 ∧
    beforeE5.length + afterPartE5.length = 809 := by
  decide +kernel

private theorem leaveE5_gates_ok :
    beforeE5.all (fun g => proper g && g.wires.all WindowCovered.domainW) = true ∧
    afterPartE5.all (fun g => proper g && g.wires.all WindowCovered.domainW) = true := by
  decide +kernel

attribute [local irreducible] barrelE5 GateMirror.forward inverse toffoliCount measurementCount gateSlots in
theorem leaveE5_counts :
    toffoliCount leaveE5 = 160 + barrelE5T false ∧
    toffoliCount leaveInvE5 = 172 + barrelE5T true ∧
    measurementCount leaveE5 = 131 + barrelE5M false ∧
    measurementCount leaveInvE5 = 119 + barrelE5M true ∧
    gateSlots leaveE5 = 940 + barrelE5Slots false ∧
    gateSlots leaveInvE5 = 928 + barrelE5Slots true := by
  have hs := leaveE5_gate_counts
  have cb : Counts beforeE5 (beforeE5.countP isCCX) (beforeE5.countP isMake) (beforeE5.countP isPop)
      beforeE5.length := ⟨rfl, rfl, rfl, rfl⟩
  have ca : Counts afterPartE5 (afterPartE5.countP isCCX) (afterPartE5.countP isMake) (afterPartE5.countP isPop)
      afterPartE5.length := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨bt1, bm1, bs1, bt2, bm2, bs2⟩ := cb.programs
  obtain ⟨at1, am1, as1, at2, am2, as2⟩ := ca.programs
  obtain ⟨f1, f2, f3⟩ := barrelE5_metrics false
  obtain ⟨g1, g2, g3⟩ := barrelE5_metrics true
  simp only [leaveE5, leaveInvE5, toffoliCount_append, measurementCount_append, gateSlots_append,
    bt1, bt2, bm1, bm2, bs1, bs2, at1, at2, am1, am2, as1, as2, f1, f2, f3, g1, g2, g3]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

attribute [local irreducible] barrelE5 GateMirror.forward inverse in
theorem leaveE5_phys : GatePhysical leaveE5 ∧ GatePhysical leaveInvE5 := by
  have ok := leaveE5_gates_ok
  have pb := physical_of_proper _ (fun g hg => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.1 g hg)).1)
  have pa := physical_of_proper _ (fun g hg => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.2 g hg)).1)
  exact ⟨WindowPhysicalW.appP (WindowPhysicalW.appP pb.1 (barrelE5_phys false)) pa.1,
    WindowPhysicalW.appP (WindowPhysicalW.appP pa.2 (barrelE5_phys true)) pb.2⟩

attribute [local irreducible] barrelE5 GateMirror.forward inverse in
theorem leaveE5_cov : WindowCovered.CoveredW leaveE5 ∧ WindowCovered.CoveredW leaveInvE5 := by
  have ok := leaveE5_gates_ok
  obtain ⟨bf, bi⟩ := allW_programs (fun g hg q hq =>
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.1 g hg)).2 q hq)
  obtain ⟨af, ai⟩ := allW_programs (fun g hg q hq =>
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.2 g hg)).2 q hq)
  exact ⟨WindowCovered.appW (WindowCovered.appW bf (barrelE5_cov false)) af,
    WindowCovered.appW (WindowCovered.appW ai (barrelE5_cov true)) bi⟩

private theorem leaveE5_inBox :
    beforeE5.all (fun g => g.wires.all (fun q => decide (leaveBoxE5 q))) = true ∧
    afterPartE5.all (fun g => g.wires.all (fun q => decide (leaveBoxE5 q))) = true := by
  decide +kernel

theorem leaveE5_keeps (q : Wire) (hq : ¬ leaveBoxE5 q) (m : List Bool) (s : State) :
    (run leaveE5 m s).basis q = s.basis q := by
  have hb := leaveE5_inBox
  have hbo : q ∉ wires (GateMirror.forward beforeE5) := fun hw => by
    have ha : AllW leaveBoxE5 beforeE5 := fun g hg w hwg =>
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hb.1 g hg) w hwg)
    exact hq ((allW_programs ha).1 q hw)
  have hao : q ∉ wires (GateMirror.forward afterPartE5) := fun hw => by
    have ha : AllW leaveBoxE5 afterPartE5 := fun g hg w hwg =>
      of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hb.2 g hg) w hwg)
    exact hq ((allW_programs ha).1 q hw)
  have hbr : q ∉ wires (barrelE5 false) := fun hw => by
    have bw := barrelE5_wires false q hw
    have hbw : (∀ i : Fin liveWE5, leaveBoxE5 (bankWE5 i.val)) ∧
        (∀ i : Fin 10, leaveBoxE5 (poolWE5 (12 + i.val))) ∧ (∀ w ∈ tagsE5, leaveBoxE5 w) := by
      decide +kernel
    apply hq
    rcases bw with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩ | ht
    · exact hbw.1 ⟨i, hi⟩
    · exact hbw.2.1 ⟨k, hk⟩
    · exact hbw.2.2 q ht
  simp only [leaveE5, run_append, run_take]
  rw [run_preserves_outside _ _ _ _ hao, run_preserves_outside _ _ _ _ hbr,
    run_preserves_outside _ _ _ _ hbo]

theorem leaveE5_keeps_mirror (q : Wire) (hq : 2070 ≤ (q : Nat) + sE5) (m : List Bool) (s : State) :
    (run leaveE5 m s).basis q = s.basis q := by
  apply leaveE5_keeps q _ m s
  have h1 : a0E5 = 498 := rfl
  have h2 : b0E5 = 818 := rfl
  have h3 : bTopP sE5 = 858 := by decide
  unfold leaveBoxE5
  rw [h1, h2, h3]
  simp only [sE5, Wire] at *
  omega

/-! ### Old archive cells survive the leave (`keep_leave15E`, MainA 19875; for P2's bank chain) -/

theorem cells_rangeG440 (t : Nat) (ht : t ≤ 440) (q : Nat) (h : q ∈ cellsRestoreP t) :
    (t + 6 ≤ q ∧ q ≤ t + 15) ∨ (t + 1034 ≤ q ∧ q ≤ t + 1042 ∧ q ≤ 1300) ∨ (2071 ≤ q + t ∧ q + t ≤ 2079 ∧ q ≤ 1812) := by
  have bcell (c : Nat) (hc : c ≤ 8) :
      (OB5.sig t (t + 1034 + c) = t + 1034 + c ∧ t + 1034 + c ≤ 1300) ∨
      (OB5.sig t (t + 1034 + c) = 3113 - (t + 1034 + c) ∧ 1301 ≤ t + 1034 + c) := by
    by_cases h1 : 1301 ≤ t + 1034 + c
    · exact Or.inr ⟨NativeJ7.sig_moved _ _ (Or.inl ⟨h1, by omega⟩), h1⟩
    · exact Or.inl ⟨NativeJ7.sig_kept _ _ (by omega) (by omega), by omega⟩
  have b0 := bcell 0 (by omega); simp only [Nat.add_zero] at b0
  have b1 := bcell 1 (by omega); have b3 := bcell 3 (by omega)
  have b5 := bcell 5 (by omega); have b6 := bcell 6 (by omega); have b8 := bcell 8 (by omega)
  simp only [cellsRestoreP, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  first
  | omega
  | (rcases b0 with ⟨e, l⟩ | ⟨e, l⟩ <;> rw [e] <;> omega)
  | (rcases b1 with ⟨e, l⟩ | ⟨e, l⟩ <;> (rw [show t+1035 = t+1034+1 by omega]; rw [e]) <;> omega)
  | (rcases b3 with ⟨e, l⟩ | ⟨e, l⟩ <;> (rw [show t+1037 = t+1034+3 by omega]; rw [e]) <;> omega)
  | (rcases b5 with ⟨e, l⟩ | ⟨e, l⟩ <;> (rw [show t+1039 = t+1034+5 by omega]; rw [e]) <;> omega)
  | (rcases b6 with ⟨e, l⟩ | ⟨e, l⟩ <;> (rw [show t+1040 = t+1034+6 by omega]; rw [e]) <;> omega)
  | (rcases b8 with ⟨e, l⟩ | ⟨e, l⟩ <;> (rw [show t+1042 = t+1034+8 by omega]; rw [e]) <;> omega)

theorem keep_leaveE5 (t : Nat) (ht0 : 60 ≤ t) (ht1 : t ≤ 440) (q : Wire) (hq : q ∈ cellsRestoreP t)
    (s : State) (m : List Bool) :
    (run leaveE5 m s).basis q = s.basis q := by
  have h1 : a0E5 = 498 := rfl
  have h2 : b0E5 = 818 := rfl
  have h3 : bTopP sE5 = 858 := by decide
  have c := cells_rangeG440 t ht1 q hq
  rcases c with c | c | c
  · exact leaveE5_keeps q (by unfold leaveBoxE5; rw [h1, h2, h3]; simp only [sE5, Wire] at *; omega) m s
  · exact leaveE5_keeps q (by unfold leaveBoxE5; rw [h1, h2, h3]; simp only [sE5, Wire] at *; omega) m s
  · exact leaveE5_keeps_mirror q (by simp only [sE5, Wire] at *; omega) m s

/-! ### Wire scope against a finite list (P4a: `coreE5_scope`; template TailB1.core_scope, MainM0 12990-13090) -/

private theorem mem_e5Dom {q : Nat}
    (h : q = 440 ∨ (441 ≤ q ∧ q < 530) ∨ (786 ≤ q ∧ q < 874) ∨ (1556 ≤ q ∧ q < 1645)) : q ∈ e5DomList := by
  simp only [e5DomList, List.mem_append, List.mem_singleton, List.mem_range'_1]; omega

private theorem portsE5_scope {a q : Nat} (ha : a < 10)
    (hq : q ∈ (IntegerPacket.ports shapeE5 a).wires) : netE5 a q ∈ e5DomList := by
  apply mem_e5Dom
  simp only [IntegerPacket.ports, shapeE5_start, shapeE5_mid, SkywalkIntegerLayout.wires,
    SkywalkIntegerLayout.ah, SkywalkIntegerLayout.bh, List.mem_append, List.mem_cons,
    List.mem_range'_1, List.not_mem_nil, or_false] at hq
  unfold netE5 OB5.sig
  simp only [sE5]
  split
  all_goals
    repeat' first | cases_type And | cases_type Or
    all_goals try simp only [Wire] at *
    all_goals omega

private theorem routedE5_scope (a n : Nat) (bound : a + n ≤ 10) :
    wires (routedE5 a n) ⊆ e5DomList.toFinset ∧ wires (unroutedE5 a n) ⊆ e5DomList.toFinset := by
  induction n generalizing a with
  | zero => constructor <;> intro q h <;> simp [routedE5, unroutedE5, wires] at h
  | succ n ih =>
    have ha : a < 10 := by omega
    have step := skywalkIntegerTick_wires_subset _ (IntegerPacket.ok shapeE5 ⟨a, shapeE5_length ▸ ha⟩)
    have hn : 0 < (IntegerPacket.ports shapeE5 a).half.length := by simp [SkywalkIntegerLayout.half]
    have ustep := ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick_support (IntegerPacket.ports shapeE5 a) _
      (IntegerPacket.ok shapeE5 ⟨a, shapeE5_length ▸ ha⟩) hn le_rfl
    have sub := ih (a + 1) (by omega)
    have ok (P : Program) (hp : wires P ⊆ (IntegerPacket.ports shapeE5 a).wires.toFinset) :
        wires (renameProgram (netE5 a) P) ⊆ e5DomList.toFinset := by
      intro q hq
      rw [renameProgram_support] at hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
      exact List.mem_toFinset.mpr (portsE5_scope ha (List.mem_toFinset.mp (hp hx)))
    exact ⟨by simp only [routedE5, wires_append, Finset.union_subset_iff]; exact ⟨ok _ step.1, sub.1⟩,
           by simp only [unroutedE5, wires_append, Finset.union_subset_iff]; exact ⟨sub.2, ok _ ustep⟩⟩

private theorem tailE5_scope : wires (unroutedE5High 1 9) ⊆ e5DomList.toFinset := by
  have hm : 1 ≤ shapeE5.mid := by rw [shapeE5_mid]; decide
  have all (a n : Nat) (bound : a + n ≤ 10) :
      wires (renameProgram windowNetE5 (TickCut.Receiver.backHigh shapeE5 a n)) ⊆ e5DomList.toFinset := by
    induction n generalizing a with
    | zero => intro q hq; simp [TickCut.Receiver.backHigh, renameProgram, wires] at hq
    | succ n ih =>
      have ha : a < 10 := by omega
      have hv := IntegerPacket.ok shapeE5 ⟨a, shapeE5_length ▸ ha⟩
      have hn : 0 < (IntegerPacket.ports shapeE5 a).half.length := by simp [SkywalkIntegerLayout.half]
      have sub : wires (TickCut.Receiver.receiverSelected shapeE5 a) ⊆
          (IntegerPacket.ports shapeE5 a).wires.toFinset := by
        unfold TickCut.Receiver.receiverSelected
        split
        · exact ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick_support _ _ hv hn le_rfl
        · exact TickCut.Static.receiverHigh_support shapeE5 a (shapeE5_length ▸ ha) hm
      have point : wires (renameProgram windowNetE5
          (TickCut.Receiver.receiverSelected shapeE5 a)) ⊆ e5DomList.toFinset := by
        intro q hq
        rw [renameProgram_support] at hq
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
        have mem := List.mem_toFinset.mp (sub hw)
        have dom := portsE5_scope ha mem
        rw [stableE5 ha mem] at dom
        exact List.mem_toFinset.mpr dom
      have tail := ih (a + 1) (by omega)
      simpa only [TickCut.Receiver.backHigh, renameProgram, List.map_append, wires_append, Finset.union_subset_iff] using
        And.intro tail point
  exact all 1 9 (by decide)

theorem e5_scope :
    wires enterE5 ⊆ e5DomList.toFinset ∧ wires enterInvE5 ⊆ e5DomList.toFinset ∧
    (∀ a n, a + n ≤ 10 → wires (routedE5 a n) ⊆ e5DomList.toFinset ∧ wires (unroutedE5 a n) ⊆ e5DomList.toFinset) ∧
    wires (unroutedE5High 1 9) ⊆ e5DomList.toFinset ∧ wires leaveE5 ⊆ e5DomList.toFinset ∧
    wires leaveInvE5 ⊆ e5DomList.toFinset := by
  have hboxDom : ∀ q, leaveBoxE5 q → q ∈ e5DomList := fun q hq => by
    apply mem_e5Dom
    have h1 : a0E5 = 498 := rfl
    have h2 : b0E5 = 818 := rfl
    have h3 : bTopP sE5 = 858 := by decide
    unfold leaveBoxE5 at hq; rw [h1, h2, h3] at hq; simp only [sE5, Wire] at *; omega
  have hboxW : ∀ ops : List GateMirror.Gate, AllW leaveBoxE5 ops →
      wires (GateMirror.forward ops) ⊆ e5DomList.toFinset ∧ wires (GateMirror.inverse ops) ⊆ e5DomList.toFinset := by
    intro ops ha
    have ha' : AllW (fun q => q ∈ e5DomList) ops := fun g hg q hq => hboxDom q (ha g hg q hq)
    obtain ⟨hf, hi⟩ := allW_programs ha'
    exact ⟨fun q hq => List.mem_toFinset.mpr (hf q hq), fun q hq => List.mem_toFinset.mpr (hi q hq)⟩
  have hbf := hboxW beforeE5 (fun g hg w hwg =>
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp leaveE5_inBox.1 g hg) w hwg))
  have haf := hboxW afterPartE5 (fun g hg w hwg =>
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp leaveE5_inBox.2 g hg) w hwg))
  have hbar : ∀ mir : Bool, wires (barrelE5 mir) ⊆ e5DomList.toFinset := fun mir q hq => by
    have bw := barrelE5_wires mir q hq
    have hbk : ∀ i : Fin liveWE5, bankWE5 i.val ∈ e5DomList := by decide +kernel
    have hpl : ∀ i : Fin 10, poolWE5 (12 + i.val) ∈ e5DomList := by decide +kernel
    have htg : ∀ w ∈ tagsE5, w ∈ e5DomList := by decide +kernel
    apply List.mem_toFinset.mpr
    rcases bw with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩ | ht
    · exact hbk ⟨i, hi⟩
    · exact hpl ⟨k, hk⟩
    · exact htg q ht
  have hports : ∀ q ∈ EnterJE5.ports, q ∈ e5DomList := by decide +kernel
  have hen : ∀ P : Program, wires P ⊆ Finset.range 13 → wires (renameProgram EnterJE5.map P) ⊆ e5DomList.toFinset := by
    intro P hP q hq
    rw [renameProgram_support] at hq
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
    have lt : w < EnterJE5.ports.length := Finset.mem_range.mp (hP hw)
    rw [EnterJE5.map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]
    exact List.mem_toFinset.mpr (hports _ (List.getElem_mem lt))
  refine ⟨hen _ enter17_fwd_subE5, hen _ enter17_bwd_subE5, routedE5_scope, tailE5_scope, ?_, ?_⟩
  · simp only [leaveE5, wires_append, Finset.union_subset_iff]; exact ⟨⟨hbf.1, hbar false⟩, haf.1⟩
  · simp only [leaveInvE5, wires_append, Finset.union_subset_iff]; exact ⟨⟨haf.2, hbar true⟩, hbf.2⟩

/-- Slot bounds of the routed ticks (P3; template `WindowSlots.route15E_slots_pub`, MainM 10000). -/
theorem routedE5_slots (a n : Nat) (_bound : a + n ≤ 10) :
    gateSlots (routedE5 a n) ≤ 5000 * n ∧ gateSlots (unroutedE5 a n) ≤ 5000 * n := by
  induction n generalizing a with
  | zero => simp only [routedE5, unroutedE5, gateSlots_nil, Nat.mul_zero, Nat.le_refl, and_self]
  | succ n ih =>
    have tail := ih (a + 1) (by omega)
    have t := WindowSlots.tick shapeE5 a
    have u := WindowSlots7.untickR_slots shapeE5 a
    simp only [routedE5, unroutedE5, gateSlots_append, rename_gateSlots, Nat.mul_succ]
    exact ⟨by omega, by omega⟩

/-! ### C1 summary -/

theorem e5_counts :
    toffoliCount enterE5 = 6 ∧ measurementCount enterE5 = 2 ∧ gateSlots enterE5 = 35 ∧
    toffoliCount enterInvE5 = 6 ∧ measurementCount enterInvE5 = 3 ∧ gateSlots enterInvE5 = 36 ∧
    toffoliCount (routedE5 0 1) = 84 ∧ measurementCount (routedE5 0 1) = 42 ∧
    toffoliCount (routedE5 1 9) = 756 ∧ measurementCount (routedE5 1 9) = 378 ∧
    toffoliCount (unroutedE5 0 1) = 83 ∧ measurementCount (unroutedE5 0 1) = 42 ∧
    toffoliCount (unroutedE5High 1 9) = 738 ∧ measurementCount (unroutedE5High 1 9) = 387 ∧
    toffoliCount leaveE5 = 216 ∧ measurementCount leaveE5 = 137 ∧ gateSlots leaveE5 = 2824 ∧
    toffoliCount leaveInvE5 = 228 ∧ measurementCount leaveInvE5 = 125 ∧ gateSlots leaveInvE5 = 2808 := by
  have e := enterE5_counts
  have r0 := routedE5_counts 0 1 (by decide)
  have r1 := routedE5_counts 1 9 (by decide)
  have tc := TickCutE5.tailE5_counts
  have lv := leaveE5_counts
  have bt : barrelE5T false = 56 ∧ barrelE5T true = 56 ∧ barrelE5M false = 6 ∧ barrelE5M true = 6 ∧
      barrelE5Slots false = 1884 ∧ barrelE5Slots true = 1880 := by decide +kernel
  have hh : hE5 + 11 = 42 := rfl
  rw [hh] at r0 r1
  have h1t : toffoliCount (unroutedE5High 1 9) = 738 := by have := tc.1; rw [r1.2.2.1] at this; omega
  have h1m : measurementCount (unroutedE5High 1 9) = 387 := by rw [tc.2.1, r1.2.2.2]
  refine ⟨e.1, e.2.2.1, e.2.2.2.2.1, e.2.1, e.2.2.2.1, e.2.2.2.2.2, by omega, by omega, by omega, by omega,
    by omega, by omega, h1t, h1m, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

end ECDSAAdd.Entrant.StairPacket.Shadow10End_h31


namespace ECDSAAdd.Entrant.StairPacket.Shadow10End_h31

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.EnterProof17
open ECDSAAdd.Entrant.StairPacket.ArchivePortAction
open ECDSAAdd.Challenge

namespace EnterJE5

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

theorem ports_length : ports.length = EnterProof17.width := rfl

private theorem enter17_fwd_sub : wires EnterProof17.forward ⊆ Finset.range 13 := by
  rw [EnterProof17.forward_all]; exact Finset.Subset.rfl

private theorem enter17_bwd_sub : wires EnterProof17.backward ⊆ Finset.range 13 := by
  have sup : wires EnterProof17.forward = wires EnterProof17.backward := by decide +kernel
  rw [← sup, EnterProof17.forward_all]; exact Finset.Subset.rfl

/-- The concrete frame of the e5 enter (`EnterJ15E.frame` at `(440, 29)`; note `2 * 29 + 440 = 498`). -/
theorem frame : sE5 = 440 ∧ hE = 26 ∧ wpE5 = 32 := by decide

theorem wpE5_val : wpE5 = 32 := by decide

theorem upperSites {q : Wire} (h : q ∈ RailPair.sites upperPairs) :
    (sE5 + hE + 33 ≤ q ∧ q + 2 < sE5 + hE + 33 + wpE5) ∨
    (hE + 803 ≤ q ∧ q + 2 < hE + 803 + wpE5) := by
  have f := frame
  simp only [RailPair.sites, upperPairs, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at h
  obtain ⟨p, ⟨i, hi, rfl⟩, hp⟩ := h
  simp only [sE5, hE, hEnterE5, wpE5_val, Wire] at *
  rcases hp with rfl | rfl <;> omega

theorem portsRegion {q : Wire} (h : q ∈ ports) :
    (sE5 + hE + 31 ≤ q ∧ q ≤ sE5 + hE + 32) ∨
    (hE + 801 ≤ q ∧ q ≤ hE + 803) ∨
    q = sE5 + 15 ∨
    (hE + 1574 ≤ q ∧ q ≤ hE + 1579) ∨
    q = 1556 := by
  simp only [ports, List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [sE5, hE, hEnterE5, wpE5_val, Wire] at *
  omega

private theorem aperture_all :
    pull gate = lay.previous ∧
    railA.map pull = (lay.a.drop (hE + 15)).take 2 ∧
    railB.map pull = (lay.b.drop (hE + 15)).take 2 ∧
    hE + 15 + 3 ≤ lay.a.length ∧
    hE + 15 + 3 ≤ lay.b.length ∧
    pull (sE5 + hE + 33) = lay.a.getD (hE + 15 + 2) 0 ∧
    pull (hE + 803) = lay.b.getD (hE + 15 + 2) 0 ∧
    (∀ q ∈ clear, pull q ∈ lay.carry) := by
  decide +kernel

theorem park_mem : (sE5 + hE + 33, hE + 803) ∈ upperPairs := by
  have f := frame
  unfold upperPairs
  exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), rfl⟩

theorem protected0 : ∀ q ∈ gate :: (railA ++ railB ++ clear),
    q ≠ flagN ∧ q ≠ flagF ∧ q ≠ flagU ∧ q ∉ RailPair.sites upperPairs := by
  have f := frame
  intro q hq
  simp only [gate, railA, railB, clear, flagN, flagF, flagU, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at hq ⊢
  refine ⟨by simp only [sE5, hE, hEnterE5, wpE5_val, Wire] at *; omega, by simp only [sE5, hE, hEnterE5, wpE5_val, Wire] at *; omega,
    by simp only [sE5, hE, hEnterE5, wpE5_val, Wire] at *; omega, fun hs => ?_⟩
  have u := upperSites hs
  simp only [sE5, hE, hEnterE5, wpE5_val, Wire] at *
  omega

def layout : EnterProof17.Aperture lowerPairs upperPairs gate
    flagN flagF flagU ports lay pull (hE5 + 10) where
  a := railA
  b := railB
  park := (sE5 + hE + 33, hE + 803)
  spec := ⟨rfl, rfl, clear, rfl⟩
  g0 := aperture_all.1
  xa := aperture_all.2.1
  xb := aperture_all.2.2.1
  na := aperture_all.2.2.2.1
  nb := aperture_all.2.2.2.2.1
  parked := park_mem
  pa := aperture_all.2.2.2.2.2.1
  pb := aperture_all.2.2.2.2.2.2.1
  protected0 := protected0
  temps := aperture_all.2.2.2.2.2.2.2

theorem from_full (raw v : State) (z : SkywalkNat.State) (G S : Bool) (m : List Bool)
    (small : Shadow7.SmallIfFar hE5 10 z)
    (p : PackedCut lowerPairs upperPairs gate flagN flagF flagU
      (PortalValues.negative S z.u) (decide (Shadow.far hE5 10 z))
      (decide (Shadow.far hE5 10 z ∧ 2 ^ hE5 ≤ z.u))
      (pullState pull raw) v)
    (input : SkywalkIntegerInput lay (SkywalkRails.encode G S z.u z.v).a
      (SkywalkRails.encode G S z.u z.v).b G raw.basis) :
    let next := run enterE5 m v
    next.phase = v.phase ∧
    (∀ q ∈ wires EnterProof17.forward,
      next.basis (map q) = (EnterProof17.shadowRow hE5 10 z G S).testBit q) ∧
    ∀ q ∉ wires enterE5, next.basis q = v.basis q := by
  have src := EnterProof17.read_packed (b := hE5) (k := 10) layout raw v z G S p input
  apply EnterProof17.actual_shadow map enterE5 false hE5 10 z G S small enterE5_inc rfl v m
  intro q h
  have lim : wires EnterProof17.forward ⊆ Finset.range 13 := enter17_fwd_sub
  have hv := EnterProof.bitAt ports v.basis q
    ((show ports.length = 13 from rfl) ▸ Finset.mem_range.mp (lim h))
  rw [src] at hv
  exact hv

theorem programCover : wires enterE5 ⊆ ports.toFinset := by
  rw [enterE5, renameProgram_support, EnterProof17.forward_all]
  intro q hq
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
  have lt : w < ports.length := Finset.mem_range.mp hw
  rw [List.mem_toFinset, map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]
  exact List.getElem_mem lt

theorem notWire {q : Wire} (h : q ∉ ports) : q ∉ wires enterE5 :=
  fun m => h (List.mem_toFinset.mp (programCover m))

theorem avoid_enter : ∀ q ∈ pending, q ∉ wires enterE5 := by
  have f := frame
  intro q hq
  apply notWire
  intro hp
  have r := portsRegion hp
  simp only [pending, List.mem_cons, List.not_mem_nil, or_false, sE5, hE, hEnterE5, Wire] at hq r ⊢
  omega

private theorem low_and_high_all :
    lowA.map pull = lay.a.take (hE + 15) ∧
    lowB.map pull = lay.b.take (hE + 15) ∧
    (upperTail.map Prod.fst).map pull = lay.a.drop (hE + 18) ∧
    (upperTail.map Prod.snd).map pull = lay.b.drop (hE + 18) ∧
    hE + 18 ≤ lay.a.length ∧
    hE + 18 ≤ lay.b.length ∧
    lay.carry = List.range' 1556 (W.compactSkywalkTickPreWidth sE5 - 1) ∧
    hE + 18 ≤ W.compactSkywalkTickPreWidth sE5 ∧
    (∀ q ∈ guarded, q < 1557 ∨ hE + 1574 ≤ q) ∧
    (IntegerPacket.ports shapeE5 0).a.map windowNetE5 = lowA ++ railA ∧
    (IntegerPacket.ports shapeE5 0).b.map windowNetE5 = lowB ++ railB ∧
    windowNetE5 (IntegerPacket.ports shapeE5 0).previous = ports.getD 4 0 ∧
    (∀ r : Fin 10, let q := windowNetE5 (IntegerPacket.ports shapeE5 r).ext
      q ∉ ports ∧ (q ∈ upperPairs.map Prod.fst ∨
        (pull q = lay.ext ∧ q ≠ flagN ∧ q ≠ flagF ∧ q ≠ flagU ∧ q ∉ RailPair.sites upperPairs))) ∧
    (∀ r : Fin 10, let q := windowNetE5 (IntegerPacket.ports shapeE5 r).history
      q ∉ ports ∧ q ≠ flagN ∧ q ≠ flagF ∧ q ≠ flagU ∧ q ∉ RailPair.sites upperPairs) := by
  decide +kernel

theorem protects (q : Wire) (h : q ∈ lowA ++ lowB) :
    q ∉ wires enterE5 ∧ q ≠ flagN ∧ q ≠ flagF ∧ q ≠ flagU ∧
    q ∉ RailPair.sites upperPairs := by
  have f := frame
  have hng : q ∉ guarded := by
    intro mem
    simp only [lowA, lowB, List.mem_append, List.mem_range'_1] at h
    simp only [guarded, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with (hp | hn) | hs
    · have r := portsRegion hp; simp only [sE5, hE, hEnterE5, wpE5_val, Wire] at *; omega
    · simp only [flagN, flagF, flagU, sE5, hE, hEnterE5, wpE5_val, Wire] at *; omega
    · have u := upperSites hs; simp only [sE5, hE, hEnterE5, wpE5_val, Wire] at *; omega
  simp only [guarded, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hng
  exact ⟨notWire hng.1.1, hng.1.2.1, hng.1.2.2.1, hng.1.2.2.2, hng.2⟩

def placement : EnterProof17.WordPlacement (b := hE5) (k := 10) layout enterE5 where
  lowA := lowA
  lowB := lowB
  al := List.length_range'
  bl := List.length_range'
  xa := low_and_high_all.1
  xb := low_and_high_all.2.1
  aTop := rfl
  bTop := rfl
  protected0 := protects
  portsCount := rfl

theorem carryPorts_eq : carryPorts = List.range' 1556 (hE + 16) := by
  have hc : (IntegerPacket.ports shapeE5 0).carry = List.range' 1556 (hE + 16) := rfl
  unfold carryPorts
  rw [hc]
  conv => rhs; rw [← List.map_id (List.range' 1556 _)]
  apply List.map_congr_left
  intro q hq
  rw [List.mem_range'_1] at hq
  simp only [windowNetE5, OB5.sig, sE5, hE, hEnterE5, id, Wire] at hq ⊢
  split <;> omega

theorem rest_eq : rest = List.range' 1557 (hE + 15) := by
  rw [rest, carryPorts_eq, List.drop_range']; congr 1

theorem ready_from_cut_at (raw v : State) (z : SkywalkNat.State) (G S : Bool) (m : List Bool)
    (small : Shadow7.SmallIfFar hE5 10 z)
    (p : PackedCut lowerPairs upperPairs gate flagN flagF flagU
      (PortalValues.negative S z.u) (decide (Shadow.far hE5 10 z))
      (decide (Shadow.far hE5 10 z ∧ 2 ^ hE5 ≤ z.u))
      (pullState pull raw) v)
    (input : SkywalkIntegerInput lay (SkywalkRails.encode G S z.u z.v).a
      (SkywalkRails.encode G S z.u z.v).b G raw.basis)
    (hist : ∀ r : Fin 10,
      raw.basis (pull (windowNetE5 (IntegerPacket.ports shapeE5 r).history)) = false) :
    let t := run enterE5 m v
    let T := Shadow.reduced hE5 10 z
    t.phase = v.phase ∧ onRailsE5 0 (SkywalkRails.encode G S T.u T.v) t.basis := by
  obtain ⟨ph, body, outer⟩ := from_full raw v z G S m small p input
  have lh := low_and_high_all
  have hcarry : ∀ q ∈ (IntegerPacket.ports shapeE5 0).carry,
      windowNetE5 q ∈ ports.drop 12 ∨
      (windowNetE5 q ∉ wires enterE5 ∧ pull (windowNetE5 q) ∈ lay.carry ∧
       windowNetE5 q ≠ flagN ∧ windowNetE5 q ≠ flagF ∧ windowNetE5 q ≠ flagU ∧
       windowNetE5 q ∉ RailPair.sites upperPairs) := by
    intro q hq
    have hm : windowNetE5 q ∈ carryPorts := List.mem_map.mpr ⟨q, hq, rfl⟩
    have hp : carryPorts = ports.drop 12 ++ rest := by
      rw [rest_eq, carryPorts_eq]
      have e : hE + 16 = 1 + (hE + 15) := by omega
      rw [e, ← List.range'_append_1]; rfl
    rw [hp, List.mem_append] at hm
    rcases hm with hm | hm
    · exact Or.inl hm
    · have hng : windowNetE5 q ∉ guarded := by
        intro hg
        have hb := lh.2.2.2.2.2.2.2.2.1 _ hg
        rw [rest_eq, List.mem_range'_1] at hm
        simp only [hE, hEnterE5, Wire] at *; omega
      simp only [guarded, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hng
      have hsrc : pull (windowNetE5 q) ∈ lay.carry := by
        rw [rest_eq, List.mem_range'_1] at hm
        rw [lh.2.2.2.2.2.2.1, List.mem_range'_1]
        have fix : pull (windowNetE5 q) = windowNetE5 q := by
          simp only [pull, OB5.sig, sE5, hE, hEnterE5, Wire] at hm ⊢
          split <;> omega
        rw [fix]; have := lh.2.2.2.2.2.2.2.1; simp only [hE, hEnterE5, Wire] at *; omega
      exact Or.inr ⟨notWire hng.1.1, hsrc, hng.1.2.1, hng.1.2.2.1, hng.1.2.2.2, hng.2⟩
  refine ⟨ph, ?_⟩
  let post := run enterE5 m v
  have values := EnterProof17.short_rails enterE5 placement z G S small raw v post p input body outer
  have move (qs : List Wire) :
      signedRegValue qs (mappedBasisE5 post.basis) = signedRegValue (qs.map windowNetE5) post.basis := by
    simp only [signedRegValue, List.length_map, PortalValues.unroute]; rfl
  have gval := EnterProof17.actual_tags ports post.basis hE5 10 z G S body
  have sc := EnterProof17.output_values ports post.basis hE5 10 z G S placement.portsCount body
  have clean := (regValue_zero _ _).mp sc.2.2
  have hCarry : regValue (IntegerPacket.ports shapeE5 0).carry (mappedBasisE5 post.basis) = 0 := by
    rw [regValue_zero]
    intro q hq
    rcases hcarry q hq with h0 | ⟨nw, hsrc, hn, hf, hu, hup⟩
    · exact clean _ h0
    · change post.basis (windowNetE5 q) = false
      rw [outer _ nw, p.unchanged _ hn hf hu hup]
      exact (regValue_zero _ _).mp input.2.2.2.2.2 _ hsrc
  refine ⟨(move _).trans (lh.2.2.2.2.2.2.2.2.2.1 ▸ values.1),
    (move _).trans (lh.2.2.2.2.2.2.2.2.2.2.1 ▸ values.2), ?_, hCarry, ?_⟩
  · change post.basis (windowNetE5 (IntegerPacket.ports shapeE5 0).previous) =
      (SkywalkRails.encode G S (Shadow.reduced hE5 10 z).u (Shadow.reduced hE5 10 z).v).g
    rw [lh.2.2.2.2.2.2.2.2.2.2.2.1, gval.1]; cases G <;> rfl
  · intro r _ hr
    have he := lh.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨r, hr⟩
    have hh := lh.2.2.2.2.2.2.2.2.2.2.2.2.2 ⟨r, hr⟩
    refine ⟨?_, ?_⟩
    · change post.basis (windowNetE5 (IntegerPacket.ports shapeE5 r).ext) = false
      rw [outer _ (notWire he.1)]
      rcases he.2 with hpair | ⟨hpl, hn, hf, hu, hup⟩
      · obtain ⟨pr, hpr, eq⟩ := List.mem_map.mp hpair
        rw [← eq]; exact (p.upper pr hpr).1
      · rw [p.unchanged _ hn hf hu hup]; change raw.basis (pull _) = false; rw [hpl]; exact input.2.2.2.1
    · change post.basis (windowNetE5 (IntegerPacket.ports shapeE5 r).history) = false
      rw [outer _ (notWire hh.1), p.unchanged _ hh.2.1 hh.2.2.1 hh.2.2.2.1 hh.2.2.2.2]
      exact hist ⟨r, hr⟩

private theorem zero_congrE5 (s t : State) (agree : ∀ q ∈ zeroSites, t.basis q = s.basis q)
    (z : SkywalkRails.State) (active : onRailsE5 0 z s.basis) :
    onRailsE5 0 z t.basis := by
  let p := shapeE5
  let L := IntegerPacket.ports p 0
  let S := mappedBasisE5 s.basis
  let T := mappedBasisE5 t.basis
  have locality (q : Wire)
      (mem : q ∈ L.a ++ L.b ++ [L.previous] ++ L.carry ++
        ((List.range' 0 10).flatMap fun r => [(IntegerPacket.ports p r).ext, (IntegerPacket.ports p r).history]) ++
        [(IntegerPacket.ports p 0).a0, (IntegerPacket.ports p 0).history]) :
      T q = S q := agree _ (List.mem_map.mpr ⟨q, mem, rfl⟩)
  have add (xs : List Wire) (incl : ∀ q ∈ xs, T q = S q) : signedRegValue xs T = signedRegValue xs S := by
    unfold signedRegValue; rw [regValue_congr _ _ _ incl]
  obtain ⟨a, b, prev, carry, free⟩ := active
  refine ⟨(add _ (fun q h => locality _ (by simp [L, p, h]))).trans a,
    (add _ (fun q h => locality _ (by simp [L, p, h]))).trans b,
    (locality _ (by simp [L, p])).trans prev,
    (regValue_congr _ _ _ (fun q h => locality _ (by simp [L, p, h]))).trans carry, ?_⟩
  intro r hr last
  have inRange : r ∈ List.range' 0 10 := by rw [List.mem_range'_1]; exact ⟨hr, last⟩
  obtain ⟨e, h⟩ := free r hr last
  exact ⟨(locality _ (by simp only [List.mem_append]; left; right; apply List.mem_flatMap.mpr; exact ⟨r, inRange, by simp [p]⟩)).trans e,
    (locality _ (by simp only [List.mem_append]; left; right; apply List.mem_flatMap.mpr; exact ⟨r, inRange, by simp [p]⟩)).trans h⟩

private theorem zeroBand_all :
    zeroSites.all (fun q => decide (q < hE + 1580 ∨ hE + 1583 ≤ q)) = true := by
  decide +kernel

private theorem avoid_live : ∀ q ∈ pending, q ∉ zeroSites := by
  intro q hq hz
  have b := of_decide_eq_true (List.all_eq_true.mp zeroBand_all q hz)
  simp only [pending, List.mem_cons, List.not_mem_nil, or_false] at hq
  simp only [sE5, hE, hEnterE5, wpE5_val, Wire] at *
  omega

attribute [local irreducible] run in
theorem ready_pending_at (raw pre : State) (z : SkywalkNat.State) (G S : Bool) (m : List Bool)
    (small : Shadow7.SmallIfFar hE5 10 z)
    (cut : PackedCut lowerPairs upperPairs gate flagN flagF flagU
      (PortalValues.negative S z.u) (decide (Shadow.far hE5 10 z))
      (decide (Shadow.far hE5 10 z ∧ 2 ^ hE5 ≤ z.u))
      (pullState pull raw) (eraseSites pending pre))
    (input : SkywalkIntegerInput lay (SkywalkRails.encode G S z.u z.v).a
      (SkywalkRails.encode G S z.u z.v).b G raw.basis)
    (hist : ∀ r : Fin 10,
      raw.basis (pull (windowNetE5 (IntegerPacket.ports shapeE5 r).history)) = false) :
    let t := run enterE5 m pre
    let T := Shadow.reduced hE5 10 z
    t.phase = pre.phase ∧ onRailsE5 0 (SkywalkRails.encode G S T.u T.v) t.basis ∧
      ∀ q ∈ pending, t.basis q = pre.basis q := by
  have eq := erase_run pending enterE5 avoid_enter m pre
  have real := ready_from_cut_at raw (eraseSites pending pre) z G S m small cut input hist
  rw [eq] at real
  refine ⟨real.1, zero_congrE5 _ _ ?_ _ real.2,
    fun q mem => run_preserves_outside _ m pre _ (avoid_enter _ mem)⟩
  intro q used
  have absent : q ∉ pending := fun h => avoid_live _ h used
  simp only [eraseSites, absent, ↓reduceIte]

attribute [local irreducible] run in
theorem high_from_cut (raw cut : State) (z : SkywalkNat.State) (G S : Bool) (m : List Bool)
    (small : Shadow7.SmallIfFar hE5 10 z)
    (packed : PackedCut lowerPairs upperPairs gate flagN flagF flagU
      (PortalValues.negative S z.u) (decide (Shadow.far hE5 10 z))
      (decide (Shadow.far hE5 10 z ∧ 2 ^ hE5 ≤ z.u))
      (pullState pull raw) cut)
    (input : SkywalkIntegerInput lay (SkywalkRails.encode G S z.u z.v).a
      (SkywalkRails.encode G S z.u z.v).b G raw.basis) :
    regValue saved (run enterE5 m cut).basis =
      if Shadow.far hE5 10 z then Shadow.high hE5 10 z else 0 := by
  have lh := low_and_high_all
  have tail_sub : ∀ p ∈ upperTail, p ∈ upperPairs := by
    intro p hp; unfold upperTail at hp; unfold upperPairs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hi
    exact List.mem_map.mpr ⟨i + 1, List.mem_range.mpr (by omega),
      congrArg₂ Prod.mk (by unfold Wire; omega) (by unfold Wire; omega)⟩
  have savedLive : ∀ q ∈ upperTail.map Prod.snd, q ∉ ports := by
    have f := frame
    intro q hq hp
    simp only [upperTail, List.map_map, List.mem_map, List.mem_range, Function.comp] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    have r := portsRegion hp
    simp only [sE5, hE, hEnterE5, wpE5_val, Wire] at *; omega
  have high := EnterProof17.stored_sub upperTail tail_sub (hE + 18) raw cut z G S packed input
    layout.g0 lh.2.2.1 lh.2.2.2.1 lh.2.2.2.2.1 lh.2.2.2.2.2.1
  obtain ⟨_, bits, outer⟩ := from_full raw cut z G S m small packed input
  have bulk := regValue_congr (upperTail.map Prod.snd) (run enterE5 m cut).basis cut.basis
    (fun q hit => outer q (notWire (savedLive q hit)))
  apply EnterProof17.assemble hE5 10 z G S _ (hE + 1574) (hE + 1575) (hE + 1576) _
  · exact bits 9 (by rw [EnterProof17.forward_all]; decide)
  · exact bits 10 (by rw [EnterProof17.forward_all]; decide)
  · exact bits 11 (by rw [EnterProof17.forward_all]; decide)
  · exact bulk.trans high

attribute [local irreducible] run in
theorem return_packed (raw v : State) (z : SkywalkNat.State) (G S : Bool) (m n : List Bool)
    (small : Shadow7.SmallIfFar hE5 10 z)
    (p : PackedCut lowerPairs upperPairs gate flagN flagF flagU
      (PortalValues.negative S z.u) (decide (Shadow.far hE5 10 z))
      (decide (Shadow.far hE5 10 z ∧ 2 ^ hE5 ≤ z.u))
      (pullState pull raw) v)
    (input : SkywalkIntegerInput lay (SkywalkRails.encode G S z.u z.v).a
      (SkywalkRails.encode G S z.u z.v).b G raw.basis) :
    run enterInvE5 n (run enterE5 m v) = v :=
  EnterProof17.return_packed (b := hE5) (k := 10) layout map enterE5 enterInvE5
    enterE5_inc (fun _ => rfl) ports_length rfl rfl raw v z G S small p input m n

attribute [local irreducible] run in
theorem return_pending (raw pre : State) (z : SkywalkNat.State) (G S : Bool) (m n : List Bool)
    (small : Shadow7.SmallIfFar hE5 10 z)
    (cut : PackedCut lowerPairs upperPairs gate flagN flagF flagU
      (PortalValues.negative S z.u) (decide (Shadow.far hE5 10 z))
      (decide (Shadow.far hE5 10 z ∧ 2 ^ hE5 ≤ z.u))
      (pullState pull raw) (eraseSites pending pre))
    (input : SkywalkIntegerInput lay (SkywalkRails.encode G S z.u z.v).a
      (SkywalkRails.encode G S z.u z.v).b G raw.basis) :
    run enterInvE5 n (run enterE5 m pre) = pre := by
  have avoidInv : ∀ q ∈ pending, q ∉ wires enterInvE5 := by
    intro q hq hw
    rw [enterInvE5, renameProgram_support] at hw
    obtain ⟨w, hw', rfl⟩ := Finset.mem_image.mp hw
    have lim : wires EnterProof17.backward ⊆ Finset.range 13 := enter17_bwd_sub
    have lt : w < ports.length := Finset.mem_range.mp (lim hw')
    have hp : map w ∈ ports := by
      rw [map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt, Option.getD_some]
      exact List.getElem_mem lt
    have r := portsRegion hp
    have f := frame
    simp only [pending, List.mem_cons, List.not_mem_nil, or_false, sE5, hE, hEnterE5, Wire] at hq r ⊢
    omega
  have eqF := erase_run pending enterE5 avoid_enter m pre
  have eqB := erase_run pending enterInvE5 avoidInv n (run enterE5 m pre)
  have rt := return_packed raw (eraseSites pending pre) z G S m n small cut input
  rw [eqF, eqB] at rt
  apply state_eq
  · simpa [eraseSites] using congrArg State.phase rt
  · intro q
    by_cases hp : q ∈ pending
    · exact (run_preserves_outside _ n _ q (avoidInv q hp)).trans
        (run_preserves_outside _ m _ q (avoid_enter q hp))
    · have h1 := congrArg (fun st : State => st.basis q) rt
      simpa only [eraseSites, hp, if_false] using h1

end EnterJE5

end ECDSAAdd.Entrant.StairPacket.Shadow10End_h31

end Merge_W2A_E5Defs

-- ===== MERGED W2A_E4Defs =====
section Merge_W2A_E4Defs
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairPacket.Shadow15End.E4_h31

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.Shadow15End
open ECDSAAdd.Challenge

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

abbrev e4 : Fin 5 := ⟨4, by decide⟩
abbrev sE4 : Nat := 425
abbrev sbE4 : Nat := 36
abbrev lowsE4 : Nat := 7
abbrev nextWpE4 : Nat := 32
abbrev nextE0E4 : Nat := 1600

def columnsE4 : List HighBankJoin.Column :=
  (List.range 17).map fun i =>
    ⟨decide (i < lowsE4), if i < 16 then some (tagsP.getD i 0) else none, a015E sE4 - 1 + i, bankW15E sE4 i⟩

def colsCE4 : List HighBankJoin.Column :=
  (List.range 16).map fun i =>
    ⟨decide (i < lowsE4), some (tagsP.getD i 0), a015E sE4 - 1 + i, bankW15E sE4 i⟩

def movesE4 : List (Wire × Wire) :=
  ((List.range (nextWpE4 - 2)).map fun i =>
    (bankW15E sE4 (lowsE4 + i), bTopP (sE4 + 15) + 3 + i - nextWpE4)) ++
  [(1557, nextE0E4 + 3), (1558, nextE0E4 + 4), (e015E sE4 + 5, nextE0E4 + 5),
   (e015E sE4 + 3, nextE0E4 + 6), (e015E sE4 + 7, nextE0E4 + 7),
   (e015E sE4 + 6, nextE0E4 + 8)]

def leaveCloseE4 : List Gate :=
  closeFlag15E sE4 ++ swapsG movesE4

def leaveLowCloseE4 : List Gate :=
  let L := lowsE4
  xsG ((List.range 15).map (sE4 + 16 + ·)) ++
  ((List.range L).map fun i => .cx (e015E sE4 + 5) (b015E sE4 - 1 + i)) ++
  ((List.range L).flatMap fun i => cswapG (sE4 + 30) (b015E sE4 - 1 + i) (a015E sE4 - 1 + i))

def leaveLowStoreE4 : List Gate :=
  let L := lowsE4 - 1
  let bs := (List.range L).map (b015E sE4 + ·)
  [.cx (e015E sE4 + 3) 1560, .cx 1559 1560, .pop (e015E sE4 + 3) (e015E sE4 + 4) 1559,
   .cx (a015E sE4 - 1) 1557, .x 1557, .make (b015E sE4 - 1) 1557 1558] ++
  ((List.range L).map fun i => .make 1556 (a015E sE4 + i) (b015E sE4 + i)) ++ xsG bs ++
  addG bs ((List.range (L - 1)).map (1559 + ·)) 1558 ++ xsG bs ++
  [.pop (b015E sE4 - 1) 1557 1558, .cx (a015E sE4 - 1) 1557, .x 1557]

def leaveStoreMappedE4 : List Gate :=
  let L := lowsE4
  let top := a015E sE4 + L - 2
  let H := liveW15E sE4 - L
  let hi := (List.range H).map fun i => bankW15E sE4 (L + i)
  let seq := fun i => if i = 0 then top else bankW15E sE4 (L + i - 1)
  let seq2 := (List.range (L - 1)).map (b015E sE4 - 1 + ·)
  [.x 1558, .x top] ++ xsG hi ++
  chainG (storeW15E sE4) seq [.cx (storeW15E sE4 (H + 1)) 1557, .x 1557] 0 (H + 1) ++
  xsG hi.reverse ++ [.x top, .x 1558, .make 1556 1557 1558, .x 1558] ++
  xsG seq2 ++ chainG (1558 + ·) (b015E sE4 - 1 + ·) [.cx (1558 + (L - 1)) 1556, .x 1556] 0 (L - 1) ++
  xsG seq2.reverse ++ [.x 1558]

def afterPartE4 : List Gate :=
  fix8P15E sE4 ++ glueG3_15E sE4 ++ (keptG (tagsP.getD · 0) (fun i => a015E sE4 - 1 + i) (scrA15E sE4) 0 8 ++ wordGM (scrB15E sE4) columnsE4) ++
  fix10P15E sE4 ++ leaveFix11 sE4 sbE4 ++ leaveFix12 sE4 sbE4 ++
  leaveLowStoreE4 ++ leaveStoreMappedE4 ++ leaveLowCloseE4 ++ leaveCloseE4

def afterPartKeptE4 : List Gate :=
  fix8P15E sE4 ++ glueG3_15E sE4 ++ (KeptParity15E.placed15E sE4 ++ wordGM (scrB15E sE4) columnsE4) ++
  fix10P15E sE4 ++ leaveFix11 sE4 sbE4 ++ leaveFix12 sE4 sbE4 ++
  leaveLowStoreE4 ++ leaveStoreMappedE4 ++ leaveLowCloseE4 ++ leaveCloseE4

def tailD0_E4 : List Gate :=
  fix8P15E sE4 ++ glueG3_15E sE4 ++ KeptParity15E.placed15E sE4 ++ CRTBarrel.wordPre (scrB15E sE4) colsCE4

def tailD1_E4 : List Gate :=
  CRTBarrel.wordPost (scrB15E sE4) colsCE4 ++ fix10P15E sE4 ++ leaveFix11 sE4 sbE4 ++ leaveFix12 sE4 sbE4 ++
  [.cx (e015E sE4 + 3) 1560, .cx 1559 1560]

def tailD1_E4Pre : List Gate :=
  CRTBarrel.wordPost (scrB15E sE4) colsCE4 ++ fix10P15E sE4 ++ leaveFix11 sE4 sbE4 ++ (leaveFix12 sE4 sbE4).take 21

def tailD1_E4Post : List Gate :=
  (leaveFix12 sE4 sbE4).drop 22 ++ [.cx (e015E sE4 + 3) 1560, .cx 1559 1560]

def tailD1_E4Sel : List Gate :=
  tailD1_E4Pre ++ selRecvOps15E sE4 ++ tailD1_E4Post

theorem tailD1_E4_splitSel :
    tailD1_E4 = tailD1_E4Pre ++ ([.pop 1560 (OB5.sig (sE4 + 14) (sE4 + 1048)) 1565] ++ tailD1_E4Post) := by
  have h21 : leaveFix12 sE4 sbE4 =
      (leaveFix12 sE4 sbE4).take 21 ++ [.pop 1560 (OB5.sig (sE4 + 14) (sE4 + 1048)) 1565] ++ (leaveFix12 sE4 sbE4).drop 22 := rfl
  unfold tailD1_E4 tailD1_E4Pre tailD1_E4Post
  conv_lhs => rw [h21]
  simp only [List.append_assoc]

def lowRestE4 : List Gate :=
  let L := lowsE4 - 1
  let bs := (List.range L).map (b015E sE4 + ·)
  [.cx (a015E sE4 - 1) 1557, .x 1557, .make (b015E sE4 - 1) 1557 1558] ++
  ((List.range L).map fun i => .make 1556 (a015E sE4 + i) (b015E sE4 + i)) ++ xsG bs ++
  addG bs ((List.range (L - 1)).map (1559 + ·)) 1558 ++ xsG bs ++
  [.pop (b015E sE4 - 1) 1557 1558, .cx (a015E sE4 - 1) 1557, .x 1557]

def storeHeadE4 : List Gate :=
  let L := lowsE4
  let top := a015E sE4 + L - 2
  let H := liveW15E sE4 - L
  [.x 1558, .x top] ++ xsG ((List.range H).map fun i => bankW15E sE4 (L + i))

def tailE0_E4 : List Gate := lowRestE4 ++ storeHeadE4

def chainMidE4 : List Gate :=
  let L := lowsE4
  let top := a015E sE4 + L - 2
  let H := liveW15E sE4 - L
  chainG (storeW15E sE4) (fun i => if i = 0 then top else bankW15E sE4 (L + i - 1))
    [.cx (storeW15E sE4 (H + 1)) 1557, .x 1557] 1 H

def tailE1_E4 : List Gate :=
  let L := lowsE4
  let top := a015E sE4 + L - 2
  let H := liveW15E sE4 - L
  let hi := (List.range H).map fun i => bankW15E sE4 (L + i)
  let seq2 := (List.range (L - 1)).map (b015E sE4 - 1 + ·)
  xsG hi.reverse ++ [.x top, .x 1558, .make 1556 1557 1558, .x 1558] ++ xsG seq2 ++
  chainG (1558 + ·) (b015E sE4 - 1 + ·) [.cx (1558 + (L - 1)) 1556, .x 1556] 0 (L - 1) ++
  xsG seq2.reverse ++ [.x 1558] ++ leaveLowCloseE4 ++ leaveCloseE4

def afterRowE4 : List Gate :=
  let top := a015E sE4 + lowsE4 - 2
  tailD0_E4 ++ tailD1_E4Sel ++ [.cx (e015E sE4 + 4) 1559] ++ tailE0_E4 ++
  [.cx top 1559] ++ chainMidE4 ++ [.cx top 1559] ++ tailE1_E4

def leaveE4_h31 : Program :=
  GateMirror.forward (beforeRow15E sE4) ++ barrel15E sE4 false ++ GateMirror.forward afterRowE4

def leaveInvE4_h31 : Program :=
  inverse afterRowE4 ++ barrel15E sE4 true ++ inverse (beforeRow15E sE4)

def leaveUnredE4_h31 : Program :=
  GateMirror.forward (before15E sE4) ++ barrel15E sE4 false ++ GateMirror.forward afterPartE4

private def boxLitE4 (q : Nat) : Bool :=
  (Nat.ble 441 q && Nat.ble q 455) || (Nat.ble 492 q && Nat.ble q 523) ||
  (Nat.ble 822 q && Nat.ble q 873) || (Nat.ble 1556 q && Nat.ble q 1644)

private theorem boxLitE4_dom (q : Nat) (h : boxLitE4 q = true) : WindowCovered.domainW q = true := by
  rw [WindowCovered.dom_iff]
  simp only [boxLitE4, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h; omega

private theorem boxLitE4_box (q : Nat) (h : boxLitE4 q = true) : leaveBox15E sE4 q := by
  have ha : a015E sE4 = 493 ∧ b015E sE4 = 823 ∧ bTopP sE4 = 873 := by decide
  unfold leaveBox15E; rw [ha.1, ha.2.1, ha.2.2]
  simp only [boxLitE4, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  show (425 + 16 ≤ q ∧ q ≤ 425 + 30) ∨ (493 - 1 ≤ q ∧ q ≤ 493 + 30) ∨
    (823 - 1 ≤ q ∧ q ≤ 873) ∨ (1556 ≤ q ∧ q + 425 ≤ 2069)
  omega

private theorem leaveE4_rows :
    ((beforeRow15E sE4).all (fun g => proper g && g.wires.all boxLitE4) = true ∧
      afterRowE4.all (fun g => proper g && g.wires.all boxLitE4) = true) ∧
    (beforeRow15E sE4).countP isCCX + afterRowE4.countP isCCX = lowsE4 + 38 ∧
    (beforeRow15E sE4).countP isMake + afterRowE4.countP isMake = adjW15E sE4 + liveW15E sE4 + 2 * lowsE4 + 57 ∧
    (beforeRow15E sE4).countP isPop + afterRowE4.countP isPop = adjW15E sE4 + liveW15E sE4 + lowsE4 + 87 ∧
    (beforeRow15E sE4).length + afterRowE4.length =
      5 * adjW15E sE4 + 4 * liveW15E sE4 + 9 * lowsE4 + 559 + 3 * nextWpE4 := by
  decide +kernel

attribute [local irreducible] barrel15E GateMirror.forward inverse toffoliCount measurementCount gateSlots in
theorem leaveE4_h31_counts :
    toffoliCount leaveE4_h31 = adjW15E sE4 + liveW15E sE4 + 3 * lowsE4 + 95 + barrel15ET sE4 false ∧
    toffoliCount leaveInvE4_h31 = adjW15E sE4 + liveW15E sE4 + 2 * lowsE4 + 125 + barrel15ET sE4 true ∧
    measurementCount leaveE4_h31 = adjW15E sE4 + liveW15E sE4 + lowsE4 + 87 + barrel15EM sE4 false ∧
    measurementCount leaveInvE4_h31 = adjW15E sE4 + liveW15E sE4 + 2 * lowsE4 + 57 + barrel15EM sE4 true ∧
    gateSlots leaveE4_h31 =
      6 * adjW15E sE4 + 5 * liveW15E sE4 + 10 * lowsE4 + 646 + 3 * nextWpE4 + barrel15ESlots sE4 false ∧
    gateSlots leaveInvE4_h31 =
      6 * adjW15E sE4 + 5 * liveW15E sE4 + 11 * lowsE4 + 616 + 3 * nextWpE4 + barrel15ESlots sE4 true := by
  have hs := leaveE4_rows.2
  have cb : Counts (beforeRow15E sE4) ((beforeRow15E sE4).countP isCCX)
      ((beforeRow15E sE4).countP isMake) ((beforeRow15E sE4).countP isPop)
      (beforeRow15E sE4).length := ⟨rfl, rfl, rfl, rfl⟩
  have ca : Counts afterRowE4 (afterRowE4.countP isCCX)
      (afterRowE4.countP isMake) (afterRowE4.countP isPop) afterRowE4.length := ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨bt1, bm1, bs1, bt2, bm2, bs2⟩ := cb.programs
  obtain ⟨at1, am1, as1, at2, am2, as2⟩ := ca.programs
  obtain ⟨f1, f2, f3⟩ := barrel15E_metrics e4 false
  obtain ⟨g1, g2, g3⟩ := barrel15E_metrics e4 true
  have hs4 : start15E e4 = sE4 := rfl
  rw [hs4] at f1 f2 f3 g1 g2 g3
  simp only [leaveE4_h31, leaveInvE4_h31, toffoliCount_append, measurementCount_append, gateSlots_append,
    bt1, bt2, bm1, bm2, bs1, bs2, at1, at2, am1, am2, as1, as2, f1, f2, f3, g1, g2, g3]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem leaveE4_h31_counts_rel :
    toffoliCount leaveE4_h31 + 9 = toffoliCount (leaveP15E e4) ∧
    toffoliCount leaveInvE4_h31 + 6 = toffoliCount (leaveInvP15E e4) ∧
    measurementCount leaveE4_h31 + 3 = measurementCount (leaveP15E e4) ∧
    measurementCount leaveInvE4_h31 + 6 = measurementCount (leaveInvP15E e4) ∧
    gateSlots leaveE4_h31 + 21 = gateSlots (leaveP15E e4) ∧
    gateSlots leaveInvE4_h31 + 24 = gateSlots (leaveInvP15E e4) := by
  have hn := leaveE4_h31_counts
  have ho := leave15E_counts e4
  have hs4 : start15E e4 = sE4 := rfl
  have hl : lows15E sE4 = 10 ∧ nextWp15E sE4 = 29 := by decide
  dsimp only at ho; rw [hs4, hl.1, hl.2] at ho
  simp only [lowsE4, nextWpE4] at hn
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

attribute [local irreducible] barrel15E GateMirror.forward inverse in
theorem leaveE4_h31_phys : GatePhysical leaveE4_h31 ∧ GatePhysical leaveInvE4_h31 := by
  have ok := leaveE4_rows.1
  have pb := physical_of_proper _ (fun g hg => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.1 g hg)).1)
  have pa := physical_of_proper _ (fun g hg => (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.2 g hg)).1)
  have bf := barrel15E_phys e4 false
  have br := barrel15E_phys e4 true
  rw [show start15E e4 = sE4 from rfl] at bf br
  exact ⟨WindowPhysicalW.appP (WindowPhysicalW.appP pb.1 bf) pa.1,
    WindowPhysicalW.appP (WindowPhysicalW.appP pa.2 br) pb.2⟩

attribute [local irreducible] barrel15E GateMirror.forward inverse in
theorem leaveE4_h31_cov : WindowCovered.CoveredW leaveE4_h31 ∧ WindowCovered.CoveredW leaveInvE4_h31 := by
  have ok := leaveE4_rows.1
  obtain ⟨bf, bi⟩ := allW_programs (fun g hg q hq =>
    boxLitE4_dom q (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.1 g hg)).2 q hq))
  obtain ⟨af, ai⟩ := allW_programs (fun g hg q hq =>
    boxLitE4_dom q (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.2 g hg)).2 q hq))
  have hf := barrel15E_cov e4 false
  have hr := barrel15E_cov e4 true
  rw [show start15E e4 = sE4 from rfl] at hf hr
  exact ⟨WindowCovered.appW (WindowCovered.appW bf hf) af,
    WindowCovered.appW (WindowCovered.appW ai hr) bi⟩

private theorem barrel15E_box4 (mir : Bool) (q : Wire) (hq : q ∈ wires (barrel15E sE4 mir)) :
    leaveBox15E sE4 q := by
  have bw := barrel15E_wires e4 mir q hq
  have hbw : (∀ i : Fin (wp15E sE4 + 15), leaveBox15E sE4 (bankW15E sE4 i.val)) ∧
      (∀ i : Fin 10, leaveBox15E sE4 (poolW15E sE4 (17 + i.val))) := by decide +kernel
  have htags : ∀ w ∈ tagsP, 1560 ≤ w ∧ w ≤ 1576 := by decide
  rcases bw with ⟨i, hi, rfl⟩ | ⟨k, hk, rfl⟩ | ht
  · exact hbw.1 ⟨i, hi⟩
  · exact hbw.2 ⟨k, hk⟩
  · have ht' := htags q ht
    unfold leaveBox15E; right; right; right; simp only [sE4, Wire] at *; omega

theorem leaveE4_h31_inBox :
    wires leaveE4_h31 ⊆ Shadow10End_h31.e5DomList.toFinset ∧
    wires leaveInvE4_h31 ⊆ Shadow10End_h31.e5DomList.toFinset := by
  have hboxDom : ∀ q, leaveBox15E sE4 q → q ∈ Shadow10End_h31.e5DomList := fun q hq => by
    have ha : a015E sE4 = 493 ∧ b015E sE4 = 823 ∧ bTopP sE4 = 873 := by decide
    unfold leaveBox15E at hq; rw [ha.1, ha.2.1, ha.2.2] at hq
    simp only [Shadow10End_h31.e5DomList, List.mem_append, List.mem_singleton, List.mem_range'_1]
    simp only [sE4, Wire] at *; omega
  have ok := leaveE4_rows.1
  have hboxW : ∀ ops : List Gate, ops.all (fun g => proper g && g.wires.all boxLitE4) = true →
      wires (GateMirror.forward ops) ⊆ Shadow10End_h31.e5DomList.toFinset ∧
      wires (inverse ops) ⊆ Shadow10End_h31.e5DomList.toFinset := fun ops ho => by
    have ha : AllW (fun w => w ∈ Shadow10End_h31.e5DomList) ops := fun g hg w hw =>
      hboxDom w (boxLitE4_box w (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ho g hg)).2 w hw))
    obtain ⟨f, b⟩ := allW_programs ha
    exact ⟨fun q hq => List.mem_toFinset.mpr (f q hq), fun q hq => List.mem_toFinset.mpr (b q hq)⟩
  have hbar : ∀ mir, wires (barrel15E sE4 mir) ⊆ Shadow10End_h31.e5DomList.toFinset := fun mir q hq =>
    List.mem_toFinset.mpr (hboxDom q (barrel15E_box4 mir q hq))
  have hb := hboxW _ ok.1; have ha := hboxW _ ok.2
  exact ⟨by unfold leaveE4_h31; simp only [wires_append, Finset.union_subset_iff]; exact ⟨⟨hb.1, hbar false⟩, ha.1⟩,
         by unfold leaveInvE4_h31; simp only [wires_append, Finset.union_subset_iff]; exact ⟨⟨ha.2, hbar true⟩, hb.2⟩⟩

theorem leaveE4_h31_keeps (q : Wire) (hq : ¬ leaveBox15E sE4 q) (m : List Bool) (s : State) :
    (run leaveE4_h31 m s).basis q = s.basis q := by
  have ok := leaveE4_rows.1
  have hbo : q ∉ wires (GateMirror.forward (beforeRow15E sE4)) := fun hw => by
    have ha : AllW (leaveBox15E sE4) (beforeRow15E sE4) := fun g hg w hwg =>
      boxLitE4_box w (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.1 g hg)).2 w hwg)
    exact hq ((allW_programs ha).1 q hw)
  have hao : q ∉ wires (GateMirror.forward afterRowE4) := fun hw => by
    have ha : AllW (leaveBox15E sE4) afterRowE4 := fun g hg w hwg =>
      boxLitE4_box w (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok.2 g hg)).2 w hwg)
    exact hq ((allW_programs ha).1 q hw)
  have hbr : q ∉ wires (barrel15E sE4 false) := fun hw => hq (barrel15E_box4 false q hw)
  simp only [leaveE4_h31, run_append, run_take]
  rw [run_preserves_outside _ _ _ _ hao, run_preserves_outside _ _ _ _ hbr,
    run_preserves_outside _ _ _ _ hbo]

theorem leaveE4_h31_keeps_mirror (q : Wire) (hq : 2070 ≤ (q : Nat) + sE4) (m : List Bool) (s : State) :
    (run leaveE4_h31 m s).basis q = s.basis q := by
  apply leaveE4_h31_keeps q _ m s
  have ha : a015E sE4 = 493 ∧ b015E sE4 = 823 ∧ bTopP sE4 = 873 := by decide
  unfold leaveBox15E; rw [ha.1, ha.2.1, ha.2.2]
  simp only [sE4, Wire] at *; omega

/-! ### FredCut form (`leaveE4C_h31` / `unleaveE4C_h31`, drops last 2 cswaps of `leaveLowCloseE4`) -/

def EblkE4 : Program :=
  GateMirror.forward (cswapG (sE4 + 30) (b015E sE4 + lowsE4 - 3) (a015E sE4 + lowsE4 - 3) ++
    cswapG (sE4 + 30) (b015E sE4 + lowsE4 - 2) (a015E sE4 + lowsE4 - 2))

def DblkE4 : Program :=
  inverse (cswapG (sE4 + 30) (b015E sE4 + lowsE4 - 3) (a015E sE4 + lowsE4 - 3) ++
    cswapG (sE4 + 30) (b015E sE4 + lowsE4 - 2) (a015E sE4 + lowsE4 - 2))

def KE4 : Nat := (GateMirror.forward leaveCloseE4).length

theorem leaveE4_tail :
    leaveE4_h31.drop (leaveE4_h31.length - (6 + KE4)) = EblkE4 ++ GateMirror.forward leaveCloseE4 := by
  decide +kernel

theorem unleaveE4_head :
    leaveInvE4_h31.take (KE4 + 6) = inverse leaveCloseE4 ++ DblkE4 := by
  decide +kernel

theorem leaveE4_shape : ∃ X, leaveE4_h31 = X ++ (EblkE4 ++ GateMirror.forward leaveCloseE4) :=
  ⟨leaveE4_h31.take (leaveE4_h31.length - (6 + KE4)), by rw [← leaveE4_tail, List.take_append_drop]⟩

theorem unleaveE4_shape : ∃ R, leaveInvE4_h31 = inverse leaveCloseE4 ++ (DblkE4 ++ R) :=
  ⟨leaveInvE4_h31.drop (KE4 + 6), by rw [← List.append_assoc, ← unleaveE4_head, List.take_append_drop]⟩

def leaveE4C_h31 : Program :=
  leaveE4_h31.take (leaveE4_h31.length - KE4 - 6) ++ leaveE4_h31.drop (leaveE4_h31.length - KE4)

def unleaveE4C_h31 : Program :=
  leaveInvE4_h31.take KE4 ++ leaveInvE4_h31.drop (KE4 + 6)

theorem leaveE4C_eq (X : Program) (hX : leaveE4_h31 = X ++ (EblkE4 ++ GateMirror.forward leaveCloseE4)) :
    leaveE4C_h31 = X ++ GateMirror.forward leaveCloseE4 := by
  have hE : EblkE4.length = 6 := by decide
  have hK : (GateMirror.forward leaveCloseE4).length = KE4 := rfl
  have hl : leaveE4_h31.length = X.length + 6 + KE4 := by
    rw [hX, List.length_append, List.length_append, hE, hK]; omega
  unfold leaveE4C_h31; rw [hl, Nat.add_sub_cancel, Nat.add_sub_cancel, hX]
  rw [List.take_left, ← List.append_assoc, List.drop_left' (by simp [hE])]

theorem unleaveE4C_eq (R : Program) (hR : leaveInvE4_h31 = inverse leaveCloseE4 ++ (DblkE4 ++ R)) :
    unleaveE4C_h31 = inverse leaveCloseE4 ++ R := by
  have hD : DblkE4.length = 6 := by decide
  have hK : (inverse leaveCloseE4).length = KE4 := by decide
  unfold unleaveE4C_h31; rw [hR, List.take_left' hK, ← List.append_assoc, List.drop_left' (by simp [hK, hD])]

end ECDSAAdd.Entrant.StairPacket.Shadow15End.E4_h31
end Merge_W2A_E4Defs

-- ===== MERGED W2A_E4LeaveA =====
section Merge_W2A_E4LeaveA
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairPacket.Shadow15End.E4_h31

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
open ECDSAAdd.Entrant.StairPacket.Shadow15End
open ECDSAAdd.Entrant.StairPacket.Shadow15End.LeaveCut15E
open SkywalkNat IntegerHigh

open private afterPart15E_valid before15E_valid barrel15E_mid_rt run_basis_any15E state_eq_of_pb15E
  from ECDSAAdd.Submission.Entrant.MainW3

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 650

/-! ### Section 1: `swap3` (`(499,844), (500,845), (501,846)`) `wordGM` Flip (`true -> false`) -/

def swap1 (a b : Wire) (f : BasisState) : BasisState :=
  fun q => f (if q = a then b else if q = b then a else q)

def swapSt (a b : Wire) (s : State) : State := ⟨s.phase, swap1 a b s.basis⟩

def swap3 (f : BasisState) : BasisState :=
  swap1 499 844 (swap1 500 845 (swap1 501 846 f))

def swap3St (s : State) : State := ⟨s.phase, swap3 s.basis⟩

theorem swap1_other {a b q : Wire} (h1 : q ≠ a) (h2 : q ≠ b) (f : BasisState) :
    swap1 a b f q = f q := by simp [swap1, h1, h2]

private theorem swap3_eq_ite (f : BasisState) (q : Wire) : swap3 f q =
    f (if q = 499 then 844 else if q = 844 then 499 else
       if q = 500 then 845 else if q = 845 then 500 else
       if q = 501 then 846 else if q = 846 then 501 else q) := by
  unfold swap3 swap1
  by_cases h1 : q = 499; · subst h1; rfl
  by_cases h2 : q = 844; · subst h2; rfl
  by_cases h3 : q = 500; · subst h3; rfl
  by_cases h4 : q = 845; · subst h4; rfl
  by_cases h5 : q = 501; · subst h5; rfl
  by_cases h6 : q = 846; · subst h6; rfl
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]

theorem swap3_other {q : Wire} (h1 : q ≠ 499) (h2 : q ≠ 844) (h3 : q ≠ 500) (h4 : q ≠ 845)
    (h5 : q ≠ 501) (h6 : q ≠ 846) (f : BasisState) : swap3 f q = f q := by
  simp [swap3, swap1, h1, h2, h3, h4, h5, h6]

private theorem writeBit_swap1 {a b x : Wire} (h1 : x ≠ a) (h2 : x ≠ b) (f : BasisState) (v : Bool) :
    writeBit (swap1 a b f) x v = swap1 a b (writeBit f x v) := by
  funext q; unfold writeBit swap1 Function.update
  by_cases hqa : q = a
  · rw [hqa]; simp [h1.symm, h2.symm]
  · by_cases hqb : q = b
    · rw [hqb]; by_cases hab : b = a <;> simp [hqa, hqb, hab, h1.symm, h2.symm]
    · simp [hqa, hqb]

private theorem swap1_comm_gate (a b : Wire) (g : Gate) (ha : a ∉ g.wires) (hb : b ∉ g.wires)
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
    simp only [front, GateMirror.erase, run, measureAndCorrect, swapSt]
    cases hbit : m.headD false <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ECDSAAdd.correct,
        writeBit_swap1 (Ne.symm ha.2.2) (Ne.symm hb.2.2),
        swap1_other (Ne.symm ha.1) (Ne.symm hb.1), swap1_other (Ne.symm ha.2.1) (Ne.symm hb.2.1),
        swap1_other (Ne.symm ha.2.2) (Ne.symm hb.2.2)]

private theorem valid_append {s : State} {a b : List Gate}
    (va : CRTBarrel.LeaveSplice.Valid s a)
    (vb : CRTBarrel.LeaveSplice.Valid (run (GateMirror.forward a) [] s) b) :
    CRTBarrel.LeaveSplice.Valid s (a ++ b) := by
  induction a generalizing s with
  | nil => exact vb
  | cons g gs ih =>
    have hstep : run (GateMirror.forward (g :: gs)) [] s = run (GateMirror.forward gs) [] (transition g s) := by
      change run ([front g] ++ GateMirror.forward gs) [] s = _
      simp only [run_append, run_take, List.drop_nil]; rfl
    have vtail := ih va.tail (hstep ▸ vb)
    refine ⟨fun x hx => (List.mem_append.mp hx).elim (fun h1 => va.physical x h1) (fun h2 => vb.physical x h2),
      ⟨va.prepared.1, vtail.prepared⟩, ⟨va.ready.1, vtail.ready⟩⟩

private theorem swap1_comm_valid (a b : Wire) (gs : List Gate) (s : State)
    (hgs : ∀ g ∈ gs, a ∉ g.wires ∧ b ∉ g.wires) :
    (CRTBarrel.LeaveSplice.Valid s gs → CRTBarrel.LeaveSplice.Valid (swapSt a b s) gs) ∧
    (∀ m, run (GateMirror.forward gs) m (swapSt a b s) = swapSt a b (run (GateMirror.forward gs) m s)) := by
  induction gs generalizing s with
  | nil => exact ⟨fun _ => ⟨(fun _ h => nomatch h), trivial, trivial⟩, fun _ => rfl⟩
  | cons g gs ih =>
    have ⟨ha, hb⟩ := hgs g List.mem_cons_self
    have hrest : ∀ g' ∈ gs, a ∉ g'.wires ∧ b ∉ g'.wires := fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')
    constructor
    · intro v
      have htr : transition g (swapSt a b s) = swapSt a b (transition g s) := by
        simpa only [transition] using swap1_comm_gate a b g ha hb s []
      have hval : ValueOK (swapSt a b s) g := by
        have hp := v.prepared.1
        cases g with
        | pop c1 c2 t =>
          simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb
          simp only [ValueOK, swapSt, swap1_other (Ne.symm ha.1) (Ne.symm hb.1),
            swap1_other (Ne.symm ha.2.1) (Ne.symm hb.2.1), swap1_other (Ne.symm ha.2.2) (Ne.symm hb.2.2)] at hp ⊢
          exact hp
        | _ => trivial
      have hfr : Fresh (swapSt a b s) g := by
        have hf := v.ready.1
        cases g with
        | make c1 c2 t =>
          simp only [Gate.wires, List.mem_cons, List.not_mem_nil, or_false, not_or] at ha hb
          simp only [Fresh, swapSt, swap1_other (Ne.symm ha.2.2) (Ne.symm hb.2.2)] at hf ⊢
          exact hf
        | _ => trivial
      have vtail := (ih (transition g s) hrest).1 v.tail
      exact ⟨v.physical, ⟨hval, htr ▸ vtail.prepared⟩, ⟨hfr, htr ▸ vtail.ready⟩⟩
    · intro m
      change run ([front g] ++ GateMirror.forward gs) m (swapSt a b s) =
        swapSt a b (run ([front g] ++ GateMirror.forward gs) m s)
      rw [run_append, run_append, run_take, run_take, swap1_comm_gate a b g ha hb s,
        (ih (run [front g] m s) hrest).2]

private theorem pairGM_swap_to_false (a s t : Wire) (has : a ≠ s) (hat : a ≠ t) (hst : s ≠ t) (u : State)
    (v : CRTBarrel.LeaveSplice.Valid u (pairGM true a s t)) :
    CRTBarrel.LeaveSplice.Valid u (pairGM false a s t) ∧
    (∀ m, run (GateMirror.forward (pairGM false a s t)) m u =
      swapSt s t (run (GateMirror.forward (pairGM true a s t)) [] u)) := by
  have hval : u.basis t = (u.basis a && (u.basis s ^^ u.basis t)) := by
    have hp := v.prepared.2.1
    simp only [pairGM, ↓reduceIte, transition, front, run, ValueOK,
      writeBit, Function.update_of_ne has, Function.update_of_ne hat, Function.update_of_ne hst,
      Function.update_of_ne hst.symm, Function.update_self] at hp
    exact hp
  have hphys : ∀ g ∈ pairGM false a s t, proper g = true := by
    intro g hg; simp only [pairGM, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · simp [proper, hst]
    · simp [proper, hst.symm]
    · simp [proper, has, hat, hst.symm]
  have hprep : Prepared u (pairGM false a s t) := by
    simp only [pairGM, Bool.false_eq_true, ↓reduceIte, Prepared, ValueOK, transition, front, run, writeBit,
      Function.update_of_ne has, Function.update_of_ne hat, Function.update_of_ne hst,
      Function.update_of_ne hst.symm, Function.update_self, true_and, and_true]
    simpa [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Bool.xor_comm] using hval
  have hready : Ready u (pairGM false a s t) := by
    simp only [pairGM, Bool.false_eq_true, ↓reduceIte, Ready, Fresh, true_and, and_true]
  have hvf : CRTBarrel.LeaveSplice.Valid u (pairGM false a s t) := ⟨hphys, hprep, hready⟩
  refine ⟨hvf, fun m => ?_⟩
  rw [hvf.default_run m]
  apply State.extensionality
  · simp [pairGM, GateMirror.forward, front, GateMirror.erase, run, measureAndCorrect, ECDSAAdd.correct, swapSt]
  · funext q
    simp only [pairGM, ↓reduceIte, Bool.false_eq_true, GateMirror.forward, List.map_cons, List.map_nil,
      front, GateMirror.erase, run, measureAndCorrect, ECDSAAdd.correct, swapSt, swap1, writeBit]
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

private theorem wordGM_flip_to_false (a : Wire) (r : HighBankJoin.Column) (rs : List HighBankJoin.Column)
    (hlow : r.low = true)
    (has : a ≠ r.shadow) (hat : a ≠ r.tube) (hst : r.shadow ≠ r.tube)
    (htog : ∀ g ∈ toggleG a r.hot, r.shadow ∉ g.wires ∧ r.tube ∉ g.wires)
    (hrest : ∀ g ∈ wordGM a rs, r.shadow ∉ g.wires ∧ r.tube ∉ g.wires)
    (u : State) (v : CRTBarrel.LeaveSplice.Valid u (wordGM a (r :: rs))) :
    let r' : HighBankJoin.Column := ⟨false, r.hot, r.shadow, r.tube⟩
    CRTBarrel.LeaveSplice.Valid u (wordGM a (r' :: rs)) ∧
    (∀ m, run (GateMirror.forward (wordGM a (r' :: rs))) m u =
      swapSt r.shadow r.tube (run (GateMirror.forward (wordGM a (r :: rs))) [] u)) := by
  intro r'
  have hw0 : wordGM a (r :: rs) = toggleG a r.hot ++ (pairGM true a r.shadow r.tube ++ (wordGM a rs ++ toggleG a r.hot)) := by
    change toggleG a r.hot ++ (pairGM r.low a r.shadow r.tube ++ (wordGM a rs ++ toggleG a r.hot)) = _; rw [hlow]
  have hv0 : CRTBarrel.LeaveSplice.Valid u (toggleG a r.hot ++ (pairGM true a r.shadow r.tube ++ (wordGM a rs ++ toggleG a r.hot))) :=
    hw0 ▸ v
  obtain ⟨v1, v234⟩ := hv0.parts; obtain ⟨v2, v34⟩ := v234.parts
  let u1 := run (GateMirror.forward (toggleG a r.hot)) [] u
  have hp := pairGM_swap_to_false a r.shadow r.tube has hat hst u1 v2
  have hc34 := swap1_comm_valid r.shadow r.tube (wordGM a rs ++ toggleG a r.hot)
    (run (GateMirror.forward (pairGM true a r.shadow r.tube)) [] u1)
    (fun g hg => (List.mem_append.mp hg).elim (hrest g) (htog g))
  have hv34' : CRTBarrel.LeaveSplice.Valid (run (GateMirror.forward (pairGM false a r.shadow r.tube)) [] u1)
      (wordGM a rs ++ toggleG a r.hot) := by rw [hp.2 []]; exact hc34.1 v34
  have hv234' : CRTBarrel.LeaveSplice.Valid u1 (pairGM false a r.shadow r.tube ++ (wordGM a rs ++ toggleG a r.hot)) :=
    valid_append hp.1 hv34'
  have hv' : CRTBarrel.LeaveSplice.Valid u (wordGM a (r' :: rs)) :=
    valid_append v1 hv234'
  refine ⟨hv', fun m => ?_⟩
  rw [hv'.default_run m, hw0]
  let rest := wordGM a rs ++ toggleG a r.hot
  change run (GateMirror.forward (toggleG a r.hot ++ (pairGM false a r.shadow r.tube ++ rest))) [] u =
    swapSt r.shadow r.tube (run (GateMirror.forward (toggleG a r.hot ++ (pairGM true a r.shadow r.tube ++ rest))) [] u)
  simp only [forward_app, run_append, run_take, List.drop_nil]
  change run (GateMirror.forward rest) [] (run (GateMirror.forward (pairGM false a r.shadow r.tube)) [] u1) =
    swapSt r.shadow r.tube (run (GateMirror.forward rest) [] (run (GateMirror.forward (pairGM true a r.shadow r.tube)) [] u1))
  rw [hp.2 [], hc34.2 []]

private theorem wordGM_step_valid (a : Wire) (r : HighBankJoin.Column) (rs1 rs2 : List HighBankJoin.Column)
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
  obtain ⟨v1, v234⟩ := v.parts; obtain ⟨v2, v34⟩ := v234.parts; obtain ⟨v3, v4⟩ := v34.parts
  let u1 := run (GateMirror.forward (toggleG a r.hot)) [] u
  let u2 := run (GateMirror.forward (pairGM r.low a r.shadow r.tube)) [] u1
  obtain ⟨v3', hrun3⟩ := hsub u2 v3
  have hc4 := swap1_comm_valid w1 w2 (toggleG a r.hot) (run (GateMirror.forward (wordGM a rs1)) [] u2) htog
  have hv4' : CRTBarrel.LeaveSplice.Valid (run (GateMirror.forward (wordGM a rs2)) [] u2) (toggleG a r.hot) := by
    rw [hrun3 []]; exact hc4.1 v4
  have hv34' : CRTBarrel.LeaveSplice.Valid u2 (wordGM a rs2 ++ toggleG a r.hot) :=
    valid_append v3' hv4'
  have hv234' : CRTBarrel.LeaveSplice.Valid u1 (pairGM r.low a r.shadow r.tube ++ (wordGM a rs2 ++ toggleG a r.hot)) :=
    valid_append v2 hv34'
  have hv' : CRTBarrel.LeaveSplice.Valid u (wordGM a (r :: rs2)) :=
    valid_append v1 hv234'
  refine ⟨hv', fun m => ?_⟩
  rw [hv'.default_run m]
  change run (GateMirror.forward (toggleG a r.hot ++ (pairGM r.low a r.shadow r.tube ++ (wordGM a rs2 ++ toggleG a r.hot)))) [] u =
    swapSt w1 w2 (run (GateMirror.forward (toggleG a r.hot ++ (pairGM r.low a r.shadow r.tube ++ (wordGM a rs1 ++ toggleG a r.hot)))) [] u)
  simp only [forward_app, run_append, run_take, List.drop_nil]
  rw [hrun3 [], hc4.2 []]

private theorem wordGM_step_prefix (a w1 w2 : Wire) (pref rs1 rs2 : List HighBankJoin.Column)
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

private def colsE4_9 : List HighBankJoin.Column :=
  (List.range 17).map fun i =>
    ⟨decide (i < 9), if i < 16 then some (tagsP.getD i 0) else none, a015E sE4 - 1 + i, bankW15E sE4 i⟩

private def colsE4_8 : List HighBankJoin.Column :=
  (List.range 17).map fun i =>
    ⟨decide (i < 8), if i < 16 then some (tagsP.getD i 0) else none, a015E sE4 - 1 + i, bankW15E sE4 i⟩

private theorem colsE4_steps_eq :
    (columns15E sE4 = (columns15E sE4).take 9 ++ ⟨true, some (tagsP.getD 9 0), 501, 846⟩ :: (columns15E sE4).drop 10 ∧
     colsE4_9 = (columns15E sE4).take 9 ++ ⟨false, some (tagsP.getD 9 0), 501, 846⟩ :: (columns15E sE4).drop 10) ∧
    (colsE4_9 = colsE4_9.take 8 ++ ⟨true, some (tagsP.getD 8 0), 500, 845⟩ :: colsE4_9.drop 9 ∧
     colsE4_8 = colsE4_9.take 8 ++ ⟨false, some (tagsP.getD 8 0), 500, 845⟩ :: colsE4_9.drop 9) ∧
    (colsE4_8 = colsE4_8.take 7 ++ ⟨true, some (tagsP.getD 7 0), 499, 844⟩ :: colsE4_8.drop 8 ∧
     columnsE4 = colsE4_8.take 7 ++ ⟨false, some (tagsP.getD 7 0), 499, 844⟩ :: colsE4_8.drop 8) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

private theorem colsE4_steps_away :
    let a := scrB15E sE4
    ((columns15E sE4).take 9).all (fun r => (toggleG a r.hot ++ pairGM r.low a r.shadow r.tube).all
      (fun g => g.wires.all fun q => decide (q ≠ 501 ∧ q ≠ 846))) = true ∧
    (toggleG a (some (tagsP.getD 9 0)) ++ wordGM a ((columns15E sE4).drop 10)).all
      (fun g => g.wires.all fun q => decide (q ≠ 501 ∧ q ≠ 846)) = true ∧
    (colsE4_9.take 8).all (fun r => (toggleG a r.hot ++ pairGM r.low a r.shadow r.tube).all
      (fun g => g.wires.all fun q => decide (q ≠ 500 ∧ q ≠ 845))) = true ∧
    (toggleG a (some (tagsP.getD 8 0)) ++ wordGM a (colsE4_9.drop 9)).all
      (fun g => g.wires.all fun q => decide (q ≠ 500 ∧ q ≠ 845)) = true ∧
    (colsE4_8.take 7).all (fun r => (toggleG a r.hot ++ pairGM r.low a r.shadow r.tube).all
      (fun g => g.wires.all fun q => decide (q ≠ 499 ∧ q ≠ 844))) = true ∧
    (toggleG a (some (tagsP.getD 7 0)) ++ wordGM a (colsE4_8.drop 8)).all
      (fun g => g.wires.all fun q => decide (q ≠ 499 ∧ q ≠ 844)) = true := by
  decide +kernel

theorem wordGM_swap3 (u : State)
    (v : CRTBarrel.LeaveSplice.Valid u (wordGM (scrB15E sE4) (columns15E sE4))) :
    CRTBarrel.LeaveSplice.Valid u (wordGM (scrB15E sE4) columnsE4) ∧
    (∀ m, run (GateMirror.forward (wordGM (scrB15E sE4) columnsE4)) m u =
      swap3St (run (GateMirror.forward (wordGM (scrB15E sE4) (columns15E sE4))) [] u)) := by
  obtain ⟨⟨e9a, e9b⟩, ⟨e8a, e8b⟩, ⟨e7a, e7b⟩⟩ := colsE4_steps_eq
  obtain ⟨hp9, hr9, hp8, hr8, hp7, hr7⟩ := colsE4_steps_away
  have mkNot : ∀ (w1 w2 : Wire) (gs : List Gate),
      gs.all (fun g => g.wires.all fun q => decide (q ≠ w1 ∧ q ≠ w2)) = true →
      ∀ g ∈ gs, w1 ∉ g.wires ∧ w2 ∉ g.wires := fun w1 w2 gs h g hg =>
    ⟨fun hm => (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h g hg) w1 hm)).1 rfl,
     fun hm => (of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h g hg) w2 hm)).2 rfl⟩
  have h9 : CRTBarrel.LeaveSplice.Valid u (wordGM (scrB15E sE4) colsE4_9) ∧
      ∀ m, run (GateMirror.forward (wordGM (scrB15E sE4) colsE4_9)) m u =
        swapSt 501 846 (run (GateMirror.forward (wordGM (scrB15E sE4) (columns15E sE4))) [] u) := by
    rw [e9a] at v ⊢; rw [e9b]
    refine wordGM_step_prefix (scrB15E sE4) 501 846 _ _ _ (fun r hr => ?_) (fun st vst => ?_) u v
    · have h := mkNot 501 846 _ (List.all_eq_true.mp hp9 r hr)
      exact ⟨fun g hg => h g (List.mem_append_left _ hg), fun g hg => h g (List.mem_append_right _ hg)⟩
    · have h := mkNot 501 846 _ hr9
      exact wordGM_flip_to_false (scrB15E sE4) ⟨true, some (tagsP.getD 9 0), 501, 846⟩ _ rfl
        (by decide) (by decide) (by decide)
        (fun g hg => h g (List.mem_append_left _ hg)) (fun g hg => h g (List.mem_append_right _ hg)) st vst
  have h8 : CRTBarrel.LeaveSplice.Valid u (wordGM (scrB15E sE4) colsE4_8) ∧
      ∀ m, run (GateMirror.forward (wordGM (scrB15E sE4) colsE4_8)) m u =
        swapSt 500 845 (run (GateMirror.forward (wordGM (scrB15E sE4) colsE4_9)) [] u) := by
    rw [e8a] at h9 ⊢; rw [e8b]
    refine wordGM_step_prefix (scrB15E sE4) 500 845 _ _ _ (fun r hr => ?_) (fun st vst => ?_) u h9.1
    · have h := mkNot 500 845 _ (List.all_eq_true.mp hp8 r hr)
      exact ⟨fun g hg => h g (List.mem_append_left _ hg), fun g hg => h g (List.mem_append_right _ hg)⟩
    · have h := mkNot 500 845 _ hr8
      exact wordGM_flip_to_false (scrB15E sE4) ⟨true, some (tagsP.getD 8 0), 500, 845⟩ _ rfl
        (by decide) (by decide) (by decide)
        (fun g hg => h g (List.mem_append_left _ hg)) (fun g hg => h g (List.mem_append_right _ hg)) st vst
  have h7 : CRTBarrel.LeaveSplice.Valid u (wordGM (scrB15E sE4) columnsE4) ∧
      ∀ m, run (GateMirror.forward (wordGM (scrB15E sE4) columnsE4)) m u =
        swapSt 499 844 (run (GateMirror.forward (wordGM (scrB15E sE4) colsE4_8)) [] u) := by
    rw [e7a] at h8 ⊢; rw [e7b]
    refine wordGM_step_prefix (scrB15E sE4) 499 844 _ _ _ (fun r hr => ?_) (fun st vst => ?_) u h8.1
    · have h := mkNot 499 844 _ (List.all_eq_true.mp hp7 r hr)
      exact ⟨fun g hg => h g (List.mem_append_left _ hg), fun g hg => h g (List.mem_append_right _ hg)⟩
    · have h := mkNot 499 844 _ hr7
      exact wordGM_flip_to_false (scrB15E sE4) ⟨true, some (tagsP.getD 7 0), 499, 844⟩ _ rfl
        (by decide) (by decide) (by decide)
        (fun g hg => h g (List.mem_append_left _ hg)) (fun g hg => h g (List.mem_append_right _ hg)) st vst
  refine ⟨h7.1, fun m => ?_⟩
  rw [h7.2 m, h8.2 [], h9.2 []]; rfl

/-! ### Section 2: `coreE4_h31Prog`, `afterHeadE4_valid` & `coreE4_h31_result` -/

attribute [local irreducible] run

def fixTailE4 : List Gate :=
  fix10P15E sE4 ++ leaveFix11 sE4 sbE4 ++ leaveFix12 sE4 sbE4 ++ lowSign15E sE4

def afterHeadE4 : List Gate :=
  fix8P15E sE4 ++ glueG3_15E sE4 ++
  (keptG (tagsP.getD · 0) (fun i => a015E sE4 - 1 + i) (scrA15E sE4) 0 8 ++ wordGM (scrB15E sE4) columnsE4) ++
  fixTailE4

def afterHeadKeptE4 : List Gate :=
  fix8P15E sE4 ++ glueG3_15E sE4 ++
  (KeptParity15E.placed15E sE4 ++ wordGM (scrB15E sE4) columnsE4) ++
  fixTailE4

def coreE4_h31Prog : Program :=
  GateMirror.forward (before15E sE4) ++ barrel15E sE4 false ++ GateMirror.forward afterHeadE4

def liveE4 (i : Nat) : Wire := if i < lowsE4 then a015E sE4 - 1 + i else bankW15E sE4 i

private theorem fixTailE4_away :
    fixTailE4.all (fun g => g.wires.all fun q =>
      decide (q ≠ 499 ∧ q ≠ 844 ∧ q ≠ 500 ∧ q ≠ 845 ∧ q ≠ 501 ∧ q ≠ 846)) = true := by
  decide +kernel

private theorem swap3_comm_fixTailE4 (u : State) :
    (CRTBarrel.LeaveSplice.Valid u fixTailE4 → CRTBarrel.LeaveSplice.Valid (swap3St u) fixTailE4) ∧
    (∀ m, run (GateMirror.forward fixTailE4) m (swap3St u) = swap3St (run (GateMirror.forward fixTailE4) m u)) := by
  have mk : ∀ w1 w2, (∀ g ∈ fixTailE4, w1 ∉ g.wires ∧ w2 ∉ g.wires) →
      ∀ st, (CRTBarrel.LeaveSplice.Valid st fixTailE4 → CRTBarrel.LeaveSplice.Valid (swapSt w1 w2 st) fixTailE4) ∧
        (∀ m, run (GateMirror.forward fixTailE4) m (swapSt w1 w2 st) = swapSt w1 w2 (run (GateMirror.forward fixTailE4) m st)) :=
    fun w1 w2 h st => swap1_comm_valid w1 w2 fixTailE4 st h
  have ha (g : Gate) (hg : g ∈ fixTailE4) :
      499 ∉ g.wires ∧ 844 ∉ g.wires ∧ 500 ∉ g.wires ∧ 845 ∉ g.wires ∧ 501 ∉ g.wires ∧ 846 ∉ g.wires := by
    have h := List.all_eq_true.mp fixTailE4_away g hg
    have f (w : Wire) (hw : w ∈ g.wires) := of_decide_eq_true (List.all_eq_true.mp h w hw)
    exact ⟨fun hm => (f 499 hm).1 rfl, fun hm => (f 844 hm).2.1 rfl,
      fun hm => (f 500 hm).2.2.1 rfl, fun hm => (f 845 hm).2.2.2.1 rfl,
      fun hm => (f 501 hm).2.2.2.2.1 rfl, fun hm => (f 846 hm).2.2.2.2.2 rfl⟩
  have h1 := mk 501 846 (fun g hg => ⟨(ha g hg).2.2.2.2.1, (ha g hg).2.2.2.2.2⟩) u
  have h2 := mk 500 845 (fun g hg => ⟨(ha g hg).2.2.1, (ha g hg).2.2.2.1⟩) (swapSt 501 846 u)
  have h3 := mk 499 844 (fun g hg => ⟨(ha g hg).1, (ha g hg).2.1⟩) (swapSt 500 845 (swapSt 501 846 u))
  exact ⟨fun v => h3.1 (h2.1 (h1.1 v)), fun m => by
    change run _ m (swapSt 499 844 (swapSt 500 845 (swapSt 501 846 u))) = _
    rw [h3.2, h2.2, h1.2]; rfl⟩

theorem afterHeadE4_bridge (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs15E e4 s z g0 s0) :
    let uB := run (GateMirror.forward (before15E sE4)) m s
    let uA := run (barrel15E sE4 false) (m.drop (measurementCount (GateMirror.forward (before15E sE4)))) uB
    CRTBarrel.LeaveSplice.Valid uA afterHeadE4 ∧
    CRTBarrel.LeaveSplice.Valid uA afterHeadKeptE4 ∧
    (∀ t, run (GateMirror.forward afterHeadE4) t uA = swap3St (run (GateMirror.forward (afterHead15E sE4)) [] uA)) ∧
    (∀ t, run (GateMirror.forward afterHeadKeptE4) t uA = run (GateMirror.forward afterHeadE4) t uA) := by
  intro uB uA
  obtain ⟨vAft0, vAftK0, hkept_eq⟩ := afterPart15E_valid e4 s m z g0 s0 h
  have vAft : CRTBarrel.LeaveSplice.Valid uA (afterPart15E sE4) := ⟨vAft0.physical, vAft0.prepared, vAft0.ready⟩
  have vAftK : CRTBarrel.LeaveSplice.Valid uA (afterPartKept15E sE4) := ⟨vAftK0.physical, vAftK0.prepared, vAftK0.ready⟩
  have hsp1 : afterPart15E sE4 =
      ((fix8P15E sE4 ++ glueG3_15E sE4 ++ keptG (tagsP.getD · 0) (fun i => a015E sE4 - 1 + i) (scrA15E sE4) 0 8) ++
        (wordGM (scrB15E sE4) (columns15E sE4) ++ fixTailE4)) ++
      (lowRest15E sE4 ++ leaveStoreMapped15E sE4 ++ leaveLowClose15E sE4 ++ leaveClose15E sE4) := by
    unfold afterPart15E fixTailE4 sbE4 lowSign15E leaveLowStore15E lowRest15E; rw [show sb15E sE4 = 36 by decide]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hsp2 : afterPartKept15E sE4 =
      ((fix8P15E sE4 ++ glueG3_15E sE4 ++ KeptParity15E.placed15E sE4) ++
        (wordGM (scrB15E sE4) (columns15E sE4) ++ fixTailE4)) ++
      (lowRest15E sE4 ++ leaveStoreMapped15E sE4 ++ leaveLowClose15E sE4 ++ leaveClose15E sE4) := by
    unfold afterPartKept15E fixTailE4 sbE4 lowSign15E leaveLowStore15E lowRest15E; rw [show sb15E sE4 = 36 by decide]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hspE : afterHeadE4 =
      (fix8P15E sE4 ++ glueG3_15E sE4 ++ keptG (tagsP.getD · 0) (fun i => a015E sE4 - 1 + i) (scrA15E sE4) 0 8) ++
      (wordGM (scrB15E sE4) columnsE4 ++ fixTailE4) := by unfold afterHeadE4; simp only [List.append_assoc]
  have hspEK : afterHeadKeptE4 =
      (fix8P15E sE4 ++ glueG3_15E sE4 ++ KeptParity15E.placed15E sE4) ++
      (wordGM (scrB15E sE4) columnsE4 ++ fixTailE4) := by unfold afterHeadKeptE4; simp only [List.append_assoc]
  have hspO : afterHead15E sE4 =
      (fix8P15E sE4 ++ glueG3_15E sE4 ++ keptG (tagsP.getD · 0) (fun i => a015E sE4 - 1 + i) (scrA15E sE4) 0 8) ++
      (wordGM (scrB15E sE4) (columns15E sE4) ++ fixTailE4) := by unfold afterHead15E fixTailE4 sbE4; rw [show sb15E sE4 = 36 by decide]; simp only [List.append_assoc]
  have vH := (hsp1 ▸ vAft).parts.1
  have vHK := (hsp2 ▸ vAftK).parts.1
  obtain ⟨vPre, vWT⟩ := vH.parts; obtain ⟨vW, vT⟩ := vWT.parts
  obtain ⟨vPreK, vWTK⟩ := vHK.parts; obtain ⟨vWK, vTK⟩ := vWTK.parts
  let uP := run (GateMirror.forward (fix8P15E sE4 ++ glueG3_15E sE4 ++
    keptG (tagsP.getD · 0) (fun i => a015E sE4 - 1 + i) (scrA15E sE4) 0 8)) [] uA
  let uPK := run (GateMirror.forward (fix8P15E sE4 ++ glueG3_15E sE4 ++ KeptParity15E.placed15E sE4)) [] uA
  have hsw := wordGM_swap3 uP vW
  have hswK := wordGM_swap3 uPK vWK
  have hcT := swap3_comm_fixTailE4 (run (GateMirror.forward (wordGM (scrB15E sE4) (columns15E sE4))) [] uP)
  have hcTK := swap3_comm_fixTailE4 (run (GateMirror.forward (wordGM (scrB15E sE4) (columns15E sE4))) [] uPK)
  have vT' : CRTBarrel.LeaveSplice.Valid (run (GateMirror.forward (wordGM (scrB15E sE4) columnsE4)) [] uP) fixTailE4 := by
    rw [hsw.2 []]; exact hcT.1 vT
  have vTK' : CRTBarrel.LeaveSplice.Valid (run (GateMirror.forward (wordGM (scrB15E sE4) columnsE4)) [] uPK) fixTailE4 := by
    rw [hswK.2 []]; exact hcTK.1 vTK
  have vWT' : CRTBarrel.LeaveSplice.Valid uP (wordGM (scrB15E sE4) columnsE4 ++ fixTailE4) :=
    valid_append hsw.1 vT'
  have vWTK' : CRTBarrel.LeaveSplice.Valid uPK (wordGM (scrB15E sE4) columnsE4 ++ fixTailE4) :=
    valid_append hswK.1 vTK'
  have vE : CRTBarrel.LeaveSplice.Valid uA afterHeadE4 := hspE ▸ valid_append vPre vWT'
  have vEK : CRTBarrel.LeaveSplice.Valid uA afterHeadKeptE4 := hspEK ▸ valid_append vPreK vWTK'
  have runApp (a b : List Gate) (st : State) :
      run (GateMirror.forward (a ++ b)) [] st = run (GateMirror.forward b) [] (run (GateMirror.forward a) [] st) := by
    rw [forward_app, run_append, run_take, List.drop_nil]
  have hrunE (t : List Bool) : run (GateMirror.forward afterHeadE4) t uA =
      swap3St (run (GateMirror.forward (afterHead15E sE4)) [] uA) := by
    rw [vE.default_run t, hspE, hspO,
      runApp _ (wordGM (scrB15E sE4) columnsE4 ++ fixTailE4),
      runApp _ (wordGM (scrB15E sE4) (columns15E sE4) ++ fixTailE4),
      runApp (wordGM (scrB15E sE4) columnsE4) fixTailE4,
      runApp (wordGM (scrB15E sE4) (columns15E sE4)) fixTailE4]
    change run (GateMirror.forward fixTailE4) [] (run (GateMirror.forward (wordGM (scrB15E sE4) columnsE4)) [] uP) =
      swap3St (run (GateMirror.forward fixTailE4) [] (run (GateMirror.forward (wordGM (scrB15E sE4) (columns15E sE4))) [] uP))
    rw [hsw.2 [], hcT.2 []]
  have hpk_eq : uPK = uP := by
    have hk : run (GateMirror.forward (afterPartKept15E sE4)) [] uA =
        run (GateMirror.forward (afterPart15E sE4)) [] uA := hkept_eq []
    let tail := (wordGM (scrB15E sE4) (columns15E sE4) ++ fixTailE4) ++
      (lowRest15E sE4 ++ leaveStoreMapped15E sE4 ++ leaveLowClose15E sE4 ++ leaveClose15E sE4)
    have hsp1' : afterPart15E sE4 =
        (fix8P15E sE4 ++ glueG3_15E sE4 ++ keptG (tagsP.getD · 0) (fun i => a015E sE4 - 1 + i) (scrA15E sE4) 0 8) ++ tail := by
      rw [hsp1]; simp only [tail, List.append_assoc]
    have hsp2' : afterPartKept15E sE4 =
        (fix8P15E sE4 ++ glueG3_15E sE4 ++ KeptParity15E.placed15E sE4) ++ tail := by
      rw [hsp2]; simp only [tail, List.append_assoc]
    have vt1 := (hsp1' ▸ vAft).parts.2
    have vt2 := (hsp2' ▸ vAftK).parts.2
    rw [hsp1', hsp2', runApp _ tail, runApp _ tail] at hk
    have r1 := vt1.undo_run [] []
    have r2 := vt2.undo_run [] []
    exact r2.symm.trans ((congrArg (run (inverse tail) []) hk).trans r1)
  refine ⟨vE, vEK, hrunE, fun t => ?_⟩
  rw [vEK.default_run t, vE.default_run t, hspEK, hspE,
    runApp _ (wordGM (scrB15E sE4) columnsE4 ++ fixTailE4),
    runApp _ (wordGM (scrB15E sE4) columnsE4 ++ fixTailE4)]
  change run _ [] uPK = run _ [] uP; rw [hpk_eq]

theorem coreE4_h31_eq (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs15E e4 s z g0 s0) :
    run coreE4_h31Prog m s = swap3St (run (core15EProg e4) m s) := by
  have hb := afterHeadE4_bridge s m z g0 s0 h
  have vAft := (afterPart15E_valid e4 s m z g0 s0 h).1
  have hsp1 : afterPart15E sE4 = afterHead15E sE4 ++
      (lowRest15E sE4 ++ leaveStoreMapped15E sE4 ++ leaveLowClose15E sE4 ++ leaveClose15E sE4) := by
    unfold afterPart15E afterHead15E lowSign15E leaveLowStore15E lowRest15E; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have vO := (hsp1 ▸ vAft).parts.1
  unfold coreE4_h31Prog core15EProg
  simp only [run_append, run_take]
  change run (GateMirror.forward afterHeadE4) _ _ = swap3St (run (GateMirror.forward (afterHead15E sE4)) _ _)
  rw [hb.2.2.1, vO.default_run]; rfl

theorem coreE4_h31_result (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs15E e4 s z g0 s0) :
    let u := LeaveJ7.Admission.flags z g0 s0
    let en := run (GateMirror.forward (entryLeave15E sE4)) m s
    let out := run coreE4_h31Prog m s
    out.phase = s.phase ∧
    (∀ i < wp15E sE4 + 15, out.basis (liveE4 i) = (TrueMiddle15E.F e4 z).testBit i) ∧
    (∀ i : Fin 17, out.basis (columnsE4[i.val]'(by simp [columnsE4])).free = false) ∧
    (∀ q : Nat, 1559 ≤ q → q ≤ 1597 → out.basis q = false) ∧
    out.basis (e015E sE4 + 3) = decide (far sbE4 15 z) ∧
    out.basis (e015E sE4 + 4) = (decide (far sbE4 15 z) && decide (2 ^ sbE4 ≤ z.u)) ∧
    out.basis (e015E sE4 + 5) = en.basis (e015E sE4 + 5) ∧
    out.basis (e015E sE4 + 6) = (decide (far sbE4 15 z) && HighBankSum.crossBit (TrueMiddle15E.d e4 z)) ∧
    out.basis (e015E sE4 + 7) = LeaveSelector.nearby (LeaveSelector.actualMode sbE4 z) ∧
    out.basis 1556 = en.basis 1556 ∧
    out.basis 1557 = false ∧
    out.basis 1558 = false ∧
    out.basis (b015E sE4 - 1) =
      (((step^[15] z).u - (PortalValues.negative u.2 (step^[15] z).u).toNat) / 2 ^ sbE4).testBit 0 ∧
    regValue (fullM15E e4) out.basis = 0 ∧
    (∀ q : Nat, ¬ (1559 ≤ q ∧ q ≤ 1597) → q ≠ e015E sE4 + 6 → q ≠ e015E sE4 + 7 → q ≠ b015E sE4 - 1 →
      HighBankBarrel.outside (bankW15E sE4) (wp15E sE4 + 15) q →
      (∀ r ∈ columnsE4, q ≠ r.shadow ∧ q ≠ r.tube) → out.basis q = en.basis q) := by
  let u := LeaveJ7.Admission.flags z g0 s0
  have par := recordedParity15E e4 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have ev := recordedEvents15E e4 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have fl := recordedFlag15E e4 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record h.far h.side
  have hc := core15E_result e4 s m z u.1 u.2 ⟨h.farSmall, h.endSmall⟩ h.odd h.room h.fit
    h.ready h.fresh h.scratch h.temp h.clean (h.clean (scrA15E sE4) (by decide)) (h.clean (scrB15E sE4) (by decide)) h.crtScratch h.padding h.bank h.zero par h.far h.side ev.2 fl
  have heq := coreE4_h31_eq s m z g0 s0 h
  dsimp only at hc ⊢
  rw [heq]
  have hlive : ∀ i < wp15E sE4 + 15, swap3 (run (core15EProg e4) m s).basis (liveE4 i) =
      (run (core15EProg e4) m s).basis (live15E e4 i) := by
    intro i hi
    have htab : ∀ k : Fin (wp15E sE4 + 15),
        (if liveE4 k.val = 499 then 844 else if liveE4 k.val = 844 then 499 else
         if liveE4 k.val = 500 then 845 else if liveE4 k.val = 845 then 500 else
         if liveE4 k.val = 501 then 846 else if liveE4 k.val = 846 then 501 else liveE4 k.val) =
        live15E e4 k.val := by decide +kernel
    have hsw := swap3_eq_ite
    rw [hsw, htab ⟨i, hi⟩]
  have hfree : ∀ i : Fin 17, swap3 (run (core15EProg e4) m s).basis (columnsE4[i.val]'(by simp [columnsE4])).free =
      (run (core15EProg e4) m s).basis ((columns15E sE4)[i.val]'(by simp [columns15E])).free := by
    intro i
    have htab : ∀ k : Fin 17,
        let w := (columnsE4[k.val]'(by simp [columnsE4])).free
        (if w = 499 then 844 else if w = 844 then 499 else
         if w = 500 then 845 else if w = 845 then 500 else
         if w = 501 then 846 else if w = 846 then 501 else w) =
        ((columns15E sE4)[k.val]'(by simp [columns15E])).free := by decide +kernel
    have hsw := swap3_eq_ite
    rw [hsw, htab i]
  have hcol_same : ∀ q : Nat, (∀ r ∈ columnsE4, q ≠ r.shadow ∧ q ≠ r.tube) →
      (∀ r ∈ columns15E sE4, q ≠ r.shadow ∧ q ≠ r.tube) ∧
      q ≠ 499 ∧ q ≠ 844 ∧ q ≠ 500 ∧ q ≠ 845 ∧ q ≠ 501 ∧ q ≠ 846 := by
    intro q hq
    have h1 : ∀ r ∈ columns15E sE4, q ≠ r.shadow ∧ q ≠ r.tube := fun r hr => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at hk
      exact hq ⟨decide (k < lowsE4), if k < 16 then some (tagsP.getD k 0) else none, a015E sE4 - 1 + k, bankW15E sE4 k⟩ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    have h7 := hq _ (List.mem_map.mpr ⟨7, List.mem_range.mpr (by decide), rfl⟩)
    have h8 := hq _ (List.mem_map.mpr ⟨8, List.mem_range.mpr (by decide), rfl⟩)
    have h9 := hq _ (List.mem_map.mpr ⟨9, List.mem_range.mpr (by decide), rfl⟩)
    have hb : bankW15E sE4 7 = 844 ∧ bankW15E sE4 8 = 845 ∧ bankW15E sE4 9 = 846 ∧ a015E sE4 = 493 := by decide
    simp only [hb] at h7 h8 h9
    exact ⟨h1, h7.1, h7.2, h8.1, h8.2, h9.1, h9.2⟩
  refine ⟨hc.1, fun i hi => (hlive i hi).trans (hc.2.1 i hi), fun i => (hfree i).trans (hc.2.2.1 i),
    fun q h1 h2 => (swap3_other (by unfold Wire; omega) (by unfold Wire; omega) (by unfold Wire; omega) (by unfold Wire; omega) (by unfold Wire; omega) (by unfold Wire; omega) _).trans (hc.2.2.2.1 q h1 h2),
    (swap3_other (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _).trans hc.2.2.2.2.1,
    (swap3_other (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _).trans hc.2.2.2.2.2.1,
    (swap3_other (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _).trans hc.2.2.2.2.2.2.1,
    (swap3_other (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _).trans hc.2.2.2.2.2.2.2.1,
    (swap3_other (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _).trans hc.2.2.2.2.2.2.2.2.1,
    (swap3_other (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _).trans hc.2.2.2.2.2.2.2.2.2.1,
    (swap3_other (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _).trans hc.2.2.2.2.2.2.2.2.2.2.1,
    (swap3_other (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _).trans hc.2.2.2.2.2.2.2.2.2.2.2.1,
    (swap3_other (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _).trans hc.2.2.2.2.2.2.2.2.2.2.2.2.1,
    ?_, fun q h1 h2 h3 h4 h5 h6 => ?_⟩
  · rw [regValue_zero]; intro q hq
    have hnot : q ≠ 499 ∧ q ≠ 844 ∧ q ≠ 500 ∧ q ≠ 845 ∧ q ≠ 501 ∧ q ≠ 846 := by
      have hall : (fullM15E e4).all (fun w => decide (w ≠ 499 ∧ w ≠ 844 ∧ w ≠ 500 ∧ w ≠ 845 ∧ w ≠ 501 ∧ w ≠ 846)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hall q hq)
    exact (swap3_other hnot.1 hnot.2.1 hnot.2.2.1 hnot.2.2.2.1 hnot.2.2.2.2.1 hnot.2.2.2.2.2 _).trans
      ((regValue_zero _ _).mp hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q hq)
  · obtain ⟨hc1, n1, n2, n3, n4, n5, n6⟩ := hcol_same q h6
    exact (swap3_other n1 n2 n3 n4 n5 n6 _).trans (hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2 q h1 h2 h3 h4 h5 hc1)

end ECDSAAdd.Entrant.StairPacket.Shadow15End.E4_h31
end Merge_W2A_E4LeaveA

-- ===== MERGED W2A_E4LeaveB1 =====
section Merge_W2A_E4LeaveB1
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairPacket.Shadow15End.E4_h31

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.PortalAnd
open ECDSAAdd.Entrant.StairPacket.RailPair
open ECDSAAdd.Entrant.StairPacket.PortalValues
open ECDSAAdd.Entrant.StairPacket.LeaveReadoutFrame
open ECDSAAdd.Entrant.StairPacket.LeaveCompanion
open ECDSAAdd.Entrant.StairPacket.LeaveSelector
open ECDSAAdd.Entrant.StairPacket.Shadow
open ECDSAAdd.Entrant.StairPacket.Shadow15End
open ECDSAAdd.Entrant.StairPacket.Shadow15End.LeaveCut15E
open ECDSAAdd.Entrant.HighBankJoin
open ECDSAAdd.Entrant.StairPacket.HighBankReassemble
open ECDSAAdd.Entrant.StairPacket.Shadow20.CRTUtil.LeaveSplice
open ECDSAAdd.Entrant.StairPacket.Shadow20.CRTUtil.FlagCut
open ECDSAAdd.Entrant.StairPacket.Shadow20.CRTUtil.FlagCut4
open ECDSAAdd.Entrant.StairPacket.Shadow20.CRTUtil.FlagCut5
open ECDSAAdd.Entrant.StairPacket.Shadow20.CRTUtil.FlagCut6
open SkywalkNat IntegerHigh HighBankSum

open private
  afterPart15E_valid before15E_valid barrel15E_mid_rt run_basis_any15E state_eq_of_pb15E
  chkMask15E addG_all15E chainG_all15E ready_chk15E forward_make15E
  forward_ccx15E forward_pop15E forward_swap3_15E run_x15E run_cx15E run_ccx15E run_nil15E
  relMask15E_notDst phase_step_any15E
  red15E_geom_checks entry15E_clean_checks red15E_sel_targets red15E_bef_fprog red15E_bef_rprog
  before15EPreClean_split4 before15E_split_core beforeRow15E_eq fix0P15E_split5 fix0P15E_scanSplit
  fix2P15E_splitMid entryLeave15EClean preMid15E postMid15E selXor6_15E before15E_splitSel
  cell15_15E suffix15_15E scanPort15E lastTwo15E_zero ccx_basis_false15E adjust15E_pair scanRow15_eq_b2
  from ECDSAAdd.Submission.Entrant.MainW3
open ECDSAAdd.Entrant.StairPacket.Shadow15End.LeaveCut15E (tb_shl15E tb_int15E)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 650

/-! ### Section 1: Tail Definitions, Moves & Numeric Geometry for `e4_h31` (`lows=7, nextWp=32, nextE0=1600`) -/

def smallAE4 : List Wire := (List.range (lowsE4 - 1)).map (a015E sE4 + ·)
def smallME4 : List Wire := (List.range (lowsE4 - 1)).map (b015E sE4 + ·)
def smallCE4 : List Wire := (List.range (lowsE4 - 2)).map (1559 + ·)
def borrowG4_E4 : Program :=
  [.CX (a015E sE4 - 1) 1557, .X 1557, .CCX (b015E sE4 - 1) 1557 1558]

def pendingPairsE4 : List (Wire × Wire) :=
  let H := liveW15E sE4 - lowsE4
  (List.range (H + 1)).map fun k =>
    (if k = 0 then a015E sE4 + lowsE4 - 2 else bankW15E sE4 (lowsE4 + k - 1), storeW15E sE4 (k + 1))

def clearFlagPairsE4 : List (Wire × Wire) :=
  (List.range lowsE4).map fun k => (b015E sE4 - 1 + k, 1559 + k)

def lowE4 : List (Wire × Wire) :=
  (List.range lowsE4).map fun i => (a015E sE4 - 1 + i, b015E sE4 - 1 + i)

def fullProgE4 : Program :=
  coreE4_h31Prog ++ (borrowG4_E4 ++ Companion.restore smallAE4 smallME4 smallCE4 1556 1558)

def beforeStoreE4 : Program :=
  fullProgE4 ++ (releaseMaskP15E e4 ++ GateMirror.forward leaveStoreMappedE4)

def storeMappedE4 : Program :=
  beforeStoreE4 ++ GateMirror.forward leaveLowCloseE4



theorem storeMappedE4_parts :
    GateMirror.forward leaveStoreMappedE4 =
      PortalAnd.latch true none 1557 1558 pendingPairsE4 ++
      [.CCX 1556 1557 1558] ++
      PortalAnd.latch true none 1556 1558 (clearFlagPairsE4.take smallME4.length) := by
  have heq : GateMirror.forward leaveStoreMappedE4 =
      PortalAnd.latch true none 1557 1558 pendingPairsE4 ++
      [.CCX 1556 1557 1558] ++
      PortalAnd.latch true none 1556 1558 (clearFlagPairsE4.take smallME4.length) := by decide +kernel
  exact heq

theorem lowCloseE4_parts :
    GateMirror.forward leaveLowCloseE4 =
      notRegister (history15E e4) ++ RailPair.store (sE4 + 30) (e015E sE4 + 5) lowE4 [] := by
  decide +kernel

theorem closeE4_parts :
    GateMirror.forward leaveCloseE4 =
      GateMirror.forward (closeFlag15E sE4) ++ LeaveRelocation.program movesE4 := by
  have hsw : ∀ ps : List (Wire × Wire), GateMirror.forward (swapsG ps) = LeaveRelocation.program ps := by
    intro ps; induction ps with
    | nil => rfl
    | cons p ps ih =>
      show GateMirror.forward ([.cx p.1 p.2, .cx p.2 p.1, .cx p.1 p.2] ++ swapsG ps) =
        [.CX p.1 p.2, .CX p.2 p.1, .CX p.1 p.2] ++ LeaveRelocation.program ps
      rw [forward_app, ih]; rfl
  unfold leaveCloseE4; rw [forward_app, hsw]

theorem leaveUnredE4_split :
    leaveUnredE4_h31 = storeMappedE4 ++ GateMirror.forward leaveCloseE4 := by
  have h1 : afterPartE4 = afterHeadE4 ++ (lowRestE4 ++ leaveStoreMappedE4 ++ leaveLowCloseE4 ++ leaveCloseE4) := by
    unfold afterPartE4 afterHeadE4 fixTailE4 lowSign15E leaveLowStoreE4 lowRestE4
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have h2 : GateMirror.forward lowRestE4 =
      borrowG4_E4 ++ Companion.restore smallAE4 smallME4 smallCE4 1556 1558 ++ releaseMaskP15E e4 := by
    decide +kernel
  unfold leaveUnredE4_h31 storeMappedE4 beforeStoreE4 fullProgE4 coreE4_h31Prog
  rw [h1]
  simp only [forward_app, h2, List.append_assoc]

theorem pendingE4_geo :
    (1557 :: (1558 : Wire) :: PortalAnd.sites pendingPairsE4).Nodup ∧
    (1556 :: (1558 : Wire) :: PortalAnd.sites clearFlagPairsE4).Nodup ∧
    Companion.Geometry smallAE4 smallME4 smallCE4 1556 1558 ∧
    RailPair.StoreGeometry (sE4 + 30) (e015E sE4 + 5) lowE4 [] ∧
    (∀ p ∈ pendingPairsE4, 1559 ≤ (p.2 : Nat) ∧ (p.2 : Nat) ≤ 1597) ∧
    (∀ p ∈ clearFlagPairsE4, 1559 ≤ (p.2 : Nat) ∧ (p.2 : Nat) ≤ 1597) ∧
    (1556 : Wire) ∉ closeRecs15E sE4 ∧ (e015E sE4 + 7 : Wire) ∉ closeRecs15E sE4 ∧
    (e015E sE4 + 4 : Wire) ∉ closeRecs15E sE4 ∧
    (∀ p ∈ movesE4, p.1 ≠ p.2) := by
  refine ⟨by decide +kernel, by decide +kernel,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩,
    ?_, ?_, by decide, by decide, by decide, by decide⟩
  · have h : pendingPairsE4.all (fun p => decide (1559 ≤ (p.2 : Nat) ∧ (p.2 : Nat) ≤ 1597)) = true := by decide +kernel
    exact fun p hp => of_decide_eq_true (List.all_eq_true.mp h p hp)
  · have h : clearFlagPairsE4.all (fun p => decide (1559 ≤ (p.2 : Nat) ∧ (p.2 : Nat) ≤ 1597)) = true := by decide +kernel
    exact fun p hp => of_decide_eq_true (List.all_eq_true.mp h p hp)

theorem clearFlagE4_digits :
    PortalAnd.digits 1558 clearFlagPairsE4 = 1558 :: (b015E sE4 - 1) :: smallME4 := by
  decide

theorem movesE4_targets :
    LeaveRelocation.source movesE4 (nextE0E4 + 3) = 1557 ∧
    LeaveRelocation.source movesE4 (nextE0E4 + 4) = 1558 ∧
    LeaveRelocation.source movesE4 (nextE0E4 + 5) = e015E sE4 + 5 ∧
    LeaveRelocation.source movesE4 (nextE0E4 + 6) = e015E sE4 + 3 ∧
    LeaveRelocation.source movesE4 (nextE0E4 + 7) = e015E sE4 + 7 ∧
    LeaveRelocation.source movesE4 (nextE0E4 + 8) = e015E sE4 + 6 ∧
    (∀ i : Fin (nextWpE4 - 2),
      LeaveRelocation.source movesE4 (b015E sE4 + lowsE4 - 1 + i.val) = bankW15E sE4 (lowsE4 + i.val) ∧
      LeaveRelocation.source movesE4 (a015E sE4 + lowsE4 - 1 + i.val) = a015E sE4 + lowsE4 - 1 + i.val) ∧
    (∀ i : Fin lowsE4,
      LeaveRelocation.source movesE4 (a015E sE4 - 1 + i.val) = a015E sE4 - 1 + i.val ∧
      LeaveRelocation.source movesE4 (b015E sE4 - 1 + i.val) = b015E sE4 - 1 + i.val) ∧
    (∀ i : Fin 15, LeaveRelocation.source movesE4 (sE4 + 16 + i.val) = sE4 + 16 + i.val) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · have h : ∀ i : Fin (nextWpE4 - 2),
      LeaveRelocation.source movesE4 (b015E sE4 + lowsE4 - 1 + i.val) = bankW15E sE4 (lowsE4 + i.val) ∧
      LeaveRelocation.source movesE4 (a015E sE4 + lowsE4 - 1 + i.val) = a015E sE4 + lowsE4 - 1 + i.val := by decide +kernel
    exact h
  · have h : ∀ i : Fin lowsE4,
      LeaveRelocation.source movesE4 (a015E sE4 - 1 + i.val) = a015E sE4 - 1 + i.val ∧
      LeaveRelocation.source movesE4 (b015E sE4 - 1 + i.val) = b015E sE4 - 1 + i.val := by decide +kernel
    exact h
  · have h : ∀ i : Fin 15, LeaveRelocation.source movesE4 (sE4 + 16 + i.val) = sE4 + 16 + i.val := by decide +kernel
    exact h

private theorem nextFlagE4_orientation (a : SkywalkNat.State) (sign : Nat) (bit : sign ≤ 1)
    (small : Shadow7.SmallIfFar 31 10 a) (hfar : far 31 10 a) :
    (2 ^ sbE4 ≤ a.u - sign) ↔ (2 ^ 31 ≤ a.u) := by
  have hsm := small hfar
  have lower := (Nat.le_div_iff_mul_le (by unfold limb; positivity : 0 < limb 31 10)).mp hfar
  unfold limb at lower
  have hpow : 2 ^ (31 + 10) = 1024 * 2 ^ 31 := by rw [Nat.pow_add, Nat.mul_comm]
  have p1 : 2 ^ sbE4 = 32 * 2 ^ 31 := by show 2 ^ 36 = 32 * 2 ^ 31; rw [show (36 : Nat) = 31 + 5 by decide, Nat.pow_add, Nat.mul_comm]
  rw [hpow] at lower; rw [p1]
  generalize 2 ^ 31 = P at *; constructor <;> intro h <;> omega

private theorem nextFlagE4_boundNear (a : SkywalkNat.State) (sign : Nat)
    (near : ¬ far 31 10 a) :
    a.u - sign < (2 * 2 ^ sbE4) * 2 ^ (smallME4.length - 1) := by
  have lo : (a.u + a.v) / limb 31 10 < 2 := Nat.lt_of_not_ge near
  have lim := (Nat.div_lt_iff_lt_mul (by unfold limb; positivity)).mp lo
  unfold limb at lim
  have he : (2 * 2 ^ sbE4) * 2 ^ (smallME4.length - 1) = 2 * 2 ^ (31 + 10) := by
    have hl : smallME4.length = 6 := rfl
    rw [hl]; show (2 * 2 ^ 36) * 2 ^ 5 = 2 * 2 ^ 41
    rw [Nat.mul_assoc, ← Nat.pow_add]
  rw [he]; omega

private theorem pendingE4_far (z : SkywalkNat.State) :
    (1 ≤ TrueMiddle15E.F e4 z / 2 ^ (lowsE4 - 1)) ↔ far 31 10 (step^[15] z) := by
  unfold TrueMiddle15E.F HighBankSum.total far Shadow.high limb
  have hsb : sb15E (start15E e4) = 36 := by decide
  rw [hsb, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have e : 2 ^ (36 + (lowsE4 - 1)) = 2 * 2 ^ (31 + 10) := by decide
  rw [e, Nat.le_div_iff_mul_le (by positivity : 0 < 2 * 2 ^ (31 + 10)),
    Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ (31 + 10))]
  omega

private theorem pendingE4_eval (v : BasisState) (F : Nat) (hF : F < 2 ^ liveW15E sE4)
    (hbits : ∀ i < liveW15E sE4, v (liveE4 i) = F.testBit i) (h58 : v 1558 = false) :
    (PortalAnd.digits 1558 pendingPairsE4).any v = decide (1 ≤ F / 2 ^ (lowsE4 - 1)) := by
  simp only [PortalAnd.digits, List.any_cons, h58, Bool.false_or]
  have hlen : (pendingPairsE4.map Prod.fst).length = 30 := by decide
  have htab : ∀ k : Fin 30, (pendingPairsE4.map Prod.fst).getD k.val 0 = liveE4 (6 + k.val) := by decide +kernel
  have hval := EnterProof.value_of_bits (pendingPairsE4.map Prod.fst) v (F / 2 ^ (lowsE4 - 1)) (by
    intro i hi; rw [hlen] at hi
    have hlw : liveW15E sE4 = 36 := by decide
    rw [htab ⟨i, hi⟩, hbits (6 + i) (by omega), Nat.testBit_div_two_pow, Nat.add_comm]; rfl)
  have hlt : F / 2 ^ (lowsE4 - 1) < 2 ^ (pendingPairsE4.map Prod.fst).length := by
    rw [hlen]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← Nat.pow_add, show 30 + (lowsE4 - 1) = liveW15E sE4 by decide]
    exact hF
  rw [Nat.mod_eq_of_lt hlt] at hval; rw [LeaveCompanion.any_positive, hval]
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)

attribute [local irreducible] run

/-! ### Section 2: `lowCloseE4_result`, `beforeStoreE4_result` & `wholeE4_h31_result` -/

theorem lowCloseE4_result (s v : State) (m : List Bool) (G sign : Bool)
    (sum mag : Nat) (previous : s.basis (sE4 + 30) = G)
    (hist : ∀ q ∈ history15E e4, v.basis q = !s.basis q)
    (signed : v.basis (e015E sE4 + 5) = sign)
    (words : ∀ i : Fin lowsE4,
      v.basis (a015E sE4 - 1 + i.val) = sum.testBit (sbE4 + i.val) ∧
      v.basis (b015E sE4 - 1 + i.val) = mag.testBit (sbE4 + i.val)) :
    let out := run (GateMirror.forward leaveLowCloseE4) m v
    out.phase = v.phase ∧ (∀ q ∈ history15E e4, out.basis q = s.basis q) ∧
    (∀ i : Fin lowsE4,
      let pos := sum.testBit (sbE4 + i.val)
      let neg := mag.testBit (sbE4 + i.val) ^^ sign
      out.basis (a015E sE4 - 1 + i.val) = (if G then neg else pos) ∧
      out.basis (b015E sE4 - 1 + i.val) = (if G then pos else neg)) ∧
    ∀ q, q ∉ RailPair.sites lowE4 → q ∉ history15E e4 → out.basis q = v.basis q := by
  have hnd : (history15E e4).Nodup := List.Nodup.map (fun _ _ e => Nat.add_left_cancel e) List.nodup_range
  have act := RailPair.store_run (sE4 + 30) (e015E sE4 + 5) lowE4 [] pendingE4_geo.2.2.2.1
    ⟨v.phase, fun q => if q ∈ history15E e4 then !v.basis q else v.basis q⟩
    (m.drop (measurementCount (notRegister (history15E e4)))) (by simp)
  have inHist : (sE4 + 30 : Wire) ∈ history15E e4 := List.mem_map.mpr ⟨14, List.mem_range.mpr (by decide), rfl⟩
  have hh : history15E e4 = (List.range 15).map (441 + ·) := by decide
  have notHist (q : Nat) (hq : q < 441 ∨ 455 < q) : (q : Wire) ∉ history15E e4 := by
    rw [hh]; intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi; unfold Wire at *; omega
  have sep : ∀ a ∈ history15E e4, a ∉ RailPair.sites lowE4 := by
    rw [hh]; intro a ha hm; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha; rw [List.mem_range] at hi
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hm; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have ⟨ha0, hb0, hlo⟩ : a015E sE4 = 493 ∧ b015E sE4 = 823 ∧ lowsE4 = 7 := by decide
    rcases hq with e | e <;> (unfold Wire at *; omega)
  dsimp only
  rw [lowCloseE4_parts, run_append, run_take, notRegister_correct _ hnd]
  refine ⟨act.1, ?_, ?_, fun q lo hn => (act.2.1 q lo (by simp [RailPair.sites])).trans (if_neg hn)⟩
  · intro q hq; rw [act.2.1 q (sep q hq) (by simp [RailPair.sites])]; dsimp only; rw [if_pos hq, hist q hq, Bool.not_not]
  · intro i
    have mem : (a015E sE4 - 1 + i.val, b015E sE4 - 1 + i.val) ∈ lowE4 :=
      List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    have l := act.2.2.2 _ mem
    have ⟨hn1, hn2, hn3, hn4⟩ : e015E sE4 + 5 = 1615 ∧ a015E sE4 = 493 ∧ b015E sE4 = 823 ∧ lowsE4 = 7 := by decide
    have hi7 : i.val < 7 := hn4 ▸ i.isLt
    have hnh1 : (e015E sE4 + 5 : Wire) ∉ history15E e4 := notHist _ (by omega)
    have hnh2 : (a015E sE4 - 1 + i.val : Wire) ∉ history15E e4 := notHist _ (by omega)
    have hnh3 : (b015E sE4 - 1 + i.val : Wire) ∉ history15E e4 := notHist _ (by omega)
    simp only [if_pos inHist, hist _ inHist, Bool.not_not, previous, if_neg hnh1, signed, if_neg hnh2, if_neg hnh3, (words i).1, (words i).2] at l
    exact l

private theorem run_borrowG4_E4 (mm : List Bool) (c : State) (h57 : c.basis 1557 = false) (h58 : c.basis 1558 = false) :
    run borrowG4_E4 mm c = ⟨c.phase, writeBit (writeBit c.basis 1557 (!c.basis (a015E sE4 - 1))) 1558
      (c.basis (b015E sE4 - 1) && !c.basis (a015E sE4 - 1))⟩ := by
  have ha0 : a015E sE4 - 1 = 492 ∧ b015E sE4 - 1 = 822 := by decide
  unfold borrowG4_E4; rw [ha0.1, ha0.2]
  have hrun : ∀ (st : State) (t : List Bool),
      run [.CX 492 1557, .X 1557, .CCX 822 1557 1558] t st =
        ⟨st.phase, writeBit (writeBit st.basis 1557 (!(st.basis 1557 ^^ st.basis 492))) 1558
          (st.basis 1558 ^^ (st.basis 822 && !(st.basis 1557 ^^ st.basis 492)))⟩ := by
    intro st t
    rw [show ([.CX 492 1557, .X 1557, .CCX 822 1557 1558] : Program) = [.CX 492 1557] ++ ([.X 1557] ++ [.CCX 822 1557 1558]) from rfl,
      run_append, run_append, run_cx15E, run_x15E, run_ccx15E]
    apply State.extensionality; · rfl
    · funext q; simp only [writeBit]
      by_cases h1 : q = 1558; · subst h1; simp [Function.update]
      by_cases h2 : q = 1557; · subst h2; simp [Function.update]
      simp [Function.update, h1, h2]
  rw [hrun, h57, h58]; simp only [Bool.false_xor]

attribute [local irreducible] SkywalkNat.step barrel15E coreE4_h31Prog entryLeave15E in
theorem beforeStoreE4_result (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs15E e4 s z g0 s0) (nextSmall : Shadow7.SmallIfFar 31 10 (step^[15] z)) :
    let u := LeaveJ7.Admission.flags z g0 s0
    let a := step^[15] z
    let sign := PortalValues.negative u.2 a.u
    let mag := a.u - sign.toNat
    let nf := decide (far 31 10 a)
    let c := run coreE4_h31Prog m s
    let f := run fullProgE4 m s
    let out := run beforeStoreE4 m s
    out.phase = s.phase ∧ out.basis 1556 = false ∧ out.basis 1557 = nf ∧
    out.basis 1558 = (nf && decide (2 ^ 31 ≤ a.u)) ∧
    regValue smallME4 out.basis = (mag / 2 ^ (sbE4 + 1)) % 2 ^ (lowsE4 - 1) ∧
    (∀ i < wp15E sE4 + 15, out.basis (liveE4 i) = (TrueMiddle15E.F e4 z).testBit i) ∧
    out.basis (e015E sE4 + 5) = sign ∧
    (∀ q ∈ history15E e4, out.basis q = !s.basis q) ∧
    (∀ i : Fin lowsE4,
      out.basis (a015E sE4 - 1 + i.val) = (a.u + a.v).testBit (sbE4 + i.val) ∧
      out.basis (b015E sE4 - 1 + i.val) = mag.testBit (sbE4 + i.val)) ∧
    (∀ q, q ≠ 1556 → q ≠ 1557 → q ≠ 1558 → out.basis q = f.basis q) ∧
    (∀ q, q ≠ 1557 → q ≠ 1558 → q ∉ smallME4 → f.basis q = c.basis q) := by
  have ⟨ha0, hb0, he0, hwp, hlw, hlo, hsE, hsb, hst4⟩ : a015E sE4 = 493 ∧ b015E sE4 = 823 ∧ e015E sE4 = 1610 ∧ wp15E sE4 = 37 ∧ liveW15E sE4 = 36 ∧ lowsE4 = 7 ∧ sE4 = 425 ∧ sbE4 = 36 ∧ start15E e4 = 425 := by decide
  let u := LeaveJ7.Admission.flags z g0 s0
  have hc := coreE4_h31_result s m z g0 s0 h
  have hfront := entry15E_core e4 s m z u.1 u.2 ⟨h.farSmall, h.endSmall⟩ h.ready h.fresh h.scratch h.temp
    (Shadow.far sbE4 15 z ∧ LeaveShadowRails.farKey sbE4 z = 0)
    (glueBound15E e4 z u.2 ⟨h.farSmall, h.endSmall⟩)
    (recordedFlag15E e4 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record h.far h.side)
  have hpar := entry15E_parity e4 s m
  have htr := LeaveRestoreTruth.truth_shadow7 sbE4 z h.farSmall u.2
  have hrest := LeaveRestoreTruth.restored_shadow7 sbE4 (lowsE4 - 1) z h.endSmall u.2
  dsimp only at hc hfront htr hrest
  let c := run coreE4_h31Prog m s
  let m1 := m.drop (measurementCount coreE4_h31Prog)
  let a := step^[15] z
  let sign := PortalValues.negative u.2 a.u
  let mag := a.u - sign.toNat
  let nf := decide (far 31 10 a)
  let nside := nf && decide (2 ^ 31 ≤ a.u)
  have ndM : [a015E sE4 - 1, b015E sE4 - 1, (1557 : Wire), 1558].Nodup := by decide
  let cb : State := ⟨c.phase, writeBit (writeBit c.basis 1557 (!c.basis (a015E sE4 - 1))) 1558
    (c.basis (b015E sE4 - 1) && !c.basis (a015E sE4 - 1))⟩
  have hcb_run (mm : List Bool) : run borrowG4_E4 mm c = cb :=
    run_borrowG4_E4 mm c hc.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.1
  have hcb_keep (q : Wire) (h7 : q ≠ 1557) (h8 : q ≠ 1558) : cb.basis q = c.basis q := by
    simp only [cb, writeBit, Function.update_of_ne h8, Function.update_of_ne h7]
  let f := run fullProgE4 m s
  have hf_eq : f = run (Companion.restore smallAE4 smallME4 smallCE4 1556 1558) m1 cb := by
    have hmc : measurementCount borrowG4_E4 = 0 := rfl
    simp only [f, fullProgE4, run_append, run_take, c, m1, hcb_run, hmc, List.drop_zero]
  have hsc : ∀ q ∈ smallCE4, cb.basis q = false := by
    intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rw [hcb_keep _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
    exact hc.2.2.2.1 _ (by unfold lowsE4 at *; omega) (by unfold lowsE4 at *; omega)
  have hsm0 : regValue smallME4 cb.basis = 0 := by
    apply (regValue_zero _ _).mpr; intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rw [hcb_keep _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
    have hb4 : b015E (start15E e4) = 823 := by decide
    exact (regValue_zero _ _).mp hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), by unfold Wire at *; omega⟩)
  have hcomp := Companion.write smallAE4 smallME4 smallCE4 1556 1558 pendingE4_geo.2.2.1 cb m1 hsc hsm0
  rw [← hf_eq] at hcomp
  have hf_keep (q : Wire) (h7 : q ≠ 1557) (h8 : q ≠ 1558) (hm : q ∉ smallME4) : f.basis q = c.basis q :=
    (hcomp.2.1 q hm).trans (hcb_keep q h7 h8)
  have hsmA : regValue smallAE4 cb.basis = ((a.u + a.v) / 2 ^ (sbE4 + 1)) % 2 ^ (lowsE4 - 1) := by
    have hv := EnterProof.value_of_bits smallAE4 cb.basis ((a.u + a.v) / 2 ^ (sbE4 + 1)) (by
      intro i hi; rw [show smallAE4.length = lowsE4 - 1 by decide] at hi
      have hget : smallAE4.getD i 0 = liveE4 (i + 1) := by
        simp only [smallAE4, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some, liveE4, if_pos (by omega : i + 1 < lowsE4)]
        unfold Wire at *; omega
      rw [hget, hcb_keep _ (by unfold liveE4; rw [if_pos (by omega)]; unfold Wire at *; omega)
        (by unfold liveE4; rw [if_pos (by omega)]; unfold Wire at *; omega)]
      have hbit := hc.2.1 (i + 1) (by omega)
      rw [hbit, TrueMiddle15E.F, HighBankSum.total, show sb15E (start15E e4) = sbE4 by decide,
        Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]; congr 1)
    simpa [smallAE4] using hv
  have h1556_c : c.basis 1556 = decide (2 ^ sbE4 ≤ mag) := by
    rw [hc.2.2.2.2.2.2.2.2.2.1, show entryLeave15E sE4 = entryLeave15E (start15E e4) by rw [hst4, hsE], hfront.2.2.2.1]
    dsimp only [mag, sign, a]; rw [htr.1]
    simpa only [Bool.or_eq_decide, decide_eq_true_eq] using htr.2.1
  have hborrow_cb : (cb.basis 1558).toNat = upperBorrow (2 ^ sbE4) a.u a.v sign.toNat := by
    simp only [cb, writeBit, Function.update_self]
    have ha_bit : c.basis (a015E sE4 - 1) = ((a.u + a.v) / 2 ^ sbE4).testBit 0 := by
      have h0 := hc.2.1 0 (by omega)
      simpa only [liveE4, if_pos (by decide : 0 < lowsE4), Nat.add_zero, TrueMiddle15E.F, HighBankSum.total,
        show sb15E (start15E e4) = sbE4 by decide] using h0
    have hb_bit : c.basis (b015E sE4 - 1) = (mag / 2 ^ sbE4).testBit 0 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [ha_bit, hb_bit]
    exact LeaveCompanion.borrowBit (2 ^ sbE4) a.u a.v sign.toNat (Nat.two_pow_pos _)
  have hsmM_val : regValue smallME4 f.basis = (mag / 2 ^ (sbE4 + 1)) % 2 ^ (lowsE4 - 1) := by
    rw [hcomp.2.2, show smallME4.length = lowsE4 - 1 by decide, hsmA, hborrow_cb]
    simp only [copyValue, hcb_keep 1556 (by decide) (by decide), h1556_c, decide_eq_true_eq]
    exact hrest
  have notInSmallM (q : Wire) (hq : q < 823 ∨ 829 ≤ q) : q ∉ smallME4 := by
    intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi; unfold start15E lowsE4 b015E sE4 sb15E Wire at *; omega
  let stU : State := ⟨f.phase, writeBit (writeBit f.basis 1557 false) 1558 false⟩
  have hu_run (mm : List Bool) : run (releaseMaskP15E e4) mm f = stU := by
    have f57 : f.basis 1557 = !f.basis (a015E sE4 - 1) := by
      rw [hcomp.2.1 1557 (notInSmallM _ (by decide)), hf_keep _ (by decide) (by decide) (notInSmallM _ (by decide))]
      simp only [cb, writeBit, Function.update_of_ne (by decide : (1557 : Wire) ≠ 1558), Function.update_self]
    have f58 : f.basis 1558 = (f.basis (b015E sE4 - 1) && f.basis 1557) := by
      rw [hcomp.2.1 1558 (notInSmallM _ (by decide)), hcomp.2.1 1557 (notInSmallM _ (by decide)),
        hf_keep _ (by decide) (by decide) (notInSmallM _ (by decide))]
      simp only [cb, writeBit, Function.update_self, Function.update_of_ne (by decide : (1557 : Wire) ≠ 1558)]
    exact LeaveCompanion.mask_close (a015E sE4 - 1) (b015E sE4 - 1) 1557 1558 f mm ndM f57 f58
  have hu_keep (q : Wire) (h7 : q ≠ 1557) (h8 : q ≠ 1558) : stU.basis q = f.basis q := by
    simp only [stU, writeBit, Function.update_of_ne h8, Function.update_of_ne h7]
  have h1556_u : stU.basis 1556 = decide (2 ^ sbE4 ≤ mag) :=
    (hu_keep 1556 (by decide) (by decide)).trans ((hf_keep 1556 (by decide) (by decide) (notInSmallM _ (by decide))).trans h1556_c)
  have hlive_away : ∀ i < wp15E sE4 + 15, liveE4 i ∉ smallME4 ∧ liveE4 i ≠ 1557 ∧ liveE4 i ≠ 1558 ∧ liveE4 i ≠ 1556 := by
    intro i hi
    have htab : ∀ k : Fin (wp15E sE4 + 15),
        liveE4 k.val ∉ smallME4 ∧ liveE4 k.val ≠ 1557 ∧ liveE4 k.val ≠ 1558 ∧ liveE4 k.val ≠ 1556 := by decide +kernel
    exact htab ⟨i, hi⟩
  have hp_clean : ∀ p ∈ pendingPairsE4, stU.basis p.2 = false := fun ⟨p1, p2⟩ hp => by
    have hpr := pendingE4_geo.2.2.2.2.1 ⟨p1, p2⟩ hp
    change 1559 ≤ (p2 : Nat) ∧ (p2 : Nat) ≤ 1597 at hpr
    rw [hu_keep p2 (by unfold Wire at *; omega) (by unfold Wire at *; omega),
      hf_keep p2 (by unfold Wire at *; omega) (by unfold Wire at *; omega) (notInSmallM p2 (by unfold Wire at *; omega))]
    exact hc.2.2.2.1 p2 hpr.1 hpr.2
  have hu57 : stU.basis 1557 = false := by simp [stU, writeBit]
  have hu58 : stU.basis 1558 = false := by simp [stU, writeBit]
  have hst1 (tp : List Bool) : run (latch true none 1557 1558 pendingPairsE4) tp stU =
      ⟨stU.phase, writeBit stU.basis 1557 nf⟩ := by
    have hr := PortalAnd.run_latch true none 1557 1558 pendingPairsE4 pendingE4_geo.1 (by simp) stU tp hp_clean
    simp only [PortalAnd.active, Option.elim_none, Bool.true_and] at hr
    have hval : (PortalAnd.digits 1558 pendingPairsE4).any stU.basis = nf := by
      rw [pendingE4_eval stU.basis (TrueMiddle15E.F e4 z) h.fit (fun i hi => by
        have ha := hlive_away i (by omega)
        rw [hu_keep _ ha.2.1 ha.2.2.1, hf_keep _ ha.2.1 ha.2.2.1 ha.1]; exact hc.2.1 i (by omega)) hu58]
      exact decide_eq_decide.mpr (pendingE4_far z)
    rw [hr, hu57, hval, Bool.false_xor]
  let b1 := writeBit stU.basis 1557 nf
  have hside : (stU.basis 1556 && nf) = nside := by
    rw [h1556_u]
    by_cases hf : far 31 10 a
    · simp only [nf, nside, decide_eq_true hf, Bool.and_true, Bool.true_and]
      exact decide_eq_decide.mpr (nextFlagE4_orientation a sign.toNat (by cases sign <;> decide) nextSmall hf)
    · simp only [nf, nside, decide_eq_false hf, Bool.and_false, Bool.false_and]
  let b2 := writeBit b1 1558 nside
  have hst2 (tp : List Bool) : run [.CCX 1556 1557 1558] tp ⟨stU.phase, b1⟩ = ⟨stU.phase, b2⟩ := by
    rw [run_ccx15E]
    simp only [writeBit, b1, b2, Function.update_of_ne (by decide : (1556 : Wire) ≠ 1557),
      Function.update_self, Function.update_of_ne (by decide : (1558 : Wire) ≠ 1557), hu58, Bool.false_xor, hside]
  have hcf_clean : ∀ p ∈ clearFlagPairsE4, b2 p.2 = false := fun ⟨p1, p2⟩ hp => by
    have hr := pendingE4_geo.2.2.2.2.2.1 ⟨p1, p2⟩ hp
    change 1559 ≤ (p2 : Nat) ∧ (p2 : Nat) ≤ 1597 at hr
    simp only [b2, b1, writeBit]; rw [Function.update_of_ne (show p2 ≠ 1558 by unfold Wire at *; omega),
      Function.update_of_ne (show p2 ≠ 1557 by unfold Wire at *; omega)]
    rw [hu_keep p2 (by unfold Wire at *; omega) (by unfold Wire at *; omega),
      hf_keep p2 (by unfold Wire at *; omega) (by unfold Wire at *; omega) (notInSmallM p2 (by unfold Wire at *; omega))]
    exact hc.2.2.2.1 p2 hr.1 hr.2
  have hb2_keep (q : Wire) (h7 : q ≠ 1557) (h8 : q ≠ 1558) : b2 q = stU.basis q := by
    simp only [b2, b1, writeBit, Function.update_of_ne h8, Function.update_of_ne h7]
  have hst3 (tp : List Bool) : run (latch true none 1556 1558 (clearFlagPairsE4.take smallME4.length)) tp ⟨stU.phase, b2⟩ =
      ⟨stU.phase, writeBit b2 1556 false⟩ := by
    have htwo : 2 * 2 ^ sbE4 = 2 ^ (sbE4 + 1) := by rw [Nat.pow_succ]; exact Nat.mul_comm _ _
    have hlen : smallME4.length = lowsE4 - 1 := rfl
    have hbot : b2 (b015E sE4 - 1) = decide (2 ^ sbE4 ≤ mag % (2 * 2 ^ sbE4)) := by
      rw [hb2_keep _ (by decide) (by decide), hu_keep _ (by decide) (by decide),
        hf_keep _ (by decide) (by decide) (notInSmallM _ (by decide)),
        hc.2.2.2.2.2.2.2.2.2.2.2.2.1, LeaveCompanion.thresholdBit _ _ (Nat.two_pow_pos _)]
    have hup : regValue smallME4 b2 = (mag / (2 * 2 ^ sbE4)) % 2 ^ smallME4.length := by
      have hreg : regValue smallME4 b2 = regValue smallME4 f.basis :=
        (regValue_eq_iff _ _ _).mpr (fun q hq' => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'; rw [List.mem_range] at hi
          exact (hb2_keep _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)).trans
            (hu_keep _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)))
      rw [hreg, hsmM_val, htwo, hlen]
    have h57b : b2 1557 = nf := by simp only [b2, b1, writeBit, Function.update_of_ne (by decide : (1557 : Wire) ≠ 1558), Function.update_self]
    have h56b : b2 1556 = decide (2 ^ sbE4 ≤ mag) := (hb2_keep 1556 (by decide) (by decide)).trans h1556_u
    have h58b : b2 1558 = (b2 1556 && b2 1557) := by
      rw [show b2 1558 = nside by simp only [b2, writeBit, Function.update_self], h56b, h57b, ← h1556_u, hside]
    have hnear : b2 1557 = false → mag < (2 * 2 ^ sbE4) * 2 ^ (smallME4.length - 1) := fun hf' =>
      nextFlagE4_boundNear a sign.toNat (by rw [h57b] at hf'; exact of_decide_eq_false hf')
    exact StairPacket.shorten_flag_latch 1556 1558 1557 (b015E sE4 - 1) smallME4 clearFlagPairsE4
      ⟨stU.phase, b2⟩ tp (2 ^ sbE4) mag (Nat.two_pow_pos _) (by decide)
      pendingE4_geo.2.1 clearFlagE4_digits hcf_clean hnear h56b h58b hbot hup
  have hout_eq : run beforeStoreE4 m s = ⟨stU.phase, writeBit b2 1556 false⟩ := by
    rw [beforeStoreE4, run_append, run_take, run_append, run_take, hu_run,
      storeMappedE4_parts, run_append, run_take, run_append, run_take, hst1, hst2, hst3]
  have hframe (q : Wire) (h6 : q ≠ 1556) (h7 : q ≠ 1557) (h8 : q ≠ 1558) :
      (run beforeStoreE4 m s).basis q = f.basis q := by
    rw [hout_eq]; simp only [writeBit, b2, b1, Function.update_of_ne h6, Function.update_of_ne h8, Function.update_of_ne h7, hu_keep q h7 h8]
  have hhist_away : ∀ i < 15, HighBankBarrel.outside (bankW15E sE4) (wp15E sE4 + 15) (sE4 + 16 + i) ∧
      (∀ r ∈ columnsE4, (sE4 + 16 + i : Wire) ≠ r.shadow ∧ (sE4 + 16 + i : Wire) ≠ r.tube) := fun i hi => by
    have ht1 : ∀ (k : Fin 15) (t : Fin (wp15E sE4 + 15)), bankW15E sE4 t.val ≠ sE4 + 16 + k.val := by decide +kernel
    have ht2 : ∀ (k : Fin 15) (t : Fin 17), (sE4 + 16 + k.val : Wire) ≠ a015E sE4 - 1 + t.val ∧ (sE4 + 16 + k.val : Wire) ≠ bankW15E sE4 t.val := by decide +kernel
    refine ⟨fun t ht e => ht1 ⟨i, hi⟩ ⟨t, ht⟩ e.symm, fun r hr => ?_⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht; exact ht2 ⟨i, hi⟩ ⟨t, ht⟩
  dsimp only
  refine ⟨by rw [hout_eq, show stU.phase = f.phase from rfl, hcomp.1, hc.1],
    by rw [hout_eq]; simp only [writeBit, Function.update_self],
    by rw [hout_eq]; simp only [writeBit, b2, b1, Function.update_of_ne (by decide : (1557 : Wire) ≠ 1556),
      Function.update_of_ne (by decide : (1557 : Wire) ≠ 1558), Function.update_self]; rfl,
    by rw [hout_eq]; simp only [writeBit, b2, Function.update_of_ne (by decide : (1558 : Wire) ≠ 1556), Function.update_self]; rfl,
    ?_, ?_, ?_, ?_, ?_, hframe, hf_keep⟩
  · exact ((regValue_eq_iff smallME4 _ f.basis).mpr (fun q hq => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
      exact hframe _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega))).trans hsmM_val
  · intro i hi
    have ha := hlive_away i hi
    exact (hframe _ ha.2.2.2 ha.2.1 ha.2.2.1).trans ((hf_keep _ ha.2.1 ha.2.2.1 ha.1).trans (hc.2.1 i hi))
  · rw [hframe _ (by decide) (by decide) (by decide),
      hf_keep _ (by decide) (by decide) (notInSmallM _ (by decide)), hc.2.2.2.2.2.2.1,
      show entryLeave15E sE4 = entryLeave15E (start15E e4) by rw [hst4, hsE],
      show e015E sE4 = e015E (start15E e4) by rw [hst4, hsE], hfront.2.2.1, show sb15E (start15E e4) = sbE4 by decide, ← htr.1]
  · intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rw [show start15E e4 = sE4 by rw [hst4, hsE]]
    rw [hframe _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega),
      hf_keep _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (notInSmallM _ (by unfold Wire at *; omega))]
    have ha := hhist_away i hi
    rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by omega) (by omega) (by omega) (by omega) ha.1 ha.2,
      show sE4 = start15E e4 by rw [hst4, hsE]]
    have hp := congrArg (fun l => l[i]?) hpar
    simp only [parityBits15E, oddRead15E, ports15E, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.some.injEq] at hp
    exact hp
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [Nat.add_zero]
      have ha0_c := hc.2.1 0 (by omega)
      simp only [liveE4, if_pos (by decide : 0 < lowsE4), Nat.add_zero, TrueMiddle15E.F, HighBankSum.total,
        show sb15E (start15E e4) = sbE4 by decide, Nat.testBit_div_two_pow, Nat.zero_add] at ha0_c
      exact ⟨by rw [hframe _ (by decide) (by decide) (by decide),
            hf_keep _ (by decide) (by decide) (notInSmallM _ (by decide)), ha0_c],
        by rw [hframe _ (by decide) (by decide) (by decide),
            hf_keep _ (by decide) (by decide) (notInSmallM _ (by decide)),
            hc.2.2.2.2.2.2.2.2.2.2.2.2.1, Nat.testBit_div_two_pow, Nat.zero_add]⟩
    | succ k =>
      have hk' : k < lowsE4 - 1 := by omega
      rw [show a015E sE4 - 1 + (k + 1) = a015E sE4 + k by omega,
        show b015E sE4 - 1 + (k + 1) = b015E sE4 + k by omega,
        show sbE4 + (k + 1) = k + (sbE4 + 1) by omega]
      constructor
      · have hp := hc.2.1 (k + 1) (by omega)
        unfold liveE4 TrueMiddle15E.F HighBankSum.total at hp
        rw [if_pos (by omega : k + 1 < lowsE4), show a015E sE4 - 1 + (k + 1) = a015E sE4 + k by omega,
          show sb15E (start15E e4) = sbE4 by decide, Nat.testBit_div_two_pow] at hp
        rw [hframe _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega),
          hf_keep _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (notInSmallM _ (by unfold Wire at *; omega)), hp]
        congr 1
      · have hbr := HighBankAdjust.bit_read smallME4 k (run beforeStoreE4 m s).basis (by simp [smallME4]; exact hk')
        have hsmk : smallME4.getD k 0 = b015E sE4 + k := by simp only [smallME4, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk', Option.map_some, Option.getD_some]
        rw [hsmk] at hbr
        have hreg : regValue smallME4 (run beforeStoreE4 m s).basis = (mag / 2 ^ (sbE4 + 1)) % 2 ^ (lowsE4 - 1) :=
          ((regValue_eq_iff smallME4 _ f.basis).mpr (fun q hq => by
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
            exact hframe _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega))).trans hsmM_val
        rw [hreg, Nat.testBit_mod_two_pow, decide_eq_true hk', Bool.true_and, Nat.testBit_div_two_pow] at hbr
        exact hbr

attribute [local irreducible] SkywalkNat.step barrel15E coreE4_h31Prog fullProgE4 beforeStoreE4 storeMappedE4 leaveUnredE4_h31 entryLeave15E leaveStoreMappedE4 in
theorem wholeE4_h31_result (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs15E e4 s z g0 s0) (nextSmall : Shadow7.SmallIfFar 31 10 (step^[15] z))
    (xs : List (Bool × Bool)) (len : xs.length = 15)
    (historyOK : far sbE4 15 z → StairArchiveTrace.chain (decide (2 ^ sbE4 ≤ z.u)) xs)
    (first : far sbE4 15 z → decide (2 ^ sbE4 ≤ z.u) = false →
      ∀ i (hi : i < xs.length), i ≤ wait 15 z.u → xs[i].2 = decide (i = wait 15 z.u))
    (saved : ∀ i < 5, s.basis (swaps15E e4 i) = (xs.getD i (false, false)).2) :
    let u := LeaveJ7.Admission.flags z g0 s0
    let a := step^[15] z
    let sign := PortalValues.negative u.2 a.u
    let mag := a.u - sign.toNat
    let nf := decide (far 31 10 a)
    let active := decide (far sbE4 15 z)
    let uf := decide (2 ^ sbE4 ≤ z.u)
    let v := run storeMappedE4 m s
    let out := run leaveUnredE4_h31 m s
    out.phase = s.phase ∧
    out.basis (nextE0E4 + 3) = nf ∧
    out.basis (nextE0E4 + 4) = (nf && decide (2 ^ 31 ≤ a.u)) ∧
    out.basis (nextE0E4 + 5) = sign ∧
    out.basis (nextE0E4 + 6) = active ∧
    out.basis (nextE0E4 + 7) = (active && StairArchiveTrace.afterFlags uf (xs.take 5)) ∧
    out.basis (nextE0E4 + 8) = (active && HighBankSum.crossBit (TrueMiddle15E.d e4 z)) ∧
    (∀ q ∈ history15E e4, out.basis q = s.basis q) ∧
    (∀ i : Fin lowsE4,
      let pos := (a.u + a.v).testBit (sbE4 + i.val)
      let neg := mag.testBit (sbE4 + i.val) ^^ sign
      out.basis (a015E sE4 - 1 + i.val) = (if u.1 then neg else pos) ∧
      out.basis (b015E sE4 - 1 + i.val) = (if u.1 then pos else neg)) ∧
    (∀ i : Fin (nextWpE4 - 2),
      out.basis (b015E sE4 + lowsE4 - 1 + i.val) = (a.u + a.v).testBit (sbE4 + lowsE4 + i.val)) ∧
    (∀ q, out.basis q = writeBit v.basis (e015E sE4 + 4) false (LeaveRelocation.source movesE4 q)) := by
  have ⟨ha0, hb0, he0, hwp, hlw, hlo, hsE, hsb, hst4⟩ : a015E sE4 = 493 ∧ b015E sE4 = 823 ∧ e015E sE4 = 1610 ∧ wp15E sE4 = 37 ∧ liveW15E sE4 = 36 ∧ lowsE4 = 7 ∧ sE4 = 425 ∧ sbE4 = 36 ∧ start15E e4 = 425 := by decide
  have hc := coreE4_h31_result s m z g0 s0 h
  have hbs := beforeStoreE4_result s m z g0 s0 h nextSmall
  have hmt := movesE4_targets
  let u := LeaveJ7.Admission.flags z g0 s0
  have hprev : s.basis (sE4 + 30) = u.1 := by
    have hr := h.ready.2.2.1
    have hp : sE4 + 30 = windowNet15E e4 (IntegerPacket.ports (shape15E e4) 15).previous := by decide
    dsimp only [u]; rw [hp]; cases hgu : (LeaveJ7.Admission.flags z g0 s0).1 <;> simpa [hgu] using hr
  have hlc := lowCloseE4_result s (run beforeStoreE4 m s) (m.drop (measurementCount beforeStoreE4))
    u.1 (PortalValues.negative u.2 (step^[15] z).u) ((step^[15] z).u + (step^[15] z).v)
    ((step^[15] z).u - (PortalValues.negative u.2 (step^[15] z).u).toNat)
    hprev hbs.2.2.2.2.2.2.2.1 hbs.2.2.2.2.2.2.1 hbs.2.2.2.2.2.2.2.2.1
  dsimp only at hc hbs hlc
  let v := run storeMappedE4 m s
  have hv_eq : v = run (GateMirror.forward leaveLowCloseE4) (m.drop (measurementCount beforeStoreE4))
      (run beforeStoreE4 m s) := by simp only [v, storeMappedE4, run_append, run_take]
  have notLow (q : Wire) (hq : (q < 492 ∨ 499 ≤ q) ∧ (q < 822 ∨ 829 ≤ q)) : q ∉ RailPair.sites lowE4 := by
    intro hm; obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hm; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    rw [List.mem_range] at hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl <;> (unfold lowsE4 a015E b015E sE4 sb15E Wire at *; omega)
  have notHist (q : Wire) (hq : q < 441 ∨ 455 < q) : q ∉ history15E e4 := by
    intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi; unfold Wire at *; omega
  have notSM (q : Wire) (hq : q < 823 ∨ 829 ≤ q) : q ∉ smallME4 := by
    intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi; unfold start15E lowsE4 b015E sE4 sb15E Wire at *; omega
  have hv_bs (q : Wire) (hl : (q < 492 ∨ 499 ≤ q) ∧ (q < 822 ∨ 829 ≤ q))
      (hh : q < 441 ∨ 455 < q) : v.basis q = (run beforeStoreE4 m s).basis q := by
    rw [hv_eq]; exact hlc.2.2.2 q (notLow q hl) (notHist q hh)
  have hv_c (q : Wire) (h6 : q ≠ 1556) (h7 : q ≠ 1557) (h8 : q ≠ 1558)
      (hl : (q < 492 ∨ 499 ≤ q) ∧ (q < 822 ∨ 829 ≤ q))
      (hh : q < 441 ∨ 455 < q) : v.basis q = (run coreE4_h31Prog m s).basis q :=
    (hv_bs q hl hh).trans ((hbs.2.2.2.2.2.2.2.2.2.1 q h6 h7 h8).trans (hbs.2.2.2.2.2.2.2.2.2.2 q h7 h8 (notSM q (by unfold Wire at hl ⊢; omega))))
  have hv3 : v.basis (e015E sE4 + 3) = decide (far sbE4 15 z) :=
    (hv_c _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.2.2.2.2.1
  have hv4 : v.basis (e015E sE4 + 4) = (decide (far sbE4 15 z) && decide (2 ^ sbE4 ≤ z.u)) :=
    (hv_c _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.2.2.2.2.2.1
  have hv6 : v.basis (e015E sE4 + 6) = (decide (far sbE4 15 z) && HighBankSum.crossBit (TrueMiddle15E.d e4 z)) :=
    (hv_c _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.2.2.2.2.2.2.2.1
  have hv7 : v.basis (e015E sE4 + 7) = nearby (actualMode sbE4 z) :=
    (hv_c _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hc.2.2.2.2.2.2.2.2.1
  have hv1556 : v.basis 1556 = false := (hv_bs 1556 (by decide) (by decide)).trans hbs.2.1
  have hvp := LeavePendingHistory.pending (decide (far sbE4 15 z)) (decide (2 ^ sbE4 ≤ z.u))
    xs ⟨wait 15 z.u, by have := wait_le 15 z.u; omega⟩ len
    (fun hf => historyOK (of_decide_eq_true hf)) (fun hf hu => first (of_decide_eq_true hf) hu)
  have hk_eq : actualMode sbE4 z =
      ofFlags (decide (far sbE4 15 z)) (decide (2 ^ sbE4 ≤ z.u)) ⟨wait 15 z.u, by have := wait_le 15 z.u; omega⟩ := by
    unfold actualMode farMode; rfl
  rw [← hk_eq] at hvp
  have hv_recs : (closeRecs15E sE4).map v.basis = (xs.take 5).map Prod.snd := by
    have hsw_keep : ∀ r : Fin 5, v.basis (swaps15E e4 r.val) = s.basis (swaps15E e4 r.val) := fun r => by
      have hsw_lit : 1469 ≤ (swaps15E e4 r.val : Nat) ∧ (swaps15E e4 r.val : Nat) ≤ 1473 ∨
          1640 ≤ (swaps15E e4 r.val : Nat) ∧ (swaps15E e4 r.val : Nat) ≤ 1644 := by
        have : ∀ k : Fin 5, (1469 ≤ (swaps15E e4 k.val : Nat) ∧ (swaps15E e4 k.val : Nat) ≤ 1473) ∨
            (1640 ≤ (swaps15E e4 k.val : Nat) ∧ (swaps15E e4 k.val : Nat) ≤ 1644) := by decide +kernel
        exact this r
      have hsw_out : HighBankBarrel.outside (bankW15E sE4) (wp15E sE4 + 15) (swaps15E e4 r.val) ∧
          (∀ col ∈ columnsE4, swaps15E e4 r.val ≠ col.shadow ∧ swaps15E e4 r.val ≠ col.tube) := by
        have ht1 : ∀ (k : Fin 5) (t : Fin (wp15E sE4 + 15)), bankW15E sE4 t.val ≠ swaps15E e4 k.val := by decide +kernel
        have ht2 : ∀ (k : Fin 5) (t : Fin 17), swaps15E e4 k.val ≠ a015E sE4 - 1 + t.val ∧ swaps15E e4 k.val ≠ bankW15E sE4 t.val := by decide +kernel
        refine ⟨fun t ht e => ht1 r ⟨t, ht⟩ e.symm, fun col hcol => ?_⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hcol; rw [List.mem_range] at ht; exact ht2 r ⟨t, ht⟩
      rw [hv_c _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)
        (by unfold Wire at *; omega) (by unfold Wire at *; omega),
        hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)
          (by unfold Wire at *; omega) (by unfold Wire at *; omega) hsw_out.1 hsw_out.2]
      have ⟨ha4, hb4, he4⟩ : a015E (start15E e4) = 493 ∧ b015E (start15E e4) = 823 ∧ e015E (start15E e4) = 1610 := by decide
      exact entry15E_keep e4 _ (by unfold Wire at *; omega) s m
    apply List.ext_getElem
    · simp [closeRecs15E, len]
    · intro r hr1 hr2
      simp only [closeRecs15E, List.length_map, List.length_range] at hr1
      simp only [closeRecs15E, List.getElem_map, List.getElem_range, List.getElem_take]
      have hsig : ∀ k : Fin 5, OB5.sig (sE4 + 14) (sE4 + 1044 + k.val) = swaps15E e4 k.val := by decide +kernel
      rw [hsig ⟨r, hr1⟩, hsw_keep ⟨r, hr1⟩, saved r hr1]
      simp [List.getD_eq_getElem?_getD, show r < xs.length by omega]
  have hval4 : v.basis (e015E sE4 + 4) =
      (v.basis (e015E sE4 + 7) && !HighBankControl.parity v.basis (closeRecs15E sE4)) := by
    rw [hv4, hv7, Shadow7.parity_bits, hv_recs]
    by_cases hf : far sbE4 15 z
    · rw [Shadow7.chain_parity 5 _ xs (historyOK hf)]
      have h2 := hvp.2; rw [decide_eq_true hf] at h2 ⊢
      generalize decide (2 ^ sbE4 ≤ z.u) = a at h2 ⊢
      generalize nearby (actualMode sbE4 z) = b at h2 ⊢
      generalize (xs.take 5).any Prod.snd = c at h2 ⊢
      cases a <;> cases b <;> cases c <;>
        simp only [Bool.true_and, Bool.false_and, Bool.not_true, Bool.not_false] at h2 ⊢ <;>
        first | rfl | exact absurd h2 (by decide)
    · have hn0 : nearby (actualMode sbE4 z) = false := by rw [hvp.1, decide_eq_false hf]; rfl
      rw [decide_eq_false hf, hn0]; rfl
  have hclose : run leaveUnredE4_h31 m s =
      ⟨v.phase, fun q => writeBit v.basis (e015E sE4 + 4) false (LeaveRelocation.source movesE4 q)⟩ := by
    rw [leaveUnredE4_split, run_append, run_take, closeE4_parts, run_append, run_take,
      closeFlag15E, Shadow7.parity_run (e015E sE4 + 7) (e015E sE4 + 4) 1556 (closeRecs15E sE4) v _
        (by decide) (by decide) (by decide)
        pendingE4_geo.2.2.2.2.2.2.1 pendingE4_geo.2.2.2.2.2.2.2.2.1 hv1556 hval4,
      LeaveRelocation.actual _ pendingE4_geo.2.2.2.2.2.2.2.2.2]
  have wb_ne (q : Wire) (hq : q ≠ e015E sE4 + 4) : writeBit v.basis (e015E sE4 + 4) false q = v.basis q := by
    simp [writeBit, Function.update, hq]
  dsimp only
  refine ⟨by rw [hclose, hv_eq, hlc.1, hbs.1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q => by rw [hclose]⟩
  · rw [hclose]; dsimp only; rw [hmt.1, wb_ne _ (by decide), hv_bs _ (by decide) (by decide)]; exact hbs.2.2.1
  · rw [hclose]; dsimp only; rw [hmt.2.1, wb_ne _ (by decide), hv_bs _ (by decide) (by decide)]; exact hbs.2.2.2.1
  · rw [hclose]; dsimp only; rw [hmt.2.2.1, wb_ne _ (by decide), hv_bs _ (by decide) (by decide)]; exact hbs.2.2.2.2.2.2.1
  · rw [hclose]; dsimp only; rw [hmt.2.2.2.1, wb_ne _ (by decide)]; exact hv3
  · rw [hclose]; dsimp only; rw [hmt.2.2.2.2.1, wb_ne _ (by decide), hv7]; exact hvp.1
  · rw [hclose]; dsimp only; rw [hmt.2.2.2.2.2.1, wb_ne _ (by decide)]; exact hv6
  · intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rw [hclose]; dsimp only; rw [show start15E e4 = sE4 by rw [hst4, hsE], hmt.2.2.2.2.2.2.2.2 ⟨i, hi⟩, wb_ne _ (by unfold Wire at *; omega), hv_eq]
    rw [show sE4 = start15E e4 by rw [hst4, hsE]]
    exact hlc.2.1 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  · intro i
    rw [hclose]; dsimp only; rw [(hmt.2.2.2.2.2.2.2.1 i).1, (hmt.2.2.2.2.2.2.2.1 i).2,
      wb_ne _ (by unfold Wire at *; omega), wb_ne _ (by unfold Wire at *; omega), hv_eq]
    exact hlc.2.2.1 i
  · intro i
    rw [hclose]; dsimp only; rw [(hmt.2.2.2.2.2.2.1 i).1]
    have hnw : nextWpE4 = 32 := rfl
    have hidx : lowsE4 + i.val < wp15E sE4 + 15 := by have := i.isLt; omega
    have hbc : bankW15E sE4 (lowsE4 + i.val) ≠ e015E sE4 + 4 ∧
        ((bankW15E sE4 (lowsE4 + i.val) < 492 ∨ 499 ≤ bankW15E sE4 (lowsE4 + i.val)) ∧
         (bankW15E sE4 (lowsE4 + i.val) < 822 ∨ 829 ≤ bankW15E sE4 (lowsE4 + i.val))) ∧
        (bankW15E sE4 (lowsE4 + i.val) < 441 ∨ 455 < bankW15E sE4 (lowsE4 + i.val)) := by
      have ht : ∀ k : Fin (nextWpE4 - 2), bankW15E sE4 (lowsE4 + k.val) ≠ e015E sE4 + 4 ∧
          ((bankW15E sE4 (lowsE4 + k.val) < 492 ∨ 499 ≤ bankW15E sE4 (lowsE4 + k.val)) ∧
           (bankW15E sE4 (lowsE4 + k.val) < 822 ∨ 829 ≤ bankW15E sE4 (lowsE4 + k.val))) ∧
          (bankW15E sE4 (lowsE4 + k.val) < 441 ∨ 455 < bankW15E sE4 (lowsE4 + k.val)) := by decide +kernel
      exact ht i
    rw [wb_ne _ hbc.1, hv_bs _ hbc.2.1 hbc.2.2]
    have hlv := hbs.2.2.2.2.2.1 (lowsE4 + i.val) hidx
    unfold liveE4 TrueMiddle15E.F HighBankSum.total at hlv
    rw [if_neg (by omega), show sb15E (start15E e4) = sbE4 by decide, Nat.testBit_div_two_pow] at hlv
    refine hlv.trans ?_; congr 1; omega

/-! ### Section 3: `afterPartE4_valid` & `leaveE4_h31_pair` -/

private def storePart1MidE4 : List Gate :=
  let L := lowsE4; let top := a015E sE4 + L - 2; let H := liveW15E sE4 - L
  let hi := (List.range H).map fun i => bankW15E sE4 (L + i)
  let seq := fun i => if i = 0 then top else bankW15E sE4 (L + i - 1)
  [.x top] ++ xsG hi ++ chainG (storeW15E sE4) seq [.cx (storeW15E sE4 (H + 1)) 1557, .x 1557] 0 (H + 1) ++
  xsG hi.reverse ++ [.x top]

private def storePart1_E4 : List Gate := [.x 1558] ++ storePart1MidE4 ++ [.x 1558]

private def storePart2_E4 : List Gate :=
  let L := lowsE4; let seq2 := (List.range (L - 1)).map (b015E sE4 - 1 + ·)
  [.x 1558] ++ xsG seq2 ++ chainG (1558 + ·) (b015E sE4 - 1 + ·) [.cx (1558 + (L - 1)) 1556, .x 1556] 0 (L - 1) ++
  xsG seq2.reverse ++ [.x 1558]

private theorem storeMappedE4_split3 :
    leaveStoreMappedE4 = storePart1_E4 ++ ([.make 1556 1557 1558] ++ storePart2_E4) := by
  unfold leaveStoreMappedE4 storePart1_E4 storePart1MidE4 storePart2_E4
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem storePart1_fwdE4 :
    GateMirror.forward storePart1_E4 = [.X 1558] ++ GateMirror.forward storePart1MidE4 ++ [.X 1558] := by
  simp only [storePart1_E4, forward_app]; rfl

private theorem unredE4_checks :
    (lowRestE4 ++ (leaveStoreMappedE4 ++ (leaveLowCloseE4 ++ leaveCloseE4))).all proper = true ∧
    chkMask15E lowRestE4 (1 <<< 1558) (GateMirror.interval (b015E sE4) (lowsE4 - 1) ||| GateMirror.interval 1557 41) = true ∧
    chkMask15E storePart1_E4 (GateMirror.interval 1559 39) (GateMirror.interval 1559 39) = true ∧
    chkMask15E storePart2_E4 0 (GateMirror.interval 1559 39) = true ∧
    (leaveLowCloseE4 ++ leaveCloseE4).all (fun g => match g with | .make _ _ _ => false | _ => true) = true ∧
    storePart1MidE4.all (fun g => decide (GateMirror.target g ≠ 1558)) = true := by
  simp only [lowRestE4, leaveStoreMappedE4, leaveLowCloseE4, leaveCloseE4, storePart1MidE4, List.all_append, addG_all15E, chainG_all15E]
  decide +kernel

private theorem afterPartE4_split4 :
    afterPartE4 = afterHeadE4 ++ (lowRestE4 ++ (leaveStoreMappedE4 ++ (leaveLowCloseE4 ++ leaveCloseE4))) := by
  unfold afterPartE4 afterHeadE4 fixTailE4 lowSign15E leaveLowStoreE4 lowRestE4
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem afterPartKeptE4_split4 :
    afterPartKeptE4 = afterHeadKeptE4 ++ (lowRestE4 ++ (leaveStoreMappedE4 ++ (leaveLowCloseE4 ++ leaveCloseE4))) := by
  unfold afterPartKeptE4 afterHeadKeptE4 fixTailE4 lowSign15E leaveLowStoreE4 lowRestE4
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem full_rel_splitE4 :
    fullProgE4 ++ releaseMaskP15E e4 = coreE4_h31Prog ++ GateMirror.forward lowRestE4 := by
  have h2 : GateMirror.forward lowRestE4 =
      borrowG4_E4 ++ Companion.restore smallAE4 smallME4 smallCE4 1556 1558 ++ releaseMaskP15E e4 := by
    decide +kernel
  unfold fullProgE4; rw [h2]; simp only [List.append_assoc]

private theorem leaveUnredE4_def : leaveUnredE4_h31 = (GateMirror.forward (before15E sE4) ++ barrel15E sE4 false) ++ GateMirror.forward afterPartE4 := rfl

attribute [local irreducible] SkywalkNat.step barrel15E coreE4_h31Prog fullProgE4 beforeStoreE4 storeMappedE4 leaveUnredE4_h31 entryLeave15E leaveStoreMappedE4 in
theorem afterPartE4_valid (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs15E e4 s z g0 s0) (nextSmall : Shadow7.SmallIfFar 31 10 (step^[15] z)) :
    let uB := run (GateMirror.forward (before15E sE4)) m s
    let uA := run (barrel15E sE4 false) (m.drop (measurementCount (GateMirror.forward (before15E sE4)))) uB
    Shadow20.CRTUtil.LeaveSplice.Valid uA afterPartE4 ∧
    Shadow20.CRTUtil.LeaveSplice.Valid uA afterPartKeptE4 ∧
    (∀ t, run (GateMirror.forward afterPartKeptE4) t uA = run (GateMirror.forward afterPartE4) t uA) := by
  let uB := run (GateMirror.forward (before15E sE4)) m s
  let uA := run (barrel15E sE4 false) (m.drop (measurementCount (GateMirror.forward (before15E sE4)))) uB
  obtain ⟨vH, vHK, _, hkeptH⟩ := afterHeadE4_bridge s m z g0 s0 h
  have hcore := coreE4_h31_result s m z g0 s0 h
  have hbs := beforeStoreE4_result s m z g0 s0 h nextSmall
  have hbf_ph := (before15E_valid e4 s z g0 s0 h).2
  obtain ⟨hmid, _, _⟩ := barrel15E_mid_rt e4 s m z g0 s0 h
  have ev := recordedEvents15E e4 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  let xs := SkywalkTrace.trace 15 (SkywalkRails.encode g0 s0 z.u z.v)
  have hwhole (m' : List Bool) := wholeE4_h31_result s m' z g0 s0 h nextSmall xs
    (SkywalkTrace.trace_length _ _) (LeaveJ7.Far.certifiedChain _ _ _ _ ⟨h.farSmall, h.endSmall⟩ h.odd)
    (LeaveJ7.Far.firstSwap _ _ _ _ ⟨h.farSmall, h.endSmall⟩ h.odd) (fun i hi => ev.1 i (by omega))
  dsimp only at hcore hbs
  have hmcH : measurementCount (GateMirror.forward afterHeadKeptE4) = measurementCount (GateMirror.forward afterHeadE4) := by
    decide +kernel
  have hkept_eq : ∀ t, run (GateMirror.forward afterPartKeptE4) t uA = run (GateMirror.forward afterPartE4) t uA := fun t => by
    let tl := lowRestE4 ++ (leaveStoreMappedE4 ++ (leaveLowCloseE4 ++ leaveCloseE4))
    rw [afterPartKeptE4_split4, afterPartE4_split4, forward_app afterHeadKeptE4 tl, forward_app afterHeadE4 tl,
      run_append, run_append, run_take, run_take, hmcH, hkeptH]
  have haf_phase : ∀ t, (run (GateMirror.forward afterPartE4) t uA).phase = uA.phase := fun t => by
    have hP : ∀ t', (run (GateMirror.forward (before15E sE4) ++ barrel15E sE4 false) t' s).phase = s.phase := fun t' => by
      rw [run_append, run_take]
      have hbe : run (GateMirror.forward (before15E sE4)) t' s = uB :=
        state_eq_of_pb15E ((hbf_ph t').trans (hbf_ph m).symm) (run_basis_any15E _ t' m s s rfl)
      rw [hbe]; exact ((hmid _).2).trans (hbf_ph m)
    have hPQ : ∀ t', (run ((GateMirror.forward (before15E sE4) ++ barrel15E sE4 false) ++
        GateMirror.forward afterPartE4) t' s).phase = s.phase := fun t' => by rw [← leaveUnredE4_def]; exact (hwhole t').1
    have hp := phase_step_any15E _ _ s hP hPQ m t
    rwa [show run (GateMirror.forward (before15E sE4) ++ barrel15E sE4 false) m s = uA by simp only [uA, uB, run_append, run_take]] at hp
  let uCore := run (GateMirror.forward afterHeadE4) [] uA
  have huCore_eqK : run (GateMirror.forward afterHeadKeptE4) [] uA = uCore := hkeptH []
  have huCore_basis : uCore.basis = (run coreE4_h31Prog m s).basis := by
    unfold coreE4_h31Prog
    rw [run_append, run_take,
      show run (GateMirror.forward (before15E sE4) ++ barrel15E sE4 false) m s = uA by simp only [uA, uB, run_append, run_take]]
    exact run_basis_any15E _ [] _ uA uA rfl
  have hrA2 := ready_chk15E lowRestE4 uCore (1 <<< 1558)
    (GateMirror.interval (b015E sE4) (lowsE4 - 1) ||| GateMirror.interval 1557 41)
    unredE4_checks.2.1 (fun q hq => by
      rw [Nat.testBit_or, tb_int15E, tb_int15E, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hq
      rw [huCore_basis]
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h8 : b015E sE4 = 823 ∧ b015E (start15E e4) = 823 ∧ lowsE4 = 7 := by decide
        exact (regValue_zero _ _).mp hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.1 q
          (List.mem_map.mpr ⟨q - b015E sE4, List.mem_range.mpr (by omega), by unfold Wire at *; omega⟩)
      · by_cases h57 : (q : Nat) = 1557
        · rw [h57]; exact hcore.2.2.2.2.2.2.2.2.2.2.1
        · by_cases h58 : (q : Nat) = 1558
          · rw [h58]; exact hcore.2.2.2.2.2.2.2.2.2.2.2.1
          · exact hcore.2.2.2.1 q (by omega) (by omega))
  let uLowR := run (GateMirror.forward lowRestE4) [] uCore
  have huLowR_eq : uLowR.basis = (run (fullProgE4 ++ releaseMaskP15E e4) m s).basis := by
    rw [full_rel_splitE4, run_append, run_take]; exact run_basis_any15E _ [] _ uCore _ huCore_basis
  have hrA3a := ready_chk15E storePart1_E4 uLowR (GateMirror.interval 1559 39)
    (GateMirror.interval 1559 39) unredE4_checks.2.2.1 (fun q hq => by
      rw [tb_int15E, decide_eq_true_eq] at hq
      rw [huLowR_eq, run_append, run_take,
        LeaveReadoutFrame.preserved _ _ _ _ (relMask15E_notDst e4 q (by unfold Wire at *; omega) (by unfold Wire at *; omega))]
      have hnotSM : (q : Wire) ∉ smallME4 := by
        intro hm'; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm'; rw [List.mem_range] at hi
        have h8 : b015E sE4 = 823 ∧ lowsE4 = 7 := by decide
        unfold Wire at *; omega
      exact (hbs.2.2.2.2.2.2.2.2.2.2 q (by unfold Wire at *; omega) (by unfold Wire at *; omega) hnotSM).trans
        (hcore.2.2.2.1 q hq.1 (by omega)))
  let uP1 := run (GateMirror.forward storePart1_E4) [] uLowR
  have huP1_1558 : uP1.basis 1558 = false := by
    have hlow58 : uLowR.basis 1558 = false := hrA2.2 1558 (by rw [tb_shl15E]; decide)
    have hnotMid : (1558 : Wire) ∉ (GateMirror.forward storePart1MidE4).map LeaveReadoutFrame.destination := by
      rw [forward_map_dest]; intro hm'; obtain ⟨g, hg', e⟩ := List.mem_map.mp hm'
      exact of_decide_eq_true (List.all_eq_true.mp unredE4_checks.2.2.2.2.2 g hg') e
    simp only [uP1, storePart1_fwdE4, run_append, run_take, run_x15E, writeBit, Function.update_self]
    rw [LeaveReadoutFrame.preserved _ _ _ _ hnotMid]; simp only [run_x15E, writeBit, Function.update_self, Bool.not_not, hlow58]
  have hrA3c := ready_chk15E storePart2_E4 (run (GateMirror.forward [.make 1556 1557 1558]) [] uP1) 0
    (GateMirror.interval 1559 39) unredE4_checks.2.2.2.1 (fun q hq => by
      rw [tb_int15E, decide_eq_true_eq] at hq
      have hb : (run (GateMirror.forward [.make 1556 1557 1558]) [] uP1).basis q = uP1.basis q := by
        simp only [forward_make15E, run_ccx15E, writeBit, Function.update_of_ne (show q ≠ 1558 by omega)]
      rw [hb]; exact hrA3a.2 q (by rw [tb_int15E, decide_eq_true_eq]; exact hq))
  have hrA3 : Ready uLowR leaveStoreMappedE4 := by
    rw [storeMappedE4_split3]; exact ready_append _ _ uLowR hrA3a.1 (ready_append _ _ uP1 ⟨huP1_1558, trivial⟩ hrA3c.1)
  have hrA4 : Ready (run (GateMirror.forward leaveStoreMappedE4) [] uLowR) (leaveLowCloseE4 ++ leaveCloseE4) :=
    (safe_drop (fun g hg => by have h' := List.all_eq_true.mp unredE4_checks.2.2.2.2.1 g hg; cases g <;> simp [NeedsZero] at h' ⊢) _ (fun _ h => h)).1
  have hrTail : Ready uCore (lowRestE4 ++ (leaveStoreMappedE4 ++ (leaveLowCloseE4 ++ leaveCloseE4))) :=
    ready_append _ _ uCore hrA2.1 (ready_append _ _ uLowR hrA3 hrA4)
  have hpTail : Proper (lowRestE4 ++ (leaveStoreMappedE4 ++ (leaveLowCloseE4 ++ leaveCloseE4))) := List.all_eq_true.mp unredE4_checks.1
  have hpO : Proper afterPartE4 := by
    rw [afterPartE4_split4]; exact fun g hg => (List.mem_append.mp hg).elim (vH.physical g) (hpTail g)
  have hpK : Proper afterPartKeptE4 := by
    rw [afterPartKeptE4_split4]; exact fun g hg => (List.mem_append.mp hg).elim (vHK.physical g) (hpTail g)
  have hrO : Ready uA afterPartE4 := by rw [afterPartE4_split4]; exact ready_append _ _ uA vH.ready hrTail
  have hrK : Ready uA afterPartKeptE4 := by rw [afterPartKeptE4_split4]; exact ready_append _ _ uA vHK.ready (huCore_eqK.symm ▸ hrTail)
  refine ⟨⟨hpO, all_prepared _ uA hpO haf_phase, hrO⟩,
    ⟨hpK, all_prepared _ uA hpK (fun t => by rw [hkept_eq t]; exact haf_phase t), hrK⟩, hkept_eq⟩

private theorem afterPartKeptE4_split5_red :
    let top := a015E sE4 + lowsE4 - 2
    afterPartKeptE4 =
      tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++
        (tailD1_E4Pre ++ ([.pop 1560 (OB5.sig (sE4 + 14) (sE4 + 1048)) 1565] ++
          (tailD1_E4Post ++ ([.pop (e015E sE4 + 3) (e015E sE4 + 4) 1559] ++ (tailE0_E4 ++
            ([.make 1558 top 1559] ++ (chainMidE4 ++ ([.pop 1558 top 1559] ++ tailE1_E4))))))))) := by
  have hw : wordGM (scrB15E sE4) columnsE4 =
      CRTBarrel.wordPre (scrB15E sE4) colsCE4 ++
        pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++
        CRTBarrel.wordPost (scrB15E sE4) colsCE4 := by
    decide +kernel
  have hch : chainG (storeW15E sE4) (fun i => if i = 0 then a015E sE4 + lowsE4 - 2 else bankW15E sE4 (lowsE4 + i - 1))
        [.cx (storeW15E sE4 (liveW15E sE4 - lowsE4 + 1)) 1557, .x 1557] 0 (liveW15E sE4 - lowsE4 + 1) =
      [.make 1558 (a015E sE4 + lowsE4 - 2) 1559] ++ chainMidE4 ++ [.pop 1558 (a015E sE4 + lowsE4 - 2) 1559] := by
    decide +kernel
  have h21 : leaveFix12 sE4 sbE4 =
      (leaveFix12 sE4 sbE4).take 21 ++ [.pop 1560 (OB5.sig (sE4 + 14) (sE4 + 1048)) 1565] ++ (leaveFix12 sE4 sbE4).drop 22 := rfl
  unfold afterPartKeptE4 tailD0_E4 tailD1_E4Pre tailD1_E4Post tailE0_E4 storeHeadE4 tailE1_E4 leaveLowStoreE4 lowRestE4 leaveStoreMappedE4; dsimp only
  rw [hw, hch]; conv_lhs => rw [h21]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private theorem redE4_aft_checks :
    (leaveFix1 sE4 sbE4 ++ Shadow7.fix2P sE4 sbE4 ++ leaveFix3 sE4 sbE4 ++ leaveFix4 sE4 sbE4 ++
      leaveFix5Move15E sE4 ++ leaveAdjust15E sE4 ++ tailD0_E4).all
      (fun g => decide (GateMirror.target g ≠ a015E sE4 + 15)) = true ∧
    ([Gate.cx (sbE4 + 1577) 1560, Gate.cx 1559 1560] ++ leaveFix4 sE4 sbE4 ++ leaveFix5Move15E sE4 ++ leaveAdjust15E sE4 ++
      tailD0_E4 ++ pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++ tailD1_E4).all
      (fun g => decide (GateMirror.target g ≠ 1559 ∧ GateMirror.target g ≠ e015E sE4 + 4)) = true ∧
    (((Shadow7.fix5P sE4 sbE4).take 27).drop 6 ++ rowGates (e015E sE4 + 6) (moveRows15E sE4) ++
      (Shadow7.fix5P sE4 sbE4).drop 43 ++ leaveAdjust15E sE4 ++
      tailD0_E4 ++ pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++ tailD1_E4Pre).all (fun g =>
      decide (GateMirror.target g ≠ 1559 ∧ GateMirror.target g ≠ 1561 ∧ GateMirror.target g ≠ 1562 ∧
              GateMirror.target g ≠ 1563 ∧ GateMirror.target g ≠ 1564 ∧ GateMirror.target g ≠ 1565 ∧
              GateMirror.target g ≠ e015E sE4 + 7)) = true ∧
    (storeHeadE4.drop 1).all (fun g => decide (GateMirror.target g ≠ 1558)) = true ∧
    chainMidE4.all (fun g => decide (GateMirror.target g ≠ 1558)) = true := by
  simp only [leaveFix5Move15E, leaveAdjust15E, leaveAdjustCore15E, adjustG, tailD0_E4, tailD1_E4, tailD1_E4Pre, storeHeadE4, chainMidE4, List.all_append, addG_all15E, chainG_all15E]
  decide +kernel

private theorem lowRestE4_1558 (t : State) :
    (run (GateMirror.forward lowRestE4) [] t).basis 1558 = false := by
  let L := lowsE4 - 1; let bs := (List.range L).map (b015E sE4 + ·)
  have hX : lowRestE4 = (([.cx (a015E sE4 - 1) 1557, .x 1557, .make (b015E sE4 - 1) 1557 1558] ++
      ((List.range L).map fun i => .make 1556 (a015E sE4 + i) (b015E sE4 + i)) ++ xsG bs ++
      addG bs ((List.range (L - 1)).map (1559 + ·)) 1558 ++ xsG bs)) ++
      [.pop (b015E sE4 - 1) 1557 1558, .cx (a015E sE4 - 1) 1557, .x 1557] := by
    unfold lowRestE4; simp only [L, bs, List.append_assoc]
  rw [hX, run_nil_append]; generalize run (GateMirror.forward _) [] t = u; obtain ⟨ph, f⟩ := u
  have hb : b015E sE4 - 1 = 822 ∧ a015E sE4 - 1 = 492 := by decide
  rw [hb.1, hb.2]
  have hrun : ∀ (st : State), (run (GateMirror.forward [.pop 822 1557 1558, .cx 492 1557, .x 1557]) [] st).basis 1558 = false := by
    intro st
    rw [show GateMirror.forward [.pop 822 1557 1558, .cx 492 1557, .x 1557] = [GateMirror.erase 822 1557 1558] ++ ([.CX 492 1557] ++ [.X 1557]) from rfl,
      run_append, run_append, run_cx15E, run_x15E]
    simp only [writeBit, Function.update_of_ne (by decide : (1558 : Wire) ≠ 1557)]
    unfold GateMirror.erase run measureAndCorrect ECDSAAdd.correct writeBit; simp [run_nil15E, Function.update]
  exact hrun ⟨ph, f⟩

private theorem redE4_1558_make (t : State) :
    (run (GateMirror.forward tailE0_E4) [] t).basis 1558 = true := by
  have he : storeHeadE4 = [.x 1558] ++ storeHeadE4.drop 1 := rfl
  rw [tailE0_E4, run_nil_append, he, run_nil_append,
    keeps_of_targets _ _ (fun g hg' => of_decide_eq_true (List.all_eq_true.mp redE4_aft_checks.2.2.2.1 g hg'))]
  have hz := lowRestE4_1558 t
  generalize run (GateMirror.forward lowRestE4) [] t = w at hz ⊢
  rw [show GateMirror.forward [.x 1558] = [.X 1558] from rfl, run_x15E]
  simp only [writeBit, Function.update_self, hz]; rfl

private theorem redE4_aft_fprog :
    let top := a015E sE4 + lowsE4 - 2
    GateMirror.forward afterRowE4 =
      GateMirror.forward tailD0_E4 ++ [] ++ GateMirror.forward tailD1_E4Pre ++
      GateMirror.forward (selRecvOps15E sE4) ++ GateMirror.forward tailD1_E4Post ++
      [.CX (e015E sE4 + 4) 1559] ++ GateMirror.forward tailE0_E4 ++ [.CX top 1559] ++
      GateMirror.forward chainMidE4 ++ [.CX top 1559] ++ GateMirror.forward tailE1_E4 := by
  simp only [afterRowE4, tailD1_E4Sel, forward_app, fwd_cons, front, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]

private theorem redE4_aft_rprog :
    let top := a015E sE4 + lowsE4 - 2
    inverse afterRowE4 =
      inverse tailE1_E4 ++ [.CX top 1559] ++ inverse chainMidE4 ++ [.CX top 1559] ++
      inverse tailE0_E4 ++ [.CX (e015E sE4 + 4) 1559] ++ inverse tailD1_E4Post ++
      inverse (selRecvOps15E sE4) ++ inverse tailD1_E4Pre ++ [] ++
      inverse tailD0_E4 := by
  simp only [afterRowE4, tailD1_E4Sel, inv_app, inv_cons, GateMirror.back, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]

attribute [local irreducible] SkywalkNat.step barrel15E leaveE4_h31 leaveInvE4_h31 leaveUnredE4_h31 in
theorem leaveE4_h31_pair (s : State) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs15E e4 s z g0 s0) (nextSmall : Shadow7.SmallIfFar 31 10 (step^[15] z)) :
    (∀ m, run leaveE4_h31 m s = run leaveUnredE4_h31 m s) ∧
    (∀ m n, run leaveInvE4_h31 n (run leaveE4_h31 m s) = s) := by
  let sc := start15E e4; let b := sb15E sc; let top := a015E sE4 + lowsE4 - 2
  have hsc_eq : sc = sE4 := rfl
  have hb_eq : b = sbE4 := by decide
  have hgeo : a015E sE4 = 493 ∧ b015E sE4 = 823 ∧ e015E sE4 = 1610 ∧ top = 498 ∧ tagsP.getD 0 0 = 1576 := by decide
  have rc := red15E_geom_checks e4; dsimp only at rc
  have vBef0 := (before15E_valid e4 s z g0 s0 h).1
  have vBef : Shadow20.CRTUtil.LeaveSplice.Valid s (before15E sE4) := vBef0
  let uB := run (GateMirror.forward (before15E sE4)) [] s
  obtain ⟨hbar0, hbar_fr0, _⟩ := barrel15E_mid_rt e4 s [] z g0 s0 h
  have hbar : ∀ t, run (barrel15E sE4 true) t (run (barrel15E sE4 false) [] uB) = uB ∧
      (run (barrel15E sE4 false) t uB).phase = uB.phase := fun t => by
    simpa only [List.drop_nil] using hbar0 t
  have hbar_fr : ∀ q, HighBankBarrel.outside (bankW15E sE4) (liveW15E sE4) q →
      (run (barrel15E sE4 false) [] uB).basis q = uB.basis q := fun q hq => by
    simpa only [List.drop_nil] using hbar_fr0 q hq
  have hbar_def (t : List Bool) : run (barrel15E sE4 false) t uB = run (barrel15E sE4 false) [] uB :=
    state_eq_of_pb15E ((hbar t).2.trans (hbar []).2.symm) (run_basis_any15E _ t [] uB uB rfl)
  let uA := run (barrel15E sE4 false) [] uB
  obtain ⟨vAft, vAftK, hkept_eq⟩ := afterPartE4_valid s [] z g0 s0 h nextSmall
  simp only [List.drop_nil] at vAft vAftK hkept_eq
  -- Before-barrel reduction (identical to MainA leaveP15E_pair e4)
  let u := LeaveJ7.Admission.flags z g0 s0
  have hscan := inputScan15E_result e4 s [] _ _ u.1 u.2 h.ready h.fresh
  have htight := LeaveShadowRails.inputTight16 b z h.farSmall
  have hrow14 := LeaveShadowRails.inputRow14 b z h.farSmall
  have h15_zero : (run (GateMirror.forward (Shadow7.fix0P sc b)) [] s).basis (b + 801) = false := by
    have hbit := (hscan.2.2.1 15 (by decide)).2
    rw [show b015E sc - 1 + 15 = b + 801 by decide] at hbit
    rw [hbit]; apply Nat.testBit_lt_two_pow
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos b)).mpr (lt_of_le_of_lt (Nat.sub_le _ _) hrow14.1)
  have hcomp15 : (run (GateMirror.forward (cell15_15E sc b)) [] (run (GateMirror.forward (firstRows15E sc b)) [] s)).basis (b + 801) =
      (run (GateMirror.forward (firstRows15E sc b)) [] s).basis (b + 1579) := by
    rw [fix0P15E_scanSplit, run_nil_append, run_nil_append, run_nil_append] at h15_zero
    have hlt := lastTwo15E_zero b _ h15_zero
    have ks1 := keeps_of_targets (suffix15_15E sc b) (b + 801) (fun g hg' => (of_decide_eq_true (List.all_eq_true.mp rc.2.1 g hg')).1) []
    have ks2 := keeps_of_targets (suffix15_15E sc b) (b + 1579) (fun g hg' => (of_decide_eq_true (List.all_eq_true.mp rc.2.1 g hg')).2) []
    have kc := keeps_of_targets (cell15_15E sc b) (b + 1579) (fun g hg' => of_decide_eq_true (List.all_eq_true.mp rc.2.2.1 g hg')) []
    exact (ks1 _).symm.trans (hlt.trans ((ks2 _).trans (kc _)))
  have oldP15 := (scanRow15_eq_b2 sc b).1
  have newP15 := (scanRow15_eq_b2 sc b).2.1
  have invP15 := (scanRow15_eq_b2 sc b).2.2
  obtain ⟨hscan15_f, hscan15_r⟩ := ScanRowGordo.placed_pair (scanPort15E sc b)
    (fun a ha b' hb' e => congrArg Fin.val (rc.1 ⟨a, Finset.mem_range.mp ha⟩ ⟨b', Finset.mem_range.mp hb'⟩ e))
    (run (GateMirror.forward (firstRows15E sc b)) [] s) (by rw [oldP15]; exact hcomp15)
  rw [oldP15, newP15] at hscan15_f; rw [oldP15, invP15] at hscan15_r
  have h16_zero : (run (GateMirror.forward (Shadow7.fix0P sc b)) [] s).basis (sc + b + 47) = false := by
    have hbit := (hscan.2.2.1 16 (by decide)).1
    rw [show a015E sc - 1 + 16 = sc + b + 47 by decide] at hbit
    rw [hbit]; exact Nat.testBit_eq_false_of_lt htight
  have hv16 : (run (GateMirror.forward (firstRows15E sc b ++ (cell15_15E sc b ++ headEnd15E sc b))) [] s).basis (sc + b + 47) =
      ((run (GateMirror.forward (firstRows15E sc b ++ (cell15_15E sc b ++ headEnd15E sc b))) [] s).basis (sc + 30) &&
       (run (GateMirror.forward (firstRows15E sc b ++ (cell15_15E sc b ++ headEnd15E sc b))) [] s).basis (b + 802)) := by
    have h0 := h16_zero
    rw [fix0P15E_split5, show firstRows15E sc b ++ (cell15_15E sc b ++ (headEnd15E sc b ++
        ([.ccx (sc + 30) (b + 802) (sc + b + 47)] ++ (Shadow7.fix0P sc b).drop 52))) =
      (firstRows15E sc b ++ (cell15_15E sc b ++ headEnd15E sc b)) ++
        ([.ccx (sc + 30) (b + 802) (sc + b + 47)] ++ (Shadow7.fix0P sc b).drop 52) by simp [List.append_assoc],
      run_nil_append, run_nil_append,
      keeps_of_targets _ _ (fun g hg' => of_decide_eq_true (List.all_eq_true.mp rc.2.2.2.1 g hg')),
      forward_ccx15E] at h0
    exact ccx_basis_false15E _ _ _ _ h0
  have imp0 : s.basis (b + 1578) = true → s.basis (b + 1577) = true := by
    rw [show b + 1578 = e015E sc + 4 by decide, show b + 1577 = e015E sc + 3 by decide, h.side, h.far]
    intro hs'; exact ((Bool.and_eq_true _ _).mp hs').1
  have ec := entry15E_clean_checks e4; dsimp only at ec
  have hpreFl : firstRows15E sc b ++ (cell15_15E sc b ++ (headEnd15E sc b ++
      ([.ccx (sc + 30) (b + 802) (sc + b + 47)] ++ headA1_15E sc))) = entryLeave15EClean sc := by
    unfold entryLeave15EClean headA1_15E; dsimp only [b]; conv_rhs => rw [fix0P15E_split5 sc (sb15E sc)]
    simp only [List.append_assoc]
  have imp1 : (run (GateMirror.forward (entryLeave15E sc)) [] s).basis (b + 1578) = true →
      (run (GateMirror.forward (entryLeave15E sc)) [] s).basis (b + 1577) = true := by
    rw [keeps_of_targets _ _ (fun g hg' => (of_decide_eq_true (List.all_eq_true.mp rc.2.2.2.2.1 g hg')).2),
        keeps_of_targets _ _ (fun g hg' => (of_decide_eq_true (List.all_eq_true.mp rc.2.2.2.2.1 g hg')).1)]
    exact imp0
  have imp1C : (run (GateMirror.forward (entryLeave15EClean sc)) [] s).basis (b + 1578) = true →
      (run (GateMirror.forward (entryLeave15EClean sc)) [] s).basis (b + 1577) = true := by
    rw [keeps_of_targets _ _ (fun g hg' => (of_decide_eq_true (List.all_eq_true.mp ec.2.2.2.1 g hg')).2),
        keeps_of_targets _ _ (fun g hg' => (of_decide_eq_true (List.all_eq_true.mp ec.2.2.2.1 g hg')).1)]
    exact imp0
  have hpreR0 : firstRows15E sc b ++ (cell15_15E sc b ++ (headEnd15E sc b ++
      ([.ccx (sc + 30) (b + 802) (sc + b + 47)] ++ (headA1_15E sc ++
        ([.make (b + 1577) (b + 1578) 1559] ++ headC0_15E sc))))) =
      entryLeave15EClean sc ++ leaveFix3 sc b ++ leaveFix4 sc b ++ (Shadow7.fix5P sc b).take 27 := by
    rw [show firstRows15E sc b ++ (cell15_15E sc b ++ (headEnd15E sc b ++
        ([.ccx (sc + 30) (b + 802) (sc + b + 47)] ++ (headA1_15E sc ++
          ([.make (b + 1577) (b + 1578) 1559] ++ headC0_15E sc))))) =
        (firstRows15E sc b ++ (cell15_15E sc b ++ (headEnd15E sc b ++
          ([.ccx (sc + 30) (b + 802) (sc + b + 47)] ++ headA1_15E sc)))) ++
        ([.make (b + 1577) (b + 1578) 1559] ++ headC0_15E sc) by simp [List.append_assoc], hpreFl]
    unfold leaveFix3 headC0_15E; dsimp only [b]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hyR : (run (GateMirror.forward (entryLeave15EClean sc ++ leaveFix3 sc b ++ leaveFix4 sc b ++ (Shadow7.fix5P sc b).take 27)) [] s).basis (e015E sc + 6) = false :=
    (keeps_of_targets _ _ (fun g hg' => of_decide_eq_true (List.all_eq_true.mp ec.2.2.2.2 g hg')) [] s).trans (h.zero _ (by simp [watched15E]))
  have vBefPre : Shadow20.CRTUtil.LeaveSplice.Valid s ((entryLeave15E sc ++ selPrefix15E sc) ++ [.cx (e015E sc + 6) (e015E sc + 3)]) :=
    (before15E_split_core sc ▸ vBef).parts.1
  have hmid15E_old : (entryLeave15E sc ++ selPrefix15E sc) ++ [.cx (e015E sc + 6) (e015E sc + 3)] =
      preMid15E sc ++ (Clean1556.oldMid sc b ++ postMid15E sc) := by
    unfold entryLeave15E preMid15E postMid15E; dsimp only [b]
    conv_lhs => rw [fix2P15E_splitMid sc (sb15E sc)]
    simp only [List.append_assoc]
  have hmid15E_new : (entryLeave15EClean sc ++ selPrefix15E sc) ++ [.cx (e015E sc + 6) (e015E sc + 3)] =
      preMid15E sc ++ (Clean1556.newMid sc b ++ postMid15E sc) := by
    unfold entryLeave15EClean preMid15E postMid15E; dsimp only [b]; simp only [List.append_assoc]
  have hu1556_15E : (run (GateMirror.forward (preMid15E sc)) [] s).basis 1556 = false :=
    (keeps_of_targets _ _ (fun g hg' => (of_decide_eq_true (List.all_eq_true.mp ec.1 g hg')).1) [] s).trans (h.scratch 1556 (by decide))
  have hu1571_15E : (run (GateMirror.forward (preMid15E sc)) [] s).basis 1571 = false :=
    (keeps_of_targets _ _ (fun g hg' => (of_decide_eq_true (List.all_eq_true.mp ec.1 g hg')).2) [] s).trans (h.scratch 1571 (by decide))
  have vBefPreRaw : DeadJoin.RawValid s (preMid15E sc ++ (Clean1556.oldMid sc b ++ postMid15E sc)) :=
    have hv := hmid15E_old ▸ vBefPre; ⟨hv.physical, hv.prepared, hv.ready⟩
  obtain ⟨vBefCleanRaw, hbefCleanEq⟩ := DeadJoin.raw_swap_mid vBefPreRaw
    (Clean1556.mid_valid_gen sc b ec.2.2.1 ec.2.1 _ hu1556_15E hu1571_15E)
    (Clean1556.mid_eq_gen sc b ec.2.2.1 _ hu1556_15E hu1571_15E)
  have vBefPreClean : Shadow20.CRTUtil.LeaveSplice.Valid s ((entryLeave15EClean sc ++ selPrefix15E sc) ++ [.cx (e015E sc + 6) (e015E sc + 3)]) :=
    hmid15E_new.symm ▸ ⟨vBefCleanRaw.physical, vBefCleanRaw.prepared, vBefCleanRaw.ready⟩
  have hbef_rep := replace4
    (firstRows15E sc b) (cell15_15E sc b) (headEnd15E sc b) [.ccx (sc + 30) (b + 802) (sc + b + 47)]
    (headA1_15E sc) [.make (b + 1577) (b + 1578) 1559] (headC0_15E sc)
    [.cx (a015E sc - 1 + 0) (e015E sc + 6), .ccx (tagsP.getD 0 0) (e015E sc + 6) (a015E sc - 1 + 0), .cx (a015E sc - 1 + 0) (e015E sc + 6)]
    (headC1_15EPre sc)
    (GateMirror.forward (shortCell15E sc b)) (inverse (shortCell15E sc b))
    [GateMirror.erase (sc + 30) (b + 802) (sc + b + 47)] [.CCX (sc + 30) (b + 802) (sc + b + 47)]
    [.CX (b + 1578) 1559] [.CX (b + 1578) 1559]
    [.CCX (tagsP.getD 0 0) (a015E sc - 1 + 0) (e015E sc + 6), .CX (e015E sc + 6) (a015E sc - 1 + 0)]
    [.CX (e015E sc + 6) (a015E sc - 1 + 0), GateMirror.erase (tagsP.getD 0 0) (a015E sc - 1 + 0) (e015E sc + 6)]
    s (before15EPreClean_split4 sc ▸ vBefPreClean) hscan15_f hscan15_r
    (fun t => by rw [forward_ccx15E]; exact erase_ccx (sc + 30) (b + 802) (sc + b + 47) _ (by decide) (by decide) hv16 t)
    (fun t => by rw [forward_ccx15E]; exact ccx_twice (sc + 30) (b + 802) (sc + b + 47) _ (by decide) (by decide) t)
    (fun t => by rw [hpreFl, forward_make15E]; exact ccx_cx (b + 1577) (b + 1578) 1559 _ imp1C t)
    (fun t => by rw [hpreFl, forward_make15E]; exact ccx_cx_back (b + 1577) (b + 1578) 1559 _ (by decide) imp1C t)
    (fun t => by rw [hpreR0, forward_swap3_15E]; exact swap_make (tagsP.getD 0 0) (a015E sc - 1 + 0) (e015E sc + 6) _ (by decide) (by decide) (by decide) hyR t)
    (fun t => by rw [hpreR0, forward_swap3_15E]; exact swap_make_back (tagsP.getD 0 0) (a015E sc - 1 + 0) (e015E sc + 6) _ (by decide) (by decide) (by decide) hyR t)
  let uPre := run (GateMirror.forward ((entryLeave15E sc ++ selPrefix15E sc) ++ [.cx (e015E sc + 6) (e015E sc + 3)])) [] s
  have hpreCleanEq : run (GateMirror.forward ((entryLeave15EClean sc ++ selPrefix15E sc) ++ [.cx (e015E sc + 6) (e015E sc + 3)])) [] s = uPre := by
    dsimp only [uPre]; rw [hmid15E_new, hmid15E_old]; exact hbefCleanEq []
  have hpre_fwd (m : List Bool) : run (GateMirror.forward (beforeRow15EPre sc)) m s = uPre := by
    rw [red15E_bef_fprog sc, hbef_rep.1 m, ← before15EPreClean_split4 sc, vBefPreClean.default_run m, hpreCleanEq]
  have hpre_rev (n : List Bool) : run (inverse (beforeRow15EPre sc)) n uPre = s := by
    rw [← hpre_fwd [], red15E_bef_rprog sc, red15E_bef_fprog sc]; exact hbef_rep.2 [] n
  obtain ⟨hadj15_f, hadj15_r⟩ := adjust15E_pair e4 s z g0 s0 h
  have huB_from_uPre : run (GateMirror.forward (leaveAdjustCore15E sc)) [] uPre = uB := by
    change run (GateMirror.forward (leaveAdjustCore15E sc)) [] uPre = run (GateMirror.forward (before15E sc)) [] s
    rw [before15E_split_core sc, forward_app, run_append, run_take, List.drop_nil]
  have hbef_fwd (m : List Bool) : run (GateMirror.forward (beforeRow15E sE4)) m s = uB := by
    change run (GateMirror.forward (beforeRow15E sc)) m s = uB
    rw [beforeRow15E_eq sc, forward_app, run_append, run_take, hpre_fwd, hadj15_f, huB_from_uPre]
  have hbef_rev (n : List Bool) : run (inverse (beforeRow15E sE4)) n uB = s := by
    change run (inverse (beforeRow15E sc)) n uB = s
    rw [beforeRow15E_eq sc, inv_app, run_append, run_take, ← huB_from_uPre, hadj15_r, hpre_rev]
  -- After-barrel reduction (FlagCut4.replace5 for afterPartKeptE4 -> afterRowE4)
  have rca := redE4_aft_checks
  have huA_a15 : (run (GateMirror.forward tailD0_E4) [] uA).basis (a015E sE4 + 15) = false := by
    have hsp0 : before15E sE4 = Shadow7.fix0P sE4 sbE4 ++
        (leaveFix1 sE4 sbE4 ++ Shadow7.fix2P sE4 sbE4 ++ leaveFix3 sE4 sbE4 ++ leaveFix4 sE4 sbE4 ++ leaveFix5Move15E sE4 ++ leaveAdjust15E sE4) := by
      unfold before15E; rw [show sb15E sE4 = sbE4 by decide]; simp only [List.append_assoc]
    have hout15 : HighBankBarrel.outside (bankW15E sE4) (liveW15E sE4) (a015E sE4 + 15) := fun i hi e => by
      have ht : ∀ k : Fin (liveW15E sE4), bankW15E sE4 k.val ≠ a015E sE4 + 15 := by decide +kernel
      exact ht ⟨i, hi⟩ e.symm
    rw [keeps_of_targets _ _ (fun g hg' => of_decide_eq_true (List.all_eq_true.mp rca.1 g (List.mem_append_right _ hg'))),
      hbar_fr _ hout15]
    dsimp only [uB]; rw [hsp0, run_nil_append,
      keeps_of_targets _ _ (fun g hg' => of_decide_eq_true (List.all_eq_true.mp rca.1 g (List.mem_append_left _ hg')))]
    simpa only [hsc_eq, hb_eq, show a015E sE4 + 15 = sc + b + 47 by decide] using h16_zero
  have hv1559 : (run (GateMirror.forward (tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++ tailD1_E4))) [] uA).basis 1559 =
      (run (GateMirror.forward (tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++ tailD1_E4))) [] uA).basis (e015E sE4 + 4) := by
    have hspFl : before15E sE4 = entryLeave15E sE4 ++ ([.make (sbE4 + 1577) (sbE4 + 1578) 1559] ++
        ([.cx (sbE4 + 1577) 1560, .cx 1559 1560] ++ leaveFix4 sE4 sbE4 ++ leaveFix5Move15E sE4 ++ leaveAdjust15E sE4)) := by
      unfold before15E entryLeave15E leaveFix3; rw [show sb15E sE4 = sbE4 by decide]
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    have vFl := hspFl ▸ vBef
    have hmk := make_flag (sbE4 + 1577) (sbE4 + 1578) 1559 _ vFl.parts.2.parts.1.ready.1 (by decide) (by simpa only [hb_eq, hsc_eq] using imp1)
    have hkeep (q : Wire) (hq : q = 1559 ∨ q = e015E sE4 + 4) :
        (run (GateMirror.forward (tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++ tailD1_E4))) [] uA).basis q =
        (run (GateMirror.forward [.make (sbE4 + 1577) (sbE4 + 1578) 1559]) [] (run (GateMirror.forward (entryLeave15E sE4)) [] s)).basis q := by
      have houtq : HighBankBarrel.outside (bankW15E sE4) (liveW15E sE4) q := fun i hi e => by
        have ht : ∀ k : Fin (liveW15E sE4), bankW15E sE4 k.val ≠ 1559 ∧ bankW15E sE4 k.val ≠ e015E sE4 + 4 := by decide +kernel
        rcases hq with rfl | rfl; exact (ht ⟨i, hi⟩).1 e.symm; exact (ht ⟨i, hi⟩).2 e.symm
      rw [keeps_of_targets _ q (fun g hg' => by
          have hm' : g ∈ [Gate.cx (sbE4 + 1577) 1560, Gate.cx 1559 1560] ++ leaveFix4 sE4 sbE4 ++ leaveFix5Move15E sE4 ++ leaveAdjust15E sE4 ++
              tailD0_E4 ++ pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++ tailD1_E4 := by
            rcases List.mem_append.mp hg' with h1 | h2
            · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h1))
            · rcases List.mem_append.mp h2 with h2a | h2b
              · exact List.mem_append_left _ (List.mem_append_right _ h2a)
              · exact List.mem_append_right _ h2b
          have ht := of_decide_eq_true (List.all_eq_true.mp rca.2.1 g hm')
          rcases hq with rfl | rfl; exact ht.1; exact ht.2), hbar_fr q houtq]
      dsimp only [uB]; rw [hspFl, run_nil_append, run_nil_append]
      exact keeps_of_targets _ q (fun g hg' => by
        have ht := of_decide_eq_true (List.all_eq_true.mp rca.2.1 g (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hg'))))
        rcases hq with rfl | rfl; exact ht.1; exact ht.2) [] _
    rw [hkeep 1559 (Or.inl rfl), hkeep (e015E sE4 + 4) (Or.inr rfl), show e015E sE4 + 4 = sbE4 + 1578 by decide]; exact hmk
  have h1558_M : (run (GateMirror.forward (tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++
      (tailD1_E4 ++ ([.pop (e015E sE4 + 3) (e015E sE4 + 4) 1559] ++ tailE0_E4))))) [] uA).basis 1558 = true := by
    simp only [run_nil_append]; exact redE4_1558_make _
  have h1558_P : (run (GateMirror.forward (tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++
      (tailD1_E4 ++ ([.pop (e015E sE4 + 3) (e015E sE4 + 4) 1559] ++ (tailE0_E4 ++ ([.make 1558 top 1559] ++ chainMidE4))))))) [] uA).basis 1558 = true := by
    simp only [run_nil_append]
    rw [keeps_of_targets _ _ (fun g hg' => of_decide_eq_true (List.all_eq_true.mp rca.2.2.2.2 g hg')),
      keeps_of_targets [.make 1558 top 1559] 1558 (fun g hg' => by simp at hg'; subst hg'; simp [GateMirror.target])]
    exact redE4_1558_make _
  have hvPop59 : (run (GateMirror.forward (tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++
      (tailD1_E4 ++ ([.pop (e015E sE4 + 3) (e015E sE4 + 4) 1559] ++ (tailE0_E4 ++ ([.make 1558 top 1559] ++ chainMidE4))))))) [] uA).basis 1559 =
      (run (GateMirror.forward (tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++
        (tailD1_E4 ++ ([.pop (e015E sE4 + 3) (e015E sE4 + 4) 1559] ++ (tailE0_E4 ++ ([.make 1558 top 1559] ++ chainMidE4))))))) [] uA).basis top := by
    have vAft4 : Shadow20.CRTUtil.LeaveSplice.Valid uA ((tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++
        (tailD1_E4 ++ ([.pop (e015E sE4 + 3) (e015E sE4 + 4) 1559] ++ (tailE0_E4 ++ ([.make 1558 top 1559] ++ chainMidE4)))))) ++
        ([.pop 1558 top 1559] ++ tailE1_E4)) := by
      have hsp := afterPartKeptE4_split5_red; dsimp only at hsp
      rw [show tailD1_E4Pre ++ ([.pop 1560 (OB5.sig (sE4 + 14) (sE4 + 1048)) 1565] ++ (tailD1_E4Post ++
        ([.pop (e015E sE4 + 3) (e015E sE4 + 4) 1559] ++ (tailE0_E4 ++ ([.make 1558 top 1559] ++ (chainMidE4 ++ ([.pop 1558 top 1559] ++ tailE1_E4))))))) =
        tailD1_E4 ++ ([.pop (e015E sE4 + 3) (e015E sE4 + 4) 1559] ++ (tailE0_E4 ++ ([.make 1558 top 1559] ++ (chainMidE4 ++ ([.pop 1558 top 1559] ++ tailE1_E4))))) by
        rw [tailD1_E4_splitSel]; simp only [List.append_assoc]] at hsp
      have hv : Shadow20.CRTUtil.LeaveSplice.Valid uA _ := hsp ▸ vAftK
      simpa only [List.append_assoc] using hv
    have val := vAft4.parts.2.parts.1.prepared.1
    simp only [GateMirror.ValueOK] at val; rw [val, h1558_P, Bool.true_and]
  have hpar1565_E4 :
      let uS := run (GateMirror.forward (tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++ tailD1_E4Pre))) [] uA
      uS.basis (e015E sE4 + 7) = (uS.basis 1559 ^^ uS.basis 1561 ^^ uS.basis 1562 ^^ uS.basis 1563 ^^ uS.basis 1564 ^^ uS.basis 1565) := by
    have hst := red15E_sel_targets e4; dsimp only at hst
    have hkeepS (q : Wire) (hq : q = 1559 ∨ (1561 ≤ (q : Nat) ∧ (q : Nat) ≤ 1565) ∨ q = e015E sE4 + 7) :
        (run (GateMirror.forward (tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++ tailD1_E4Pre))) [] uA).basis q =
        (run (GateMirror.forward (selXor6_15E sE4)) [] (run (GateMirror.forward (entryLeave15E sE4 ++ leaveFix3 sE4 sbE4 ++ leaveFix4 sE4 sbE4)) [] s)).basis q := by
      have houtq : HighBankBarrel.outside (bankW15E sE4) (liveW15E sE4) q := fun i hi e => by
        have ht : ∀ k : Fin (liveW15E sE4), bankW15E sE4 k.val ≠ 1559 ∧ ¬(1561 ≤ (bankW15E sE4 k.val : Nat) ∧ (bankW15E sE4 k.val : Nat) ≤ 1565) ∧ bankW15E sE4 k.val ≠ e015E sE4 + 7 := by decide +kernel
        rcases hq with rfl | ⟨h1, h2⟩ | rfl
        · exact (ht ⟨i, hi⟩).1 e.symm
        · exact (ht ⟨i, hi⟩).2.1 (e.symm ▸ ⟨h1, h2⟩)
        · exact (ht ⟨i, hi⟩).2.2 e.symm
      have kMem (g : Gate) (hm : g ∈ ((Shadow7.fix5P sE4 sbE4).take 27).drop 6 ++ rowGates (e015E sE4 + 6) (moveRows15E sE4) ++
          (Shadow7.fix5P sE4 sbE4).drop 43 ++ leaveAdjust15E sE4 ++
          tailD0_E4 ++ pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++ tailD1_E4Pre) :
          GateMirror.target g ≠ q := by
        have ht := of_decide_eq_true (List.all_eq_true.mp rca.2.2.1 g hm)
        rcases hq with rfl | ⟨_, _⟩ | rfl
        · exact ht.1
        · unfold Wire at *; omega
        · exact ht.2.2.2.2.2.2
      rw [keeps_of_targets _ q (fun g hg' => kMem g (by
          rcases List.mem_append.mp hg' with h1 | h2
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h1))
          · rcases List.mem_append.mp h2 with h2a | h2b
            · exact List.mem_append_left _ (List.mem_append_right _ h2a)
            · exact List.mem_append_right _ h2b)), hbar_fr q houtq]
      dsimp only [uB]; rw [before15E_splitSel sE4, show sb15E sE4 = sbE4 by decide, run_nil_append, run_nil_append, run_nil_append,
        keeps_of_targets _ q (fun g hg' => kMem g (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hg'))))),
        keeps_of_targets _ q (fun g hg' => kMem g (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hg')))))]
    dsimp only
    rw [hkeepS (e015E sE4 + 7) (Or.inr (Or.inr rfl)), hkeepS 1559 (Or.inl rfl),
        hkeepS 1561 (Or.inr (Or.inl ⟨by decide, by decide⟩)), hkeepS 1562 (Or.inr (Or.inl ⟨by decide, by decide⟩)),
        hkeepS 1563 (Or.inr (Or.inl ⟨by decide, by decide⟩)), hkeepS 1564 (Or.inr (Or.inl ⟨by decide, by decide⟩)),
        hkeepS 1565 (Or.inr (Or.inl ⟨by decide, by decide⟩))]
    have hz7 : (run (GateMirror.forward (entryLeave15E sE4 ++ leaveFix3 sE4 sbE4 ++ leaveFix4 sE4 sbE4)) [] s).basis (e015E sE4 + 7) = false :=
      (keeps_of_targets _ _ (fun g hg' => of_decide_eq_true (List.all_eq_true.mp hst.1 g hg')) [] s).trans
        (h.zero _ (by simp [watched15E]))
    exact DeadJoin.selXor6_parity (e015E sE4 + 7) (by decide) _ hz7
  have vAft5 := afterPartKeptE4_split5_red ▸ vAftK
  have hD1_E4_eq : tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++
      (tailD1_E4Pre ++ ([.pop 1560 (OB5.sig (sE4 + 14) (sE4 + 1048)) 1565] ++ tailD1_E4Post))) =
      tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++ tailD1_E4) := by
    rw [tailD1_E4_splitSel]
  have haft_rep := replace5
    tailD0_E4 (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16))
    tailD1_E4Pre [.pop 1560 (OB5.sig (sE4 + 14) (sE4 + 1048)) 1565]
    tailD1_E4Post [.pop (e015E sE4 + 3) (e015E sE4 + 4) 1559]
    tailE0_E4 [.make 1558 top 1559]
    chainMidE4 [.pop 1558 top 1559] tailE1_E4
    [] []
    (GateMirror.forward (selRecvOps15E sE4)) (inverse (selRecvOps15E sE4))
    [.CX (e015E sE4 + 4) 1559] [.CX (e015E sE4 + 4) 1559]
    [.CX top 1559] [.CX top 1559] [.CX top 1559] [.CX top 1559]
    uA vAft5
    (fun t => (run_nil15E t _).trans (pair_high_id (scrB15E sE4) _ _ _ (by decide) huA_a15).symm)
    (fun t => (run_nil15E t _).trans (pair_high_id (scrB15E sE4) _ _ _ (by decide) huA_a15))
    (fun t => DeadJoin.pop_selRecv 1560 (OB5.sig (sE4 + 14) (sE4 + 1048)) (e015E sE4 + 7) (by decide) _ hpar1565_E4 t)
    (fun t => DeadJoin.pop_selRecv_back 1560 (OB5.sig (sE4 + 14) (sE4 + 1048)) (e015E sE4 + 7) (by decide) _ hpar1565_E4 t)
    (fun t => by rw [hD1_E4_eq, forward_pop15E]; exact erase_cx (e015E sE4 + 3) (e015E sE4 + 4) 1559 _ hv1559 t)
    (fun t => by rw [hD1_E4_eq, forward_pop15E]; exact erase_cx_back (e015E sE4 + 3) (e015E sE4 + 4) 1559 _ (by decide) hv1559 t)
    (fun t => by
      have h' : tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++
          (tailD1_E4Pre ++ ([.pop 1560 (OB5.sig (sE4 + 14) (sE4 + 1048)) 1565] ++
            (tailD1_E4Post ++ ([.pop (e015E sE4 + 3) (e015E sE4 + 4) 1559] ++ tailE0_E4))))) =
          tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++
            (tailD1_E4 ++ ([.pop (e015E sE4 + 3) (e015E sE4 + 4) 1559] ++ tailE0_E4))) := by
        rw [tailD1_E4_splitSel]; simp only [List.append_assoc]
      rw [h', forward_make15E]; exact ccx_cx 1558 top 1559 _ (fun _ => h1558_M) t)
    (fun t => by
      have h' : tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++
          (tailD1_E4Pre ++ ([.pop 1560 (OB5.sig (sE4 + 14) (sE4 + 1048)) 1565] ++
            (tailD1_E4Post ++ ([.pop (e015E sE4 + 3) (e015E sE4 + 4) 1559] ++ tailE0_E4))))) =
          tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++
            (tailD1_E4 ++ ([.pop (e015E sE4 + 3) (e015E sE4 + 4) 1559] ++ tailE0_E4))) := by
        rw [tailD1_E4_splitSel]; simp only [List.append_assoc]
      rw [h', forward_make15E]; exact ccx_cx_back 1558 top 1559 _ (by decide) (fun _ => h1558_M) t)
    (fun t => by
      have h' : tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++
          (tailD1_E4Pre ++ ([.pop 1560 (OB5.sig (sE4 + 14) (sE4 + 1048)) 1565] ++
            (tailD1_E4Post ++ ([.pop (e015E sE4 + 3) (e015E sE4 + 4) 1559] ++ (tailE0_E4 ++
              ([.make 1558 top 1559] ++ chainMidE4))))))) =
          tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++
            (tailD1_E4 ++ ([.pop (e015E sE4 + 3) (e015E sE4 + 4) 1559] ++ (tailE0_E4 ++
              ([.make 1558 top 1559] ++ chainMidE4))))) := by
        rw [tailD1_E4_splitSel]; simp only [List.append_assoc]
      rw [h', forward_pop15E]; exact erase_cx 1558 top 1559 _ hvPop59 t)
    (fun t => by
      have h' : tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++
          (tailD1_E4Pre ++ ([.pop 1560 (OB5.sig (sE4 + 14) (sE4 + 1048)) 1565] ++
            (tailD1_E4Post ++ ([.pop (e015E sE4 + 3) (e015E sE4 + 4) 1559] ++ (tailE0_E4 ++
              ([.make 1558 top 1559] ++ chainMidE4))))))) =
          tailD0_E4 ++ (pairGM false (scrB15E sE4) (a015E sE4 + 15) (bankW15E sE4 16) ++
            (tailD1_E4 ++ ([.pop (e015E sE4 + 3) (e015E sE4 + 4) 1559] ++ (tailE0_E4 ++
              ([.make 1558 top 1559] ++ chainMidE4))))) := by
        rw [tailD1_E4_splitSel]; simp only [List.append_assoc]
      rw [h', forward_pop15E]; exact erase_cx_back 1558 top 1559 _ (by decide) hvPop59 t)
  have haft_fwd (m : List Bool) : run (GateMirror.forward afterRowE4) m uA =
      run (GateMirror.forward afterPartE4) [] uA := by
    rw [redE4_aft_fprog, haft_rep.1 m, ← afterPartKeptE4_split5_red, vAftK.default_run m, hkept_eq []]
  have haft_rev (n : List Bool) : run (inverse afterRowE4) n (run (GateMirror.forward afterPartE4) [] uA) = uA := by
    rw [← haft_fwd [], redE4_aft_rprog, redE4_aft_fprog]; exact haft_rep.2 [] n
  have hred_eq (m : List Bool) : run leaveE4_h31 m s = run (GateMirror.forward afterPartE4) [] uA := by
    unfold leaveE4_h31; simp only [run_append, run_take]; rw [hbef_fwd, hbar_def, haft_fwd]
  have hold_eq (m : List Bool) : run leaveUnredE4_h31 m s = run (GateMirror.forward afterPartE4) [] uA := by
    unfold leaveUnredE4_h31; simp only [run_append, run_take]; rw [vBef.default_run, hbar_def, vAft.default_run]
  refine ⟨fun m => (hred_eq m).trans (hold_eq m).symm, fun m n => ?_⟩
  rw [hred_eq m]; unfold leaveInvE4_h31; simp only [run_append, run_take]
  rw [haft_rev, (hbar _).1, hbef_rev]

end ECDSAAdd.Entrant.StairPacket.Shadow15End.E4_h31
end Merge_W2A_E4LeaveB1

-- ===== MERGED W2A_E4LeaveB2 =====
section Merge_W2A_E4LeaveB2
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairPacket.Shadow15End.E4_h31

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.Shadow
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.ArchivePortAction
open ECDSAAdd.Entrant.StairPacket.Shadow15End
open ECDSAAdd.Entrant.StairPacket.Shadow15End.NativeJ15E
open ECDSAAdd.Entrant.StairPacket.Shadow15End.LeaveCut15E
open ECDSAAdd.Entrant.StairPacket.Shadow20.WideReference20
open SkywalkNat IntegerHigh

open private
  cells15E_eq swaps15E_not_target swaps15E_ge_2055
  box15E_of_leaveBox15E origin_phase15E flagEq15E
  recorded_equal15E cells15E_eq_local addG_all15E chainG_all15E
  from ECDSAAdd.Submission.Entrant.MainW3

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 650

/-! ### Section 1: `swapsE4_kept`, `archiveCutE4_h31_core`, `highZeroE4_h31`, `boundaryRailsE4_h31` -/

private theorem afterRowE4_not_swap :
    afterRowE4.all (fun g => decide (GateMirror.target g < 2055 - start15E e4)) = true := by
  simp only [afterRowE4, tailD0_E4, tailD1_E4Sel, tailD1_E4Pre, tailD1_E4Post, tailE0_E4, lowRestE4,
    storeHeadE4, chainMidE4, tailE1_E4, leaveLowCloseE4, leaveCloseE4, List.all_append, addG_all15E, chainG_all15E]
  decide +kernel

private theorem swapsE4_kept_leaveE4 (k : Fin 15) (m : List Bool) (s : State) :
    (run leaveE4_h31 m s).basis (swaps15E e4 k.val) = s.basis (swaps15E e4 k.val) := by
  have hnt := swaps15E_not_target e4
  have hge := swaps15E_ge_2055 e4 k
  have hbef : swaps15E e4 k.val ∉ (GateMirror.forward (beforeRow15E sE4)).map LeaveReadoutFrame.destination := by
    rw [LeaveJ7.dest_forward]; intro hm; obtain ⟨g, hg, eq⟩ := List.mem_map.mp hm
    exact Nat.not_le.mpr (eq ▸ of_decide_eq_true (List.all_eq_true.mp hnt.1 g hg)) hge
  have haft : swaps15E e4 k.val ∉ (GateMirror.forward afterRowE4).map LeaveReadoutFrame.destination := by
    rw [LeaveJ7.dest_forward]; intro hm; obtain ⟨g, hg, eq⟩ := List.mem_map.mp hm
    exact Nat.not_le.mpr (eq ▸ of_decide_eq_true (List.all_eq_true.mp afterRowE4_not_swap g hg)) hge
  have hbar : swaps15E e4 k.val ∉ wires (barrel15E sE4 false) := fun hw => by
    have hk' := List.all_eq_true.mp hnt.2.2 k (List.mem_finRange k)
    simp only [Bool.and_eq_true] at hk'
    rcases barrel15E_wires e4 false _ hw with ⟨i, hi, eq⟩ | ⟨i, hi, eq⟩ | ht
    · exact of_decide_eq_true (List.all_eq_true.mp hk'.1.1 ⟨i, hi⟩ (List.mem_finRange _)) eq
    · exact of_decide_eq_true (List.all_eq_true.mp hk'.1.2 ⟨i, hi⟩ (List.mem_finRange _)) eq
    · exact of_decide_eq_true (List.all_eq_true.mp hk'.2 _ ht) rfl
  simp only [leaveE4_h31, run_append, run_take]
  rw [LeaveReadoutFrame.preserved _ _ _ _ haft, run_preserves_outside _ _ _ _ hbar,
    LeaveReadoutFrame.preserved _ _ _ _ hbef]

attribute [local irreducible] run SkywalkNat.step barrel15E coreE4_h31Prog fullProgE4 beforeStoreE4 storeMappedE4 leaveE4_h31 leaveInvE4_h31 leaveUnredE4_h31 in
theorem archiveCutE4_h31_core (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs15E e4 s z g0 s0) (nextSmall : Shadow7.SmallIfFar 31 10 (step^[15] z)) :
    let out := run leaveE4_h31 m s
    physicalCells15E e4 out = SkywalkTrace.trace 15 (SkywalkRails.encode g0 s0 z.u z.v) ∧
    out.basis 1606 = decide (Shadow.far sbE4 15 z) ∧
    out.basis 1607 =
      (decide (Shadow.far sbE4 15 z) &&
        StairArchiveTrace.afterFlags (decide (z.v < z.u)) ((physicalCells15E e4 out).take 5)) ∧
    out.basis 1608 =
      (decide (Shadow.far sbE4 15 z) && HighBankSum.crossBit (TrueMiddle15E.d e4 z)) := by
  let xs := SkywalkTrace.trace 15 (SkywalkRails.encode g0 s0 z.u z.v)
  have ev := recordedEvents15E e4 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have w := wholeE4_h31_result s m z g0 s0 h nextSmall xs (SkywalkTrace.trace_length _ _)
    (LeaveJ7.Far.certifiedChain _ _ _ _ ⟨h.farSmall, h.endSmall⟩ h.odd)
    (LeaveJ7.Far.firstSwap _ _ _ _ ⟨h.farSmall, h.endSmall⟩ h.odd) (fun i hi => ev.1 i (by omega))
  have hred := (leaveE4_h31_pair s z g0 s0 h nextSmall).1 m
  have hkept : physicalCells15E e4 (run leaveE4_h31 m s) = xs := by
    unfold physicalCells15E
    rw [cells15E_eq e4, show xs = readCells (shape15E e4) 0 15 (mappedBasis15E e4 s.basis) from h.record.symm, cells15E_eq e4]
    apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk
    have ha : (run leaveE4_h31 m s).basis (start15E e4 + 16 + k) = s.basis (start15E e4 + 16 + k) := by
      rw [hred]; exact w.2.2.2.2.2.2.2.1 _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    have hb : (run leaveE4_h31 m s).basis (swaps15E e4 k) = s.basis (swaps15E e4 k) :=
      swapsE4_kept_leaveE4 ⟨k, hk⟩ m s
    exact Prod.ext ha hb
  dsimp only
  refine ⟨hkept, by rw [hred]; exact w.2.2.2.2.1, ?_, by rw [hred]; exact w.2.2.2.2.2.2.1⟩
  rw [hkept, hred, w.2.2.2.2.2.1]
  by_cases hf : Shadow.far sbE4 15 z
  · have hf' : Shadow.far (sb15E (start15E e4)) 15 z := hf
    rw [show sbE4 = sb15E (start15E e4) by decide, LeaveJ7.Far.orient _ _ ⟨h.farSmall, h.endSmall⟩ hf']
  · simp [hf]

attribute [local irreducible] run SkywalkNat.step barrel15E coreE4_h31Prog fullProgE4 beforeStoreE4 storeMappedE4 leaveE4_h31 leaveInvE4_h31 leaveUnredE4_h31 in
theorem highZeroE4_h31 (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs15E e4 s z g0 s0) (nextSmall : Shadow7.SmallIfFar 31 10 (step^[15] z))
    (top : ∀ q : Nat, a015E sE4 + 16 ≤ q → q ≤ 528 → s.basis q = false) :
    ∀ i : Fin (nextWpE4 - 2), (run leaveE4_h31 m s).basis (a015E sE4 + lowsE4 - 1 + i.val) = false := by
  have ⟨ha0, hb0, he0, hwp, hlw, hlo, hsE, hsb, hnw, hst4⟩ :
      a015E sE4 = 493 ∧ b015E sE4 = 823 ∧ e015E sE4 = 1610 ∧ wp15E sE4 = 37 ∧ liveW15E sE4 = 36 ∧
      lowsE4 = 7 ∧ sE4 = 425 ∧ sbE4 = 36 ∧ nextWpE4 = 32 ∧ start15E e4 = 425 := by decide
  let u := LeaveJ7.Admission.flags z g0 s0
  let xs := SkywalkTrace.trace 15 (SkywalkRails.encode g0 s0 z.u z.v)
  have ev := recordedEvents15E e4 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have w := wholeE4_h31_result s m z g0 s0 h nextSmall xs (SkywalkTrace.trace_length _ _)
    (LeaveJ7.Far.certifiedChain _ _ _ _ ⟨h.farSmall, h.endSmall⟩ h.odd)
    (LeaveJ7.Far.firstSwap _ _ _ _ ⟨h.farSmall, h.endSmall⟩ h.odd) (fun i hi => ev.1 i (by omega))
  have hc := coreE4_h31_result s m z g0 s0 h
  have hbs := beforeStoreE4_result s m z g0 s0 h nextSmall
  have hprev : s.basis (sE4 + 30) = u.1 := by
    have hr := h.ready.2.2.1
    have hp : sE4 + 30 = windowNet15E e4 (IntegerPacket.ports (shape15E e4) 15).previous := by decide
    dsimp only [u]; rw [hp]; cases hgu : (LeaveJ7.Admission.flags z g0 s0).1 <;> simpa [hgu] using hr
  have hlc := lowCloseE4_result s (run beforeStoreE4 m s) (m.drop (measurementCount beforeStoreE4))
    u.1 (PortalValues.negative u.2 (step^[15] z).u) ((step^[15] z).u + (step^[15] z).v)
    ((step^[15] z).u - (PortalValues.negative u.2 (step^[15] z).u).toNat)
    hprev hbs.2.2.2.2.2.2.2.1 hbs.2.2.2.2.2.2.1 hbs.2.2.2.2.2.2.2.2.1
  rw [(leaveE4_h31_pair s z g0 s0 h nextSmall).1 m]
  intro i
  have hi := i.isLt
  have hwb := w.2.2.2.2.2.2.2.2.2.2 (a015E sE4 + lowsE4 - 1 + i.val)
  rw [(movesE4_targets.2.2.2.2.2.2.1 i).2, writeBit, Function.update_of_ne (by unfold Wire at *; omega)] at hwb
  rw [hwb, show run storeMappedE4 m s =
      run (GateMirror.forward leaveLowCloseE4) (m.drop (measurementCount beforeStoreE4)) (run beforeStoreE4 m s) by
      unfold storeMappedE4; rw [run_append, run_take]]
  have hnotLow : (a015E sE4 + lowsE4 - 1 + i.val : Wire) ∉ RailPair.sites lowE4 := by
    intro hm; obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hm; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    rw [List.mem_range] at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with e | e <;> (unfold Wire at *; omega)
  have hnotHist : (a015E sE4 + lowsE4 - 1 + i.val : Wire) ∉ history15E e4 := by
    have hh : history15E e4 = (List.range 15).map (441 + ·) := by decide
    rw [hh]; intro hm; obtain ⟨k, hk, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hk; unfold Wire at *; omega
  have hnotSM : (a015E sE4 + lowsE4 - 1 + i.val : Wire) ∉ smallME4 := by
    intro hm; obtain ⟨k, hk, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hk; unfold Wire at *; omega
  rw [hlc.2.2.2 _ hnotLow hnotHist,
    hbs.2.2.2.2.2.2.2.2.2.1 _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega),
    hbs.2.2.2.2.2.2.2.2.2.2 _ (by unfold Wire at *; omega) (by unfold Wire at *; omega) hnotSM]
  by_cases hlt : lowsE4 + i.val < 17
  · have hfr : (columnsE4[lowsE4 + i.val]'(by simp [columnsE4]; exact hlt)).free = a015E sE4 + lowsE4 - 1 + i.val := by
      simp only [columnsE4, List.getElem_map, List.getElem_range, HighBankJoin.Column.free, decide_eq_true_eq]
      rw [if_neg (by omega)]; unfold Wire; omega
    have hcf := hc.2.2.1 ⟨lowsE4 + i.val, hlt⟩; dsimp only at hcf; rwa [hfr] at hcf
  · have haway : HighBankBarrel.outside (bankW15E sE4) (wp15E sE4 + 15) (a015E sE4 + lowsE4 - 1 + i.val) ∧
        (∀ col ∈ columnsE4, (a015E sE4 + lowsE4 - 1 + i.val : Wire) ≠ col.shadow ∧
          (a015E sE4 + lowsE4 - 1 + i.val : Wire) ≠ col.tube) := by
      have ht1 : ∀ (k : Fin (nextWpE4 - 2)) (t : Fin (wp15E sE4 + 15)),
          17 ≤ lowsE4 + k.val → bankW15E sE4 t.val ≠ a015E sE4 + lowsE4 - 1 + k.val := by decide +kernel
      have ht2 : ∀ (k : Fin (nextWpE4 - 2)) (t : Fin 17),
          17 ≤ lowsE4 + k.val → (a015E sE4 + lowsE4 - 1 + k.val : Wire) ≠ a015E sE4 - 1 + t.val ∧
            (a015E sE4 + lowsE4 - 1 + k.val : Wire) ≠ bankW15E sE4 t.val := by decide +kernel
      refine ⟨fun t ht e => ht1 i ⟨t, ht⟩ (by omega) e.symm, fun col hcol => ?_⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hcol; rw [List.mem_range] at ht; exact ht2 i ⟨t, ht⟩ (by omega)
    rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by omega) (by omega) (by omega) (by omega) haway.1 haway.2,
      show entryLeave15E sE4 = entryLeave15E (start15E e4) by rw [hst4, hsE]]
    have ha4 : a015E (start15E e4) = 493 ∧ b015E (start15E e4) = 823 ∧ e015E (start15E e4) = 1610 := by decide
    rw [entry15E_keep e4 _ (by omega) s m]
    exact top _ (by omega) (by omega)

attribute [local irreducible] run SkywalkNat.step leaveE4_h31 leaveUnredE4_h31 in
theorem boundaryRailsE4_h31 (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs15E e4 s z g0 s0) (nextSmall : Shadow7.SmallIfFar 31 10 (step^[15] z))
    (top : ∀ q : Nat, a015E sE4 + 16 ≤ q → q ≤ 528 → s.basis q = false)
    (raw : State)
    (input : let a := step^[15] z; let u := LeaveJ7.Admission.flags z g0 s0
      SkywalkIntegerInput (L15E e4) (SkywalkRails.encode u.1 u.2 a.u a.v).a
        (SkywalkRails.encode u.1 u.2 a.u a.v).b u.1 raw.basis) :
    let o := pullState (OB5.sig 439) raw
    let out := run leaveE4_h31 m s
    (∀ i : Fin 43, out.basis (456 + i.val) = o.basis (456 + i.val) ∧ out.basis (786 + i.val) = o.basis (786 + i.val)) ∧
    ∀ i : Fin 30,
      out.basis (499 + i.val) = false ∧
      out.basis (829 + i.val) = (if o.basis 455 then o.basis (829 + i.val) else o.basis (499 + i.val)) := by
  let a := step^[15] z
  let r15 := step^[15] (TrueMiddle15E.r e4 z)
  let u := LeaveJ7.Admission.flags z g0 s0
  let xs := SkywalkTrace.trace 15 (SkywalkRails.encode g0 s0 z.u z.v)
  let o := pullState (OB5.sig 439) raw
  have ev := recordedEvents15E e4 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have w := wholeE4_h31_result s m z g0 s0 h nextSmall xs (SkywalkTrace.trace_length _ _)
    (LeaveJ7.Far.certifiedChain _ _ _ _ ⟨h.farSmall, h.endSmall⟩ h.odd)
    (LeaveJ7.Far.firstSwap _ _ _ _ ⟨h.farSmall, h.endSmall⟩ h.odd) (fun i hi => ev.1 i (by omega))
  have hz := highZeroE4_h31 s m z g0 s0 h nextSmall top
  have hred := (leaveE4_h31_pair s z g0 s0 h nextSmall).1 m
  have orient : o.basis 455 = u.1 := by
    have geo : (L15E e4).previous = OB5.sig 439 455 := by decide
    change raw.basis (OB5.sig 439 455) = u.1; rw [← geo]; exact input.2.2.1
  have law := LeaveRestoreTruth.truth_shadow7 sbE4 z h.farSmall u.2
  have hr440 : railP (start15E e4 + 15) = 73 := by decide
  dsimp only
  constructor
  · intro i
    have fit : i.val < railP (start15E e4 + 15) := by have := i.isLt; omega
    have ref := wide15E e4 a u.1 u.2 raw input ⟨i.val, fit⟩
    dsimp only at ref
    change o.basis (456 + i.val) = _ ∧ o.basis (786 + i.val) = _ at ref
    by_cases low : i.val < 36
    · have hw := short15E e4 r15 u.1 u.2 s h.ready ⟨i.val, low⟩
      dsimp only at hw
      have u1 : (run leaveE4_h31 m s).basis (456 + i.val) = s.basis (456 + i.val) :=
        leaveE4_h31_keeps _ (by unfold leaveBox15E a015E b015E sE4 sb15E Wire; omega) m s
      have u2 : (run leaveE4_h31 m s).basis (786 + i.val) = s.basis (786 + i.val) :=
        leaveE4_h31_keeps _ (by unfold leaveBox15E a015E b015E sE4 sb15E Wire; omega) m s
      have htb1 : (a.u + a.v).testBit i.val = (r15.u + r15.v).testBit i.val := by
        have h1 := congrArg (fun n => n.testBit i.val) law.2.2.2
        simpa only [Nat.testBit_mod_two_pow, decide_eq_true low, Bool.true_and] using h1
      have htb2 : (a.u - (PortalValues.negative u.2 a.u).toNat).testBit i.val =
          (r15.u - (PortalValues.negative u.2 r15.u).toNat).testBit i.val := by
        have h1 := congrArg (fun n => n.testBit i.val) law.2.2.1
        change ((a.u - (PortalValues.negative u.2 r15.u).toNat) % 2 ^ sbE4).testBit i.val =
          ((r15.u - (PortalValues.negative u.2 r15.u).toNat) % 2 ^ sbE4).testBit i.val at h1
        have heqN : PortalValues.negative u.2 a.u = PortalValues.negative u.2 r15.u := law.1
        rw [heqN]
        simpa only [Nat.testBit_mod_two_pow, decide_eq_true low, Bool.true_and] using h1
      change s.basis (456 + i.val) = _ ∧ s.basis (786 + i.val) = _ at hw
      rw [u1, u2, hw.1, hw.2, ref.1, ref.2, htb1, htb2, show PortalValues.negative u.2 a.u = PortalValues.negative u.2 r15.u from law.1]
      exact ⟨rfl, rfl⟩
    · have hk : i.val - 36 < lowsE4 := by have := i.isLt; unfold lowsE4; omega
      have hwl := w.2.2.2.2.2.2.2.2.1 ⟨i.val - 36, hk⟩
      have ha4 : a015E sE4 = 493 := by decide
      have hb4 : b015E sE4 = 823 := by decide
      have ha_eq : a015E sE4 - 1 + (i.val - 36) = 456 + i.val := by omega
      have hb_eq : b015E sE4 - 1 + (i.val - 36) = 786 + i.val := by omega
      have hs_eq : sbE4 + (i.val - 36) = i.val := by unfold sbE4; omega
      rw [ha_eq, hb_eq, hs_eq] at hwl
      rw [hred, hwl.1, hwl.2, ref.1, ref.2]; exact ⟨rfl, rfl⟩
  · intro i
    have fit : 43 + i.val < railP (start15E e4 + 15) := by have := i.isLt; omega
    have ref := wide15E e4 a u.1 u.2 raw input ⟨43 + i.val, fit⟩
    dsimp only at ref
    have hs4 : start15E e4 = 425 := by decide
    have ha4 : a015E sE4 = 493 := by decide
    have hb4 : b015E sE4 = 823 := by decide
    have hlo : lowsE4 = 7 := rfl
    have ha_eq : start15E e4 + 31 + (43 + i.val) = 499 + i.val := by omega
    have hb_eq : 786 + (43 + i.val) = 829 + i.val := by omega
    rw [ha_eq, hb_eq] at ref
    have hhi := w.2.2.2.2.2.2.2.2.2.1 ⟨i.val, i.isLt⟩
    have hzi := hz ⟨i.val, i.isLt⟩
    have ha_eq2 : a015E sE4 + lowsE4 - 1 + i.val = 499 + i.val := by omega
    have hb_eq2 : b015E sE4 + lowsE4 - 1 + i.val = 829 + i.val := by omega
    have hs_eq2 : sbE4 + lowsE4 + i.val = 43 + i.val := by unfold sbE4 lowsE4; omega
    rw [ha_eq2] at hzi; rw [hb_eq2, hs_eq2] at hhi
    refine ⟨hzi, ?_⟩
    dsimp only [o] at orient ref
    rw [hs4] at ref
    rw [hred, hhi, orient, ref.1, ref.2]
    cases u.1 <;> rfl

/-! ### Section 2: `zerosE4_h31`, `boundaryCleanE4_h31`, `releasedActualE4_h31`, `frameHistoryE4_h31` -/

def zerosE4_h31 : List Nat :=
  List.range' 1556 (1603 - 1556) ++ List.range' 1609 (1630 - 1609) ++ List.range' 859 (873 - 858)

private theorem colE4_free_03 : ∀ k : Fin 3, (columnsE4[k.val]'(by simp [columnsE4]; omega)).free = 1610 + k.val := by decide
private theorem colE4_free_37 : ∀ k : Fin 4, (columnsE4[3 + k.val]'(by simp [columnsE4]; omega)).free = 840 + k.val := by decide

private theorem srcE4_zeros_class : ∀ q ∈ zerosE4_h31,
    let p : Nat := LeaveRelocation.source movesE4 q
    p = 1614 ∨ p = 1556 ∨ (1559 ≤ p ∧ p ≤ 1597) ∨ (1610 ≤ p ∧ p ≤ 1612) ∨
    (1618 ≤ p ∧ p ≤ 1619) ∨ (1623 ≤ p ∧ p ≤ 1629) ∨
    (829 ≤ p ∧ p ≤ 838) ∨ p = 839 ∨ (840 ≤ p ∧ p ≤ 843) ∨
    (1598 ≤ p ∧ p ≤ 1609) ∨ (1620 ≤ p ∧ p ≤ 1622) := by
  have h : zerosE4_h31.all (fun q =>
      let p : Nat := LeaveRelocation.source movesE4 q
      decide (p = 1614 ∨ p = 1556 ∨ (1559 ≤ p ∧ p ≤ 1597) ∨ (1610 ≤ p ∧ p ≤ 1612) ∨
        (1618 ≤ p ∧ p ≤ 1619) ∨ (1623 ≤ p ∧ p ≤ 1629) ∨
        (829 ≤ p ∧ p ≤ 838) ∨ p = 839 ∨ (840 ≤ p ∧ p ≤ 843) ∨
        (1598 ≤ p ∧ p ≤ 1609) ∨ (1620 ≤ p ∧ p ≤ 1622))) = true := by decide +kernel
  exact fun q hq => of_decide_eq_true (List.all_eq_true.mp h q hq)

attribute [local irreducible] run SkywalkNat.step barrel15E coreE4_h31Prog fullProgE4 beforeStoreE4 storeMappedE4 leaveE4_h31 leaveInvE4_h31 leaveUnredE4_h31 in
theorem boundaryCleanE4_h31 (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : Inputs15E e4 s z g0 s0) (nextSmall : Shadow7.SmallIfFar 31 10 (step^[15] z))
    (quiet : ∀ q : Nat, e015E sE4 + 8 ≤ q → q < 1630 → s.basis q = false) :
    ∀ q ∈ zerosE4_h31, (run leaveE4_h31 m s).basis q = false := by
  have ⟨ha0, hb0, he0, hwp, hlw, hlo, hsE, hsb, hst4⟩ :
      a015E sE4 = 493 ∧ b015E sE4 = 823 ∧ e015E sE4 = 1610 ∧ wp15E sE4 = 37 ∧ liveW15E sE4 = 36 ∧
      lowsE4 = 7 ∧ sE4 = 425 ∧ sbE4 = 36 ∧ start15E e4 = 425 := by decide
  let u := LeaveJ7.Admission.flags z g0 s0
  let xs := SkywalkTrace.trace 15 (SkywalkRails.encode g0 s0 z.u z.v)
  have ev := recordedEvents15E e4 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have w := wholeE4_h31_result s m z g0 s0 h nextSmall xs (SkywalkTrace.trace_length _ _)
    (LeaveJ7.Far.certifiedChain _ _ _ _ ⟨h.farSmall, h.endSmall⟩ h.odd)
    (LeaveJ7.Far.firstSwap _ _ _ _ ⟨h.farSmall, h.endSmall⟩ h.odd) (fun i hi => ev.1 i (by omega))
  have hc := coreE4_h31_result s m z g0 s0 h
  have hbs := beforeStoreE4_result s m z g0 s0 h nextSmall
  have hprev : s.basis (sE4 + 30) = u.1 := by
    have hr := h.ready.2.2.1
    have hp : sE4 + 30 = windowNet15E e4 (IntegerPacket.ports (shape15E e4) 15).previous := by decide
    dsimp only [u]; rw [hp]; cases hgu : (LeaveJ7.Admission.flags z g0 s0).1 <;> simpa [hgu] using hr
  have hlc := lowCloseE4_result s (run beforeStoreE4 m s) (m.drop (measurementCount beforeStoreE4))
    u.1 (PortalValues.negative u.2 (step^[15] z).u) ((step^[15] z).u + (step^[15] z).v)
    ((step^[15] z).u - (PortalValues.negative u.2 (step^[15] z).u).toNat)
    hprev hbs.2.2.2.2.2.2.2.1 hbs.2.2.2.2.2.2.1 hbs.2.2.2.2.2.2.2.2.1
  let v := run storeMappedE4 m s
  have hv_eq : v = run (GateMirror.forward leaveLowCloseE4) (m.drop (measurementCount beforeStoreE4)) (run beforeStoreE4 m s) := by
    unfold v storeMappedE4; rw [run_append, run_take]
  have notLow (p : Wire) (hp : (p < 492 ∨ 499 ≤ p) ∧ (p < 822 ∨ 829 ≤ p)) : p ∉ RailPair.sites lowE4 := by
    intro hm; obtain ⟨pr, hpr, hq'⟩ := List.mem_flatMap.mp hm; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hpr
    rw [List.mem_range] at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with e | e <;> (unfold Wire at *; omega)
  have notHist (p : Wire) (hp : p < 441 ∨ 455 < p) : p ∉ history15E e4 := by
    have hh : history15E e4 = (List.range 15).map (441 + ·) := by decide
    rw [hh]; intro hm; obtain ⟨k, hk, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hk; unfold Wire at *; omega
  have notSM (p : Wire) (hp : p < 823 ∨ 829 ≤ p) : p ∉ smallME4 := by
    intro hm; obtain ⟨k, hk, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hk; unfold Wire at *; omega
  have hv_core (p : Nat) (h56 : p ≠ 1556) (h57 : p ≠ 1557) (h58 : p ≠ 1558)
      (hl : (p < 492 ∨ 499 ≤ p) ∧ (p < 822 ∨ 829 ≤ p)) (hh : p < 441 ∨ 455 < p) :
      v.basis p = (run coreE4_h31Prog m s).basis p := by
    rw [hv_eq, hlc.2.2.2 p (notLow p hl) (notHist p hh),
      hbs.2.2.2.2.2.2.2.2.2.1 p h56 h57 h58,
      hbs.2.2.2.2.2.2.2.2.2.2 p h57 h58 (notSM p (by unfold Wire at *; omega))]
  have hquiet_out : ∀ p : Nat, (1618 ≤ p ∧ p ≤ 1619) ∨ (1623 ≤ p ∧ p ≤ 1629) ∨ p = 839 →
      HighBankBarrel.outside (bankW15E sE4) (wp15E sE4 + 15) p ∧
      (∀ r ∈ columnsE4, (p : Wire) ≠ r.shadow ∧ (p : Wire) ≠ r.tube) := by
    have ht : ∀ p : Fin 1630, ((1618 ≤ p.val ∧ p.val ≤ 1619) ∨ (1623 ≤ p.val ∧ p.val ≤ 1629) ∨ p.val = 839) →
        (∀ t : Fin (wp15E sE4 + 15), bankW15E sE4 t.val ≠ p.val) ∧
        (∀ t : Fin 17, (p.val : Wire) ≠ a015E sE4 - 1 + t.val ∧ (p.val : Wire) ≠ bankW15E sE4 t.val) := by
      decide +kernel
    intro p hp
    have hlt : p < 1630 := by omega
    have hr := ht ⟨p, hlt⟩ hp
    refine ⟨fun t ht' e => hr.1 ⟨t, ht'⟩ e.symm, fun r hmem => ?_⟩
    obtain ⟨t, ht', rfl⟩ := List.mem_map.mp hmem; rw [List.mem_range] at ht'; exact hr.2 ⟨t, ht'⟩
  have h1598_live : ∀ k : Fin 12, (1598 + k.val : Wire) = liveE4 (37 + k.val) := by decide +kernel
  have h1620_live : ∀ k : Fin 3, (1620 + k.val : Wire) = liveE4 (49 + k.val) := by decide +kernel
  rw [(leaveE4_h31_pair s z g0 s0 h nextSmall).1 m]
  intro q hq
  rw [w.2.2.2.2.2.2.2.2.2.2 q]
  have hcl := srcE4_zeros_class q hq; dsimp only at hcl
  generalize LeaveRelocation.source movesE4 q = p at hcl ⊢
  rcases hcl with hp | hp | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | hp | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hp, he0]; simp [writeBit]
  · rw [hp, writeBit, Function.update_of_ne (by unfold Wire; omega)]
    change v.basis 1556 = false
    rw [hv_eq, hlc.2.2.2 1556 (notLow 1556 (by decide)) (notHist 1556 (by decide))]; exact hbs.2.1
  · rw [writeBit, Function.update_of_ne (by unfold Wire; omega)]
    exact (hv_core p (by omega) (by omega) (by omega) (by omega) (by omega)).trans (hc.2.2.2.1 p h1 h2)
  · rw [writeBit, Function.update_of_ne (by unfold Wire; omega)]
    rw [hv_core p (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hfr : (columnsE4[p - 1610]'(by simp [columnsE4]; unfold Wire at *; omega)).free = p := by
      have h1' := colE4_free_03 ⟨p - 1610, by unfold Wire at *; omega⟩
      dsimp only at h1'
      have he : 1610 + ((p : Nat) - 1610) = (p : Nat) := by unfold Wire at *; omega
      simpa only [he] using h1'
    have hcf := hc.2.2.1 ⟨p - 1610, by omega⟩; dsimp only at hcf; rw [hfr] at hcf; exact hcf
  · rw [writeBit, Function.update_of_ne (by unfold Wire; omega)]
    rw [hv_core p (by omega) (by omega) (by omega) (by omega) (by omega)]
    have ho := hquiet_out p (Or.inl ⟨h1, h2⟩)
    rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p (by omega) (by omega) (by omega) (by omega) ho.1 ho.2,
      show entryLeave15E sE4 = entryLeave15E (start15E e4) by rw [hst4, hsE]]
    have ha4 : a015E (start15E e4) = 493 ∧ b015E (start15E e4) = 823 ∧ e015E (start15E e4) = 1610 := by decide
    exact (entry15E_keep e4 p (by omega) s m).trans (quiet p (by omega) (by omega))
  · rw [writeBit, Function.update_of_ne (by unfold Wire; omega)]
    rw [hv_core p (by omega) (by omega) (by omega) (by omega) (by omega)]
    have ho := hquiet_out p (Or.inr (Or.inl ⟨h1, h2⟩))
    rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p (by omega) (by omega) (by omega) (by omega) ho.1 ho.2,
      show entryLeave15E sE4 = entryLeave15E (start15E e4) by rw [hst4, hsE]]
    have ha4 : a015E (start15E e4) = 493 ∧ b015E (start15E e4) = 823 ∧ e015E (start15E e4) = 1610 := by decide
    exact (entry15E_keep e4 p (by omega) s m).trans (quiet p (by omega) (by omega))
  · rw [writeBit, Function.update_of_ne (by unfold Wire; omega)]
    rw [hv_core p (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hb4 : b015E (start15E e4) = 823 := by decide
    exact (regValue_zero _ _).mp hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p
      (List.mem_map.mpr ⟨p - 823, List.mem_range.mpr (by omega), by unfold Wire; omega⟩)
  · rw [hp, writeBit, Function.update_of_ne (by unfold Wire; omega)]
    rw [hv_core 839 (by omega) (by omega) (by omega) (by omega) (by omega)]
    have ho := hquiet_out 839 (Or.inr (Or.inr rfl))
    rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2 839 (by omega) (by omega) (by omega) (by omega) ho.1 ho.2,
      show entryLeave15E sE4 = entryLeave15E (start15E e4) by rw [hst4, hsE]]
    have ha4 : a015E (start15E e4) = 493 ∧ b015E (start15E e4) = 823 ∧ e015E (start15E e4) = 1610 := by decide
    exact (entry15E_keep e4 839 (by omega) s m).trans (by simpa only [show b015E (start15E e4) + 16 = 839 by decide] using h.parked)
  · rw [writeBit, Function.update_of_ne (by unfold Wire; omega)]
    rw [hv_core p (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hfr : (columnsE4[p - 837]'(by simp [columnsE4]; unfold Wire at *; omega)).free = p := by
      have hk : (p : Nat) - 840 < 4 := by unfold Wire at *; omega
      have h1' := colE4_free_37 ⟨p - 840, hk⟩
      dsimp only at h1'
      have he1 : 3 + ((p : Nat) - 840) = (p : Nat) - 837 := by unfold Wire at *; omega
      have he2 : 840 + ((p : Nat) - 840) = (p : Nat) := by unfold Wire at *; omega
      simpa only [he1, he2] using h1'
    have hcf := hc.2.2.1 ⟨p - 837, by omega⟩; dsimp only at hcf; rw [hfr] at hcf; exact hcf
  · rw [writeBit, Function.update_of_ne (by unfold Wire; omega)]
    have hql : (p : Wire) = liveE4 (37 + (p - 1598)) := by
      have h1' := h1598_live ⟨p - 1598, by unfold Wire at *; omega⟩
      dsimp only at h1'
      have he : 1598 + ((p : Nat) - 1598) = (p : Nat) := by unfold Wire at *; omega
      simpa only [he] using h1'
    have hlw4 : liveW15E (start15E e4) = 36 := by decide
    change v.basis p = false
    rw [hv_core p (by omega) (by omega) (by omega) (by omega) (by omega), hql, hc.2.1 _ (by omega)]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h.fit (Nat.pow_le_pow_right (by decide) (by unfold Wire at *; omega)))
  · rw [writeBit, Function.update_of_ne (by unfold Wire; omega)]
    have hql : (p : Wire) = liveE4 (49 + (p - 1620)) := by
      have h1' := h1620_live ⟨p - 1620, by unfold Wire at *; omega⟩
      dsimp only at h1'
      have he : 1620 + ((p : Nat) - 1620) = (p : Nat) := by unfold Wire at *; omega
      simpa only [he] using h1'
    have hlw4 : liveW15E (start15E e4) = 36 := by decide
    change v.basis p = false
    rw [hv_core p (by omega) (by omega) (by omega) (by omega) (by omega), hql, hc.2.1 _ (by omega)]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h.fit (Nat.pow_le_pow_right (by decide) (by unfold Wire at *; omega)))

attribute [local irreducible] run SkywalkNat.step leaveE4_h31 in
theorem releasedActualE4_h31 (x p : Nat) (good : Bounds x p) (raw v : State)
    (dom : Domain 425 x p raw) (m : List Bool)
    (pre : ∀ q : Wire, (q = 425 + 31 + railP 440) ∨ (1301 ≤ q ∧ q ≤ 1058 + 425) → v.basis q = false)
    (clear : ∀ q ∈ zerosE4_h31, (run leaveE4_h31 m v).basis q = false) :
    ∀ q : Wire, releasedSite15E e4 q →
      (run leaveE4_h31 m v).basis q = (Shadow20.WideReference20.origin 425 15 15 raw v).basis q := by
  intro q site
  have ho := releasedOrigin15E e4 x p good raw v dom q site
  have ⟨hs4, hp4, hr440, hr425⟩ : start15E e4 = 425 ∧ prevLen15E e4 = 15 ∧ railP 440 = 73 ∧ railP 425 = 88 := by decide
  rw [hs4, hp4] at ho; rw [ho]
  unfold releasedSite15E at site; rw [hs4, hr440, hr425] at site
  have hbT : bTopP 425 = 873 := by decide
  have haE : a015E 425 = 493 ∧ b015E 425 = 823 ∧ sb15E 425 = 36 := by decide
  rcases site with hq | ⟨lo, hi⟩ | ⟨lo, hi⟩
  · rw [leaveE4_h31_keeps q (by unfold leaveBox15E sE4; rw [hbT, haE.1, haE.2.1]; unfold Wire at *; omega) m v]
    exact pre q (Or.inl (by rw [hr440]; exact hq))
  · exact clear q (by simp only [zerosE4_h31, List.mem_append, List.mem_range'_1]; right; unfold Wire at *; omega)
  · rw [leaveE4_h31_keeps q (by unfold leaveBox15E sE4; rw [hbT, haE.1, haE.2.1]; unfold Wire at *; omega) m v]
    exact pre q (Or.inr ⟨lo, hi⟩)

attribute [local irreducible] run SkywalkNat.step leaveE4_h31 in
theorem frameHistoryE4_h31 (x p : Nat) (good : Bounds x p) (raw s : State) (m : List Bool) (g sg : Bool)
    (domain : Domain 425 x p raw)
    (input : InputAt 425 (SkywalkRails.encode g sg (unsigned 425 x p).u (unsigned 425 x p).v) raw)
    (record : physicalCells15E e4 s = SkywalkTrace.trace 15 (SkywalkRails.encode g sg (unsigned 425 x p).u (unsigned 425 x p).v))
    (kept : physicalCells15E e4 (run leaveE4_h31 m s) = physicalCells15E e4 s)
    (extra : ∀ q : Wire, releasedSite15E e4 q →
      (run leaveE4_h31 m s).basis q = (Shadow20.WideReference20.origin 425 15 15 raw s).basis q) :
    ∀ q, leftovers15E e4 q →
      (run leaveE4_h31 m s).basis q = (Shadow20.WideReference20.origin 425 15 15 raw s).basis q := by
  let out := run leaveE4_h31 m s
  let o := Shadow20.WideReference20.origin 425 15 15 raw s
  have agree (k : Fin 15) : out.basis (441 + k.val) = o.basis (441 + k.val) ∧
      out.basis (swaps15E e4 k.val) = o.basis (swaps15E e4 k.val) := by
    have old := recorded_equal15E e4 x p good raw s domain g sg input record k
    have hnow := congrArg (fun l : List (Bool × Bool) => l[k.val]?) kept
    dsimp only at hnow; unfold physicalCells15E at hnow
    rw [cells15E_eq_local e4 out.basis, cells15E_eq_local e4 s.basis] at hnow
    have hlt1 : k.val < ((List.range 15).map (fun r => (out.basis (start15E e4 + 16 + r), out.basis (swaps15E e4 r)))).length := by simp [k.isLt]
    have hlt2 : k.val < ((List.range 15).map (fun r => (s.basis (start15E e4 + 16 + r), s.basis (swaps15E e4 r)))).length := by simp [k.isLt]
    rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hnow
    simp only [Option.some.injEq, List.getElem_map, List.getElem_range] at hnow
    have eq := hnow.trans old; exact ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩
  have inSites : (440 : Wire) ∈ Shadow20.WideReference20.sites 425 15 15 := by decide +kernel
  have previous : out.basis 440 = o.basis 440 := by
    rw [show o.basis 440 = s.basis 440 from Shadow20.WideReference20.inside _ _ _ _ _ _ inSites]
    exact leaveE4_h31_keeps 440 (by decide) m s
  intro q residual; unfold leftovers15E at residual
  have hs4 : start15E e4 = 425 := by decide
  rw [hs4] at residual
  rcases residual with ⟨lo, hi⟩ | ⟨lo, hi⟩ | rel | ⟨lo, hi, top⟩
  · by_cases e : (q : Nat) = 440
    · rw [e]; exact previous
    · have a := (agree ⟨q - 441, by unfold Wire at *; omega⟩).1; dsimp only at a
      rwa [show 441 + ((q : Nat) - 441) = q by unfold Wire at *; omega] at a
  · by_cases moved : 1301 ≤ (q : Nat)
    · exact extra q (Or.inr (Or.inr ⟨moved, by rw [hs4]; unfold Wire at *; omega⟩))
    · have a := (agree ⟨q - 1469, by unfold Wire at *; omega⟩).2; dsimp only at a
      rwa [show swaps15E e4 ((q : Nat) - 1469) = q by
        unfold swaps15E OB5.sig; rw [hs4, if_neg (by unfold Wire at *; omega)]; unfold Wire at *; omega] at a
  · exact extra q rel
  · have a := (agree ⟨1644 - q, by unfold Wire at *; omega⟩).2; dsimp only at a
    rwa [show swaps15E e4 (1644 - (q : Nat)) = q by
      unfold swaps15E OB5.sig; rw [hs4, if_pos (by unfold Wire at *; omega)]; unfold Wire at *; omega] at a

/-! ### Section 3: `assembleCutE4_h31` & `endpointE4_h31` -/

theorem assembleCutE4_h31 (s o : State) (neg far long : Bool)
    (phase : s.phase = o.phase)
    (sign : s.basis 1605 = neg) (mode : s.basis 1603 = far) (side : s.basis 1604 = long)
    (low : ∀ i : Fin 43, s.basis (456 + i.val) = o.basis (456 + i.val) ∧ s.basis (786 + i.val) = o.basis (786 + i.val))
    (high : ∀ i : Fin 30, s.basis (499 + i.val) = false ∧
      s.basis (829 + i.val) = (if o.basis 455 then o.basis (829 + i.val) else o.basis (499 + i.val)))
    (ext : ∀ q : Wire, ¬ Shadow20.WideReference20.Box20 425 15 q → ¬ leftovers15E e4 q →
      ¬ (2070 ≤ (q : Nat) + 425 ∧ (q : Nat) ≤ 1812) → s.basis q = o.basis q)
    (mirror : ∀ q : Nat, 2070 ≤ q + 425 → q ≤ 1812 → s.basis q = o.basis q)
    (left : ∀ q, leftovers15E e4 q → s.basis q = o.basis q)
    (clear : ∀ q ∈ zerosE4_h31, s.basis q = false)
    (carry : ∀ q : Nat, 1556 ≤ q → q + 425 ≤ 2054 → q ≤ 1812 → o.basis q = false) :
    PackedCut Shadow10End_h31.EnterJE5.lowerPairs Shadow10End_h31.EnterJE5.upperPairs 455 1605 1603 1604 neg far long o
      (eraseSites Shadow10End_h31.EnterJE5.pending s) := by
  have hlp : Shadow10End_h31.EnterJE5.lowerPairs = [(497, 827), (498, 828)] := by decide
  have hhp : Shadow10End_h31.EnterJE5.upperPairs = (List.range 30).map (fun i => (499 + i, 829 + i)) := by decide
  have hsrc : Shadow10End_h31.EnterJE5.pending = [1606, 1607, 1608] := rfl
  have away (q : Wire) (small : q < 1556) : (eraseSites Shadow10End_h31.EnterJE5.pending s).basis q = s.basis q := by
    have no : q ∉ Shadow10End_h31.EnterJE5.pending := by rw [hsrc]; simp only [List.mem_cons, List.not_mem_nil, or_false, Wire] at *; omega
    simp only [eraseSites, if_neg no]
  have flagOff (q : Wire) (hq : q = 1605 ∨ q = 1603 ∨ q = 1604) : (eraseSites Shadow10End_h31.EnterJE5.pending s).basis q = s.basis q := by
    have no : q ∉ Shadow10End_h31.EnterJE5.pending := by rw [hsrc]; rcases hq with rfl | rfl | rfl <;> decide
    simp only [eraseSites, if_neg no]
  refine ⟨phase, by rw [flagOff _ (Or.inl rfl)]; exact sign, by rw [flagOff _ (Or.inr (Or.inl rfl))]; exact mode,
    by rw [flagOff _ (Or.inr (Or.inr rfl))]; exact side, ?_, ?_, ?_⟩
  · intro pair mem; rw [hlp] at mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> dsimp only
    · rw [away _ (by decide), away _ (by decide)]; exact low ⟨41, by decide⟩
    · rw [away _ (by decide), away _ (by decide)]; exact low ⟨42, by decide⟩
  · intro pair mem; rw [hhp] at mem; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem; rw [List.mem_range] at hi; dsimp only
    rw [away _ (by unfold Wire; omega), away _ (by unfold Wire; omega)]; exact high ⟨i, hi⟩
  · intro q notN notF notU notLo notHi
    by_cases pend : q ∈ Shadow10End_h31.EnterJE5.pending
    · have r : 1556 ≤ (q : Nat) ∧ (q : Nat) + 425 ≤ 2054 ∧ (q : Nat) ≤ 1812 := by
        rw [hsrc] at pend; simp only [List.mem_cons, List.not_mem_nil, or_false] at pend
        rcases pend with rfl | rfl | rfl <;> (unfold Wire at *; omega)
      simp only [eraseSites, if_pos pend]; exact (carry q r.1 r.2.1 r.2.2).symm
    simp only [eraseSites, if_neg pend]
    by_cases lf : leftovers15E e4 q
    · exact left q lf
    by_cases mr : 2070 ≤ (q : Nat) + 425 ∧ (q : Nat) ≤ 1812
    · exact mirror q mr.1 mr.2
    by_cases bx : Shadow20.WideReference20.Box20 425 15 q
    · have hbx : (456 ≤ (q : Nat) ∧ (q : Nat) ≤ 498) ∨ (786 ≤ (q : Nat) ∧ (q : Nat) ≤ 828) ∨
          (1556 ≤ (q : Nat) ∧ (q : Nat) ≤ 1602) ∨ (1609 ≤ (q : Nat) ∧ (q : Nat) ≤ 1629) := by
        unfold Shadow20.WideReference20.Box20 at bx
        rw [WideReference.route_eq 425 (by decide), WideReference.route_eq 439 (by decide)] at bx
        simp only [show ¬(439 < 225) by decide, show ¬(439 < 257) by decide,
          show ¬(425 < 225) by decide, show ¬(425 < 257) by decide, ↓reduceIte] at bx
        have hnoHi : ¬(499 ≤ (q : Nat) ∧ (q : Nat) ≤ 528) ∧ ¬(829 ≤ (q : Nat) ∧ (q : Nat) ≤ 858) := by
          constructor
          · rintro ⟨h1, h2⟩; exact notHi (List.mem_flatMap.mpr ⟨(q, q + 330), by
              rw [hhp]; exact List.mem_map.mpr ⟨q - 499, List.mem_range.mpr (by unfold Wire at *; omega), Prod.ext (by unfold Wire at *; omega) (by unfold Wire at *; omega)⟩, by simp⟩)
          · rintro ⟨h1, h2⟩; exact notHi (List.mem_flatMap.mpr ⟨(q - 330, q), by
              rw [hhp]; exact List.mem_map.mpr ⟨q - 829, List.mem_range.mpr (by unfold Wire at *; omega), Prod.ext (by unfold Wire at *; omega) (by unfold Wire at *; omega)⟩, by simp⟩)
        have ⟨hs4, h529, h858, h873⟩ : start15E e4 = 425 ∧ start15E e4 + 31 + railP (start15E e4 + 15) = 529 ∧
            785 + railP (start15E e4 + 15) = 858 ∧ 785 + railP (start15E e4) = 873 := by decide
        have hnoLf : ¬(440 ≤ (q : Nat) ∧ (q : Nat) ≤ 455) ∧ ¬(1469 ≤ (q : Nat) ∧ (q : Nat) ≤ 1483) ∧ (q : Nat) ≠ 529 ∧ ¬(859 ≤ (q : Nat) ∧ (q : Nat) ≤ 873) ∧
            ¬(1630 ≤ (q : Nat) ∧ (q : Nat) ≤ 1644) := by
          refine ⟨fun h => lf (Or.inl ⟨by unfold Wire at *; omega, by unfold Wire at *; omega⟩),
            fun h => lf (Or.inr (Or.inl ⟨by unfold Wire at *; omega, by unfold Wire at *; omega⟩)),
            fun h => lf (Or.inr (Or.inr (Or.inl (Or.inl (by unfold Wire at *; omega))))),
            fun h => lf (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨by unfold Wire at *; omega, by unfold Wire at *; omega⟩))))),
            fun h => lf (Or.inr (Or.inr (Or.inr ⟨by unfold Wire at *; omega, by unfold Wire at *; omega, by unfold Wire at *; omega⟩)))⟩
        have hnoP : (q : Nat) ≠ 1606 ∧ (q : Nat) ≠ 1607 ∧ (q : Nat) ≠ 1608 := by
          rw [hsrc] at pend; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at pend; exact ⟨pend.1, pend.2.1, pend.2.2⟩
        have hne1 : (q : Nat) ≠ 1605 := notN
        have hne2 : (q : Nat) ≠ 1603 := notF
        have hne3 : (q : Nat) ≠ 1604 := notU
        unfold Wire at *; omega
      rcases hbx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have r := (low ⟨q - 456, by unfold Wire at *; omega⟩).1; rwa [show 456 + ((q : Nat) - 456) = q by unfold Wire at *; omega] at r
      · have r := (low ⟨q - 786, by unfold Wire at *; omega⟩).2; rwa [show 786 + ((q : Nat) - 786) = q by unfold Wire at *; omega] at r
      · rw [clear q (by simp only [zerosE4_h31, List.mem_append, List.mem_range'_1]; left; left; unfold Wire at *; omega),
          carry q (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
      · rw [clear q (by simp only [zerosE4_h31, List.mem_append, List.mem_range'_1]; left; right; unfold Wire at *; omega),
          carry q (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
    · exact ext q bx lf mr

attribute [local irreducible] run SkywalkNat.step nextWindow15E window15E EnterJ15E.enterP15E leaveE4_h31 leaveInvE4_h31 in
theorem endpointE4_h31 (d : Bool) (x p : Nat) (good : Bounds x p)
    (raw s : State) (m n : List Bool) (domain : Domain 425 x p raw) (G S : Bool)
    (cut : PackedCut (EnterJ15E.lowerPairs e4) (EnterJ15E.upperPairs e4) (EnterJ15E.gate e4) (EnterJ15E.flagN e4)
      (EnterJ15E.flagF e4) (EnterJ15E.flagU e4) (PortalValues.negative S (unsigned 425 x p).u)
      (decide (Shadow.far 36 15 (unsigned 425 x p)))
      (decide (Shadow.far 36 15 (unsigned 425 x p) ∧ 2 ^ 36 ≤ (unsigned 425 x p).u))
      (pullState (EnterJ15E.pull e4) raw) (eraseSites (EnterJ15E.pending e4) s))
    (input : SkywalkIntegerInput (EnterJ15E.lay e4)
      (SkywalkRails.encode G S (unsigned 425 x p).u (unsigned 425 x p).v).a
      (SkywalkRails.encode G S (unsigned 425 x p).u (unsigned 425 x p).v).b G raw.basis)
    (scratch : ∀ r : Fin 157, 23 ≤ r.val →
      let pre := run (EnterJ15E.enterP15E e4) m s
      let tape := m.drop (measurementCount (EnterJ15E.enterP15E e4))
      (run (packProg15E e4 d) (tape.drop (measurementCount (routed15E e4 0 1)))
        (run (routed15E e4 0 1) tape pre)).basis (prevRawPorts15E e4 r) = false)
    (past : SkywalkNat.State) (pg ps cross : Bool) (po : past.v % 2 = 1)
    (pm : PrevSmall15E e4 past) (prior : PrevPast15E e4 past pg ps cross s) :
    let v := run (nextWindow15E e4 d) m s
    let out := run leaveE4_h31 n v
    PackedCut Shadow10End_h31.EnterJE5.lowerPairs Shadow10End_h31.EnterJE5.upperPairs 455 1605 1603 1604
      (PortalValues.negative (LeaveJ7.Admission.flags (unsigned 425 x p) G S).2 (unsigned 440 x p).u)
      (decide (2 * 2 ^ 41 ≤ (unsigned 440 x p).u + (unsigned 440 x p).v))
      (decide (2 * 2 ^ 41 ≤ (unsigned 440 x p).u + (unsigned 440 x p).v ∧ 2 ^ 31 ≤ (unsigned 440 x p).u))
      (pullState (OB5.sig 439) (Shadow20.WideReference20.endRaw 425 15 15 raw v))
      (eraseSites Shadow10End_h31.EnterJE5.pending out) ∧
    physicalCells15E e4 out = SkywalkTrace.trace 15 (SkywalkRails.encode G S (unsigned 425 x p).u (unsigned 425 x p).v) ∧
    out.basis 1606 = decide (Shadow.far 36 15 (unsigned 425 x p)) ∧
    out.basis 1607 = (decide (Shadow.far 36 15 (unsigned 425 x p)) &&
      StairArchiveTrace.afterFlags (decide ((unsigned 425 x p).v < (unsigned 425 x p).u)) ((physicalCells15E e4 out).take 5)) ∧
    out.basis 1608 = (decide (Shadow.far 36 15 (unsigned 425 x p)) && HighBankSum.crossBit (TrueMiddle15E.d e4 (unsigned 425 x p))) ∧
    (∀ t, run leaveInvE4_h31 t out = v) ∧
    (∀ t, run (nextUnwind15E e4 d) t v = s) := by
  have adm := admitted15E e4 d x p good raw s m domain G S cut input scratch past pg ps cross po pm prior
  have endpointState : step^[15] (unsigned 425 x p) = unsigned 440 x p := by
    show step^[15] (step^[425] (init x p)) = step^[440] (init x p)
    rw [show (440 : Nat) = 425 + 15 by decide, Nat.add_comm, Function.iterate_add_apply]
  have hnextSmall : Shadow7.SmallIfFar 31 10 (step^[15] (unsigned 425 x p)) := by
    rw [endpointState]
    exact (Shadow10Math.inputs10 x p 440 31 (lt_trans good.small good.cap) good.cap (by decide)).1
  obtain ⟨v, hv⟩ : ∃ st, st = run (nextWindow15E e4 d) m s := ⟨_, rfl⟩
  rw [← hv] at adm ⊢
  have runEq : v = run (window15E e4 d) (m.drop (measurementCount (EnterJ15E.enterP15E e4)))
      (run (EnterJ15E.enterP15E e4) m s) := by rw [hv]; unfold nextWindow15E; rw [run_append, run_take]
  have origIn : InputAt 425 (StockWindowTicket.signedAt 425 x p G S) raw := by
    unfold InputAt StockWindowTicket.signedAt; rw [flagEq15E]; exact input
  have carried := Shadow20.WideReference20.stepInput15 425 15 (sb15E 425) x p (by decide) (by decide)
    good raw v G S domain origIn adm.1.farSmall
  have nextInput : SkywalkIntegerInput (L15E e4)
      (SkywalkRails.encode (LeaveJ7.Admission.flags (unsigned 425 x p) G S).1
        (LeaveJ7.Admission.flags (unsigned 425 x p) G S).2
        (step^[15] (unsigned 425 x p)).u (step^[15] (unsigned 425 x p)).v).a
      (SkywalkRails.encode (LeaveJ7.Admission.flags (unsigned 425 x p) G S).1
        (LeaveJ7.Admission.flags (unsigned 425 x p) G S).2
        (step^[15] (unsigned 425 x p)).u (step^[15] (unsigned 425 x p)).v).b
      (LeaveJ7.Admission.flags (unsigned 425 x p) G S).1
      (Shadow20.WideReference20.endRaw 425 15 15 raw v).basis := by
    have c2 := carried.2; unfold InputAt StockWindowTicket.signedAt at c2; rw [flagEq15E] at c2
    rw [endpointState]; exact c2
  have upper : ∀ q : Nat, a015E sE4 + 16 ≤ q → q ≤ 529 → v.basis q = false :=
    fun q lo hi => runEq ▸ upper_clear15E e4 d raw s x p domain m (m.drop (measurementCount (EnterJ15E.enterP15E e4))) _ _ _ cut q lo
      (Nat.le_min.mpr ⟨by rw [show start15E e4 + 30 + railP (start15E e4 + 14) = 529 by decide]; exact hi, hi⟩)
  have hs4_eq : start15E e4 = 425 := rfl
  have hp4_eq : prevLen15E e4 = 15 := rfl
  have hrails := boundaryRailsE4_h31 v n (unsigned 425 x p) G S adm.1 hnextSmall
    (fun q lo hi => upper q lo (by omega)) _ nextInput
  have eo : pullState (OB5.sig 439) (Shadow20.WideReference20.endRaw 425 15 15 raw v) =
      Shadow20.WideReference20.origin 425 15 15 raw v :=
    Shadow20.WideReference20.endpoint 425 15 15 (by decide) raw v
  dsimp only at hrails; rw [eo] at hrails
  have harch := archiveCutE4_h31_core v n (unsigned 425 x p) G S adm.1 hnextSmall
  have hkept : physicalCells15E e4 (run leaveE4_h31 n v) = physicalCells15E e4 v := harch.1.trans adm.1.record.symm
  have hquiet : ∀ q : Nat, e015E sE4 + 8 ≤ q → q < 1630 → v.basis q = false := by
    intro q lo hi; by_cases h8 : q = e015E sE4 + 8
    · rw [h8]; simpa using adm.2.2.1 2
    · exact adm.2.2.2.1 q (by simp only [tailTemps15E, start15E, List.mem_range'_1]; rw [show e015E (365 + 15 * 4) = 1610 by decide]; rw [show e015E sE4 = 1610 by decide] at lo h8; omega)
  have hclear := boundaryCleanE4_h31 v n (unsigned 425 x p) G S adm.1 hnextSmall hquiet
  have hband := band_clean15E e4 d x p good raw s m domain _ _ _ cut
  rw [← hv] at hband
  have hrel := releasedActualE4_h31 x p good raw v domain n (fun q hq => by
    rcases hq with rfl | ⟨lo, hi⟩
    · exact upper _ (by decide) (by decide)
    · exact hband q lo hi) hclear
  have hleft := frameHistoryE4_h31 x p good raw v n G S domain origIn adm.1.record hkept hrel
  let xs := SkywalkTrace.trace 15 (SkywalkRails.encode G S (unsigned 425 x p).u (unsigned 425 x p).v)
  have ev := recordedEvents15E e4 v _ G S ⟨adm.1.farSmall, adm.1.endSmall⟩ adm.1.odd adm.1.record
  have w := wholeE4_h31_result v n (unsigned 425 x p) G S adm.1 hnextSmall xs (SkywalkTrace.trace_length _ _)
    (LeaveJ7.Far.certifiedChain _ _ _ _ ⟨adm.1.farSmall, adm.1.endSmall⟩ adm.1.odd)
    (LeaveJ7.Far.firstSwap _ _ _ _ ⟨adm.1.farSmall, adm.1.endSmall⟩ adm.1.odd) (fun i hi => ev.1 i (by omega))
  have hpair := leaveE4_h31_pair v (unsigned 425 x p) G S adm.1 hnextSmall
  have hfar440 : Shadow.far 31 10 (unsigned 440 x p) ↔ 2 * 2 ^ 41 ≤ (unsigned 440 x p).u + (unsigned 440 x p).v := by
    unfold Shadow.far Shadow.high Shadow.limb
    exact Nat.le_div_iff_mul_le (by positivity)
  obtain ⟨hrec, hfar6, hside7, hcross8⟩ := harch
  refine ⟨?_, hrec, hfar6, hside7, hcross8, fun t => hpair.2 n t, adm.2.2.2.2.1⟩
  rw [eo]
  refine assembleCutE4_h31 (run leaveE4_h31 n v) (Shadow20.WideReference20.origin 425 15 15 raw v) _ _ _
    (by rw [hpair.1 n]; exact w.1.trans (adm.2.1.trans (cut.phase.trans (origin_phase15E 425 15 x p (by decide) good raw v domain).symm)))
    ?_ ?_ ?_ hrails.1 hrails.2 ?_ ?_ hleft hclear ?_
  · rw [hpair.1 n, ← endpointState]; exact w.2.2.2.1
  · rw [hpair.1 n, ← endpointState]
    exact w.2.1.trans (decide_eq_decide.mpr (by rw [endpointState]; exact hfar440))
  · rw [hpair.1 n, ← endpointState]
    exact w.2.2.1.trans ((both15E _ _).trans (decide_eq_decide.mpr (by rw [endpointState]; exact and_congr hfar440 Iff.rfl)))
  · intro q nb nl nm
    rw [leaveE4_h31_keeps q (fun hb => nb (box15E_of_leaveBox15E e4 q hb nm)) n v, runEq]
    unfold leftovers15E releasedSite15E at nl; simp only [not_or, not_and] at nl
    rw [hs4_eq] at nl
    have ha := agree_origin15E e4 d x p raw s domain m (m.drop (measurementCount (EnterJ15E.enterP15E e4))) _ _ _ cut
      (fun w hw hlt => by rw [← runEq]; exact adm.2.2.2.2.2 w hw hlt) q (by rwa [hs4_eq]) (by unfold Wire at *; omega) (by unfold Wire at *; omega)
    rwa [hs4_eq, hp4_eq] at ha
  · intro q lo hi
    rw [leaveE4_h31_keeps_mirror q lo n v, runEq]
    have hm := mirror_origin15E e4 d raw s m (m.drop (measurementCount (EnterJ15E.enterP15E e4))) _ _ _ cut q (by rw [hs4_eq]; exact lo) hi
    rwa [hs4_eq, hp4_eq] at hm
  · intro q lo hs' hi
    exact Shadow20.WideReference20.carry_origin20 (upper := 1629) (by decide) (by decide) (by decide) (by decide) good raw v domain
      (fun q' l u' => NativeJ7.sig_kept 439 q' (by unfold Wire at *; omega) (by unfold Wire at *; omega)) q lo (by omega)

end ECDSAAdd.Entrant.StairPacket.Shadow15End.E4_h31
end Merge_W2A_E4LeaveB2

-- ===== MERGED W2A_E5Native =====
section Merge_W2A_E5Native
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairPacket.Shadow10End_h31.NativeJE5

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.ArchivePortAction
open ECDSAAdd.Entrant.StairArchiveRaw
open ECDSAAdd.Entrant.StairArchiveTrace
open ECDSAAdd.Entrant.StairArchiveIntegerHook
open ECDSAAdd.Entrant.StairPacket.EnterProof
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.Shadow10End_h31
open ECDSAAdd.Entrant.StairPacket.Shadow10End_h31.EnterJE5
open ECDSAAdd.Entrant.StairPacket.Shadow15End
open ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow20.WideReference20
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow
open SkywalkRails

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 1024

/-! ### Frozen definitions (INTERFACES, section P1b) -/

def bodyE5 (admin : Program) : Program := routedE5 0 1 ++ (admin ++ routedE5 1 9)
def unbodyE5 (reverse : Program) : Program := unroutedE5High 1 9 ++ (reverse ++ unroutedE5 0 1)

/-- The previous block is e4 (15 ticks, ends at 440). -/
def prevLenE5 : Nat := 15
def e4 : Fin 5 := ⟨4, by decide⟩

def packProgE5 (d : Bool) : Program := packW d 440 430
def packRevE5 (d : Bool) : Program := unpackW d 440 430
def archLoadE5 (d : Bool) : Program := ArchiveE5_h31.archiveLoadE5 d
def archRestoreE5 (d : Bool) : Program := ArchiveE5_h31.archiveRestoreE5 d
def withArchiveE5 (d : Bool) : Program := packProgE5 d ++ archLoadE5 d
def fromArchiveE5 (d : Bool) : Program := archRestoreE5 d ++ packRevE5 d
def windowE5 (d : Bool) : Program := bodyE5 (withArchiveE5 d)
def unwindE5 (d : Bool) : Program := unbodyE5 (fromArchiveE5 d)
def nextWindowE5 (d : Bool) : Program := enterE5 ++ windowE5 d
def nextUnwindE5 (d : Bool) : Program := unwindE5 d ++ enterInvE5

def prevRawPortsE5 : Ports := ArchiveE5_h31.rawPorts
def prevCodePortsE5 : Ports := ArchiveE5_h31.codePorts

/-- Past facts of e4 (15-tick block) as archived into bank 86 at e5's entry. -/
def PrevPastE5 (past : SkywalkNat.State) (pg ps cross : Bool) (s : State) : Prop :=
  NativeJ15E.PastFacts15E e4 ArchiveE5_h31.rawPorts past pg ps cross s
def PrevSmallE5 (past : SkywalkNat.State) : Prop := Shadow7.SmallIfFar (sb15E 425) 15 past

/-- Past facts of e5 itself (10 records, no take-5 suffix: P2's codec). -/
structure PastFactsE5 (ps : Ports) (z : SkywalkNat.State) (g sign cross : Bool) (s : State) : Prop where
  records : physicalCellsE5 s = SkywalkTrace.trace 10 (encode g sign z.u z.v)
  far : s.basis (ps 20) = decide (Shadow.far hE5 10 z)
  suffix : s.basis (ps 21) = (decide (Shadow.far hE5 10 z) && decide (z.v < z.u))
  crossed : s.basis (ps 22) = (decide (Shadow.far hE5 10 z) && cross)


def fourHolesE5 : List Wire := let t := sE5; [2069 - (t - 8), 2069 - (t - 6), 2069 - (t - 3), 2069 - (t - 1)]

/-- Common entry hypotheses of the e5 window (the `EnterJ15E` cut at 440, i.e. `AtExit440.cut`). -/
abbrev EntryCut (raw s : State) (neg far long : Bool) : Prop :=
  PackedCut lowerPairs upperPairs gate flagN flagF flagU neg far long (pullState pull raw) (eraseSites pending s)

/-! ### Pack-prefix generalisation (walk: `packProgE5 d` / `packRevE5 d`; kernel row 0: `[]` / `[]`) -/

def windowE5G (pk : Program) (d : Bool) : Program := bodyE5 (pk ++ archLoadE5 d)
def unwindE5G (pr : Program) (d : Bool) : Program := unbodyE5 (archRestoreE5 d ++ pr)
def nextWindowE5G (pk : Program) (d : Bool) : Program := enterE5 ++ windowE5G pk d
def nextUnwindE5G (pr : Program) (d : Bool) : Program := unwindE5G pr d ++ enterInvE5

theorem nextWindowE5_eq (d : Bool) : nextWindowE5 d = nextWindowE5G (packProgE5 d) d := rfl

/-! ### Section 1: 10-tick window body (`bodyE5`, `watchE5`, `MayTouchE5`) -/

def watchE5 : List Wire :=
  let p := shapeE5
  let L := IntegerPacket.ports p 1
  (L.a ++ L.b ++ [L.previous] ++ L.carry ++
    ((List.range' 1 9).flatMap fun r => [(IntegerPacket.ports p r).ext, (IntegerPacket.ports p r).history]) ++
    [(IntegerPacket.ports p 0).a0, (IntegerPacket.ports p 0).history]).map windowNetE5

theorem pulled_historyE5 {x p : Nat} {raw : State} (dom : Domain sE5 x p raw) :
    ∀ r : Fin 10, raw.basis (EnterJE5.pull (windowNetE5 (IntegerPacket.ports shapeE5 r).history)) = false := by
  intro r
  have hr := r.isLt
  have w : EnterJE5.pull (windowNetE5 (IntegerPacket.ports shapeE5 r).history) =
      (2069 - (sE5 + r.val) : Nat) := by
    change OB5.sigNat (sE5 - 1) (OB5.sigNat (sE5 + 9) (sE5 + r.val + 16 + 1028)) = _
    unfold OB5.sigNat sE5
    split_ifs <;> omega
  rw [w]
  exact domain_carry (by unfold sE5; omega) dom _ (by unfold sE5; omega) (by unfold sE5; omega)

private theorem split_runE5 (z : SkywalkRails.State) (odd : (z.a + z.b) % 2 = 1) (s : State) (m n : List Bool)
    (ready : onRailsE5 0 z s.basis) (v : State)
    (active : onRailsE5 1 (SkywalkTrace.next z) v.basis)
    (first : cell shapeE5 0 (mappedBasisE5 v.basis) =
      cell shapeE5 0 (mappedBasisE5 (run (routedE5 0 1) m s).basis)) :
    let out := run (routedE5 1 9) n v
    onRailsE5 10 (SkywalkTrace.next^[10] z) out.basis ∧
    readCells shapeE5 0 10 (mappedBasisE5 out.basis) = SkywalkTrace.trace 10 z := by
  have post := routeE5_frame 1 9 (by decide) (SkywalkTrace.next z) (nextOdd z odd) v n active
  have back := routeE5_records 1 9 (by decide) (SkywalkTrace.next z) (nextOdd z odd) v n active
  have front := (routeE5_records 0 1 (by decide) z odd s m ready).1
  have firstValue := congrArg List.head? front
  simp only [readCells, SkywalkTrace.trace, List.head?_cons, Option.some.injEq] at firstValue
  exact ⟨post.2, congr (congrArg List.cons ((back.2 0 (by decide)).trans (first.trans firstValue))) back.1⟩

theorem watchE5_congr (s t : State) (agree : ∀ q ∈ watchE5, t.basis q = s.basis q)
    (z : SkywalkRails.State) (active : onRailsE5 1 z s.basis) :
    onRailsE5 1 z t.basis ∧
      cell shapeE5 0 (mappedBasisE5 t.basis) = cell shapeE5 0 (mappedBasisE5 s.basis) := by
  let p := shapeE5; let L := IntegerPacket.ports p 1
  let S := mappedBasisE5 s.basis; let T := mappedBasisE5 t.basis
  have locality (q : Wire) (mem : q ∈ L.a ++ L.b ++ [L.previous] ++ L.carry ++
      ((List.range' 1 9).flatMap fun r => [(IntegerPacket.ports p r).ext, (IntegerPacket.ports p r).history]) ++
      [(IntegerPacket.ports p 0).a0, (IntegerPacket.ports p 0).history]) :
      T q = S q := agree _ (List.mem_map.mpr ⟨q, mem, rfl⟩)
  have add (xs : List Wire) (incl : ∀ q ∈ xs, T q = S q) : signedRegValue xs T = signedRegValue xs S := by
    unfold signedRegValue; rw [regValue_congr _ _ _ incl]
  obtain ⟨a, b, prev, carry, free⟩ := active
  refine ⟨⟨(add _ (fun q h => locality _ (by simp [L, p, h]))).trans a,
    (add _ (fun q h => locality _ (by simp [L, p, h]))).trans b,
    (locality _ (by simp [L, p])).trans prev,
    (regValue_congr _ _ _ (fun q h => locality _ (by simp [L, p, h]))).trans carry, ?_⟩, ?_⟩
  · intro r hr last
    have inRange : r ∈ List.range' 1 9 := by rw [List.mem_range'_1]; exact ⟨hr, last⟩
    obtain ⟨e, h⟩ := free r hr last
    exact ⟨(locality _ (by simp only [List.mem_append]; left; right; apply List.mem_flatMap.mpr; exact ⟨r, inRange, by simp [p]⟩)).trans e,
      (locality _ (by simp only [List.mem_append]; left; right; apply List.mem_flatMap.mpr; exact ⟨r, inRange, by simp [p]⟩)).trans h⟩
  · exact Prod.ext (locality _ (by simp [L, p])) (locality _ (by simp [L, p]))

structure AdminResultE5 (reverse : Program) (src out : State) : Prop where
  phase : out.phase = src.phase
  unchanged : ∀ q ∈ watchE5, out.basis q = src.basis q
  undo : ∀ m, run reverse m out = src

private theorem watchE5_a (q : Wire)
    (hq : q ∈ (IntegerPacket.ports shapeE5 1).a) :
    windowNetE5 q ∈ watchE5 := by
  unfold watchE5; dsimp only
  apply List.mem_map.mpr; refine ⟨q, ?_, rfl⟩
  simp only [List.mem_append]; tauto

private theorem watchE5_congrPlus (s t : State)
    (agree : ∀ q ∈ watchE5, t.basis q = s.basis q)
    (z : SkywalkRails.State) (active : TickCutE5.onRailsE5Plus 1 z s.basis) :
    TickCutE5.onRailsE5Plus 1 z t.basis := by
  have old := (watchE5_congr s t agree z active.1).1
  refine ⟨old, ?_⟩
  intro positive
  have hm : 1 ≤ shapeE5.mid := by simp [shapeE5]
  have hp : TickCut.Receiver.highP shapeE5 1 ∈ (IntegerPacket.ports shapeE5 1).a := by
    simp only [SkywalkIntegerLayout.a, TickCut.Receiver.ah_shape _ _ hm, List.mem_cons, List.mem_append]; simp
  have hq : TickCut.Receiver.highQ shapeE5 1 ∈ (IntegerPacket.ports shapeE5 1).a := by
    simp only [SkywalkIntegerLayout.a, TickCut.Receiver.ah_shape _ _ hm, List.mem_cons, List.mem_append]; simp
  change t.basis (windowNetE5 (TickCut.Receiver.highP shapeE5 1)) =
    t.basis (windowNetE5 (TickCut.Receiver.highQ shapeE5 1))
  rw [agree _ (watchE5_a _ hp), agree _ (watchE5_a _ hq)]
  exact active.2 positive

attribute [local irreducible] run unroutedE5 unroutedE5High in
theorem bodyE5_run (admin reverse : Program) (s : State) (m : List Bool)
    (z : SkywalkRails.State) (odd : (z.a + z.b) % 2 = 1) (active : onRailsE5 0 z s.basis)
    (mid : let src := run (routedE5 0 1) m s
      AdminResultE5 reverse src (run admin (m.drop (measurementCount (routedE5 0 1))) src)) :
    let out := run (bodyE5 admin) m s
    out.phase = s.phase ∧ onRailsE5 10 (SkywalkTrace.next^[10] z) out.basis ∧
      readCells shapeE5 0 10 (mappedBasisE5 out.basis) = SkywalkTrace.trace 10 z ∧
      ∀ n, run (unbodyE5 reverse) n out = s := by
  let src := run (routedE5 0 1) m s
  let t := m.drop (measurementCount (routedE5 0 1))
  let pre := run admin t src
  let n := t.drop (measurementCount admin)
  have strong0 : TickCutE5.onRailsE5Plus 0 z s.basis := ⟨active, by intro bad; omega⟩
  have head := TickCutE5.routeE5FramePlus 0 1 (by decide) z odd s m strong0
  have valid : TickCutE5.onRailsE5Plus 1 (SkywalkTrace.next z) src.basis := head.2
  have passPlus := watchE5_congrPlus src pre mid.unchanged _ valid
  have pass := watchE5_congr src pre mid.unchanged _ valid.1
  have span := split_runE5 z odd s m n active pre pass.1 pass.2
  have last := routeE5_frame 1 9 (by decide) (SkywalkTrace.next z) (nextOdd z odd) pre n pass.1
  dsimp only [bodyE5, unbodyE5]
  simp only [run_append, run_take]
  refine ⟨last.1.trans (mid.phase.trans head.1), span.1, span.2, ?_⟩
  intro r
  have endBack := TickCutE5.routeE5UndoHigh 1 9 (by decide) (SkywalkTrace.next z) (nextOdd z odd) pre n r passPlus
  change run (unroutedE5 0 1) _ (run reverse _ (run (unroutedE5High 1 9) r (run (routedE5 1 9) n pre))) = s
  rw [endBack, mid.undo]
  exact routeE5_undo 0 1 (by decide) z odd s m _ active

theorem ready_after_headE5 (P : Program) (s : State) (a b : List Bool) (z : SkywalkRails.State)
    (odd : (z.a + z.b) % 2 = 1) (active : onRailsE5 0 z s.basis)
    (preserve : ∀ t : State, ∀ q ∈ watchE5, (run P b t).basis q = t.basis q) :
    onRailsE5 1 (SkywalkTrace.next z) (run P b (run (routedE5 0 1) a s)).basis :=
  (watchE5_congr _ _ (preserve _) _ (routeE5_frame 0 1 (by decide) z odd s a active).2).1

def tickSitesE5 (a : Nat) : List Wire :=
  (IntegerPacket.ports shapeE5 a).wires.map windowNetE5

def spanSitesE5 (a n : Nat) : List Wire :=
  (List.range' a n).flatMap tickSitesE5

private theorem shapeE5_lenP : shapeE5.length = 10 := rfl

attribute [local irreducible] shapeE5 in
theorem routeE5_sites (a n : Nat) (lim : a + n ≤ 10) (q : Wire)
    (inP : q ∈ wires (routedE5 a n)) : q ∈ spanSitesE5 a n := by
  induction n generalizing a with
  | zero => simp [routedE5, wires] at inP
  | succ n ih =>
    rw [routedE5, wires_append, Finset.mem_union] at inP
    rw [spanSitesE5, List.range'_succ, List.flatMap_cons, List.mem_append]
    rcases inP with h | h
    · rw [renameProgram_support, Finset.mem_image] at h
      obtain ⟨t, used, eq⟩ := h
      have ht : a < 10 := by omega
      have ht' : a < shapeE5.length := by rw [shapeE5_lenP]; exact ht
      have inside := List.mem_toFinset.mp ((skywalkIntegerTick_wires_subset _ (IntegerPacket.ok shapeE5 ⟨a, ht'⟩)).1 used)
      exact Or.inl (List.mem_map.mpr ⟨t, inside, (stableE5 ht inside).symm.trans eq⟩)
    · exact Or.inr (ih (a + 1) (by omega) h)

theorem routeE5_outside (a n : Nat) (lim : a + n ≤ 10) (q : Wire)
    (free : q ∉ spanSitesE5 a n) (s : State) (m : List Bool) :
    (run (routedE5 a n) m s).basis q = s.basis q :=
  run_preserves_outside _ _ _ _ (fun used => free (routeE5_sites a n lim q used))

theorem old_clearE5 {a n q : Nat} (lim : a + n ≤ 10)
    (old : oldRange (sE5 + a) (windowNetE5 q)) : q ∉ spanSitesE5 a n := by
  intro mem
  obtain ⟨r, hr, inside⟩ := List.mem_flatMap.mp mem
  rw [List.mem_range'_1] at hr
  obtain ⟨w, hw, eq⟩ := List.mem_map.mp inside
  rw [← eq, netE5_invol w] at old
  simp only [IntegerPacket.ports, shapeE5, hE5, sE5, SkywalkIntegerLayout.wires,
    SkywalkIntegerLayout.ah, SkywalkIntegerLayout.bh, List.mem_cons, List.mem_append,
    List.mem_range'_1, List.not_mem_nil, or_false] at hw
  simp only [oldRange, sE5] at old
  repeat' first | cases_type Or | cases_type And
  all_goals try simp only [Wire] at *
  all_goals omega

def MayTouchE5 (w : Wire) : Prop :=
  (sE5 + 15 ≤ w ∧ w ≤ sE5 + 9 + 16 + shapeE5.mid + 2) ∨
  (786 ≤ w ∧ w ≤ 787 + shapeE5.mid) ∨
  (1556 ≤ w ∧ w ≤ 1556 + shapeE5.mid) ∨
  (1044 + sE5 ≤ w ∧ w < 1044 + sE5 + 10)

instance (w : Wire) : Decidable (MayTouchE5 w) := by unfold MayTouchE5; infer_instance

theorem named_rangeE5 (a n q : Nat) (lim : a + n ≤ 10)
    (outside : ¬ MayTouchE5 (windowNetE5 q)) : q ∉ spanSitesE5 a n := by
  intro mem
  obtain ⟨r, hr, inside⟩ := List.mem_flatMap.mp mem
  rw [List.mem_range'_1] at hr
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp inside
  rw [netE5_invol w] at outside
  apply outside
  simp only [IntegerPacket.ports, SkywalkIntegerLayout.wires, SkywalkIntegerLayout.ah, SkywalkIntegerLayout.bh,
    List.mem_cons, List.mem_append, List.mem_range'_1, List.not_mem_nil, or_false,
    shapeE5, hE5, sE5] at hw
  simp only [MayTouchE5, shapeE5, hE5, sE5]
  repeat' first | cases_type Or | cases_type And
  all_goals try simp only [Wire] at *
  all_goals omega

theorem through_bodyE5 (P : Program) (s : State) (m : List Bool) (q : Nat)
    (free : ¬ MayTouchE5 (windowNetE5 q))
    (admin : let a := run (routedE5 0 1) m s
      (run P (m.drop (measurementCount (routedE5 0 1))) a).basis q = a.basis q) :
    (run (bodyE5 P) m s).basis q = s.basis q := by
  simp only [bodyE5, run_append, run_take]
  exact (routeE5_outside 1 9 (by decide) q (named_rangeE5 1 9 q (by decide) free) _ _).trans
    (admin.trans (routeE5_outside 0 1 (by decide) q (named_rangeE5 0 1 q (by decide) free) s m))

theorem bodyE5_cover (P : Program) (controls effects : List Wire)
    (clean : ∀ q ∈ controls, ¬ MayTouchE5 (windowNetE5 q))
    (apart : ∀ q ∈ controls, q ∉ effects) (cover : wires P ⊆ effects.toFinset)
    (s : State) (m : List Bool) (q : Wire) (hit : q ∈ controls) :
    (run (bodyE5 P) m s).basis q = s.basis q :=
  through_bodyE5 P s m q (clean q hit) (run_preserves_outside P _ _ q
    (fun used => apart q hit (List.mem_toFinset.mp (cover used))))

theorem ext_headE5 (P : Program) (Q : Program) (effects : List Wire)
    (s : State) (m n : List Bool) (q : Wire) (native : ¬ MayTouchE5 (windowNetE5 q))
    (enter : q ∉ wires P) (admin : q ∉ effects) (cover : wires Q ⊆ effects.toFinset) :
    (run (bodyE5 Q) n (run P m s)).basis q = s.basis q :=
  (through_bodyE5 Q _ n q native (run_preserves_outside Q _ _ q
    (fun used => admin (List.mem_toFinset.mp (cover used))))).trans (run_preserves_outside P _ _ q enter)

def firstUnchangedE5 (q : Wire) : Prop :=
  let r := windowNetE5 q
  r = (IntegerPacket.ports shapeE5 0).previous ∨ r ∉ (IntegerPacket.ports shapeE5 0).wires

instance (q : Wire) : Decidable (firstUnchangedE5 q) := by unfold firstUnchangedE5; infer_instance

/-- Shape-free core of `first_preservesE5`: the first tick of a routed block leaves its `previous` input and every
wire outside its layout alone. -/
private theorem first_preserves_genE5 (sh : IntegerPacket.Shape) (net : Wire → Wire) (R : Program)
    (inv : ∀ q, net (net q) = q) (first : 0 < sh.length)
    (pull : ∀ (m : List Bool) (s : State),
      pullState net (run R m s) = run (skywalkIntegerTick (IntegerPacket.ports sh 0)) m (pullState net s))
    (z : SkywalkRails.State) (odd : (z.a + z.b) % 2 = 1)
    (s : State) (m : List Bool) (ready : IntegerPacket.ready sh 0 z (fun q => s.basis (net q)))
    (q : Wire) (free : net q = (IntegerPacket.ports sh 0).previous ∨ net q ∉ (IntegerPacket.ports sh 0).wires) :
    (run R m s).basis q = s.basis q := by
  let L := IntegerPacket.ports sh 0
  let virt := pullState net s; let v := net q
  have hinv : net v = q := inv q
  have at_q := congrArg (fun x : State => x.basis v) (pull m s)
  change (run R m s).basis (net v) = (run (skywalkIntegerTick L) m virt).basis v at at_q
  rw [hinv] at at_q
  refine at_q.trans (Eq.trans ?_ (show virt.basis v = s.basis q from congrArg s.basis hinv))
  rcases free with e | e
  · change v = L.previous at e; rw [e]
    obtain ⟨ha, hb, hg, hc, hnew⟩ := ready
    obtain ⟨he, hh⟩ := hnew 0 (by decide) first
    obtain ⟨_, _, _, _, _, prev, _⟩ :=
      IntegerPacket.executed sh ⟨0, first⟩ _ _ _ odd virt m ⟨ha, hb, hg, he, hh, hc⟩
    exact prev.trans hg.symm
  · apply run_preserves_outside
    exact fun used => e (List.mem_toFinset.mp ((skywalkIntegerTick_wires_subset _ (IntegerPacket.ok sh ⟨0, first⟩)).1 used))

private theorem pull_firstE5 (m : List Bool) (s : State) :
    pullState windowNetE5 (run (routedE5 0 1) m s) =
      run (skywalkIntegerTick (IntegerPacket.ports shapeE5 0)) m (pullState windowNetE5 s) := by
  have step := pull_routedE5 0 1 (by decide) m s
  have hseq : IntegerPacket.seq shapeE5 0 1 = skywalkIntegerTick (IntegerPacket.ports shapeE5 0) := by
    simp only [IntegerPacket.seq, List.append_nil]
  rw [hseq] at step
  exact step

theorem first_preservesE5 (z : SkywalkRails.State) (odd : (z.a + z.b) % 2 = 1)
    (s : State) (m : List Bool) (ready : onRailsE5 0 z s.basis)
    (q : Wire) (free : firstUnchangedE5 q) : (run (routedE5 0 1) m s).basis q = s.basis q :=
  first_preserves_genE5 shapeE5 windowNetE5 (routedE5 0 1) netE5_invol (by decide) pull_firstE5 z odd s m ready q free

def FirstFreeE5 (r : Wire) : Prop :=
  r = sE5 + 15 ∨
  ¬ (r = sE5 + 1044 ∨ (sE5 + 16 ≤ r ∧ r ≤ sE5 + hEnterE5 + 34) ∨
     (786 ≤ r ∧ r ≤ hEnterE5 + 803) ∨ (1556 ≤ r ∧ r ≤ hEnterE5 + 1571))

instance (r : Wire) : Decidable (FirstFreeE5 r) := by unfold FirstFreeE5; infer_instance

theorem firstFreeE5 {q : Wire} (h : FirstFreeE5 (windowNetE5 q)) : firstUnchangedE5 q := by
  unfold firstUnchangedE5
  by_cases hp : (windowNetE5 q : Nat) = sE5 + 15
  · left; rw [hp]; show sE5 + 15 = sE5 + 0 + 16 - 1; omega
  · right; intro mem
    rcases h with h | h
    · exact hp h
    · apply h
      simp only [IntegerPacket.ports, shapeE5, hE5, SkywalkIntegerLayout.wires,
        SkywalkIntegerLayout.ah, SkywalkIntegerLayout.bh, List.mem_cons, List.mem_append,
        List.mem_range'_1, List.not_mem_nil, or_false] at mem
      simp only [sE5, hEnterE5, Wire] at *; omega

/-- Shape-free core of `bodyE5_keeps` (keeps the kernel away from the concrete routed programs). -/
private theorem keeps_splitE5 (R0 P R1 : Program) (ps : Ports) (d : Bool) (row : Nat) (S : List Wire)
    (outside : ∀ q, q ∉ S → ∀ (m : List Bool) (s : State), (run R1 m s).basis q = s.basis q)
    (s : State) (m : List Bool) (off : ∀ i : Fin 16, ps ⟨i.val, by omega⟩ ∉ S)
    (hold : Frame ps (code d) row (run P (m.drop (measurementCount R0)) (run R0 m s))) :
    Kept ps d row (run (R0 ++ (P ++ R1)) m s) := by
  intro i; simp only [run_append, run_take]
  exact (outside _ (off i) _ _).trans (hold ⟨i.val, by omega⟩)

theorem bodyE5_keeps (P : Program) (ps : Ports) (d : Bool) (row : Nat)
    (s : State) (m : List Bool) (off : ∀ i : Fin 16, ps ⟨i.val, by omega⟩ ∉ spanSitesE5 1 9)
    (hold : Frame ps (code d) row (run P (m.drop (measurementCount (routedE5 0 1)))
      (run (routedE5 0 1) m s))) : Kept ps d row (run (bodyE5 P) m s) :=
  keeps_splitE5 (routedE5 0 1) P (routedE5 1 9) ps d row (spanSitesE5 1 9)
    (fun q hq m s => routeE5_outside 1 9 (by decide) q hq s m) s m off hold

theorem after_encodedE5 (P : Program) (outPorts : Ports) (d : Bool) (row : Nat)
    (src : State) (m : List Bool)
    (final : Frame outPorts (code d) row (run P (m.drop (measurementCount (routedE5 0 1)))
      (run (routedE5 0 1) m src)))
    (i : Fin 157) (hi : 16 ≤ i.val) (q : Wire) (slot : outPorts i = q)
    (free : ¬ MayTouchE5 (windowNetE5 q)) : (run (bodyE5 P) m src).basis q = false := by
  simp only [bodyE5, run_append, run_take]
  apply (routeE5_outside 1 9 (by decide) q (named_rangeE5 1 9 q (by decide) free) _ _).trans
  rw [← slot, final, archive_blank _ _ hi, Nat.zero_testBit]

/-! ### Section 2: e5 block administration (`prev = e4`, bank 86, `packW d 440 430` or no pack) -/


/-- The e5 analog of `true_records_shadow7` (entry cut `(29, 15)`, ten records). -/
theorem true_recordsE5 (z : SkywalkNat.State) (small : Shadow7.SmallIfFar hE5 10 z) (odd : z.v % 2 = 1)
    (G S : Bool) :
    let T := Shadow.reduced hE5 10 z
    SkywalkTrace.trace 10 (encode G S T.u T.v) = SkywalkTrace.trace 10 (encode G S z.u z.v) :=
  Shadow10Math.true_records10 hE5 z small odd G S

abbrev histE5 : Fin 10 → Wire := NativeJ15E.hist15E sE5 425

def supportE5 : List Wire :=
  (List.range' 425 5).flatMap fun v => [OB5.sig sE5 (base v), OB5.sig sE5 (base (1028 + v))]

def prevRawHeadE5 : List Wire := cellsLoadP sE5 ++ [e0E5 + 6, e0E5 + 7, e0E5 + 8]
def prevScratchE5 : List Wire := (List.range 134).map (archScratch15E sE5 e0E5)

theorem prevRaw_splitE5 : ArchiveE5_h31.rawPortsList = prevRawHeadE5 ++ prevScratchE5 := by
  decide +kernel

theorem prevRaw_head_memE5 (i : Fin 23) : prevRawPortsE5 ⟨i, by omega⟩ ∈ prevRawHeadE5 := by
  have chk : ∀ r : Fin 23, prevRawPortsE5 ⟨r, by omega⟩ ∈ prevRawHeadE5 := by decide +kernel
  exact chk i

private theorem prevRaw_scratch_allE5 :
    ∀ k : Fin 157, 23 ≤ k.val → prevRawPortsE5 k = prevCodePortsE5 ⟨k.val - 7, by omega⟩ := by
  decide +kernel

theorem prevRaw_scratch_eqE5 (k : Fin 157) (hk : 23 ≤ k.val) :
    prevRawPortsE5 k = prevCodePortsE5 ⟨k.val - 7, by omega⟩ := prevRaw_scratch_allE5 k hk

private theorem packE5_geom :
    (∀ a b : Fin 10, histE5 a = histE5 b → a = b) ∧
    (∀ i : Fin 10, histE5 i ∈ supportE5 ∧
      FirstFreeE5 (windowNetE5 (histE5 i)) ∧ histE5 i ∉ EnterJE5.ports) ∧
    (∀ r : Fin 5,
      histE5 ⟨2 * r.val, by omega⟩ = windowNet15E e4 (IntegerPacket.ports (shape15E e4) r.val).a0 ∧
      histE5 ⟨2 * r.val + 1, by omega⟩ = windowNet15E e4 (IntegerPacket.ports (shape15E e4) r.val).history) ∧
    (∀ q ∈ prevRawHeadE5, FirstFreeE5 (windowNetE5 q) ∧
      (q ∉ EnterJE5.ports ∨ q = EnterJE5.gate) ∧ q ∉ supportE5) ∧
    watchE5.all (fun q => decide (q ∉ supportE5 ∧ q ∉ prevRawHeadE5)) = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

/-- What a pack prefix must satisfy: it stays inside the five cells of ticks 425..429 and is undone by `pr`
when those cells are codec-legal. Walk: `packProgE5 d` / `packRevE5 d`; kernel row 0: `[]` / `[]`. -/
structure PackSpecE5 (pk pr : Program) : Prop where
  cover : wires pk ⊆ supportE5.toFinset
  coverR : wires pr ⊆ supportE5.toFinset
  law : ∀ (s : State) (m : List Bool), MeasuredCodec5.legalAt histE5 s.basis →
    (run pk m s).phase = s.phase ∧ ∀ t, run pr t (run pk m s) = s

theorem packSpecE5_walk (d : Bool) : PackSpecE5 (packProgE5 d) (packRevE5 d) := by
  have cover (h : Fin 10 → Wire) (hs : ∀ i, h i ∈ supportE5) :
      wires (Rolling1588.codeEncodeAt d h) ⊆ supportE5.toFinset ∧
      wires (Rolling1588.codeDecodeAt d h) ⊆ supportE5.toFinset := by
    rw [Rolling1588.codeEncodeAt, Rolling1588.codeDecodeAt, renameProgram_support, renameProgram_support,
      (Rolling1588.code_support d).1, (Rolling1588.code_support d).2]
    have img : Finset.image (MeasuredCodec5.label h) (Finset.range 10) ⊆ supportE5.toFinset := by
      intro q hq; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hq
      have lt := Finset.mem_range.mp hw
      simp only [MeasuredCodec5.label, dif_pos lt, List.mem_toFinset]; exact hs ⟨w, lt⟩
    exact ⟨img, img⟩
  have pg := packE5_geom
  have hd : History5.packDue 430 = true := by decide
  have e := NativeJ15E.pack_eq15E sE5 430 (by decide) hd d
  have c := cover histE5 (fun i => (pg.2.1 i).1)
  refine ⟨?_, ?_, ?_⟩
  · unfold packProgE5; rw [show (440 : Nat) = sE5 from rfl, e.1]; exact c.1
  · unfold packRevE5; rw [show (440 : Nat) = sE5 from rfl, e.2]; exact c.2
  · intro s m ok
    unfold packProgE5 packRevE5; rw [show (440 : Nat) = sE5 from rfl, e.1, e.2]
    exact ⟨(Rolling1588.codeEncodeAt_correct d _ pg.1 s m ok).1,
      fun t => Rolling1588.codeRoundtripAt d _ pg.1 s m t ok⟩

theorem packSpecE5_nil : PackSpecE5 [] [] where
  cover := by intro q hq; simp [wires] at hq
  coverR := by intro q hq; simp [wires] at hq
  law := fun s m _ => ⟨rfl, fun t => rfl⟩

theorem pack_retainsE5G {pk pr : Program} (spec : PackSpecE5 pk pr) (s : State) (m : List Bool) :
    ∀ q ∈ watchE5, (run pk m s).basis q = s.basis q := fun q hq =>
  run_preserves_outside _ m s q fun hit =>
    (of_decide_eq_true (List.all_eq_true.mp packE5_geom.2.2.2.2 q hq)).1
      (List.mem_toFinset.mp (spec.cover hit))

private theorem enterTargetsE5 : ∀ g ∈ enterE5,
    CodecBitSliceVerify.target g ≠ EnterJE5.gate ∧
    CodecBitSliceVerify.target g ∈ EnterJE5.ports := by
  have fwd : ∀ g ∈ EnterProof17.forward, CodecBitSliceVerify.target g ≠ 4 ∧
      CodecBitSliceVerify.target g < EnterProof17.width := by decide +kernel
  intro g hg
  rw [enterE5, renameProgram, List.mem_map] at hg
  obtain ⟨g0, h0, rfl⟩ := hg
  have t : CodecBitSliceVerify.target (renameInstr EnterJE5.map g0) =
      EnterJE5.map (CodecBitSliceVerify.target g0) := by cases g0 <;> rfl
  obtain ⟨n4, lt⟩ := fwd g0 h0
  rw [t]
  refine ⟨fun e => n4 ?_, ?_⟩
  · exact congrArg Fin.val (enterE5_inc ⟨_, lt⟩ ⟨4, by decide⟩ (e.trans (rfl : EnterJE5.gate = EnterJE5.map 4)))
  · rw [EnterJE5.map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [EnterJE5.ports_length]; exact lt),
      Option.getD_some]
    exact List.getElem_mem _

private theorem enter_readonlyE5 {q : Wire} (h : q ∉ EnterJE5.ports ∨ q = EnterJE5.gate) :
    ∀ g ∈ enterE5, CodecBitSliceVerify.target g ≠ q := by
  intro g hg eq
  obtain ⟨ng, mp⟩ := enterTargetsE5 g hg
  rcases h with h | h
  · exact h (eq ▸ mp)
  · exact ng (eq.trans h)

theorem bank_keptE5G {pk pr : Program} (spec : PackSpecE5 pk pr) (s : State) (e t p : List Bool)
    (z : SkywalkRails.State) (odd : (z.a + z.b) % 2 = 1)
    (active : onRailsE5 0 z (run enterE5 e s).basis) :
    let now := run pk p (run (routedE5 0 1) t (run enterE5 e s))
    ∀ i : Fin 23, now.basis (prevRawPortsE5 ⟨i, by omega⟩) = s.basis (prevRawPortsE5 ⟨i, by omega⟩) := by
  dsimp only; intro i
  obtain ⟨f, no, sup⟩ := packE5_geom.2.2.2.1 _ (prevRaw_head_memE5 i)
  exact (run_preserves_outside _ _ _ _ (fun h => sup (List.mem_toFinset.mp (spec.cover h)))).trans
    ((first_preservesE5 _ odd _ t active _ (firstFreeE5 f)).trans
      (preserve_readonly _ _ (enter_readonlyE5 no) s e))

theorem prev_chronE5 :
    ∀ i : Fin 20, ArchiveE5_h31.rawPorts ⟨i, by omega⟩ = NativeJ15E.nativeRawPort15E e4 i := by
  decide +kernel

theorem admitsE5G {pk pr : Program} (spec : PackSpecE5 pk pr) (before : State) (et first pack : List Bool)
    (nowZ : SkywalkRails.State) (parity : (nowZ.a + nowZ.b) % 2 = 1)
    (ready : onRailsE5 0 nowZ (run enterE5 et before).basis)
    (scratch : ∀ k : Fin 157, 23 ≤ k.val →
      (run pk pack (run (routedE5 0 1) first (run enterE5 et before))).basis (prevRawPortsE5 k) = false)
    (past : SkywalkNat.State) (g sign cross : Bool) (odd : past.v % 2 = 1)
    (small : PrevSmallE5 past) (prior : PrevPastE5 past g sign cross before) :
    let src := run (routedE5 0 1) first (run enterE5 et before)
    let out := run pk pack src
    MeasuredCodec5.legalAt histE5 src.basis ∧
    ∃ row < 63145, ArchivePortAction.Frame prevRawPortsE5 ArchivePortAction.raw row out := by
  dsimp only
  have pg := packE5_geom
  have bk := bank_keptE5G spec before et first pack nowZ parity ready
  simp only [prevRawPortsE5] at bk scratch
  unfold PrevPastE5 at prior
  unfold PrevSmallE5 at small
  have hleg : StairArchiveRaw.legal (physicalCells15E e4 before) := by
    rw [prior.records]; exact legal_signed 15 past g sign (by omega) odd
  have hkept (i : Fin 10) : (run (routedE5 0 1) first (run enterE5 et before)).basis (histE5 i) =
      before.basis (histE5 i) :=
    (first_preservesE5 _ parity _ first ready _ (firstFreeE5 (pg.2.1 i).2.1)).trans
      (run_preserves_outside _ _ _ _ (EnterJE5.notWire (pg.2.1 i).2.2))
  have okA : MeasuredCodec5.legalAt histE5 (run (routedE5 0 1) first (run enterE5 et before)).basis := by
    apply (MeasuredCodec5.legalAt_iff _ _).mpr; intro i
    rw [hkept, hkept, (pg.2.2.1 i).1, (pg.2.2.1 i).2]
    apply not_both; simpa only [Nat.zero_add, cell, mappedBasis15E] using
      hleg _ (member_cell (shape15E e4) 15 0 i.val (mappedBasis15E e4 before.basis) (by omega))
  refine ⟨okA, ?_⟩
  let cells := physicalCells15E e4 before
  let f := decide (Shadow.far (sb15E (start15E e4)) 15 past)
  let u := f && afterFlags (decide (past.v < past.u)) (cells.take 5)
  let c := f && cross
  let data := rawBit (StairArchiveRaw.read (cells.drop 5)) f u c
  have hrec : ∀ i : Fin 157, i.val < 23 →
      (run pk pack (run (routedE5 0 1) first (run enterE5 et before))).basis
        (ArchiveE5_h31.rawPorts i) = data i := by
    intro k hk
    by_cases y : k.val < 20
    · refine (bk ⟨k, hk⟩).trans ?_; rw [prev_chronE5 ⟨k, y⟩]
      exact (NativeJ15E.native_raw_read15E e4 before k y).trans (by simp [data, cells, rawBit, y])
    · have eq : k = 20 ∨ k = 21 ∨ k = 22 := by omega
      rcases eq with rfl | rfl | rfl
      · exact (bk 20).trans prior.far
      · exact (bk 21).trans prior.suffix
      · exact (bk 22).trans prior.crossed
  obtain ⟨row, lim, matchRow⟩ := interrupted_row_shadow7 (sb15E (start15E e4)) past small odd g sign cross _
    (prior.records.trans (true_records_shadow7 _ _ small odd _ _).symm)
  exact ⟨row, lim, starting_frame ArchiveE5_h31.rawPorts _ row data matchRow hrec scratch⟩

theorem archive_runE5 (d : Bool) (row : Nat) (hr : row < 63145) (s : State) (m : List Bool)
    (raw : Frame prevRawPortsE5 ArchivePortAction.raw row s) :
    let t := run (archLoadE5 d) m s
    t.phase = s.phase ∧ Frame prevCodePortsE5 (code d) row t ∧
    (∀ q, (∀ i, prevRawPortsE5 i ≠ q) → t.basis q = s.basis q) ∧
    (∀ n, run (archRestoreE5 d) n t = s) := by
  have f := ArchiveE5_h31.load_run d row hr s m raw
  exact ⟨f.1, f.2.1, f.2.2, fun n => ArchiveE5_h31.roundtrip d row hr s m n raw⟩

theorem adminE5G {pk pr : Program} (spec : PackSpecE5 pk pr) (d : Bool) (s : State) (m : List Bool)
    (ok : MeasuredCodec5.legalAt histE5 s.basis)
    (row : Nat) (limit : row < 63145)
    (raw : Frame prevRawPortsE5 ArchivePortAction.raw row (run pk m s))
    (clean : ∀ k : Fin 157, 23 ≤ k.val → prevRawPortsE5 k ∈ watchE5 →
      (run pk m s).basis (prevRawPortsE5 k) = false) :
    let out := run (pk ++ archLoadE5 d) m s
    AdminResultE5 (archRestoreE5 d ++ pr) s out ∧ Frame prevCodePortsE5 (code d) row out := by
  let p := run pk m s
  let tape := m.drop (measurementCount pk)
  let a := run (archLoadE5 d) tape p
  have old := spec.law s m ok
  have stay := pack_retainsE5G spec s m
  have arr := archive_runE5 d row limit p tape raw
  have untouched : ∀ q ∈ watchE5, a.basis q = p.basis q := by
    intro q hq
    by_cases mem : ∃ k, prevRawPortsE5 k = q
    · obtain ⟨k, rfl⟩ := mem
      have hk : 23 ≤ k.val := by
        by_contra! bad
        exact (of_decide_eq_true (List.all_eq_true.mp packE5_geom.2.2.2.2 _ hq)).2
          (prevRaw_head_memE5 ⟨k.val, bad⟩)
      rw [clean k hk hq, prevRaw_scratch_eqE5 k hk, arr.2.1, archive_blank _ _ (by dsimp; omega), Nat.zero_testBit]
    · exact arr.2.2.1 _ (fun k eq => mem ⟨k, eq⟩)
  simp only [run_append, run_take]
  refine ⟨⟨arr.1.trans old.1, fun q h => (untouched _ h).trans (stay _ h), ?_⟩, arr.2.1⟩
  intro n
  rw [run_append, run_take]
  change run pr _ (run (archRestoreE5 d) _ a) = s
  rw [arr.2.2.2 n]; exact old.2 _

theorem prevArch_load_coverE5 (d : Bool) :
    wires (archLoadE5 d) ⊆ ArchiveE5_h31.rawPortsList.toFinset :=
  ArchiveE5_h31.load_cover d

theorem admin_coverE5 {pk pr : Program} (spec : PackSpecE5 pk pr) (d : Bool) :
    wires (pk ++ archLoadE5 d) ⊆ (supportE5 ++ ArchiveE5_h31.rawPortsList).toFinset := by
  rw [wires_append, List.toFinset_append]
  exact Finset.union_subset_union spec.cover (prevArch_load_coverE5 d)

attribute [local irreducible] run onRailsE5 unroutedE5 in
theorem next_windowE5G {pk pr : Program} (spec : PackSpecE5 pk pr) (d : Bool) (raw s : State) (m : List Bool)
    (z : SkywalkNat.State) (G S : Bool) (odd : z.v % 2 = 1) (small : Shadow7.SmallIfFar hE5 10 z)
    (cut : EntryCut raw s (PortalValues.negative S z.u) (decide (Shadow.far hE5 10 z))
      (decide (Shadow.far hE5 10 z ∧ 2 ^ hE5 ≤ z.u)))
    (input : SkywalkIntegerInput lay (encode G S z.u z.v).a (encode G S z.u z.v).b G raw.basis)
    (hist : ∀ r : Fin 10, raw.basis (pull (windowNetE5 (IntegerPacket.ports shapeE5 r).history)) = false)
    (scratch : ∀ k : Fin 157, 23 ≤ k.val →
      let pre := run enterE5 m s
      let tape := m.drop (measurementCount enterE5)
      (run pk (tape.drop (measurementCount (routedE5 0 1)))
        (run (routedE5 0 1) tape pre)).basis (prevRawPortsE5 k) = false)
    (past : SkywalkNat.State) (pg ps cross : Bool) (po : past.v % 2 = 1)
    (pm : PrevSmallE5 past) (prior : PrevPastE5 past pg ps cross s) :
    let out := run (nextWindowE5G pk d) m s
    let T := Shadow.reduced hE5 10 z
    out.phase = s.phase ∧ onRailsE5 10 (SkywalkTrace.next^[10] (encode G S T.u T.v)) out.basis ∧
      physicalCellsE5 out = SkywalkTrace.trace 10 (encode G S z.u z.v) ∧
      ∀ t, run (nextUnwindE5G pr d) t out = s := by
  let pre := run enterE5 m s
  let tape := m.drop (measurementCount enterE5)
  let T := Shadow.reduced hE5 10 z
  let Z := encode G S T.u T.v
  have to' : T.v % 2 = 1 := Shadow10Math.shadow_odd10 hE5 z small odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum G S _ _ (by omega)
  have ready := EnterJE5.ready_pending_at raw s z G S m small cut input hist
  obtain ⟨ok, row, limit, frame⟩ := admitsE5G spec s m tape (tape.drop (measurementCount (routedE5 0 1)))
    Z parity ready.2.1 scratch past pg ps cross po pm prior
  have adm := (adminE5G spec d _ _ ok row limit frame (fun k hk _ => scratch k hk)).1
  have all := bodyE5_run (pk ++ archLoadE5 d) (archRestoreE5 d ++ pr) pre tape Z parity ready.2.1 adm
  dsimp only [nextWindowE5G, nextUnwindE5G, windowE5G, unwindE5G]
  simp only [run_append, run_take]
  refine ⟨all.1.trans ready.1, all.2.1, all.2.2.1.trans (true_recordsE5 z small odd G S), ?_⟩
  intro n
  rw [all.2.2.2 n]
  exact EnterJE5.return_pending raw s z G S m _ small cut input


def protectedSitesE5 : List Wire :=
  EnterJE5.flagN :: EnterJE5.flagF :: EnterJE5.flagU :: EnterJE5.saved

private theorem protected_okE5 :
    protectedSitesE5.all (fun w =>
      decide (¬ MayTouchE5 (windowNetE5 w) ∧ w ∉ supportE5 ++ ArchiveE5_h31.rawPortsList ∧
        w ∉ EnterJE5.pending)) = true := by
  decide +kernel

attribute [local irreducible] run SkywalkNat.step bodyE5 routedE5 enterE5 in
theorem saved_with_pendingE5G {pk pr : Program} (spec : PackSpecE5 pk pr) (d : Bool) (raw cut : State)
    (z : SkywalkNat.State) (G S : Bool)
    (head ticks : List Bool) (small : Shadow7.SmallIfFar hE5 10 z)
    (packed : EntryCut raw cut (PortalValues.negative S z.u) (decide (Shadow.far hE5 10 z))
      (decide (Shadow.far hE5 10 z ∧ 2 ^ hE5 ≤ z.u)))
    (input : SkywalkIntegerInput lay (encode G S z.u z.v).a (encode G S z.u z.v).b G raw.basis) :
    let out := run (windowE5G pk d) ticks (run enterE5 head cut)
    regValue EnterJE5.saved out.basis =
        (if Shadow.far hE5 10 z then Shadow.high hE5 10 z else 0) ∧
      out.basis EnterJE5.flagN = false ∧
      out.basis EnterJE5.flagF = decide (Shadow.far hE5 10 z) ∧
      out.basis EnterJE5.flagU = decide (Shadow.far hE5 10 z ∧ 2 ^ hE5 ≤ z.u) := by
  have pok := protected_okE5
  have keeps (st : State) : ∀ q ∈ protectedSitesE5, (run (windowE5G pk d) ticks st).basis q = st.basis q :=
    fun q hq => bodyE5_cover (pk ++ archLoadE5 d) protectedSitesE5 (supportE5 ++ ArchiveE5_h31.rawPortsList)
      (fun w hw => (of_decide_eq_true (List.all_eq_true.mp pok w hw)).1)
      (fun w hw => (of_decide_eq_true (List.all_eq_true.mp pok w hw)).2.1) (admin_coverE5 spec d) st ticks q hq
  have eq := masked_body enterE5 (windowE5G pk d) protectedSitesE5 EnterJE5.pending cut head ticks
    EnterJE5.avoid_enter (fun w hw => (of_decide_eq_true (List.all_eq_true.mp pok w hw)).2.2) keeps
  have high := EnterJE5.high_from_cut raw (eraseSites EnterJE5.pending cut) z G S head small packed input
  have body0 := EnterJE5.from_full raw (eraseSites EnterJE5.pending cut) z G S head small packed input
  have tags := (EnterProof17.actual_tags EnterJE5.ports _ hE5 10 z G S body0.2.1).2
  have obs := keep_values EnterJE5.flagN EnterJE5.flagF EnterJE5.flagU EnterJE5.saved
    (run enterE5 head (eraseSites EnterJE5.pending cut)) _ _ _ _ (keeps _)
    high tags.1 tags.2.1 tags.2.2
  exact keep_values EnterJE5.flagN EnterJE5.flagF EnterJE5.flagU EnterJE5.saved _ _ _ _ _ eq
    obs.1 obs.2.1 obs.2.2.1 obs.2.2.2

/-! ### Section 3: head cleaners, origin agreement (`prev = e4`) -/

attribute [local irreducible] run SkywalkNat.step enterE5 enterInvE5 routedE5 unroutedE5
  packProgE5 packRevE5 archLoadE5 archRestoreE5

/-- Pool temps that e5's window leaves clean: `1612..1619` (up to e5's history partners `1620..1629`). -/
def tailTempsE5 : List Wire :=
  List.range' (e0E5 + 9) (2060 - sE5 - (e0E5 + 9))

theorem prevScratch_codeE5 {w : Wire} (hw : w ∈ prevScratchE5) :
    ∃ k : Fin 134, prevCodePortsE5 ⟨16 + k.val, by omega⟩ = w := by
  have all : ∀ k : Fin 134, prevCodePortsE5 ⟨16 + k.val, by omega⟩ = prevScratchE5.getD k.val 0 := by
    decide +kernel
  obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hw
  have hlen : prevScratchE5.length = 134 := by simp [prevScratchE5]
  refine ⟨⟨idx, hlen ▸ hidx⟩, ?_⟩
  have eq := all ⟨idx, hlen ▸ hidx⟩
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some] using eq

private theorem prevScratch_geomE5 : prevScratchE5.all (fun w =>
    decide ((1556 ≤ (w : Nat) ∧ (w : Nat) ≤ 1812) ∨
      (786 + railP sE5 ≤ (w : Nat) ∧ (w : Nat) < 1044 ∧ ¬ MayTouchE5 (windowNetE5 w)))) = true := by
  decide +kernel

theorem prevScratch_cleanE5G (P : Program) (d : Bool) (s : State) (a b : List Bool) (row : Nat)
    (frame : Frame prevCodePortsE5 (code d) row
      (run P (b.drop (measurementCount (routedE5 0 1)))
        (run (routedE5 0 1) b (run enterE5 a s)))) :
    ∀ q ∈ prevScratchE5, (q : Nat) < 1044 → (run (bodyE5 P) b (run enterE5 a s)).basis q = false := by
  intro q hq hlt
  obtain ⟨k, eq⟩ := prevScratch_codeE5 hq
  rcases of_decide_eq_true (List.all_eq_true.mp prevScratch_geomE5 q hq) with ⟨lo, _⟩ | ⟨_, _, hnt⟩
  · unfold Wire at *; omega
  · exact after_encodedE5 P prevCodePortsE5 d row (run enterE5 a s) b
      frame ⟨16 + k.val, by omega⟩ (by dsimp; omega) q eq hnt

theorem codesOldE5 :
    (∀ i : Fin 16, oldRange (sE5 + 1) (windowNetE5 (prevCodePortsE5 ⟨i.val, by omega⟩))) ∧
    (∀ k : Fin 3, prevCodePortsE5 ⟨154 + k.val, by omega⟩ = e0E5 + 6 + k.val ∧
      ¬ MayTouchE5 (windowNetE5 (e0E5 + 6 + k.val))) ∧
    (∀ i : Fin 4, prevCodePortsE5 ⟨150 + i.val, by omega⟩ = fourHolesE5.getD i.val 0 ∧
      ¬ MayTouchE5 (windowNetE5 (fourHolesE5.getD i.val 0))) ∧
    (e0E5 - 1 ∈ prevScratchE5 ∧ ¬ MayTouchE5 (windowNetE5 (e0E5 - 1))) ∧
    (¬ MayTouchE5 (windowNetE5 EnterJE5.parked) ∧
      EnterJE5.parked ∉ supportE5 ++ ArchiveE5_h31.rawPortsList ∧
      EnterJE5.parked ∉ EnterJE5.pending) ∧
    (∀ q ∈ prevRawHeadE5 ++ supportE5,
      (q < e0E5 + 9 ∨ 2060 ≤ q + sE5) ∧
      q ≠ e0E5 - 1 ∧ q ≠ EnterJE5.parked ∧
      (q < a0E5 + 11 ∨ 1043 < q)) := by
  decide +kernel

theorem tail_cleanE5G {pk pr : Program} (spec : PackSpecE5 pk pr) (d : Bool) (x p : Nat) (raw s : State)
    (domain : Domain sE5 x p raw) (a b : List Bool) (neg far long : Bool)
    (cut : EntryCut raw s neg far long)
    (row : Nat) (frame : Frame prevCodePortsE5 (code d) row
      (run (pk ++ archLoadE5 d) (b.drop (measurementCount (routedE5 0 1)))
        (run (routedE5 0 1) b (run enterE5 a s)))) :
    ∀ q ∈ tailTempsE5, (run (windowE5G pk d) b (run enterE5 a s)).basis q = false := by
  have hchk : ∀ w ∈ tailTempsE5,
      windowNetE5 w = w ∧ EnterJE5.pull w = w ∧ ¬ MayTouchE5 w ∧
      w ∉ EnterJE5.ports ∧ w ∉ EnterJE5.pending ∧ w ≠ EnterJE5.flagN ∧
      w ≠ EnterJE5.flagF ∧ w ≠ EnterJE5.flagU ∧ w ∉ RailPair.sites EnterJE5.upperPairs ∧
      1556 ≤ (w : Nat) ∧ (w : Nat) ≤ 1812 := by
    decide +kernel
  intro q hq
  obtain ⟨wn, pl, nt, np, npend, hN, hF, hU, hHi, lo, hi⟩ := hchk q hq
  by_cases sc : q ∈ prevScratchE5
  · obtain ⟨k, eq⟩ := prevScratch_codeE5 sc
    exact after_encodedE5 (pk ++ archLoadE5 d) prevCodePortsE5 d row (run enterE5 a s) b
      frame ⟨16 + k.val, by omega⟩ (by dsimp; omega) q eq (by rw [wn]; exact nt)
  · have notAdmin : q ∉ supportE5 ++ ArchiveE5_h31.rawPortsList := by
      rw [prevRaw_splitE5, List.mem_append, List.mem_append]
      rintro (h | h | h)
      · have := (codesOldE5.2.2.2.2.2 q (List.mem_append_right _ h)).1
        simp only [tailTempsE5, List.mem_range'_1, e0E5, hE5, sE5, Wire] at hq this; omega
      · have := (codesOldE5.2.2.2.2.2 q (List.mem_append_left _ h)).1
        simp only [tailTempsE5, List.mem_range'_1, e0E5, hE5, sE5, Wire] at hq this; omega
      · exact sc h
    have stay := ext_headE5 enterE5 (pk ++ archLoadE5 d) _ s a b q (by rw [wn]; exact nt)
      (EnterJE5.notWire np) notAdmin (admin_coverE5 spec d)
    have read := cut.unchanged q hN hF hU hHi
    have canon : s.basis q = raw.basis q := by simpa only [pullState, pl, eraseSites, if_neg npend] using read
    exact stay.trans (canon.trans (domain_carry (by unfold sE5; omega) domain q lo hi))

theorem top_cleanE5G (P : Program) (d : Bool) (s : State) (a b : List Bool) (row : Nat)
    (frame : Frame prevCodePortsE5 (code d) row
      (run P (b.drop (measurementCount (routedE5 0 1)))
        (run (routedE5 0 1) b (run enterE5 a s)))) :
    (run (bodyE5 P) b (run enterE5 a s)).basis (e0E5 - 1) = false := by
  have hsc : ∃ k : Fin 134, prevCodePortsE5 ⟨16 + k.val, by omega⟩ = e0E5 - 1 := by
    decide +kernel
  obtain ⟨k, eq⟩ := hsc
  exact after_encodedE5 P prevCodePortsE5 d row (run enterE5 a s) b
    frame ⟨16 + k.val, by omega⟩ (by dsimp; omega) _ eq codesOldE5.2.2.2.1.2

theorem top2_cleanE5G (P : Program) (d : Bool) (s : State) (a b : List Bool) (row : Nat)
    (frame : Frame prevCodePortsE5 (code d) row
      (run P (b.drop (measurementCount (routedE5 0 1)))
        (run (routedE5 0 1) b (run enterE5 a s)))) :
    (run (bodyE5 P) b (run enterE5 a s)).basis (e0E5 - 2) = false := by
  have hsc : ∃ k : Fin 134, prevCodePortsE5 ⟨16 + k.val, by omega⟩ = e0E5 - 2 ∧
      ¬ MayTouchE5 (windowNetE5 (e0E5 - 2)) := by
    decide +kernel
  obtain ⟨k, eq, nmt⟩ := hsc
  exact after_encodedE5 P prevCodePortsE5 d row (run enterE5 a s) b
    frame ⟨16 + k.val, by omega⟩ (by dsimp; omega) _ eq nmt

theorem parked_cleanE5G {pk pr : Program} (spec : PackSpecE5 pk pr) (d : Bool) (raw cut : State)
    (z : SkywalkNat.State) (G S : Bool)
    (head ticks : List Bool) (small : Shadow7.SmallIfFar hE5 10 z)
    (packed : EntryCut raw cut (PortalValues.negative S z.u) (decide (Shadow.far hE5 10 z))
      (decide (Shadow.far hE5 10 z ∧ 2 ^ hE5 ≤ z.u)))
    (input : SkywalkIntegerInput lay (encode G S z.u z.v).a (encode G S z.u z.v).b G raw.basis) :
    (run (windowE5G pk d) ticks (run enterE5 head cut)).basis EnterJE5.parked = false := by
  have hf := codesOldE5.2.2.2.2.1
  have keep (st : State) : ∀ q ∈ [EnterJE5.parked], (run (windowE5G pk d) ticks st).basis q = st.basis q :=
    fun q hq => bodyE5_cover (pk ++ archLoadE5 d) [EnterJE5.parked] (supportE5 ++ ArchiveE5_h31.rawPortsList)
      (fun w hw => by rw [List.mem_singleton.mp hw]; exact hf.1)
      (fun w hw => by rw [List.mem_singleton.mp hw]; exact hf.2.1) (admin_coverE5 spec d) st ticks q hq
  have eq := masked_body enterE5 (windowE5G pk d) [EnterJE5.parked] EnterJE5.pending cut head ticks
    EnterJE5.avoid_enter (fun w hw => by rw [List.mem_singleton.mp hw]; exact hf.2.2) keep
    EnterJE5.parked (List.mem_singleton.mpr rfl)
  rw [eq, keep _ EnterJE5.parked (List.mem_singleton.mpr rfl)]
  have body0 := EnterJE5.from_full raw (eraseSites EnterJE5.pending cut) z G S head small packed input
  exact EnterProof17.actual_parked EnterJE5.ports _ hE5 10 z G S body0.2.1

private theorem scratch_raw_auditE5 :
    let car := (IntegerPacket.ports shapeE5 1).carry.map windowNetE5
    let sup := supportE5
    let epts := EnterJE5.ports
    let epend := EnterJE5.pending
    let loS := RailPair.sites EnterJE5.lowerPairs
    let hiS := RailPair.sites EnterJE5.upperPairs
    (List.finRange 134).all (fun i =>
      let k : Fin 157 := ⟨23 + i.val, by omega⟩
      let q := prevRawPortsE5 k
      decide (q ∈ car ∨
        (q ∉ sup ∧ FirstFreeE5 (windowNetE5 q) ∧ q ∉ epts ∧
         q ≠ EnterJE5.flagN ∧ q ≠ EnterJE5.flagF ∧ q ≠ EnterJE5.flagU ∧
         q ∉ epend ∧ q ∉ loS ∧ q ∉ hiS ∧
         ((1556 ≤ (EnterJE5.pull q : Nat) ∧ (EnterJE5.pull q : Nat) ≤ 1812) ∨
          (786 + railP sE5 ≤ (EnterJE5.pull q : Nat) ∧ (EnterJE5.pull q : Nat) < 1044))))) = true := by
  decide +kernel

theorem scratch_raw_cleanE5G {pk pr : Program} (spec : PackSpecE5 pk pr) (raw s : State) (m : List Bool)
    (x p : Nat) (good : Bounds x p) (domain : Domain sE5 x p raw)
    (neg far long : Bool) (Z : SkywalkRails.State) (parity : (Z.a + Z.b) % 2 = 1)
    (active : onRailsE5 0 Z (run enterE5 m s).basis)
    (cut : EntryCut raw s neg far long) :
    ∀ k : Fin 157, 23 ≤ k.val →
      let pre := run enterE5 m s
      let tape := m.drop (measurementCount enterE5)
      (run pk (tape.drop (measurementCount (routedE5 0 1)))
        (run (routedE5 0 1) tape pre)).basis (prevRawPortsE5 k) = false := by
  intro k hk; dsimp only
  have hscr_prop := of_decide_eq_true (List.all_eq_true.mp scratch_raw_auditE5 ⟨k.val - 23, by have := k.isLt; omega⟩ (List.mem_finRange _))
  have hk_eq : (⟨23 + (k.val - 23), by have := k.isLt; omega⟩ : Fin 157) = k := Fin.ext (by dsimp; omega)
  rw [hk_eq] at hscr_prop
  rcases hscr_prop with hcar | ⟨ns, nf, ne, nN, nF, nU, nP, nLo, nHi, hval⟩
  · have on := ready_after_headE5 pk (run enterE5 m s)
      (m.drop (measurementCount enterE5))
      ((m.drop (measurementCount enterE5)).drop (measurementCount (routedE5 0 1)))
      Z parity active (fun t => pack_retainsE5G spec t _)
    obtain ⟨c, hc, eq⟩ := List.mem_map.mp hcar
    unfold onRailsE5 at on
    rw [← eq]; exact (regValue_zero _ _).mp on.2.2.2.1 _ hc
  · rw [run_preserves_outside _ _ _ _ (fun used => ns (List.mem_toFinset.mp (spec.cover used))),
      first_preservesE5 Z parity _ _ active _ (firstFreeE5 nf),
      run_preserves_outside _ _ _ _ (EnterJE5.notWire ne)]
    have cf := cut.frame _ nN nF nU nLo nHi
    simp only [eraseSites, nP, ↓reduceIte, pullState] at cf
    rw [cf]
    rcases hval with ⟨lo, hi⟩ | ⟨b1, b2⟩
    · exact domain_carry (by unfold sE5; omega) domain _ lo hi
    · have hre := WideReference.route_eq sE5 (by unfold sE5; omega)
      have hrl : railP sE5 ≤ 258 := by decide
      have hrelB : (EnterJE5.pull (prevRawPortsE5 k) : Nat) ∈ (W.compactSkywalkSignPoolB base sE5).released :=
        poolB_released sE5 _ (by rw [hre]; unfold railP at hrl; exact hrl)
          (by rw [hre]; unfold railP at b1; exact b1) b2
      exact WideReference.incoming_free_B sE5 x p (by unfold sE5; omega) raw domain _
        (by have : 786 + railP sE5 = 859 := by decide
            unfold sE5; omega) b2 hrelB

theorem scratch_raw_cleanE5 (d : Bool) (raw s : State) (m : List Bool)
    (x p : Nat) (good : Bounds x p) (domain : Domain sE5 x p raw)
    (neg far long : Bool) (Z : SkywalkRails.State) (parity : (Z.a + Z.b) % 2 = 1)
    (active : onRailsE5 0 Z (run enterE5 m s).basis)
    (cut : EntryCut raw s neg far long) :
    ∀ k : Fin 157, 23 ≤ k.val →
      let pre := run enterE5 m s
      let tape := m.drop (measurementCount enterE5)
      (run (packProgE5 d) (tape.drop (measurementCount (routedE5 0 1)))
        (run (routedE5 0 1) tape pre)).basis (prevRawPortsE5 k) = false :=
  scratch_raw_cleanE5G (packSpecE5_walk d) raw s m x p good domain neg far long Z parity active cut

/-- `box_origin20` with the bound `s + curLen ≤ 450` (the 9928c3e lemma stops at 440). -/
theorem box_origin20E5 {s prevLen curLen : Nat} (lo : 1 ≤ s) (hc : 1 ≤ curLen) (hi : s + curLen ≤ 450)
    {q : Wire} (out : ¬ Box20 s curLen q) (raw history : State)
    (same : q ∉ sites s prevLen curLen → history.basis q = (pullState (OB5.sig (s - 1)) raw).basis q) :
    history.basis q = (origin s prevLen curLen raw history).basis q := by
  by_cases h : q ∈ sites s prevLen curLen
  · exact (inside s prevLen curLen raw history q h).symm
  rw [same h, WideReference20.outside s prevLen curLen raw history q h]
  change raw.basis (OB5.sig (s - 1) q) = _
  have box := out
  unfold Box20 at box
  have w0 := route_width s (by omega)
  have agree : OB5.sig (s - 1) q = OB5.sig (s + curLen - 1) q := by
    rw [OB5.sig_nat, OB5.sig_nat]; unfold OB5.sigNat
    split_ifs <;> first | rfl | omega
  have away : ¬ Box20 s curLen (OB5.sig (s + curLen - 1) q) := by
    rw [OB5.sig_nat]; unfold Box20 OB5.sigNat
    split_ifs <;> omega
  rw [agree, span_unchanged s curLen _ (by omega) (box20_away (by omega) hc (by omega) away)]

private theorem agree_hallE5 : (supportE5 ++ prevRawHeadE5).all (fun w =>
    decide (w ∈ WideReference20.sites sE5 prevLenE5 10 ∨
      (sE5 + 15 ≤ (w : Nat) ∧ (w : Nat) ≤ sE5 + 25 + railP (sE5 + 9) ∧ (w : Nat) ≤ 529) ∨
      (786 ≤ (w : Nat) ∧ (w : Nat) ≤ 785 + railP sE5) ∨
      (1556 ≤ (w : Nat) ∧ (w : Nat) ≤ 1812) ∨
      (1044 + sE5 ≤ (w : Nat) ∧ (w : Nat) < 1044 + sE5 + 10))) = true := by
  decide +kernel

private theorem agree_flagsE5 : EnterJE5.flagN ∈ List.range' 1556 257 ∧ EnterJE5.flagF ∈ List.range' 1556 257 ∧
    EnterJE5.flagU ∈ List.range' 1556 257 ∧
    (EnterJE5.flagN : Nat) + sE5 ≤ 2069 ∧ (EnterJE5.flagF : Nat) + sE5 ≤ 2069 ∧
    (EnterJE5.flagU : Nat) + sE5 ≤ 2069 ∧
    (∀ w ∈ EnterJE5.pending, 1556 ≤ (w : Nat) ∧ (w : Nat) ≤ 1812 ∧ (w : Nat) + sE5 ≤ 2069) := by
  decide +kernel

theorem agree_originE5G {pk pr : Program} (spec : PackSpecE5 pk pr) (d : Bool) (x p : Nat) (raw s : State)
    (domain : Domain sE5 x p raw) (m t : List Bool) (neg far long : Bool)
    (packed : EntryCut raw s neg far long)
    (hscr : ∀ w ∈ prevScratchE5, (w : Nat) < 1044 → (run (windowE5G pk d) t (run enterE5 m s)).basis w = false)
    (q : Wire) (ext : ¬ WideReference20.Box20 sE5 10 q)
    (still : ¬ (1301 ≤ (q : Nat) ∧ (q : Nat) ≤ 1044 + (sE5 + 9)))
    (mirror : ¬ (2069 ≤ (q : Nat) + (sE5 + 9) ∧ (q : Nat) ≤ 1812)) :
    let history := run (windowE5G pk d) t (run enterE5 m s)
    history.basis q = (WideReference20.origin sE5 prevLenE5 10 raw history).basis q := by
  intro history
  have hw := route_width (sE5 + 9) (by unfold sE5; omega)
  have h0 := route_width sE5 (by unfold sE5; omega)
  have hre0 := WideReference.route_eq sE5 (by unfold sE5; omega)
  have hre1 := WideReference.route_eq (sE5 + 9) (by unfold sE5; omega)
  have wn : windowNetE5 q = q := sig_fixed still mirror
  have pullId : OB5.sig (sE5 - 1) q = q :=
    sig_fixed (fun h => still ⟨h.1, by simp only [sE5, Wire] at *; omega⟩)
      (fun h => mirror ⟨by simp only [sE5, Wire] at *; omega, h.2⟩)
  have notMay : ¬ MayTouchE5 q := by
    intro mt; apply ext
    unfold MayTouchE5 at mt
    have mid : shapeE5.mid = hEnterE5 + 15 := rfl
    rw [mid] at mt; unfold WideReference20.Box20
    rw [show sE5 + 10 - 1 = sE5 + 9 by omega]
    simp only [sE5, hEnterE5, Wire] at *; omega
  have port : q ∉ EnterJE5.ports := fun mem => by
    apply ext; have r := EnterJE5.portsRegion mem
    unfold WideReference20.Box20
    rw [show sE5 + 10 - 1 = sE5 + 9 by omega]
    simp only [EnterJE5.hE, sE5, hEnterE5, Wire] at *; omega
  apply box_origin20E5 (by unfold sE5; omega) (by decide) (by unfold sE5; omega) ext raw history
  intro notSite
  by_cases sc : q ∈ prevScratchE5
  · rcases of_decide_eq_true (List.all_eq_true.mp prevScratch_geomE5 q sc) with ⟨lo, hi⟩ | ⟨b1, b2, _⟩
    · exfalso
      by_cases hsum : (q : Nat) + sE5 ≤ 2069
      · exact ext (Or.inr (Or.inr (Or.inl ⟨lo, hi, hsum⟩)))
      · exact mirror ⟨by simp only [sE5, Wire] at *; omega, hi⟩
    · rw [hscr q sc b2]
      simp only [pullState, pullId]
      have hrl : railP sE5 ≤ 258 := by decide
      have hrelB : (q : Nat) ∈ (W.compactSkywalkSignPoolB base sE5).released :=
        poolB_released sE5 _ (by rw [hre0]; unfold railP at hrl; exact hrl)
          (by rw [hre0]; unfold railP at b1; exact b1) b2
      exact (WideReference.incoming_free_B sE5 x p (by unfold sE5; omega) raw domain _
        (by have : 786 + railP sE5 = 859 := by decide
            unfold sE5; omega) b2 hrelB).symm
  · have notAdmin : q ∉ supportE5 ++ ArchiveE5_h31.rawPortsList := by
      rw [prevRaw_splitE5, List.mem_append, List.mem_append]
      rintro (h | h | h)
      · rcases of_decide_eq_true (List.all_eq_true.mp agree_hallE5 q (List.mem_append_left _ h)) with h' | h' | h' | ⟨lo, hi⟩ | h'
        · exact notSite h'
        · apply ext; unfold WideReference20.Box20; rw [show sE5 + 10 - 1 = sE5 + 9 by omega, hre1]; exact Or.inl h'
        · apply ext; unfold WideReference20.Box20; rw [hre0]; exact Or.inr (Or.inl h')
        · by_cases hsum : (q : Nat) + sE5 ≤ 2069
          · exact ext (Or.inr (Or.inr (Or.inl ⟨lo, hi, hsum⟩)))
          · exact mirror ⟨by simp only [sE5, Wire] at *; omega, hi⟩
        · exact ext (Or.inr (Or.inr (Or.inr h')))
      · rcases of_decide_eq_true (List.all_eq_true.mp agree_hallE5 q (List.mem_append_right _ h)) with h' | h' | h' | ⟨lo, hi⟩ | h'
        · exact notSite h'
        · apply ext; unfold WideReference20.Box20; rw [show sE5 + 10 - 1 = sE5 + 9 by omega, hre1]; exact Or.inl h'
        · apply ext; unfold WideReference20.Box20; rw [hre0]; exact Or.inr (Or.inl h')
        · by_cases hsum : (q : Nat) + sE5 ≤ 2069
          · exact ext (Or.inr (Or.inr (Or.inl ⟨lo, hi, hsum⟩)))
          · exact mirror ⟨by simp only [sE5, Wire] at *; omega, hi⟩
        · exact ext (Or.inr (Or.inr (Or.inr h')))
      · exact sc h
    have stay := ext_headE5 enterE5 (pk ++ archLoadE5 d) _ s m t q (by rwa [wn])
      (EnterJE5.notWire port) notAdmin (admin_coverE5 spec d)
    have hf' := agree_flagsE5
    have hn : q ≠ EnterJE5.flagN := fun eq => ext (by rw [eq]; unfold WideReference20.Box20; have := List.mem_range'_1.mp hf'.1; simp only [sE5, Wire] at *; omega)
    have hf : q ≠ EnterJE5.flagF := fun eq => ext (by rw [eq]; unfold WideReference20.Box20; have := List.mem_range'_1.mp hf'.2.1; simp only [sE5, Wire] at *; omega)
    have hu : q ≠ EnterJE5.flagU := fun eq => ext (by rw [eq]; unfold WideReference20.Box20; have := List.mem_range'_1.mp hf'.2.2.1; simp only [sE5, Wire] at *; omega)
    have hi : q ∉ RailPair.sites EnterJE5.upperPairs := fun mem => by
      apply ext; have u := EnterJE5.upperSites mem
      unfold WideReference20.Box20
      rw [show sE5 + 10 - 1 = sE5 + 9 by omega]
      simp only [EnterJE5.hE, EnterJE5.wpE5_val, sE5, hEnterE5, Wire] at *; omega
    have pend : q ∉ EnterJE5.pending := fun mem => by
      apply ext; have hp := hf'.2.2.2.2.2.2 q mem
      unfold WideReference20.Box20; simp only [sE5, Wire] at *; omega
    have old := packed.unchanged q hn hf hu hi
    change (run (bodyE5 (pk ++ archLoadE5 d)) t (run enterE5 m s)).basis q = _
    rw [stay]; simpa only [eraseSites, if_neg pend, EnterJE5.pull, pullId] using old

theorem mirror_originE5G {pk pr : Program} (spec : PackSpecE5 pk pr) (d : Bool) (raw s : State) (m t : List Bool)
    (neg far long : Bool) (packed : EntryCut raw s neg far long)
    (q : Wire) (lo : 2070 ≤ (q : Nat) + sE5) (hi : (q : Nat) ≤ 1812) :
    let history := run (windowE5G pk d) t (run enterE5 m s)
    history.basis q = (WideReference20.origin sE5 prevLenE5 10 raw history).basis q := by
  intro history
  have ext : ¬ WideReference20.Box20 sE5 10 q := by
    unfold WideReference20.Box20
    rw [show sE5 + 10 - 1 = sE5 + 9 by omega,
      WideReference.route_eq sE5 (by unfold sE5; omega),
      WideReference.route_eq (sE5 + 9) (by unfold sE5; omega)]
    simp only [sE5, Wire] at *; split_ifs <;> omega
  have wn : windowNetE5 q = 3113 - q :=
    NativeJ7.sig_moved (sE5 + 9) q (Or.inr ⟨by simp only [sE5, Wire] at *; omega, hi⟩)
  have free : ¬ MayTouchE5 (windowNetE5 q) := by
    rw [wn]; unfold MayTouchE5; simp only [shapeE5, hE5, sE5, Wire] at *; omega
  have port : q ∉ EnterJE5.ports := fun mem => by
    have r := EnterJE5.portsRegion mem; simp only [EnterJE5.hE, hEnterE5, sE5, Wire] at *; omega
  have hall : (supportE5 ++ ArchiveE5_h31.rawPortsList).all (fun w =>
      decide (w ∈ WideReference20.sites sE5 prevLenE5 10 ∨ (w : Nat) + sE5 < 2070)) = true := by
    decide +kernel
  apply box_origin20E5 (by unfold sE5; omega) (by decide) (by unfold sE5; omega) ext raw history
  intro notSite
  have notAdmin : q ∉ supportE5 ++ ArchiveE5_h31.rawPortsList := fun mem => by
    rcases of_decide_eq_true (List.all_eq_true.mp hall q mem) with h | h
    · exact notSite h
    · simp only [sE5, Wire] at *; omega
  have stay := ext_headE5 enterE5 (pk ++ archLoadE5 d) _ s m t q free
    (EnterJE5.notWire port) notAdmin (admin_coverE5 spec d)
  have hn : q ≠ EnterJE5.flagN := by simp only [EnterJE5.flagN, EnterJE5.hE, hEnterE5, sE5, Wire] at *; omega
  have hf : q ≠ EnterJE5.flagF := by simp only [EnterJE5.flagF, EnterJE5.hE, hEnterE5, sE5, Wire] at *; omega
  have hu : q ≠ EnterJE5.flagU := by simp only [EnterJE5.flagU, EnterJE5.hE, hEnterE5, sE5, Wire] at *; omega
  have hi' : q ∉ RailPair.sites EnterJE5.upperPairs := fun mm => by
    have u := EnterJE5.upperSites mm; simp only [EnterJE5.hE, EnterJE5.wpE5_val, hEnterE5, sE5, Wire] at *; omega
  have pend : q ∉ EnterJE5.pending := by
    simp only [EnterJE5.pending, EnterJE5.hE, hEnterE5, sE5, List.mem_cons, List.not_mem_nil, or_false, Wire] at *; omega
  have old := packed.unchanged q hn hf hu hi'
  change (run (bodyE5 (pk ++ archLoadE5 d)) t (run enterE5 m s)).basis q = _
  rw [stay]; have e : s.basis q = (eraseSites EnterJE5.pending s).basis q := by simp [eraseSites, pend]
  rw [e, old]; rfl

theorem band_cleanE5G {pk pr : Program} (spec : PackSpecE5 pk pr) (d : Bool) (x p : Nat) (good : Bounds x p)
    (raw s : State) (m : List Bool)
    (domain : Domain sE5 x p raw) (neg far long : Bool) (cut : EntryCut raw s neg far long) :
    ∀ q : Nat, 1301 ≤ q → q ≤ 1058 + sE5 → (run (nextWindowE5G pk d) m s).basis q = false := by
  intro q lo hi
  have split : run (nextWindowE5G pk d) m s = run (bodyE5 (pk ++ archLoadE5 d))
      (m.drop (measurementCount enterE5)) (run enterE5 m s) := by
    simp only [nextWindowE5G, windowE5G, run_append, run_take]
  rw [split]
  have free : ¬ MayTouchE5 (windowNetE5 q) := by
    by_cases mv : q ≤ 1044 + (sE5 + 9)
    · rw [show windowNetE5 q = 3113 - q from NativeJ7.sig_moved (sE5 + 9) q (Or.inl ⟨lo, mv⟩)]
      unfold MayTouchE5; simp only [shapeE5, hE5, sE5, Wire] at *; omega
    · rw [show windowNetE5 q = q from NativeJ7.sig_kept (sE5 + 9) q (by omega) (by simp only [sE5] at *; omega)]
      unfold MayTouchE5; simp only [shapeE5, hE5, sE5, Wire] at *; omega
  have port : (q : Wire) ∉ EnterJE5.ports := fun mem => by
    have r := EnterJE5.portsRegion mem; simp only [EnterJE5.hE, hEnterE5, sE5, Wire] at *; omega
  have hall : (supportE5 ++ ArchiveE5_h31.rawPortsList).all (fun w =>
      decide ((w : Nat) < 1301 ∨ 1058 + sE5 < (w : Nat))) = true := by
    decide +kernel
  have notAdmin : (q : Wire) ∉ supportE5 ++ ArchiveE5_h31.rawPortsList := fun mem => by
    have := of_decide_eq_true (List.all_eq_true.mp hall q mem); simp only [sE5, Wire] at *; omega
  rw [ext_headE5 enterE5 (pk ++ archLoadE5 d) _ s m _ q free (EnterJE5.notWire port) notAdmin (admin_coverE5 spec d)]
  have hn : (q : Wire) ≠ EnterJE5.flagN := by simp only [EnterJE5.flagN, EnterJE5.hE, hEnterE5, sE5, Wire] at *; omega
  have hf : (q : Wire) ≠ EnterJE5.flagF := by simp only [EnterJE5.flagF, EnterJE5.hE, hEnterE5, sE5, Wire] at *; omega
  have hu : (q : Wire) ≠ EnterJE5.flagU := by simp only [EnterJE5.flagU, EnterJE5.hE, hEnterE5, sE5, Wire] at *; omega
  have hi' : (q : Wire) ∉ RailPair.sites EnterJE5.upperPairs := fun mm => by
    have u := EnterJE5.upperSites mm; simp only [EnterJE5.hE, EnterJE5.wpE5_val, hEnterE5, sE5, Wire] at *; omega
  have pend : (q : Wire) ∉ EnterJE5.pending := by
    simp only [EnterJE5.pending, EnterJE5.hE, hEnterE5, sE5, List.mem_cons, List.not_mem_nil, or_false, Wire] at *; omega
  have old := cut.unchanged q hn hf hu hi'
  have e1 : s.basis q = (eraseSites EnterJE5.pending s).basis q := by simp [eraseSites, pend]
  rw [e1, old]; show raw.basis (OB5.sig (sE5 - 1) q) = false
  by_cases mv : q ≤ 1043 + sE5
  · rw [NativeJ7.sig_moved (sE5 - 1) q (Or.inl ⟨lo, by simp only [sE5] at *; omega⟩)]
    have c := WideReference.full_carry sE5 0 x p (by unfold sE5; omega) good raw domain [] (3113 - q)
      (by simp only [sE5] at *; omega) (by simp only [sE5] at *; omega)
    simpa only [WideReference.span, run] using c
  · rw [NativeJ7.sig_kept (sE5 - 1) q (by simp only [sE5] at *; omega) (by simp only [sE5] at *; omega)]
    rw [show (q : Wire) = base (1028 + (q - 1044)) by simp only [base, Wire]; omega]
    exact WideReference.future_history (show sE5 ≤ q - 1044 by simp only [sE5] at *; omega)
      (by simp only [sE5] at *; omega) domain

theorem upper_clearE5G {pk pr : Program} (spec : PackSpecE5 pk pr) (d : Bool) (raw s : State) (x p : Nat)
    (domain : Domain sE5 x p raw) (m t : List Bool) (neg far long : Bool) (cut : EntryCut raw s neg far long) :
    ∀ q : Nat, a0E5 + 11 ≤ q → q ≤ min (sE5 + 25 + railP (sE5 + 9)) 529 →
      (run (windowE5G pk d) t (run enterE5 m s)).basis q = false := by
  intro q lo hi
  have hr9 : railP (sE5 + 9) = 64 := by decide
  have ha0 : a0E5 = 498 := by decide
  rw [hr9] at hi; rw [ha0] at lo
  have wn : windowNetE5 q = q := NativeJ7.sig_kept (sE5 + 9) q (by simp only [sE5] at *; omega)
    (by simp only [sE5] at *; omega)
  have free : ¬ MayTouchE5 (windowNetE5 q) := by
    rw [wn]; unfold MayTouchE5; simp only [shapeE5, hE5, sE5, Wire] at *; omega
  have port : (q : Wire) ∉ EnterJE5.ports := fun mem => by
    have r := EnterJE5.portsRegion mem; simp only [EnterJE5.hE, hEnterE5, sE5, Wire] at *; omega
  have notAdmin : (q : Wire) ∉ supportE5 ++ ArchiveE5_h31.rawPortsList := by
    rw [prevRaw_splitE5, List.mem_append, List.mem_append]
    rintro (h | h | h)
    · have := (codesOldE5.2.2.2.2.2 q (List.mem_append_right _ h)).2.2.2; rw [ha0] at this; simp only [Wire] at *; omega
    · have := (codesOldE5.2.2.2.2.2 q (List.mem_append_left _ h)).2.2.2; rw [ha0] at this; simp only [Wire] at *; omega
    · have hsc : ∀ w ∈ prevScratchE5, 862 ≤ (w : Nat) := by decide +kernel
      have := hsc q h; simp only [Wire] at *; omega
  have stay := ext_headE5 enterE5 (pk ++ archLoadE5 d) _ s m t q free
    (EnterJE5.notWire port) notAdmin (admin_coverE5 spec d)
  have pend : (q : Wire) ∉ EnterJE5.pending := by
    simp only [EnterJE5.pending, EnterJE5.hE, hEnterE5, List.mem_cons, List.not_mem_nil, or_false, Wire] at *; omega
  change (run (bodyE5 (pk ++ archLoadE5 d)) t (run enterE5 m s)).basis q = false
  rw [stay]; have e : s.basis q = (eraseSites EnterJE5.pending s).basis q := by simp [eraseSites, pend]
  rw [e]
  by_cases hq529 : q < 529
  · have hup : (q : Wire) ∈ EnterJE5.upperPairs.map Prod.fst := by
      unfold EnterJE5.upperPairs; rw [List.mem_map]
      refine ⟨(q, q + (787 + EnterJE5.hE + 16 - (sE5 + EnterJE5.hE + 33))), ?_, rfl⟩
      rw [List.mem_map]
      refine ⟨q - (sE5 + EnterJE5.hE + 33), List.mem_range.mpr (by
        simp only [EnterJE5.wpE5_val, EnterJE5.hE, hEnterE5, sE5, Wire] at *; omega), ?_⟩
      ext <;> (simp only [EnterJE5.hE, hEnterE5, sE5, Wire] at *; omega)
    obtain ⟨pair, hpm, rfl⟩ := List.mem_map.mp hup
    exact (cut.upper pair hpm).1
  · have hqeq : q = 529 := by omega
    subst hqeq
    have h529 : (529 : Wire) ≠ EnterJE5.flagN ∧ (529 : Wire) ≠ EnterJE5.flagF ∧
        (529 : Wire) ≠ EnterJE5.flagU ∧ (529 : Wire) ∉ RailPair.sites EnterJE5.upperPairs ∧
        EnterJE5.pull 529 = 529 ∧
        ((529 : Wire) ∈ (W.compactSkywalkSignPoolA base sE5).released ∨
          sE5 + 274 ≤ 529 ∧ 529 < 786) := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    have src := WideReference.incoming_free_A sE5 x p (by unfold sE5; omega) raw domain 529
      (by unfold sE5; omega) (by decide) h529.2.2.2.2.2
    exact (cut.unchanged 529 h529.1 h529.2.1 h529.2.2.1 h529.2.2.2.1).trans
      (by simpa only [pullState, h529.2.2.2.2.1] using src)

theorem cleared_holesE5G {pk pr : Program} (spec : PackSpecE5 pk pr) (d : Bool) (raw s : State) (m : List Bool)
    (z : SkywalkNat.State) (G S : Bool) (odd : z.v % 2 = 1) (small : Shadow7.SmallIfFar hE5 10 z)
    (cut : EntryCut raw s (PortalValues.negative S z.u) (decide (Shadow.far hE5 10 z))
      (decide (Shadow.far hE5 10 z ∧ 2 ^ hE5 ≤ z.u)))
    (input : SkywalkIntegerInput lay (encode G S z.u z.v).a (encode G S z.u z.v).b G raw.basis)
    (hist : ∀ r : Fin 10, raw.basis (pull (windowNetE5 (IntegerPacket.ports shapeE5 r).history)) = false)
    (scratch : ∀ k : Fin 157, 23 ≤ k.val →
      let pre := run enterE5 m s
      let tape := m.drop (measurementCount enterE5)
      (run pk (tape.drop (measurementCount (routedE5 0 1)))
        (run (routedE5 0 1) tape pre)).basis (prevRawPortsE5 k) = false)
    (past : SkywalkNat.State) (pg ps cross : Bool) (po : past.v % 2 = 1)
    (pm : PrevSmallE5 past) (prior : PrevPastE5 past pg ps cross s) :
    let out := run (nextWindowE5G pk d) m s
    (∀ k : Fin 3, out.basis (e0E5 + 6 + k.val) = false) ∧
    (∀ i : Fin 4, out.basis (fourHolesE5.getD i.val 0) = false) := by
  let pre := run enterE5 m s
  let tape := m.drop (measurementCount enterE5)
  let T := Shadow.reduced hE5 10 z
  let Z := encode G S T.u T.v
  have to' : T.v % 2 = 1 := Shadow10Math.shadow_odd10 hE5 z small odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum G S _ _ (by omega)
  have ready := EnterJE5.ready_pending_at raw s z G S m small cut input hist
  obtain ⟨_, row, limit, frame⟩ := admitsE5G spec s m tape (tape.drop (measurementCount (routedE5 0 1)))
    Z parity ready.2.1 scratch past pg ps cross po pm prior
  have cframe : Frame prevCodePortsE5 (code d) row
      (run (pk ++ archLoadE5 d) (tape.drop (measurementCount (routedE5 0 1))) (run (routedE5 0 1) tape pre)) :=
    from_append (prop := Frame prevCodePortsE5 (code d) row) (archive_runE5 d row limit _ _ frame).2.1
  dsimp only [nextWindowE5G, windowE5G]; simp only [run_append, run_take]
  exact ⟨fun k => after_encodedE5 (pk ++ archLoadE5 d) prevCodePortsE5 d row pre tape cframe
      ⟨154 + k.val, by omega⟩ (by dsimp; omega) _ (codesOldE5.2.1 k).1 (codesOldE5.2.1 k).2,
    fun i => after_encodedE5 (pk ++ archLoadE5 d) prevCodePortsE5 d row pre tape cframe
      ⟨150 + i.val, by omega⟩ (by dsimp; omega) _ (codesOldE5.2.2.1 i).1 (codesOldE5.2.2.1 i).2⟩

/-- Cells of ticks `t..t+9` (`t + 15 ≤ 440`) survive the e5 window and the leave (MainA 19886 analog). -/
theorem keep_cells_E5G {pk pr : Program} (spec : PackSpecE5 pk pr) (d : Bool) (t : Nat) (ht0 : 60 ≤ t)
    (ht1 : t + 15 ≤ 440) (q : Wire) (hq : q ∈ cellsRestoreP t) (s : State) (m : List Bool) :
    (run (nextWindowE5G pk d ++ leaveE5) m s).basis q = s.basis q := by
  have c := Shadow20.MixedChain425.cells_rangeG425 t (by omega) q hq
  rw [run_append, run_take, keep_leaveE5 t ht0 (by omega) q hq]
  simp only [nextWindowE5G, windowE5G, run_append, run_take]
  have native : ¬ MayTouchE5 (windowNetE5 q) := by
    have mid : shapeE5.mid = 41 := rfl
    rcases c with c | c | c
    · rw [show windowNetE5 q = q from NativeJ7.sig_kept _ _ (by simp only [sE5]; omega) (by simp only [sE5]; omega)]
      unfold MayTouchE5; rw [mid]; simp only [sE5, Wire] at *; omega
    · rw [show windowNetE5 q = q from NativeJ7.sig_kept _ _ (by simp only [sE5]; omega) (by simp only [sE5]; omega)]
      unfold MayTouchE5; rw [mid]; simp only [sE5, Wire] at *; omega
    · rw [show windowNetE5 q = 3113 - q from NativeJ7.sig_moved _ _ (Or.inr ⟨by simp only [sE5]; omega, c.2.2⟩)]
      unfold MayTouchE5; rw [mid]; simp only [sE5, Wire] at *; omega
  have port : q ∉ EnterJE5.ports := fun hm => by
    have r := EnterJE5.portsRegion hm
    simp only [EnterJE5.hE, hEnterE5, sE5, Wire] at *; omega
  have admin : q ∉ supportE5 ++ ArchiveE5_h31.rawPortsList := by
    have hall : (supportE5 ++ ArchiveE5_h31.rawPortsList).all (fun w =>
        decide ((sE5 - prevLenE5 + 16 ≤ (w : Nat) ∧ (w : Nat) < sE5 + 16) ∨
          (862 ≤ (w : Nat) ∧ (w : Nat) ≤ 1043) ∨
          (1556 ≤ (w : Nat) ∧ (w : Nat) + sE5 ≤ 2069 + prevLenE5))) = true := by
      decide +kernel
    intro mem
    have hw := of_decide_eq_true (List.all_eq_true.mp hall q mem)
    simp only [prevLenE5, sE5] at hw
    rcases c with ⟨c1, c2⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ <;> rcases hw with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      (simp only [Wire] at *; omega)
  exact ext_headE5 enterE5 (pk ++ archLoadE5 d) _ s _ _ q native (EnterJE5.notWire port) admin (admin_coverE5 spec d)

theorem keep_cells_E5 (d : Bool) (t : Nat) (ht0 : 60 ≤ t) (ht1 : t + 15 ≤ 440) (q : Wire)
    (hq : q ∈ cellsRestoreP t) (s : State) (m : List Bool) :
    (run (nextWindowE5 d ++ leaveE5) m s).basis q = s.basis q := by
  rw [nextWindowE5_eq]
  exact keep_cells_E5G (packSpecE5_walk d) d t ht0 ht1 q hq s m

/-! ### Walk instances (`pk = packProgE5 d`) with the 15E statement shapes -/




theorem bank_keptE5 (d : Bool) (s : State) (e t p : List Bool)
    (z : SkywalkRails.State) (odd : (z.a + z.b) % 2 = 1)
    (active : onRailsE5 0 z (run enterE5 e s).basis) :
    let now := run (packProgE5 d) p (run (routedE5 0 1) t (run enterE5 e s))
    ∀ i : Fin 23, now.basis (prevRawPortsE5 ⟨i, by omega⟩) = s.basis (prevRawPortsE5 ⟨i, by omega⟩) :=
  bank_keptE5G (packSpecE5_walk d) s e t p z odd active

theorem admitsE5 (d : Bool) (before : State) (et first pack : List Bool)
    (nowZ : SkywalkRails.State) (parity : (nowZ.a + nowZ.b) % 2 = 1)
    (ready : onRailsE5 0 nowZ (run enterE5 et before).basis)
    (scratch : ∀ k : Fin 157, 23 ≤ k.val →
      (run (packProgE5 d) pack (run (routedE5 0 1) first (run enterE5 et before))).basis
        (prevRawPortsE5 k) = false)
    (past : SkywalkNat.State) (g sign cross : Bool) (odd : past.v % 2 = 1)
    (small : PrevSmallE5 past) (prior : PrevPastE5 past g sign cross before) :
    let src := run (routedE5 0 1) first (run enterE5 et before)
    let out := run (packProgE5 d) pack src
    MeasuredCodec5.legalAt histE5 src.basis ∧
    ∃ row < 63145, ArchivePortAction.Frame prevRawPortsE5 ArchivePortAction.raw row out :=
  admitsE5G (packSpecE5_walk d) before et first pack nowZ parity ready scratch past g sign cross odd small prior









/-! ### Frozen INTERFACES statements (walk instances, `pk = packProgE5 d`) -/




theorem cleared_holesE5 (d : Bool) (raw s : State) (m : List Bool)
    (z : SkywalkNat.State) (G S : Bool) (odd : z.v % 2 = 1) (small : Shadow7.SmallIfFar hE5 10 z)
    (cut : EntryCut raw s (PortalValues.negative S z.u) (decide (Shadow.far hE5 10 z))
      (decide (Shadow.far hE5 10 z ∧ 2 ^ hE5 ≤ z.u)))
    (input : SkywalkIntegerInput lay (encode G S z.u z.v).a (encode G S z.u z.v).b G raw.basis)
    (hist : ∀ r : Fin 10, raw.basis (pull (windowNetE5 (IntegerPacket.ports shapeE5 r).history)) = false)
    (scratch : ∀ k : Fin 157, 23 ≤ k.val →
      let pre := run enterE5 m s
      let tape := m.drop (measurementCount enterE5)
      (run (packProgE5 d) (tape.drop (measurementCount (routedE5 0 1)))
        (run (routedE5 0 1) tape pre)).basis (prevRawPortsE5 k) = false)
    (past : SkywalkNat.State) (pg ps cross : Bool) (po : past.v % 2 = 1)
    (pm : PrevSmallE5 past) (prior : PrevPastE5 past pg ps cross s) :
    let out := run (nextWindowE5 d) m s
    (∀ k : Fin 3, out.basis (e0E5 + 6 + k.val) = false) ∧
    (∀ i : Fin 4, out.basis (fourHolesE5.getD i.val 0) = false) := by
  dsimp only; rw [nextWindowE5_eq]
  exact cleared_holesE5G (packSpecE5_walk d) d raw s m z G S odd small cut input hist scratch past pg ps cross po pm prior

end ECDSAAdd.Entrant.StairPacket.Shadow10End_h31.NativeJE5

end Merge_W2A_E5Native

-- ===== MERGED W2A_E5LeaveA =====
section Merge_W2A_E5LeaveA
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairPacket.Shadow10End_h31.LeaveCutE5
open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket ECDSAAdd.Entrant.StairPacket.Partial ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.Shadow10End ECDSAAdd.Entrant.StairPacket.Shadow10Math
open ECDSAAdd.Entrant.HighBankJoin
open SkywalkNat IntegerHigh Shadow HighBankSum

def historyE5 : List Wire := (List.range 10).map (sE5 + 16 + ·)
def longPairsE5 : List (Wire × Wire) := (List.range 11).map fun i => (b0E5 + i, 1557 + i)
def fullAE5 : List Wire := (List.range 11).map (a0E5 + ·)
def fullME5 : List Wire := (List.range 11).map (b0E5 + ·)
def fullCE5 : List Wire := (List.range 10).map (1559 + ·)
def entryLeaveE5 : List Gate := fix0E5 sE5 hE5 ++ leaveFix1E5 sE5 ++ fix2E5 sE5 hE5
def selPortsE5 : LeaveSelector.Ports := ⟨sE5 + 16, a0E5 - 1, e0E5 + 6, e0E5 + 7⟩
def swapsE5 (i : Nat) : Wire := OB5.sig (sE5 + 9) (sE5 + 1044 + i)
/-- 1559..1592 (selector, tags incl. the five dummies, chain, sign/product) and the controls. -/
def watchedE5 : List Wire := [e0E5 + 6, e0E5 + 7] ++ List.range' 1559 34
def ysE5 : List Wire := (List.range adjWE5).map bankWE5
def carriesE5 : List Wire := (List.range (adjWE5 - 1)).map poolWE5
def liveE5 (i : Nat) : Wire := if i < lowsE5 then a0E5 - 1 + i else bankWE5 i
def releaseMaskPE5 : Program :=
  GateMirror.forward [.pop (b0E5 - 1) 1557 1558, .cx (a0E5 - 1) 1557, .x 1557]
def lowSignE5 : List Gate := [.cx (e0E5 + 3) 1560, .cx 1559 1560, .pop (e0E5 + 3) (e0E5 + 4) 1559]
def oddReadE5 (v : BasisState) : List Bool := (List.range 10).map fun i => !v (selPortsE5.g + i)

namespace TrueMiddleE5
abbrev r (z : SkywalkNat.State) := Shadow.reduced hE5 10 z
def key (z : SkywalkNat.State) : Fin 11 :=
  ⟨if 2 ^ hE5 ≤ z.u then 0 else wait 10 z.u, by have := wait_le 10 z.u; split <;> omega⟩
def X (z : SkywalkNat.State) : Nat := total (step^[10] (r z)) / 2 ^ hE5
def F (z : SkywalkNat.State) : Nat := total (step^[10] z) / 2 ^ hE5
def d (z : SkywalkNat.State) : Nat := X z / 2 ^ (key z).val
def neg (z : SkywalkNat.State) : Bool :=
  cross17 (d z) && (!(decide (2 ^ hE5 ≤ z.u)) && IntegerHigh.negative (oddBits (letters 10 (r z))))
end TrueMiddleE5

/-- The cross flag of e5 as a function of the block-start state (P2's `crossE5`). -/
def crossE5 (z : SkywalkNat.State) : Bool := HighBankSum.crossBit (TrueMiddleE5.d z)

def coreE5Prog : Program :=
  GateMirror.forward beforeE5 ++ barrelE5 false ++
    GateMirror.forward (fix8E5 ++ glueG3E5 ++ (keptE5 ++ wordGM scrBE5 columnsE5) ++ fix10E5 ++
      leaveFix11E5 sE5 hE5 ++ leaveFix12E5 sE5 ++ lowSignE5)

structure InputsE5 (s : State) (z : SkywalkNat.State) (g0 s0 : Bool) : Prop where
  odd : z.v % 2 = 1
  farSmall : Shadow7.SmallIfFar hE5 10 z
  endSmall : EndSmall10 hE5 z
  nextFarSmall : Shadow7.SmallIfFar nextHE5 15 (step^[10] z)
  adjTight : Shadow.high hE5 10 z + 1 < 2 ^ adjWE5
  fit : TrueMiddleE5.F z < 2 ^ liveWE5
  ready : onRailsE5 10 (SkywalkRails.encode (flagsE5 z g0 s0).1 (flagsE5 z g0 s0).2
    (step^[10] (Shadow.reduced hE5 10 z)).u (step^[10] (Shadow.reduced hE5 10 z)).v) s.basis
  record : physicalCellsE5 s = SkywalkTrace.trace 10 (SkywalkRails.encode g0 s0 z.u z.v)
  fresh : s.basis (e0E5 + 5) = false
  scratch : ∀ q ∈ 1556 :: 1557 :: 1558 :: fullCE5, s.basis q = false
  temp : ∀ p ∈ longPairsE5, s.basis p.2 = false
  clean : ∀ q ∈ carriesE5, s.basis q = false
  cPool : ∀ q : Nat, 1613 ≤ q → q ≤ 1614 → s.basis q = false
  crtScratch : ∀ k < 10, s.basis (poolWE5 (12 + k)) = false
  padding : ∀ i, adjWE5 ≤ i → i < wpE5 + 10 → s.basis (bankWE5 i) = false
  parked : s.basis (b0E5 + 11) = false
  bank : regValue ysE5 s.basis = if Shadow.far hE5 10 z then Shadow.high hE5 10 z else 0
  zero : ∀ q ∈ watchedE5, s.basis q = false
  far : s.basis (e0E5 + 3) = decide (Shadow.far hE5 10 z)
  side : s.basis (e0E5 + 4) = (decide (Shadow.far hE5 10 z) && decide (2 ^ hE5 ≤ z.u))
  top : ∀ q : Nat, 1556 ≤ q → q < e0E5 → s.basis q = false

-- ---- P1m slice ((internal note)) ----
open ECDSAAdd.Entrant.StairPacket.HighBankReassemble
set_option maxRecDepth 30000

/-! ### Recorded cells: parity, events, first flag -/

private theorem cells_eqE5_map : ∀ i : Fin 10,
    windowNetE5 (IntegerPacket.ports shapeE5 i.val).a0 = sE5 + 16 + i.val ∧
    windowNetE5 (IntegerPacket.ports shapeE5 i.val).history = swapsE5 i.val := by
  decide +kernel

private theorem cells_eqE5 (v : BasisState) :
    ∀ (a n : Nat), a + n ≤ 10 → readCells shapeE5 a n (mappedBasisE5 v) =
      (List.range' a n).map (fun i => (v (sE5 + 16 + i), v (swapsE5 i)))
  | _, 0, _ => rfl
  | a, n + 1, h => by
    rw [readCells, cells_eqE5 v (a + 1) n (by omega), List.range'_succ, List.map_cons]
    congr 1
    have hm := cells_eqE5_map ⟨a, by omega⟩
    simp only [cell, mappedBasisE5, hm.1, hm.2]

/-- The recorded cells give the leave's parity, events and first flag (MainA 13500, 13511, 13540; P1c → P1e). -/
theorem recordedParityE5 (s : State) (z : SkywalkNat.State) (g0 s0 : Bool)
    (small : Small10 hE5 z) (odd : z.v % 2 = 1)
    (hrec : physicalCellsE5 s = SkywalkTrace.trace 10 (SkywalkRails.encode g0 s0 z.u z.v)) :
    oddReadE5 s.basis = oddBits (letters 10 (TrueMiddleE5.r z)) := by
  have hports : oddReadE5 s.basis = (physicalCellsE5 s).map (fun pair => !pair.1) := by
    unfold physicalCellsE5
    rw [cells_eqE5 s.basis 0 10 (by omega), List.map_map]
    simp only [oddReadE5, selPortsE5, List.range_eq_range', Function.comp_def]
  rw [hports, hrec, ← true_records10 hE5 z small.1 odd g0 s0]
  exact parity10 _ _ _ (shadow_odd10 _ _ small.1 odd)

theorem recordedEventsE5 (s : State) (z : SkywalkNat.State) (g0 s0 : Bool)
    (small : Small10 hE5 z) (odd : z.v % 2 = 1)
    (hrec : physicalCellsE5 s = SkywalkTrace.trace 10 (SkywalkRails.encode g0 s0 z.u z.v)) :
    (∀ i < 10, s.basis (swapsE5 i) = ((SkywalkTrace.trace 10 (SkywalkRails.encode g0 s0 z.u z.v)).getD i (false, false)).2) ∧
    (right10 (actualMode10 hE5 z) = true → ∀ i < 10, i ≤ key10 (actualMode10 hE5 z) →
      s.basis (swapsE5 i) = decide (i = key10 (actualMode10 hE5 z))) := by
  let xs := SkywalkTrace.trace 10 (SkywalkRails.encode g0 s0 z.u z.v)
  have hcells := cells_eqE5 s.basis 0 10 (by omega)
  have htape : (List.range 10).map (fun i => s.basis (swapsE5 i)) = xs.map Prod.snd := by
    change _ = (SkywalkTrace.trace 10 _).map _
    rw [← hrec]; unfold physicalCellsE5; rw [hcells, List.map_map, List.range_eq_range']; rfl
  constructor
  · intro i hi
    have hlen : i < xs.length := by simpa only [xs, SkywalkTrace.trace_length] using hi
    have phys := congrArg (fun a : List Bool => a[i]?) htape
    simpa [xs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, hi] using phys
  · intro hrt i hi early
    have hfar : Shadow.far hE5 10 z := by
      by_contra h
      have e : actualMode10 hE5 z = 0 := by simp only [actualMode10, farMode10, decide_eq_false h]; rfl
      rw [e] at hrt
      exact absurd hrt (by decide)
    obtain ⟨keyEq, orientation, _⟩ := modeKey10 hE5 z hfar
    have side : decide (2 ^ hE5 ≤ z.u) = false := by rw [orientation] at hrt; simpa using hrt
    have keyWait : key10 (actualMode10 hE5 z) = wait 10 z.u := by
      rw [keyEq, place10, if_neg (of_decide_eq_false side)]
    have hlen : i < xs.length := by simpa only [xs, SkywalkTrace.trace_length] using hi
    have phys := congrArg (fun a : List Bool => a[i]?) htape
    have before := firstSwap10 hE5 z g0 s0 small odd hfar side i hlen (keyWait ▸ early)
    rw [keyWait]
    exact Eq.trans (by simpa [List.getElem?_eq_getElem hlen, hi] using phys) before

theorem recordedFlagE5 (s : State) (z : SkywalkNat.State) (g0 s0 : Bool)
    (small : Small10 hE5 z) (odd : z.v % 2 = 1)
    (hrec : physicalCellsE5 s = SkywalkTrace.trace 10 (SkywalkRails.encode g0 s0 z.u z.v))
    (far : s.basis (e0E5 + 3) = decide (Shadow.far hE5 10 z))
    (side : s.basis (e0E5 + 4) = (decide (Shadow.far hE5 10 z) && decide (2 ^ hE5 ≤ z.u))) :
    (s.basis (e0E5 + 4) ^^ (s.basis (e0E5 + 3) && s.basis (swapsE5 0))) =
      decide (Shadow.far hE5 10 z ∧ farKey10 hE5 z = 0) := by
  have rec0 := (recordedEventsE5 s z g0 s0 small odd hrec).1 0 (by decide)
  rw [side, far, rec0]
  by_cases f : Shadow.far hE5 10 z
  · have k := key0Flag10 hE5 z g0 s0 (small.1 f) odd f
    simp only [List.getD_eq_getElem?_getD, f, true_and] at k ⊢
    exact k
  · simp [f]

/-! ### `keptE5_run` (kept 5 columns; `kept8_15E_run` at e5) -/

private theorem keptE5_geom :
    a0E5 = 498 ∧ scrAE5 = 1613 ∧
    ∀ i : Fin 5, 1560 ≤ (tagsE5.getD i.val 0 : Nat) ∧ (tagsE5.getD i.val 0 : Nat) ≤ 1576 := by
  decide +kernel

theorem keptE5_run (s : State) (m : List Bool) (X : Nat) (k : Mode10)
    (h1613 : s.basis scrAE5 = if enabled10 k then ((X / 2 ^ key10 k) / 2 % 2 == 1) else false)
    (htags : ∀ i : Nat, i < 5 → s.basis (tagsE5.getD i 0) = (enabled10 k && decide (i = key10 k)))
    (hX : ∀ i : Nat, i < 12 → s.basis (a0E5 - 1 + i) = if enabled10 k && decide (i = key10 k) then false else X.testBit i)
    (hbound : enabled10 k = true → X / 2 ^ key10 k ≤ 2)
    (hdead : enabled10 k = true → 5 ≤ key10 k → (X / 2 ^ key10 k) / 2 % 2 = 0) :
    let out := run (GateMirror.forward keptE5) m s
    out.phase = s.phase ∧
    (∀ i : Nat, i < 12 → out.basis (a0E5 - 1 + i) = if enabled10 k then (X % 2 ^ key10 k).testBit i else X.testBit i) ∧
    (∀ q : Wire, (∀ i : Nat, i < 5 → q ≠ a0E5 - 1 + (i + 1)) → out.basis q = s.basis q) := by
  dsimp only
  unfold keptE5
  obtain ⟨ha0, hscr, htr'⟩ := keptE5_geom
  have htr : ∀ (i : Nat), i < 5 → 1560 ≤ (tagsE5.getD i 0 : Nat) ∧ (tagsE5.getD i 0 : Nat) ≤ 1576 :=
    fun i hi => htr' ⟨i, hi⟩
  have hstep : ∀ (p n : Nat) (st : State) (tp : List Bool), p + n ≤ 5 →
      (∀ (i : Nat), p ≤ i → i < p + n → st.basis (tagsE5.getD i 0) = s.basis (tagsE5.getD i 0)) →
      st.basis scrAE5 = s.basis scrAE5 →
      (run (GateMirror.forward (keptG (tagsE5.getD · 0) (fun i => a0E5 - 1 + i) scrAE5 p n)) tp st).phase = st.phase ∧
      (∀ (i : Nat), p ≤ i → i < p + n →
        (run (GateMirror.forward (keptG (tagsE5.getD · 0) (fun i => a0E5 - 1 + i) scrAE5 p n)) tp st).basis
          (a0E5 - 1 + (i + 1)) =
        (st.basis (a0E5 - 1 + (i + 1)) ^^ (s.basis (tagsE5.getD i 0) && s.basis scrAE5))) ∧
      (∀ q : Wire, (∀ (i : Nat), p ≤ i → i < p + n → q ≠ a0E5 - 1 + (i + 1)) →
        (run (GateMirror.forward (keptG (tagsE5.getD · 0) (fun i => a0E5 - 1 + i) scrAE5 p n)) tp st).basis q =
          st.basis q) := by
    intro p n; induction n generalizing p with
    | zero => intro st tp _ _ _; exact ⟨rfl, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
    | succ n ih =>
      intro st tp hpn htg h13
      have hsplit : GateMirror.forward (keptG (tagsE5.getD · 0) (fun i => a0E5 - 1 + i) scrAE5 p (n + 1)) =
          [Instr.CCX (tagsE5.getD p 0) scrAE5 (a0E5 - 1 + (p + 1))] ++
            GateMirror.forward (keptG (tagsE5.getD · 0) (fun i => a0E5 - 1 + i) scrAE5 (p + 1) n) := rfl
      rw [hsplit, run_append, run_take]
      have hdrop : tp.drop (measurementCount [Instr.CCX (tagsE5.getD p 0) scrAE5 (a0E5 - 1 + (p + 1))]) = tp := rfl
      rw [hdrop]
      let st1 := run [Instr.CCX (tagsE5.getD p 0) scrAE5 (a0E5 - 1 + (p + 1))] tp st
      have hst1 : st1 = ⟨st.phase, writeBit st.basis (a0E5 - 1 + (p + 1))
          (st.basis (a0E5 - 1 + (p + 1)) ^^ (st.basis (tagsE5.getD p 0) && st.basis scrAE5))⟩ := rfl
      have hneT : ∀ (i : Nat), i < 5 → tagsE5.getD i 0 ≠ a0E5 - 1 + (p + 1) := fun i hi => by
        have := htr i hi; unfold Wire at *; omega
      have hrec := ih (p + 1) st1 tp (by omega)
        (fun i h1 h2 => by rw [hst1]; simp only [writeBit, Function.update_of_ne (hneT i (by omega)), htg i (by omega) (by omega)])
        (by rw [hst1]; simp only [writeBit, Function.update_of_ne (show (scrAE5 : Wire) ≠ a0E5 - 1 + (p + 1) by
          unfold Wire at *; omega), h13])
      refine ⟨hrec.1.trans (by rw [hst1]), fun i h1 h2 => ?_, fun q hq => ?_⟩
      · by_cases eq : i = p
        · subst eq; rw [hrec.2.2 _ (fun i' h1' _ => by unfold Wire; omega), hst1]
          simp only [writeBit, Function.update_self, htg i (by omega) (by omega), h13]
        · rw [hrec.2.1 i (by omega) (by omega), hst1]
          simp only [writeBit, Function.update_of_ne (show (a0E5 - 1 + (i + 1) : Nat) ≠ a0E5 - 1 + (p + 1) by omega)]
      · rw [hrec.2.2 q (fun i h1 h2 => hq i (by omega) (by omega)), hst1]
        simp only [writeBit, Function.update_of_ne (hq p (le_refl _) (by omega))]
  have hs0 := hstep 0 5 s m (by decide) (fun _ _ _ => rfl) rfl
  refine ⟨hs0.1, fun i hi => ?_, fun q hq => hs0.2.2 q (fun r _ hr => hq r hr)⟩
  cases hen : enabled10 k
  · have hzero : ∀ (r : Nat), r < 5 → s.basis (tagsE5.getD r 0) = false := fun r hr => by rw [htags r hr, hen]; rfl
    by_cases h1 : 1 ≤ i ∧ i ≤ 5
    · rw [show i = (i - 1) + 1 by omega, hs0.2.1 (i - 1) (by omega) (by omega), hzero (i - 1) (by omega),
        Bool.false_and, Bool.xor_false, show (i - 1) + 1 = i by omega, hX i hi, hen]; rfl
    · rw [hs0.2.2 _ (fun r _ hr => by unfold Wire; omega), hX i hi, hen]; rfl
  · rw [if_pos rfl, Nat.testBit_mod_two_pow]
    by_cases hlt : i < key10 k
    · rw [decide_eq_true hlt, Bool.true_and]
      by_cases h1 : 1 ≤ i ∧ i ≤ 5
      · rw [show i = (i - 1) + 1 by omega, hs0.2.1 (i - 1) (by omega) (by omega), htags (i - 1) (by omega), hen,
          Bool.true_and, decide_eq_false (by omega), Bool.false_and, Bool.xor_false, show (i - 1) + 1 = i by omega,
          hX i hi, hen, Bool.true_and, decide_eq_false (by omega)]; rfl
      · rw [hs0.2.2 _ (fun r _ hr => by unfold Wire; omega), hX i hi, hen, Bool.true_and, decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false hlt, Bool.false_and]
      have hbd := hbound hen
      by_cases heq : i = key10 k
      · subst heq
        by_cases h1 : 1 ≤ key10 k ∧ key10 k ≤ 5
        · rw [show key10 k = (key10 k - 1) + 1 by omega, hs0.2.1 (key10 k - 1) (by omega) (by omega),
            htags (key10 k - 1) (by omega), hen, Bool.true_and, decide_eq_false (by omega), Bool.false_and, Bool.xor_false,
            show (key10 k - 1) + 1 = key10 k by omega, hX _ hi, hen, Bool.true_and, decide_eq_true rfl]; rfl
        · rw [hs0.2.2 _ (fun r _ hr => by unfold Wire; omega), hX _ hi, hen, Bool.true_and, decide_eq_true rfl]; rfl
      · by_cases hsuc : i = key10 k + 1
        · subst hsuc
          have hbit1 : X.testBit (key10 k + 1) = ((X / 2 ^ key10 k) / 2 % 2 == 1) := by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, ← Nat.div_div_eq_div_mul]; rfl
          by_cases hk5 : key10 k < 5
          · rw [hs0.2.1 (key10 k) (Nat.zero_le _) hk5, hX _ hi, hen, Bool.true_and, decide_eq_false (by omega)]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [htags (key10 k) hk5, hen, Bool.true_and, decide_eq_true rfl, Bool.true_and,
              h1613, hen, if_pos rfl, hbit1, Bool.xor_self]
          · rw [hs0.2.2 _ (fun r _ hr => by unfold Wire; omega), hX _ hi, hen, Bool.true_and, decide_eq_false (by omega)]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hbit1, hdead hen (by omega)]; rfl
        · have hge2 : key10 k + 2 ≤ i := by omega
          have hzeroX : X.testBit i = false := by
            have hltX : X < 2 ^ (key10 k + 2) := by
              have h1 := Nat.mul_le_mul_left (2 ^ key10 k) hbd
              have h2 := Nat.div_add_mod X (2 ^ key10 k)
              have h3 := Nat.mod_lt X (Nat.two_pow_pos (key10 k))
              rw [Nat.pow_add]; omega
            exact Nat.testBit_lt_two_pow (hltX.trans_le (Nat.pow_le_pow_right (by decide) hge2))
          by_cases h1 : 1 ≤ i ∧ i ≤ 5
          · rw [show i = (i - 1) + 1 by omega, hs0.2.1 (i - 1) (by omega) (by omega), htags (i - 1) (by omega),
              hen, Bool.true_and, decide_eq_false (by omega), Bool.false_and, Bool.xor_false,
              show (i - 1) + 1 = i by omega, hX i hi, hen, Bool.true_and, decide_eq_false (by omega)]
            simp only [Bool.false_eq_true, ↓reduceIte, hzeroX]
          · rw [hs0.2.2 _ (fun r _ hr => by unfold Wire; omega), hX i hi, hen, Bool.true_and,
              decide_eq_false (by omega)]
            simp only [Bool.false_eq_true, ↓reduceIte, hzeroX]

/-! ### `scheduleE5_ok` (the join schedule of the 12 columns; `schedule15E_ok` at e5) -/

theorem scheduleE5_ok (ref : BasisState) (k : Mode10)
    (htags : ∀ i < 11, ref (tagsE5.getD i 0) = (enabled10 k && decide (i = key10 k))) :
    schedule ref (if enabled10 k then key10 k else 12) false 0 columnsE5 = true := by
  have haux : ∀ (t : Nat) (ht : t ≤ 12) (a : Bool),
      a = decide ((if enabled10 k then key10 k else 12) < t) →
      schedule ref (if enabled10 k then key10 k else 12) a t
        ((List.range' t (12 - t)).map fun i =>
          ⟨decide (i < lowsE5), if i < 11 then some (tagsE5.getD i 0) else none,
           a0E5 - 1 + i, bankWE5 i⟩) = true := by
    intro t ht; induction hlen : 12 - t generalizing t with
    | zero => intro a _; simp [schedule]
    | succ d ih =>
      intro a ha
      rw [show List.range' t (d + 1) = t :: List.range' (t + 1) d from rfl, List.map_cons, schedule]
      have ht12 : t < 12 := by omega
      have hnext : (a ^^ HighBankJoin.control ref (if t < 11 then some (tagsE5.getD t 0) else none)) =
          decide ((if enabled10 k then key10 k else 12) ≤ t) := by
        rw [ha]
        cases hen : enabled10 k
        · simp only [Bool.false_eq_true, if_false, decide_eq_false (show ¬ 12 < t by omega),
            decide_eq_false (show ¬ 12 ≤ t by omega), Bool.false_xor]
          split_ifs with h11
          · simp only [HighBankJoin.control, Option.map_some, Option.getD_some, htags t h11, hen, Bool.false_and]
          · rfl
        · simp only [if_true]
          have hkle := key10_le k
          split_ifs with h11
          · simp only [HighBankJoin.control, Option.map_some, Option.getD_some, htags t h11, hen, Bool.true_and]
            by_cases hlt : key10 k < t
            · rw [decide_eq_true hlt, decide_eq_false (show t ≠ key10 k by omega),
                decide_eq_true (show key10 k ≤ t by omega)]; rfl
            · by_cases heq : t = key10 k
              · subst heq; rw [decide_eq_false (by omega), decide_eq_true rfl, decide_eq_true (le_refl _)]; rfl
              · rw [decide_eq_false hlt, decide_eq_false heq, decide_eq_false (show ¬ key10 k ≤ t by omega)]; rfl
          · simp only [HighBankJoin.control, Option.map_none, Option.getD_none,
              decide_eq_true (show key10 k < t by omega), decide_eq_true (show key10 k ≤ t by omega), Bool.xor_false]
      rw [hnext, beq_self_eq_true, Bool.true_and]
      exact ih (t + 1) (by omega) (by omega) _ (Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega))
  simpa [columnsE5, List.range_eq_range'] using haux 0 (by decide) false (by cases enabled10 k <;> simp)

-- ---- P1c body ----

/-! ## P1c proofs: leave cut A + B1 for `e5` (mirror of MainA 12377-14726; selector lift as Mixed20D 13699-14214) -/

open ECDSAAdd.Entrant.StairPacket.PortalAnd
open ECDSAAdd.Entrant.StairPacket.RailPair
open ECDSAAdd.Entrant.StairPacket.PortalValues
open ECDSAAdd.Entrant.StairPacket.LeaveReadoutFrame
open ECDSAAdd.Entrant.StairPacket.LeaveCompanion
open ECDSAAdd.Entrant.StairPacket.LeaveSelector
open ECDSAAdd.Entrant.StairPacket.HighBankReassemble

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### Section 1: entry (`fix0E5 ++ leaveFix1E5 ++ fix2E5`) -/

def scanPairsE5 : List (Wire × Wire) := (List.range 12).map fun i => (a0E5 - 1 + i, b0E5 - 1 + i)
def longPairsE5_9 : List (Wire × Wire) := (List.range 9).map fun i => (b0E5 + i, 1557 + i)
def fullAE5_9 : List Wire := (List.range 9).map (a0E5 + ·)
def fullME5_9 : List Wire := (List.range 9).map (b0E5 + ·)
def fullCE5_8 : List Wire := (List.range 8).map (1559 + ·)
def maskPE5 : Program := [.X 1557, .CX (a0E5 - 1) 1557, .CCX (b0E5 - 1) 1557 1558]
def latchG2E5 : Program :=
  PortalAnd.latchMid true 1556 (b0E5 - 1) longPairsE5_9
    (fun top => PortalAnd.orFlag (e0E5 + 4) (e0E5 + 3) (OB5.sig (sE5 + 9) (sE5 + 1044)) 1566 top 1556)
def parityBitsE5 (p : LeaveSelector.Ports) (v : BasisState) : List Bool :=
  (List.range 10).map fun i => v (p.g + i)

/-- Concrete geometry of `e5` (all `rfl`/`decide`). -/
theorem geomCutE5 :
    sE5 = 440 ∧ hE5 = 31 ∧ e0E5 = 1600 ∧ a0E5 = 498 ∧ b0E5 = 818 ∧ wpE5 = 32 ∧ adjWE5 = 31 ∧
    liveWE5 = 31 ∧ lowsE5 = 10 ∧ scrAE5 = 1613 ∧ scrBE5 = 1614 ∧ bTopP sE5 = 858 := by
  decide

theorem bankE5_cases {i : Nat} (hi : i < wpE5 + 10) :
    (i < 3 ∧ bankWE5 i = 1600 + i) ∨ (3 ≤ i ∧ i < 32 ∧ bankWE5 i = 827 + i) ∨
      (32 ≤ i ∧ ((i < 39 ∧ bankWE5 i = 1561 + i) ∨ (39 ≤ i ∧ bankWE5 i = 1571 + i))) := by
  have h : ∀ k : Fin 42, (k.val < 3 ∧ bankWE5 k.val = 1600 + k.val) ∨
      (3 ≤ k.val ∧ k.val < 32 ∧ bankWE5 k.val = 827 + k.val) ∨
      (32 ≤ k.val ∧ ((k.val < 39 ∧ bankWE5 k.val = 1561 + k.val) ∨ (39 ≤ k.val ∧ bankWE5 k.val = 1571 + k.val))) := by
    decide
  exact h ⟨i, by have : wpE5 = 32 := rfl; omega⟩

theorem bankE5_inj {a b : Nat} (ha : a < wpE5 + 10) (hb : b < wpE5 + 10)
    (e : bankWE5 a = bankWE5 b) : a = b := by
  have hnd : ((List.range (wpE5 + 10)).map bankWE5).Nodup := by decide
  exact (hnd.getElem_inj_iff (i := a) (j := b) (hi := by simp [ha]) (hj := by simp [hb])).mp
    (by simpa only [List.getElem_map, List.getElem_range] using e)

theorem poolE5_cases (i : Nat) :
    (i < 7 ∧ poolWE5 i = 1593 + i) ∨ (7 ≤ i ∧ i < 12 ∧ poolWE5 i = 1603 + i) ∨
      (12 ≤ i ∧ poolWE5 i = 498 + i) := by
  have he0 : e0E5 = 1600 := rfl
  have ha0 : a0E5 = 498 := rfl
  have hs : sE5 = 440 := rfl
  unfold poolWE5; split_ifs with h1 h2
  · exact Or.inl ⟨by omega, rfl⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, rfl⟩)
  · refine Or.inr (Or.inr ⟨by omega, ?_⟩); unfold Wire; omega

private theorem scanE5_emitted :
    GateMirror.forward (fix0E5 sE5 hE5) =
      RailPair.scan (a0E5 + 10) (b0E5 + 10) (sE5 + 25) (e0E5 + 5) scanPairsE5 := by
  decide +kernel

private theorem scanE5_layout :
    ScanGeometry (a0E5 + 10) (b0E5 + 10) (sE5 + 25) (e0E5 + 5) scanPairsE5 := by
  constructor <;> decide +kernel

private theorem scanE5_ports :
    scanPairsE5.map Prod.fst = ((IntegerPacket.ports shapeE5 10).a.drop hE5).map windowNetE5 ∧
    scanPairsE5.map Prod.snd = ((IntegerPacket.ports shapeE5 10).b.drop hE5).map windowNetE5 ∧
    a0E5 + 10 = windowNetE5 (IntegerPacket.ports shapeE5 10).aSign ∧
    b0E5 + 10 = windowNetE5 (IntegerPacket.ports shapeE5 10).bSign ∧
    sE5 + 25 = windowNetE5 (IntegerPacket.ports shapeE5 10).previous ∧
    hE5 ≤ (IntegerPacket.ports shapeE5 10).a.length ∧
    hE5 ≤ (IntegerPacket.ports shapeE5 10).b.length := by
  decide +kernel

theorem fix2E5_parts :
    GateMirror.forward (fix2E5 sE5 hE5) =
      latchG2E5 ++ (maskPE5 ++ (Companion.eraseM fullAE5_9 fullME5_9 fullCE5_8 1556 1558 ++ releaseMaskPE5)) := by
  decide +kernel

private theorem fullE5_geometry : Companion.Geometry fullAE5_9 fullME5_9 fullCE5_8 1556 1558 := by
  constructor <;> decide +kernel

theorem entryE5_dest : (entryLeaveE5).all (fun g =>
    (decide (a0E5 - 1 ≤ GateMirror.target g) && decide (GateMirror.target g ≤ a0E5 + 10)) ||
    (decide (b0E5 - 1 ≤ GateMirror.target g) && decide (GateMirror.target g ≤ b0E5 + 10)) ||
    (decide (sE5 + 16 ≤ GateMirror.target g) && decide (GateMirror.target g ≤ sE5 + 25)) ||
    (decide (1556 ≤ GateMirror.target g) && decide (GateMirror.target g ≤ 1566)) ||
    decide (GateMirror.target g = e0E5 + 5)) = true := by
  decide +kernel

theorem entryE5_keep (q : Nat)
    (hq : ¬ ((a0E5 - 1 ≤ q ∧ q ≤ a0E5 + 10) ∨ (b0E5 - 1 ≤ q ∧ q ≤ b0E5 + 10) ∨
      (sE5 + 16 ≤ q ∧ q ≤ sE5 + 25) ∨ (1556 ≤ q ∧ q ≤ 1566) ∨ q = e0E5 + 5)) (s : State) (m : List Bool) :
    (run (GateMirror.forward entryLeaveE5) m s).basis q = s.basis q := by
  apply LeaveReadoutFrame.preserved
  intro hm
  rw [LeaveJ7.dest_forward] at hm
  obtain ⟨g, hg, e⟩ := List.mem_map.mp hm
  have h := List.all_eq_true.mp entryE5_dest g hg
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [e] at h; exact hq (by unfold Wire at *; omega)

theorem inputScanE5_result (s : State) (tape : List Bool) (u v : Nat)
    (G sg : Bool) (ready : onRailsE5 10 (SkywalkRails.encode G sg u v) s.basis)
    (fresh : s.basis (e0E5 + 5) = false) :
    let t := run (GateMirror.forward (fix0E5 sE5 hE5)) tape s
    let e := PortalValues.negative sg u
    t.phase = s.phase ∧ t.basis (e0E5 + 5) = e ∧
      (∀ i < 12, t.basis (a0E5 - 1 + i) = ((u + v) / 2 ^ hE5).testBit i ∧
        t.basis (b0E5 - 1 + i) = ((u - e.toNat) / 2 ^ hE5).testBit i) ∧
      ∀ q, q ≠ e0E5 + 5 → q ∉ RailPair.sites scanPairsE5 → t.basis q = s.basis q := by
  obtain ⟨pl, pr, pa, pb, pg, la, lb⟩ := scanE5_ports
  rw [scanE5_emitted]
  let L := IntegerPacket.ports shapeE5 10
  let e := PortalValues.negative sg u
  have gh : mappedBasisE5 s.basis L.previous = G := by
    have eq := ready.2.2.1; cases G <;> exact eq
  have math := signedWords L G sg u v (mappedBasisE5 s.basis) ready.1 ready.2.1 gh
  have gg : s.basis (sE5 + 25) = G := pg ▸ gh
  have ss : (s.basis (a0E5 + 10) ^^ s.basis (b0E5 + 10)) = e := by
    rw [pa, pb]; exact math.2.1
  have act := RailPair.scan_run _ _ _ _ _ scanE5_layout s tape fresh
  have vals := scan_values _ _ _ _ _ scanE5_layout s tape fresh
  dsimp only at vals act ⊢
  set st := run (RailPair.scan (a0E5 + 10) (b0E5 + 10) (sE5 + 25) (e0E5 + 5) scanPairsE5) tape s
  have hout : st.basis (e0E5 + 5) = e ∧
      regValue (scanPairsE5.map Prod.fst) st.basis = (u + v) / 2 ^ hE5 ∧
      regValue (scanPairsE5.map Prod.snd) st.basis = (u - e.toNat) / 2 ^ hE5 := by
    refine ⟨act.2.1.trans ss, ?_⟩
    rw [gg, ss] at vals; rw [pl, pr] at vals ⊢
    simp only [unroute, shiftedValue, la, lb] at vals ⊢
    obtain ⟨pos, mag⟩ := math.2.2
    cases G <;> simp only [wordPos, wordSigned, ite_true, Bool.false_eq_true, ite_false] at pos mag vals
    all_goals exact ⟨vals.1.trans (congrArg (· / 2 ^ hE5) pos), vals.2.trans (congrArg (· / 2 ^ hE5) mag)⟩
  refine ⟨act.1, hout.1, ?_, act.2.2.1⟩
  intro i hi
  have g1 : (scanPairsE5.map Prod.fst).getD i 0 = a0E5 - 1 + i := by
    simp [scanPairsE5, List.getD_eq_getElem?_getD, hi]
  have g2 : (scanPairsE5.map Prod.snd).getD i 0 = b0E5 - 1 + i := by
    simp [scanPairsE5, List.getD_eq_getElem?_getD, hi]
  have hb1 := HighBankAdjust.bit_read (scanPairsE5.map Prod.fst) i st.basis (by simp [scanPairsE5, hi])
  have hb2 := HighBankAdjust.bit_read (scanPairsE5.map Prod.snd) i st.basis (by simp [scanPairsE5, hi])
  rw [g1, hout.2.1] at hb1; rw [g2, hout.2.2] at hb2
  exact ⟨hb1, hb2⟩

private theorem leaveFix1E5_eq_notReg :
    GateMirror.forward (leaveFix1E5 sE5) = notRegister historyE5 := by
  decide +kernel

private theorem glueE5_layout :
    (1556 :: (b0E5 - 1) :: PortalAnd.sites longPairsE5_9).Nodup ∧
    e0E5 + 4 ∉ 1556 :: (b0E5 - 1) :: PortalAnd.sites longPairsE5_9 ∧
    e0E5 + 3 ∉ 1556 :: (b0E5 - 1) :: PortalAnd.sites longPairsE5_9 ∧
    OB5.sig (sE5 + 9) (sE5 + 1044) ∉ 1556 :: (b0E5 - 1) :: PortalAnd.sites longPairsE5_9 ∧
    (1566 : Wire) ∉ 1556 :: (b0E5 - 1) :: PortalAnd.sites longPairsE5_9 ∧
    e0E5 + 4 ≠ 1566 ∧ e0E5 + 3 ≠ 1566 ∧ OB5.sig (sE5 + 9) (sE5 + 1044) ≠ 1566 := by
  decide +kernel

theorem latchG2E5_run (s : State) (m : List Bool)
    (clean : ∀ p ∈ longPairsE5_9, s.basis p.2 = false) (c66 : s.basis 1566 = false) :
    run latchG2E5 m s = ⟨s.phase, writeBit s.basis 1556 (s.basis 1556 ^^
      (PortalAnd.digits (b0E5 - 1) longPairsE5_9).any s.basis ^^
      (!(PortalAnd.digits (b0E5 - 1) longPairsE5_9).any s.basis &&
        (s.basis (e0E5 + 4) ^^ (s.basis (e0E5 + 3) && s.basis (OB5.sig (sE5 + 9) (sE5 + 1044))))))⟩ := by
  obtain ⟨gn, gs, gf, gr, gt, gsT, gfT, grT⟩ := glueE5_layout
  exact PortalAnd.run_latchMid true 1556 (b0E5 - 1) _ _ _ 1566 longPairsE5_9
    gn gs gf gr gt gsT gfT grT s m clean c66

private theorem glueE5_entry_frame :
    ((e0E5 + 3 < sE5 + 16 ∨ sE5 + 25 < e0E5 + 3) ∧ e0E5 + 3 ≠ e0E5 + 5 ∧ e0E5 + 3 ∉ RailPair.sites scanPairsE5) ∧
    ((e0E5 + 4 < sE5 + 16 ∨ sE5 + 25 < e0E5 + 4) ∧ e0E5 + 4 ≠ e0E5 + 5 ∧ e0E5 + 4 ∉ RailPair.sites scanPairsE5) ∧
    ((OB5.sig (sE5 + 9) (sE5 + 1044) < sE5 + 16 ∨ sE5 + 25 < OB5.sig (sE5 + 9) (sE5 + 1044)) ∧
      OB5.sig (sE5 + 9) (sE5 + 1044) ≠ e0E5 + 5 ∧ OB5.sig (sE5 + 9) (sE5 + 1044) ∉ RailPair.sites scanPairsE5) := by
  decide +kernel

theorem glueBoundE5 (z : SkywalkNat.State) (sg : Bool) (small : Small10 hE5 z) :
    (far hE5 10 z ∧ farKey10 hE5 z = 0) →
      ¬ 2 ^ hE5 ≤ (step^[10] (reduced hE5 10 z)).u -
        (PortalValues.negative sg (step^[10] (reduced hE5 10 z)).u).toNat →
      (step^[10] (reduced hE5 10 z)).u + (step^[10] (reduced hE5 10 z)).v < 2 * 2 ^ hE5 := by
  intro K low
  exact key0EraseBound10 _ z (small.1 K.1) K.1 K.2 _
    (by cases PortalValues.negative sg (step^[10] (reduced hE5 10 z)).u <;> decide) low

attribute [local irreducible] run SkywalkNat.step fix0E5 leaveFix1E5 fix2E5 latchG2E5 Companion.eraseM in
theorem entryE5_core (s : State) (m : List Bool) (z : SkywalkNat.State)
    (G sg : Bool) (small : Small10 hE5 z)
    (ready : onRailsE5 10 (SkywalkRails.encode G sg
      (SkywalkNat.step^[10] (Shadow.reduced hE5 10 z)).u
      (SkywalkNat.step^[10] (Shadow.reduced hE5 10 z)).v) s.basis)
    (fresh : s.basis (e0E5 + 5) = false)
    (scratch : ∀ q ∈ 1556 :: 1557 :: 1558 :: fullCE5, s.basis q = false)
    (temp : ∀ p ∈ longPairsE5, s.basis p.2 = false)
    (K : Prop) [Decidable K]
    (hK : K → ¬ 2 ^ hE5 ≤ (SkywalkNat.step^[10] (Shadow.reduced hE5 10 z)).u -
      (PortalValues.negative sg (SkywalkNat.step^[10] (Shadow.reduced hE5 10 z)).u).toNat →
      (SkywalkNat.step^[10] (Shadow.reduced hE5 10 z)).u +
      (SkywalkNat.step^[10] (Shadow.reduced hE5 10 z)).v < 2 * 2 ^ hE5)
    (flag : (s.basis (e0E5 + 4) ^^ (s.basis (e0E5 + 3) &&
      s.basis (OB5.sig (sE5 + 9) (sE5 + 1044)))) = decide K) :
    let a := SkywalkNat.step^[10] (Shadow.reduced hE5 10 z)
    let e := PortalValues.negative sg a.u
    let out := run (GateMirror.forward entryLeaveE5) m s
    out.phase = s.phase ∧ regValue fullME5 out.basis = 0 ∧ out.basis (e0E5 + 5) = e ∧
      out.basis 1556 = decide (2 ^ hE5 ≤ a.u - e.toNat ∨ K) ∧
      (out.basis 1557 = false ∧ out.basis 1558 = false) ∧
      (∀ i < 12, out.basis (a0E5 - 1 + i) = ((a.u + a.v) / 2 ^ hE5).testBit i) ∧
      ∀ q, q ∉ 1556 :: 1557 :: 1558 :: fullME5 → (q < sE5 + 16 ∨ sE5 + 25 < q) →
        q ≠ e0E5 + 5 → q ∉ RailPair.sites scanPairsE5 → out.basis q = s.basis q := by
  obtain ⟨hs, hh, he0, ha0, hb0, -⟩ := geomCutE5
  intro a e out
  have scanActual := inputScanE5_result s m a.u a.v G sg ready fresh
  generalize hu : run (GateMirror.forward (fix0E5 sE5 hE5)) m s = u at scanActual
  generalize ht : m.drop (measurementCount (GateMirror.forward (fix0E5 sE5 hE5))) = t
  generalize hv : run (GateMirror.forward (leaveFix1E5 sE5)) t u = v
  have hfl : GateMirror.forward (leaveFix1E5 sE5) = notRegister historyE5 := leaveFix1E5_eq_notReg
  have hnd : historyE5.Nodup := List.Nodup.map (fun _ _ eq => Nat.add_left_cancel eq) List.nodup_range
  have hist (q : Wire) (hq : q < sE5 + 16 ∨ sE5 + 25 < q) : v.basis q = u.basis q := by
    rw [← hv]; apply LeaveReadoutFrame.preserved; rw [hfl]
    simp only [historyE5, notRegister, List.map_map, List.mem_map, List.mem_range, not_exists, not_and]
    intro i hi eq; simp only [Function.comp, destination] at eq; unfold Wire at *; omega
  have vphase : v.phase = u.phase := by rw [← hv, hfl, notRegister_correct _ hnd]
  have outputBits (i : Nat) (hi : i < 12) :
      v.basis (a0E5 - 1 + i) = ((a.u + a.v) / 2 ^ hE5).testBit i ∧
      v.basis (b0E5 - 1 + i) = ((a.u - e.toNat) / 2 ^ hE5).testBit i := by
    rw [hist _ (Or.inr (by unfold Wire; omega)), hist _ (Or.inr (by unfold Wire; omega))]
    exact scanActual.2.2.1 i hi
  have same (q : Wire) (h1q : q < sE5 + 16 ∨ sE5 + 25 < q) (h2q : q ≠ e0E5 + 5)
      (h3q : q ∉ RailPair.sites scanPairsE5) : v.basis q = s.basis q :=
    (hist _ h1q).trans (scanActual.2.2.2 _ h2q h3q)
  have scanLt : ∀ q ∈ RailPair.sites scanPairsE5, (q : Nat) < 1556 := by
    intro q hq
    obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl <;> (unfold Wire at *; omega)
  have away (q : Nat) (hq : 1556 ≤ q ∧ q ≤ 1568) :
      (q < sE5 + 16 ∨ sE5 + 25 < q) ∧ q ≠ e0E5 + 5 ∧ q ∉ RailPair.sites scanPairsE5 :=
    ⟨Or.inr (by omega), by omega, fun hm => by have hlt := scanLt q hm; unfold Wire at *; omega⟩
  have capSmall : min a.u a.v < 2 ^ hE5 := inputFit10 hE5 z small
  have htight : (a.u + a.v) / 2 ^ hE5 < 2 ^ 11 := inputTight10 hE5 z small.1
  have hrow10 := inputRow10 hE5 z small.1
  have htightU : a.u / 2 ^ hE5 < 2 ^ 10 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hrow10.1
  have htightL : 2 ^ hE5 ≤ a.u - e.toNat → (a.u + a.v) / 2 ^ hE5 < 2 ^ 10 :=
    fun hl => (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (hrow10.2 capSmall (le_trans hl (Nat.sub_le _ _)))
  have hse : e.toNat ≤ 1 := by cases e <;> decide
  have hsu : e.toNat ≤ a.u := by
    by_cases h : 0 < a.u
    · cases e <;> [exact Nat.zero_le _; exact Nat.succ_le_of_lt h]
    · simp [e, PortalValues.negative, h]
  have hb_top10 : (a.u - e.toNat) / 2 ^ hE5 < 2 ^ 10 :=
    lt_of_le_of_lt (Nat.div_le_div_right (Nat.sub_le _ _)) htightU
  have htemps9 : ∀ p ∈ longPairsE5_9, v.basis p.2 = false := fun p hp => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hi
    have hm : (b0E5 + i, 1557 + i) ∈ longPairsE5 :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
    rw [same _ (away _ (by omega)).1 (away _ (by omega)).2.1 (away _ (by omega)).2.2]
    exact temp _ hm
  have hc66 : v.basis 1566 = false := by
    rw [same _ (away 1566 (by omega)).1 (away 1566 (by omega)).2.1 (away 1566 (by omega)).2.2]
    exact temp (b0E5 + 9, 1566) (List.mem_map.mpr ⟨9, List.mem_range.mpr (by decide), rfl⟩)
  obtain ⟨g3, g4, gr⟩ := glueE5_entry_frame
  have flagV : (v.basis (e0E5 + 4) ^^ (v.basis (e0E5 + 3) &&
      v.basis (OB5.sig (sE5 + 9) (sE5 + 1044)))) = decide K := by
    rw [same _ g4.1 g4.2.1 g4.2.2, same _ g3.1 g3.2.1 g3.2.2, same _ gr.1 gr.2.1 gr.2.2]; exact flag
  have hd_any : (PortalAnd.digits (b0E5 - 1) longPairsE5_9).any v.basis =
      decide (2 ^ hE5 ≤ a.u - e.toNat) := by
    have hge_iff : 2 ^ hE5 ≤ a.u - e.toNat ↔ (a.u - e.toNat) / 2 ^ hE5 ≠ 0 := by
      constructor
      · intro hle h0; have := (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp h0; omega
      · intro h0; by_contra hlt; exact h0 (Nat.div_eq_of_lt (Nat.lt_of_not_ge hlt))
    rw [decide_eq_decide.mpr hge_iff]
    cases hne : decide ((a.u - e.toNat) / 2 ^ hE5 ≠ 0)
    · simp only [decide_eq_false_iff_not, not_not] at hne
      apply Bool.eq_false_iff.mpr; intro htrue
      obtain ⟨w, hw, hvw⟩ := List.any_eq_true.mp htrue
      simp only [PortalAnd.digits, List.mem_cons, longPairsE5_9, List.mem_map, List.mem_range] at hw
      rcases hw with rfl | ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      · have hb := (outputBits 0 (by decide)).2; rw [Nat.add_zero, hne, Nat.zero_testBit] at hb
        rw [hb] at hvw; exact Bool.noConfusion hvw
      · have hb := (outputBits (i + 1) (by omega)).2
        rw [show b0E5 - 1 + (i + 1) = b0E5 + i by omega, hne, Nat.zero_testBit] at hb
        rw [hb] at hvw; exact Bool.noConfusion hvw
    · simp only [decide_eq_true_eq] at hne
      obtain ⟨i, hi, hbit⟩ : ∃ i < 10, ((a.u - e.toNat) / 2 ^ hE5).testBit i = true := by
        by_contra hall; push_neg at hall
        have heq0 : (a.u - e.toNat) / 2 ^ hE5 = 0 := Nat.eq_of_testBit_eq fun k => by
          rw [Nat.zero_testBit]
          by_cases hk : k < 10
          · exact Bool.eq_false_iff.mpr (hall k hk)
          · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hb_top10 (Nat.pow_le_pow_right (by decide) (by omega)))
        exact hne heq0
      apply List.any_eq_true.mpr
      cases i with
      | zero => exact ⟨b0E5 - 1, by simp [PortalAnd.digits],
          by simpa [Nat.add_zero] using (outputBits 0 (by decide)).2.trans hbit⟩
      | succ k =>
        refine ⟨b0E5 + k, ?_, ?_⟩
        · simp only [PortalAnd.digits, List.mem_cons, longPairsE5_9, List.mem_map, List.mem_range]
          right; exact ⟨_, ⟨k, by omega, rfl⟩, rfl⟩
        · have hb := (outputBits (k + 1) (by omega)).2
          rw [show b0E5 - 1 + (k + 1) = b0E5 + k by omega] at hb
          exact hb.trans hbit
  let t2 := t.drop (measurementCount (GateMirror.forward (leaveFix1E5 sE5)))
  have vclean : ∀ q ∈ (1556 :: 1557 :: 1558 :: fullCE5 : List Wire), v.basis q = false := fun q hq => by
    have hr : 1556 ≤ (q : Nat) ∧ (q : Nat) ≤ 1568 := by
      simp only [List.mem_cons, fullCE5, List.mem_map, List.mem_range] at hq
      rcases hq with rfl | rfl | rfl | ⟨i, hi, rfl⟩ <;> (unfold Wire; omega)
    exact (same q (away q hr).1 (away q hr).2.1 (away q hr).2.2).trans (scratch q hq)
  have orK : ∀ P : Prop, ∀ [Decidable P], (false ^^ decide P ^^ (!decide P && decide K)) = decide (P ∨ K) := by
    intro P _; by_cases hP : P <;> by_cases hK' : K <;> simp [hP, hK']
  generalize hl : run latchG2E5 t2 v = l
  generalize hs1 : t2.drop (measurementCount latchG2E5) = s1
  have hl_eq : l = ⟨v.phase, writeBit v.basis 1556 (decide (2 ^ hE5 ≤ a.u - e.toNat ∨ K))⟩ := by
    rw [← hl, latchG2E5_run v t2 htemps9 hc66, hd_any, vclean 1556 (by simp), flagV, orK]
  have lbase (q : Wire) (hq : q ≠ 1556) : l.basis q = v.basis q := by rw [hl_eq]; simp [writeBit, hq]
  have ndM : [a0E5 - 1, b0E5 - 1, (1557 : Wire), 1558].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or,
      not_false_eq_true]
    unfold Wire; omega
  have mo := LeaveCompanion.mask_open (a0E5 - 1) (b0E5 - 1) 1557 1558 l s1 ndM
    ((lbase 1557 (by decide)).trans (vclean 1557 (by simp))) ((lbase 1558 (by decide)).trans (vclean 1558 (by simp)))
  generalize hw : (⟨l.phase, writeBit (writeBit l.basis 1557 (!l.basis (a0E5 - 1))) 1558
    (l.basis (b0E5 - 1) && !l.basis (a0E5 - 1))⟩ : State) = w
  have wphase : w.phase = v.phase := by rw [← hw, hl_eq]
  have wkept (q : Wire) (hq : q ∉ ([1556, 1557, 1558] : List Wire)) : w.basis q = v.basis q := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [← hw]; simp only [writeBit, Function.update_of_ne hq.2.2, Function.update_of_ne hq.2.1]; exact lbase q hq.1
  have wisLong : w.basis 1556 = decide (2 ^ hE5 ≤ a.u - e.toNat ∨ K) := by rw [← hw, hl_eq]; simp [writeBit]
  have wborrow : (w.basis 1558).toNat = upperBorrow (2 ^ hE5) a.u a.v e.toNat := by
    rw [← hw]; simp only [writeBit, Function.update_self]
    rw [lbase _ (by unfold Wire; omega), lbase _ (by unfold Wire; omega)]
    have b0 := outputBits 0 (by decide); simp only [Nat.add_zero] at b0
    rw [b0.1, b0.2]; exact LeaveCompanion.borrowBit (2 ^ hE5) a.u a.v e.toNat (Nat.two_pow_pos _)
  have half2 (x : Nat) : x / 2 ^ (hE5 + 1) = (x / 2 ^ hE5) / 2 ^ 1 := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have wregA : regValue fullAE5 w.basis = ((a.u + a.v) / 2 ^ (hE5 + 1)) % 2 ^ 11 := by
    have hv' := EnterProof.value_of_bits fullAE5 w.basis ((a.u + a.v) / 2 ^ (hE5 + 1)) (fun i hi => by
      have hi11 : i < 11 := by simpa [fullAE5] using hi
      have hget : fullAE5.getD i 0 = a0E5 - 1 + (i + 1) := by
        simp [fullAE5, List.getD_eq_getElem?_getD, hi11]; unfold Wire; omega
      rw [hget, wkept _ (by simp [Wire]; omega), half2, Nat.testBit_div_two_pow, Nat.add_comm i 1]
      exact (outputBits (1 + i) (by omega)).1)
    simpa [fullAE5] using hv'
  have wregM : regValue fullME5 w.basis = ((a.u - e.toNat) / 2 ^ (hE5 + 1)) % 2 ^ 11 := by
    have hv' := EnterProof.value_of_bits fullME5 w.basis ((a.u - e.toNat) / 2 ^ (hE5 + 1)) (fun i hi => by
      have hi11 : i < 11 := by simpa [fullME5] using hi
      have hget : fullME5.getD i 0 = b0E5 - 1 + (i + 1) := by
        simp [fullME5, List.getD_eq_getElem?_getD, hi11]; unfold Wire; omega
      rw [hget, wkept _ (by simp [Wire]; omega), half2, Nat.testBit_div_two_pow, Nat.add_comm i 1]
      exact (outputBits (1 + i) (by omega)).2)
    simpa [fullME5] using hv'
  have cond11 : (regValue fullME5 w.basis + (w.basis 1558).toNat) % 2 ^ 11 =
      copyValue (some 1556) w.basis (regValue fullAE5 w.basis) := by
    rw [wregM, wregA, wborrow]
    have twice : 2 * 2 ^ hE5 = 2 ^ (hE5 + 1) := by show 2 * 2 ^ 31 = 2 ^ (31 + 1); norm_num
    have cv := LeaveShadowRails.upper_clear_or (2 ^ hE5) a.u a.v e.toNat (2 ^ 11) (Nat.two_pow_pos _) hse hsu
      capSmall K hK
    rw [twice] at cv
    simpa only [copyValue, wisLong, decide_eq_true_eq] using cv
  have htightE : (2 ^ hE5 ≤ a.u - e.toNat ∨ K) → (a.u + a.v) / 2 ^ hE5 < 2 ^ 10 := by
    intro hl'
    by_cases hlong : 2 ^ hE5 ≤ a.u - e.toNat
    · exact htightL hlong
    · have lt := hK (hl'.resolve_left hlong) hlong
      have two : (a.u + a.v) / 2 ^ hE5 < 2 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by omega)
      omega
  have wA10 : w.basis (a0E5 + 10) = false := by
    rw [wkept _ (by simp [Wire]; omega)]
    have h11 := (outputBits 11 (by decide)).1
    rw [show a0E5 - 1 + 11 = a0E5 + 10 by omega] at h11
    rw [h11]; exact Nat.testBit_eq_false_of_lt htight
  have wA9 (hl' : 2 ^ hE5 ≤ a.u - e.toNat ∨ K) : w.basis (a0E5 + 9) = false := by
    rw [wkept _ (by simp [Wire]; omega)]
    have h10 := (outputBits 10 (by decide)).1
    rw [show a0E5 - 1 + 10 = a0E5 + 9 by omega] at h10
    rw [h10]; exact Nat.testBit_eq_false_of_lt (htightE hl')
  have wM10 : w.basis (b0E5 + 10) = false := by
    rw [wkept _ (by simp [Wire]; omega)]
    have h11 := (outputBits 11 (by decide)).2
    rw [show b0E5 - 1 + 11 = b0E5 + 10 by omega] at h11
    rw [h11]; exact Nat.testBit_eq_false_of_lt (lt_trans hb_top10 (by decide))
  have wM9 : w.basis (b0E5 + 9) = false := by
    rw [wkept _ (by simp [Wire]; omega)]
    have h10 := (outputBits 10 (by decide)).2
    rw [show b0E5 - 1 + 10 = b0E5 + 9 by omega] at h10
    rw [h10]; exact Nat.testBit_eq_false_of_lt hb_top10
  have fullA_sp : fullAE5 = fullAE5_9 ++ [a0E5 + 9, a0E5 + 10] := by
    simp [fullAE5, fullAE5_9, List.range_succ]
  have fullM_sp : fullME5 = fullME5_9 ++ [b0E5 + 9, b0E5 + 10] := by
    simp [fullME5, fullME5_9, List.range_succ]
  have rA (hl' : 2 ^ hE5 ≤ a.u - e.toNat ∨ K) : regValue fullAE5 w.basis = regValue fullAE5_9 w.basis := by
    rw [fullA_sp, regValue_append]; simp [regValue, wA10, wA9 hl']
  have rM : regValue fullME5 w.basis = regValue fullME5_9 w.basis := by
    rw [fullM_sp, regValue_append]; simp [regValue, wM10, wM9]
  have bA9 : regValue fullAE5_9 w.basis < 2 ^ 9 := by
    have := regValue_lt fullAE5_9 w.basis; simpa [fullAE5_9] using this
  have bM9 : regValue fullME5_9 w.basis < 2 ^ 9 := by
    have := regValue_lt fullME5_9 w.basis; simpa [fullME5_9] using this
  have b1 : (w.basis 1558).toNat ≤ 1 := by cases w.basis 1558 <;> decide
  have cond9 : (regValue fullME5_9 w.basis + (w.basis 1558).toNat) % 2 ^ fullME5_9.length =
      copyValue (some 1556) w.basis (regValue fullAE5_9 w.basis) := by
    rw [rM] at cond11
    rw [show fullME5_9.length = 9 by simp [fullME5_9]]
    simp only [copyValue, wisLong, decide_eq_true_eq] at cond11 ⊢
    split_ifs at cond11 ⊢ with hl'
    · rw [rA hl'] at cond11; omega
    · omega
  have wcs8 : ∀ q ∈ fullCE5_8, w.basis q = false := fun q hq => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rw [wkept _ (by simp [Wire]; omega)]
    exact vclean _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩))))
  have herase := Companion.clearM fullAE5_9 fullME5_9 fullCE5_8 1556 1558 fullE5_geometry w s1 wcs8 cond9
  generalize hE : run (Companion.eraseM fullAE5_9 fullME5_9 fullCE5_8 1556 1558) s1 w = E at herase
  have notInM9 (q : Wire) (hq : q < b0E5 ∨ b0E5 + 9 ≤ q) : q ∉ fullME5_9 := fun hm => by
    obtain ⟨i, hi, eq⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi; unfold Wire at *; omega
  have zero11 : regValue fullME5 E.basis = 0 := by
    rw [fullM_sp, regValue_append, herase.2.2]
    simp only [regValue, List.foldr]
    rw [herase.2.1 (b0E5 + 9) (notInM9 _ (Or.inr (by omega))),
      herase.2.1 (b0E5 + 10) (notInM9 _ (Or.inr (by omega))), wM9, wM10]
    rfl
  have E57 : E.basis 1557 = w.basis 1557 := herase.2.1 1557 (notInM9 1557 (Or.inr (by unfold Wire; omega)))
  have E58 : E.basis 1558 = w.basis 1558 := herase.2.1 1558 (notInM9 1558 (Or.inr (by unfold Wire; omega)))
  have EA : E.basis (a0E5 - 1) = v.basis (a0E5 - 1) :=
    (herase.2.1 _ (notInM9 _ (Or.inl (by unfold Wire; omega)))).trans (wkept _ (by simp [Wire]; omega))
  have EB : E.basis (b0E5 - 1) = v.basis (b0E5 - 1) :=
    (herase.2.1 _ (notInM9 _ (Or.inl (by unfold Wire; omega)))).trans (wkept _ (by simp [Wire]; omega))
  have w57 : w.basis 1557 = !v.basis (a0E5 - 1) := by
    rw [← hw]; simp only [writeBit, Function.update_of_ne (show (1557 : Wire) ≠ 1558 by decide), Function.update_self]
    rw [lbase (a0E5 - 1) (by unfold Wire; omega)]
  have w58 : w.basis 1558 = (v.basis (b0E5 - 1) && !v.basis (a0E5 - 1)) := by
    rw [← hw]; simp only [writeBit, Function.update_self]
    rw [lbase (b0E5 - 1) (by unfold Wire; omega), lbase (a0E5 - 1) (by unfold Wire; omega)]
  have hrel := LeaveCompanion.mask_close (a0E5 - 1) (b0E5 - 1) 1557 1558 E
    (s1.drop (measurementCount (Companion.eraseM fullAE5_9 fullME5_9 fullCE5_8 1556 1558)))
    ndM (by rw [E57, EA, w57]) (by rw [E58, EB, E57, w57, w58])
  have hout_eq : out = ⟨E.phase, writeBit (writeBit E.basis 1557 false) 1558 false⟩ := by
    have mc0 : measurementCount maskPE5 = 0 := rfl
    have hsp : out = run (GateMirror.forward (fix2E5 sE5 hE5)) t2 v := by
      simp only [out, entryLeaveE5, forward_app, run_append, run_take, hu, ht, hv, t2]
      rw [measurementCount_append, ← List.drop_drop, ht]
    rw [hsp, fix2E5_parts, run_append, run_take, run_append, run_take, run_append, run_take, hl, hs1]
    rw [mc0, List.drop_zero,
      show maskPE5 = [.X 1557, .CX (a0E5 - 1) 1557, .CCX (b0E5 - 1) 1557 1558] from rfl, mo, hw, hE]
    exact hrel
  rw [hout_eq]
  refine ⟨herase.1.trans (wphase.trans (vphase.trans scanActual.1)), ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [← zero11]; apply (regValue_eq_iff _ _ _).mpr; intro q hq
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    simp only [writeBit, Function.update_of_ne (show (b0E5 + i : Wire) ≠ 1558 by unfold Wire; omega),
      Function.update_of_ne (show (b0E5 + i : Wire) ≠ 1557 by unfold Wire; omega)]
  · simp only [writeBit, Function.update_of_ne (show e0E5 + 5 ≠ 1558 by omega),
      Function.update_of_ne (show e0E5 + 5 ≠ 1557 by omega)]
    rw [herase.2.1 (e0E5 + 5) (notInM9 _ (Or.inr (by omega))),
      wkept _ (by simp [Wire]; omega), hist _ (Or.inr (by omega))]
    exact scanActual.2.1
  · simp only [writeBit, Function.update_of_ne (by decide : (1556 : Wire) ≠ 1558),
      Function.update_of_ne (by decide : (1556 : Wire) ≠ 1557)]
    rw [herase.2.1 1556 (notInM9 1556 (Or.inr (by unfold Wire; omega))), wisLong]
  · simp only [writeBit, Function.update_of_ne (by decide : (1557 : Wire) ≠ 1558), Function.update_self]
  · simp only [writeBit, Function.update_self]
  · intro i hi
    unfold Wire at *
    have hlt : (a0E5 - 1 + i : Nat) < 520 := by omega
    have hne58 : a0E5 - 1 + i ≠ 1558 := by omega
    have hne57 : a0E5 - 1 + i ≠ 1557 := by omega
    have hne56 : a0E5 - 1 + i ≠ 1556 := by omega
    simp only [writeBit, Function.update_of_ne hne58, Function.update_of_ne hne57]
    rw [herase.2.1 (a0E5 - 1 + i) (notInM9 _ (Or.inl (by omega))),
      wkept _ (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]; exact ⟨hne56, hne57, hne58⟩)]
    exact (outputBits i hi).1
  · intro q hq h1 h2 h3
    simp only [List.mem_cons, not_or] at hq
    simp only [writeBit, Function.update_of_ne hq.2.2.1, Function.update_of_ne hq.2.1]
    have hnf : q ∉ fullME5_9 := fun hm => hq.2.2.2 (by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
      exact List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
    rw [herase.2.1 q hnf, wkept q (by simp [hq.1, hq.2.1, hq.2.2.1])]
    exact same q h1 h2 h3

private theorem entryE5_parity_off : ∀ i : Fin 10,
    (sE5 + 16 + i.val : Wire) ∉ (GateMirror.forward (fix0E5 sE5 hE5)).map destination ∧
    (sE5 + 16 + i.val : Wire) ∉ (GateMirror.forward (fix2E5 sE5 hE5)).map destination := by
  decide +kernel

theorem entryE5_parity (s : State) (m : List Bool) :
    parityBitsE5 selPortsE5 (run (GateMirror.forward entryLeaveE5) m s).basis = oddReadE5 s.basis := by
  have hfl := leaveFix1E5_eq_notReg
  have hnd : historyE5.Nodup := List.Nodup.map (fun _ _ e => Nat.add_left_cancel e) List.nodup_range
  apply List.ext_getElem (by simp [parityBitsE5, oddReadE5])
  intro i h1 _
  have hi : i < 10 := by simp [parityBitsE5] at h1; exact h1
  simp only [parityBitsE5, oddReadE5, selPortsE5, List.getElem_map, List.getElem_range]
  simp only [entryLeaveE5, forward_app, run_append, run_take]
  rw [LeaveReadoutFrame.preserved _ _ _ _ (entryE5_parity_off ⟨i, hi⟩).2, hfl, notRegister_correct _ hnd]
  have hmem : (sE5 + 16 + i : Wire) ∈ historyE5 := List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  dsimp only; rw [if_pos hmem, LeaveReadoutFrame.preserved _ _ _ _ (entryE5_parity_off ⟨i, hi⟩).1]

private theorem fix2E5_split_bm1 :
    let ops := fix2E5 sE5 hE5
    let w : Wire := b0E5 - 1
    ops.take 1 = [.x w] ∧
    w ∉ (GateMirror.forward ((ops.drop 1).take 42)).map destination ∧
    (ops.drop 43).take 1 = [.x w] ∧
    w ∉ (GateMirror.forward (ops.drop 44)).map destination := by
  decide +kernel

private theorem fix2E5_keeps_bm1 (s : State) (m : List Bool) :
    (run (GateMirror.forward (fix2E5 sE5 hE5)) m s).basis (b0E5 - 1) = s.basis (b0E5 - 1) := by
  have hsp := fix2E5_split_bm1
  set ops := fix2E5 sE5 hE5
  set w : Wire := b0E5 - 1
  have hlist : ops = ops.take 1 ++ ((ops.drop 1).take 42 ++ ((ops.drop 43).take 1 ++ ops.drop 44)) := by
    have h1 : ops.take 1 ++ ops.drop 1 = ops := List.take_append_drop 1 ops
    have h2 : (ops.drop 1).take 42 ++ (ops.drop 1).drop 42 = ops.drop 1 := List.take_append_drop 42 _
    have h3 : (ops.drop 43).take 1 ++ (ops.drop 43).drop 1 = ops.drop 43 := List.take_append_drop 1 _
    simp only [List.drop_drop, Nat.reduceAdd] at h2 h3
    rw [← h3] at h2; rw [← h2] at h1; exact h1.symm
  have hX (u : State) (t : List Bool) : (run (GateMirror.forward [.x w]) t u).basis w = !u.basis w := by
    simp [GateMirror.forward, GateMirror.front, run, writeBit]
  rw [hlist, forward_app, forward_app, forward_app, run_append, run_append, run_append]
  rw [LeaveReadoutFrame.preserved _ _ _ _ hsp.2.2.2]
  rw [hsp.2.2.1, hX]
  rw [LeaveReadoutFrame.preserved _ _ _ _ hsp.2.1]
  rw [hsp.1, hX, Bool.not_not]

attribute [local irreducible] run SkywalkNat.step fix0E5 leaveFix1E5 fix2E5 in
theorem entryE5_bm1 (s : State) (m : List Bool) (z : SkywalkNat.State) (G sg : Bool)
    (ready : onRailsE5 10 (SkywalkRails.encode G sg
      (step^[10] (TrueMiddleE5.r z)).u (step^[10] (TrueMiddleE5.r z)).v) s.basis)
    (fresh : s.basis (e0E5 + 5) = false) :
    let a := step^[10] (TrueMiddleE5.r z)
    let e := PortalValues.negative sg a.u
    (run (GateMirror.forward entryLeaveE5) m s).basis (b0E5 - 1) =
      ((a.u - e.toNat) / 2 ^ hE5).testBit 0 := by
  obtain ⟨hs, hh, he0, ha0, hb0, -⟩ := geomCutE5
  let a := step^[10] (TrueMiddleE5.r z)
  let e := PortalValues.negative sg a.u
  have scanActual := inputScanE5_result s m a.u a.v G sg ready fresh
  have hfl := leaveFix1E5_eq_notReg
  dsimp only [entryLeaveE5]
  simp only [forward_app, run_append, run_take]
  rw [fix2E5_keeps_bm1]
  rw [LeaveReadoutFrame.preserved _ _ _ _ (by
    rw [hfl]; simp only [historyE5, notRegister, List.map_map, List.mem_map, List.mem_range, not_exists, not_and]
    intro i hi eq; simp only [Function.comp, destination] at eq; unfold Wire at *; omega)]
  simpa only [Nat.add_zero] using (scanActual.2.2.1 0 (by decide)).2

/-! ### Section 2: selector (`leaveFix3E5 ++ leaveFix4E5 ++ leaveFix5MoveE5`) as `Selector10` lifted by `σE5`
(Mixed20D 13699-14214 pattern; canonical certificate `Shadow10Math.Selector10.selector10_certs`). -/

open Shadow10Math.Selector10

/-- Wire renaming from `canonPorts` (`g = 100..109`, `u = 200..210`, `crossing = 300`, `near = 301`) to `selPortsE5`. -/
def σE5 (q : Wire) : Wire :=
  if 100 ≤ q ∧ q < 110 then sE5 + 16 + (q - 100)
  else if 200 ≤ q ∧ q < 211 then a0E5 - 1 + (q - 200)
  else if q = 300 then e0E5 + 6
  else if q = 301 then e0E5 + 7
  else q

abbrev inDomE5 (q : Wire) : Prop :=
  (100 ≤ q ∧ q < 110) ∨ (200 ≤ q ∧ q < 211) ∨ q = 300 ∨ q = 301 ∨ (1559 ≤ q ∧ q ≤ 1592)

theorem σE5_inj {a b : Wire} (ha : inDomE5 a) (hb : inDomE5 b) (e : σE5 a = σE5 b) : a = b := by
  obtain ⟨hs, hh, he0, ha0, -⟩ := geomCutE5
  unfold inDomE5 at ha hb
  unfold σE5 at e
  unfold Wire at *
  split_ifs at e <;> omega

theorem σE5_mid {q : Wire} (h1 : 1559 ≤ q) (h2 : q ≤ 1592) : σE5 q = q := by
  unfold σE5; split_ifs <;> (unfold Wire at *; omega)

theorem opE5_in_dom :
    (prepOps10 canonPorts ++ retireOps10 canonPorts).all (fun o =>
      decide (inDomE5 o.dst) && o.args.all (fun a => decide (inDomE5 a))) = true := by
  decide +kernel

theorem prepE5_map_eq :
    (prepOps10 canonPorts).map (Shadow20.LeaveCut20.mapOp σE5) = prepOps10 selPortsE5 ∧
    (retireOps10 canonPorts).map (Shadow20.LeaveCut20.mapOp σE5) = retireOps10 selPortsE5 := by
  decide +kernel

/-- Where the ten first-swap records of e5 live (frame `OB5.sig 449`), against everything the leave touches. -/
theorem swapsE5_disj : ∀ i : Fin 10,
    swapsE5 i.val ≠ scrAE5 ∧ swapsE5 i.val ≠ scrBE5 ∧ swapsE5 i.val ≠ e0E5 + 3 ∧ swapsE5 i.val ≠ e0E5 + 4 ∧
    swapsE5 i.val ≠ e0E5 + 5 ∧ swapsE5 i.val ≠ e0E5 + 6 ∧ swapsE5 i.val ≠ e0E5 + 7 ∧
    ¬ (1556 ≤ (swapsE5 i.val : Nat) ∧ (swapsE5 i.val : Nat) ≤ 1592) ∧
    (∀ t : Fin 12, swapsE5 i.val ≠ a0E5 - 1 + t.val) ∧ (∀ t : Fin 12, swapsE5 i.val ≠ b0E5 - 1 + t.val) ∧
    (∀ t : Fin (wpE5 + 10), swapsE5 i.val ≠ bankWE5 t.val) ∧ (∀ t : Fin 27, swapsE5 i.val ≠ poolWE5 t.val) ∧
    ¬ (sE5 + 16 ≤ (swapsE5 i.val : Nat) ∧ (swapsE5 i.val : Nat) ≤ sE5 + 25) ∧ swapsE5 i.val ≠ b0E5 - 1 ∧
    ¬ (1593 ≤ (swapsE5 i.val : Nat) ∧ (swapsE5 i.val : Nat) ≤ 1614) := by
  decide +kernel

theorem swapsE5_at (i : Nat) (hi : i < 10) :
    swapsE5 i ≠ scrAE5 ∧ swapsE5 i ≠ scrBE5 ∧ swapsE5 i ≠ e0E5 + 3 ∧ swapsE5 i ≠ e0E5 + 4 ∧
    swapsE5 i ≠ e0E5 + 5 ∧ swapsE5 i ≠ e0E5 + 6 ∧ swapsE5 i ≠ e0E5 + 7 ∧
    ¬ (1556 ≤ (swapsE5 i : Nat) ∧ (swapsE5 i : Nat) ≤ 1592) ∧
    (∀ t : Fin 12, swapsE5 i ≠ a0E5 - 1 + t.val) ∧ (∀ t : Fin 12, swapsE5 i ≠ b0E5 - 1 + t.val) ∧
    (∀ t : Fin (wpE5 + 10), swapsE5 i ≠ bankWE5 t.val) ∧ (∀ t : Fin 27, swapsE5 i ≠ poolWE5 t.val) ∧
    ¬ (sE5 + 16 ≤ (swapsE5 i : Nat) ∧ (swapsE5 i : Nat) ≤ sE5 + 25) ∧ swapsE5 i ≠ b0E5 - 1 ∧
    ¬ (1593 ≤ (swapsE5 i : Nat) ∧ (swapsE5 i : Nat) ≤ 1614) :=
  swapsE5_disj ⟨i, hi⟩

theorem hitE5_layout : HighBankFirstHit.Layout 1560 swapsE5 LeaveSelector.tags 0 10 := by
  have hrow : ∀ i : Fin 10, ([1560, swapsE5 i.val, LeaveSelector.tags i.val] : List Wire).Nodup := by
    decide +kernel
  have hdis : ∀ i i' : Fin 10, LeaveSelector.tags i.val ≠ swapsE5 i'.val := by decide +kernel
  refine ⟨fun i _ hi => hrow ⟨i, by omega⟩, fun i _ hi i' _ hi' =>
    ⟨by simp [LeaveSelector.tags]; omega, (hdis ⟨i, by omega⟩ ⟨i', by omega⟩).symm⟩⟩

theorem swapsE5_disj_tags (i k : Fin 10) : swapsE5 i.val ≠ LeaveSelector.tags k.val := by
  have h := (swapsE5_at i.val i.isLt).2.2.2.2.2.2.2.1
  simp only [LeaveSelector.tags]; unfold Wire at *; omega

theorem fix34E5_eq :
    GateMirror.forward (leaveFix3E5 hE5) = (flagOps (e0E5 + 3) (e0E5 + 4) false).map Op.enter ∧
    GateMirror.forward (leaveFix4E5 sE5) = HighBankFirstHit.putAll 1560 swapsE5 LeaveSelector.tags 0 10 ∧
    GateMirror.forward (leaveFix11E5 sE5 hE5) = (retireOps10 selPortsE5).map Op.exit ∧
    GateMirror.forward (leaveFix12E5 sE5) = HighBankFirstHit.dropAll 1560 swapsE5 LeaveSelector.tags 0 10 ∧
    GateMirror.forward lowSignE5 = (flagOps (e0E5 + 3) (e0E5 + 4) true).reverse.map Op.exit := by
  decide +kernel

theorem fix5E5_move_eq :
    GateMirror.forward (leaveFix5PreE5 sE5 hE5) ++ MoveChain.mux (e0E5 + 6) moveRowsE5 ++
      GateMirror.forward (leaveFix5PostE5 hE5) = (prepOps10 selPortsE5).map Op.enter := by
  decide +kernel

theorem moveE5_geom :
    MoveChain.apart (e0E5 + 6) moveRowsE5 = true ∧ MoveChain.lone moveRowsE5 = true ∧
    moveRowsE5.all (fun r =>
      (GateMirror.forward (leaveFix5PostE5 hE5)).all (MoveChain.quiet (e0E5 + 6) r)) = true := by
  decide +kernel

private theorem fix5preE5_dest :
    (leaveFix5PreE5 sE5 hE5).all (fun g =>
      decide ((1571 ≤ GateMirror.target g ∧ GateMirror.target g ≤ 1579) ∨
        GateMirror.target g = e0E5 + 7)) = true := by
  decide +kernel

private theorem fix5postE5_dest :
    (leaveFix5PostE5 hE5).all (fun g =>
      decide (GateMirror.target g = 1591 ∨ GateMirror.target g = 1592)) = true := by
  decide +kernel

private theorem mc5preE5_zero : measurementCount (GateMirror.forward (leaveFix5PreE5 sE5 hE5)) = 0 := by
  decide +kernel

private theorem mc5postE5_zero : measurementCount (GateMirror.forward (leaveFix5PostE5 hE5)) = 0 := by
  decide +kernel

theorem tagsP10_range : ∀ i : Fin 11, 1560 ≤ (tagsP10.getD i.val 0 : Nat) ∧ (tagsP10.getD i.val 0 : Nat) ≤ 1571 := by
  decide

theorem tagsE5_head : ∀ i : Fin 11, tagsE5.getD i.val 0 = tagsP10.getD i.val 0 := fun _ => rfl

theorem tagsE5_range : ∀ i : Fin 16, 1560 ≤ (tagsE5.getD i.val 0 : Nat) ∧ (tagsE5.getD i.val 0 : Nat) ≤ 1584 := by
  decide

theorem tagsE5_rng (r : Nat) (hr : r < 16) :
    1560 ≤ (tagsE5.getD r 0 : Nat) ∧ (tagsE5.getD r 0 : Nat) ≤ 1584 := tagsE5_range ⟨r, hr⟩

/-! Canonical start values of the selector (spelling-independent facts about `start10Sel`). -/
theorem start10_hits : ∀ (k : Mode10) (i : Fin 10),
    start10Sel canonPorts k (1561 + i.val) = .bit (hot10 k i.val) := by decide +kernel

theorem start10_mid : ∀ (k : Mode10) (i : Fin 22),
    start10Sel canonPorts k (1571 + i.val) = .bit false := by
  decide +kernel

theorem start10_fixed : ∀ k : Mode10,
    start10Sel canonPorts k 1559 = .bit (left10 k) ∧ start10Sel canonPorts k 1560 = .bit (hot10 k 10) ∧
    start10Sel canonPorts k 300 = .bit false ∧ start10Sel canonPorts k 301 = .bit false := by
  decide +kernel

theorem start10_out (k : Mode10) (q : Wire) (h1 : ¬ (1559 ≤ q ∧ q ≤ 1592)) (h3 : q ≠ 300) (h4 : q ≠ 301) :
    start10Sel canonPorts k q = .wire q := by
  unfold start10Sel canonPorts
  simp only [ite_eq_right_iff]
  split_ifs <;> first | rfl | (exfalso; unfold Wire at *; omega)

theorem prep10_dst_range : ∀ o ∈ prepOps10 canonPorts,
    (1571 ≤ o.dst ∧ o.dst ≤ 1592) ∨ o.dst = 300 ∨ o.dst = 301 := by decide +kernel

theorem retire10_dst_range : ∀ o ∈ retireOps10 canonPorts, 1571 ≤ o.dst ∧ o.dst ≤ 1592 := by
  decide +kernel

def selPrefixE5 : List Gate := leaveFix3E5 hE5 ++ leaveFix4E5 sE5 ++ leaveFix5MoveE5

/-- Symbolic state after `prepOps10` on canonical ports, read at `v ∘ σE5`. -/
def symE5 (k : Mode10) (v : BasisState) (q : Wire) : Bool :=
  (sim (prepOps10 canonPorts) (start10Sel canonPorts k) q).read (fun w => v (σE5 w))

/-- The start symbol of a canonical wire, read at `v ∘ σE5`, given the zeroed scratch and controls. -/
theorem start10_read (k : Mode10) (v : BasisState)
    (zW : ∀ q : Nat, 1559 ≤ q → q ≤ 1592 → v q = false) (zc : v (e0E5 + 6) = false) (zn : v (e0E5 + 7) = false)
    (q : Wire) (hq : inDomE5 q) (h59 : q ≠ 1559) (h60 : q ≠ 1560) (hhit : ¬ (1561 ≤ q ∧ q ≤ 1570)) :
    (start10Sel canonPorts k q).read (fun w => v (σE5 w)) = v (σE5 q) := by
  unfold Wire at *
  by_cases hm : 1571 ≤ q ∧ q ≤ 1592
  · have hσ := σE5_mid (q := q) (by unfold Wire at *; omega) hm.2
    have h := start10_mid k ⟨q - 1571, by unfold Wire at *; omega⟩
    rw [show 1571 + (q - 1571) = q by unfold Wire at *; omega] at h
    rw [h]; simp only [Expr.read, hσ]; exact (zW q (by unfold Wire at *; omega) hm.2).symm
  · by_cases h300 : q = 300
    · subst h300; rw [(start10_fixed k).2.2.1]; simp only [Expr.read]; exact zc.symm
    · by_cases h301 : q = 301
      · subst h301; rw [(start10_fixed k).2.2.2]; simp only [Expr.read]; exact zn.symm
      · rw [start10_out k q (by unfold Wire at *; omega) h300 h301]; rfl

attribute [local irreducible] run in
theorem selPrefixE5_run (s : State) (m : List Bool) (small : Nat) (k : Mode10)
    (mode : k = farMode10 (s.basis (e0E5 + 3)) (s.basis (e0E5 + 4)) small)
    (zero : ∀ q ∈ watchedE5, s.basis q = false)
    (events : right10 k = true → ∀ i < 10, i ≤ key10 k → s.basis (swapsE5 i) = decide (i = key10 k)) :
    let out := run (GateMirror.forward selPrefixE5) m s
    let ref : State := ⟨s.phase, fun q => if q ∈ List.range' 1559 34 ∨ q = e0E5 + 6 ∨ q = e0E5 + 7
      then (if q = e0E5 + 6 then symE5 k s.basis 300
            else if q = e0E5 + 7 then symE5 k s.basis 301
            else symE5 k s.basis q)
      else s.basis q⟩
    out = MoveChain.clrAll (e0E5 + 6) moveRowsE5 ref := by
  obtain ⟨hs, hh, he0, ha0, hb0, -⟩ := geomCutE5
  have hmf := mode10_flags (s.basis (e0E5 + 3)) (s.basis (e0E5 + 4)) small
  rw [← mode] at hmf
  have zW : ∀ q : Nat, 1559 ≤ q → q ≤ 1592 → s.basis q = false := fun q h1 h2 =>
    zero q (by simp only [watchedE5, List.mem_append, List.mem_range'_1]; right; omega)
  have z59 : s.basis 1559 = false := zW 1559 (by decide) (by decide)
  have z60 : s.basis 1560 = false := zW 1560 (by decide) (by decide)
  have zc : s.basis (e0E5 + 6) = false := zero _ (by simp [watchedE5])
  have zn : s.basis (e0E5 + 7) = false := zero _ (by simp [watchedE5])
  have hf3 := flag_prepare (e0E5 + 3) (e0E5 + 4) false s m
    (by unfold Wire; omega) (by unfold Wire; omega) z59 z60
  let st1 : State := ⟨s.phase, flagUpdate (e0E5 + 3) (e0E5 + 4) s.basis⟩
  have hclean4 : ∀ i : Nat, 0 ≤ i → i < 0 + 10 → st1.basis (LeaveSelector.tags i) = false := fun i _ hi => by
    simp only [st1, flagUpdate, LeaveSelector.tags]
    rw [if_neg (by unfold Wire; omega), if_neg (by unfold Wire; omega)]; exact zW _ (by omega) (by omega)
  have hf4_frame := HighBankFirstHit.put_frame hitE5_layout st1
    (m.drop (measurementCount (GateMirror.forward (leaveFix3E5 hE5)))) hclean4
  let st2 := run (HighBankFirstHit.putAll 1560 swapsE5 LeaveSelector.tags 0 10)
    (m.drop (measurementCount (GateMirror.forward (leaveFix3E5 hE5)))) st1
  have st2_phase : st2.phase = s.phase := hf4_frame.1
  have hst1_q (q : Wire) (h59 : q ≠ 1559) (h60 : q ≠ 1560) : st1.basis q = s.basis q := by
    simp only [st1, flagUpdate, if_neg h59, if_neg h60]
  have st2_rest (q : Wire) (h59 : q ≠ 1559) (h60 : q ≠ 1560) (hhit : ¬ (1561 ≤ q ∧ q ≤ 1570)) :
      st2.basis q = s.basis q := by
    rw [hf4_frame.2 q h60 (fun i _ hi e => hhit (by simp only [LeaveSelector.tags] at e; unfold Wire at *; omega))]
    exact hst1_q q h59 h60
  have st2_dom : ∀ q, inDomE5 q → st2.basis (σE5 q) = (start10Sel canonPorts k q).read (fun w => s.basis (σE5 w)) := by
    intro q hq
    by_cases q59 : q = 1559
    · subst q59
      rw [σE5_mid (by decide) (by decide), hf4_frame.2 1559 (by decide)
        (fun i _ _ e => by unfold LeaveSelector.tags Wire at e; omega), (start10_fixed k).1]
      simp [st1, flagUpdate, Expr.read, hmf.1]
    · by_cases q60 : q = 1560
      · subst q60
        rw [σE5_mid (by decide) (by decide), (start10_fixed k).2.1]
        by_cases hr : right10 k = true
        · have hw : st1.basis 1560 = decide (0 ≤ key10 k) := by
            simp [st1, flagUpdate, hmf.2.1.symm, hr]
          have hraw : ∀ i : Nat, 0 ≤ i → i < 0 + 10 → i ≤ key10 k → st1.basis (swapsE5 i) = decide (i = key10 k) := by
            intro i _ hi hle
            have hb := (swapsE5_at i (by omega)).2.2.2.2.2.2.2.1
            rw [hst1_q _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
            exact events hr i (by omega) hle
          obtain ⟨hwait, -⟩ := HighBankFirstHit.one_hot hitE5_layout st1 _ (key10 k) hw hclean4 hraw
          rw [hwait]
          simp only [Expr.read, hot10, hr, Bool.true_and]
          have := key10_le k
          by_cases h10 : key10 k = 10
          · rw [h10]; rfl
          · rw [decide_eq_false (by omega), decide_eq_false (by omega)]
        · have hrf : right10 k = false := Bool.eq_false_iff.mpr hr
          have hw : st1.basis 1560 = false := by simp [st1, flagUpdate, hmf.2.1.symm, hrf]
          have hinact : st2 = st1 := HighBankFirstHit.inactive hitE5_layout st1 _ hw hclean4
          rw [hinact]
          simp [st1, flagUpdate, hot10, hrf, Expr.read, hmf.2.1.symm]
      · by_cases qhit : 1561 ≤ q ∧ q ≤ 1570
        · rw [σE5_mid (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
          have hsx := start10_hits k ⟨q - 1561, by unfold Wire at *; omega⟩
          rw [show 1561 + (q - 1561) = q by unfold Wire at *; omega] at hsx
          rw [hsx]; simp only [Expr.read]
          by_cases hr : right10 k = true
          · have hw : st1.basis 1560 = decide (0 ≤ key10 k) := by
              simp [st1, flagUpdate, hmf.2.1.symm, hr]
            have hraw : ∀ i : Nat, 0 ≤ i → i < 0 + 10 → i ≤ key10 k → st1.basis (swapsE5 i) = decide (i = key10 k) := by
              intro i _ hi hle
              have hb := (swapsE5_at i (by omega)).2.2.2.2.2.2.2.1
              rw [hst1_q _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
              exact events hr i (by omega) hle
            obtain ⟨-, htags⟩ := HighBankFirstHit.one_hot hitE5_layout st1 _ (key10 k) hw hclean4 hraw
            have ht' := htags (q - 1561) (by omega) (by unfold Wire at *; omega)
            change st2.basis (1561 + (q - 1561)) = decide (q - 1561 = key10 k) at ht'
            rw [show (1561 + (q - 1561) : Wire) = q by unfold Wire at *; omega] at ht'
            rw [ht']; simp only [hot10, hr, Bool.true_and]
            exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact eq_comm)
          · have hrf : right10 k = false := Bool.eq_false_iff.mpr hr
            have hw : st1.basis 1560 = false := by simp [st1, flagUpdate, hmf.2.1.symm, hrf]
            have hinact : st2 = st1 := HighBankFirstHit.inactive hitE5_layout st1 _ hw hclean4
            rw [hinact, hst1_q q q59 q60,
              zW q (by unfold Wire at *; omega) (by unfold Wire at *; omega)]
            simp [hot10, hrf]
        · have hne59 : σE5 q ≠ 1559 := fun e => q59 (σE5_inj hq (by unfold inDomE5; right; right; right; right; decide)
            (e.trans (σE5_mid (by decide) (by decide)).symm))
          have hne60 : σE5 q ≠ 1560 := fun e => q60 (σE5_inj hq (by unfold inDomE5; right; right; right; right; decide)
            (e.trans (σE5_mid (by decide) (by decide)).symm))
          have hnehit : ¬ (1561 ≤ σE5 q ∧ σE5 q ≤ 1570) := by
            intro hh'
            have hσσ := σE5_mid (q := σE5 q) (by unfold Wire at *; omega) (by unfold Wire at *; omega)
            have := σE5_inj hq (by unfold inDomE5 Wire at *; right; right; right; right; omega) (hσσ.symm)
            rw [← this] at hh'; exact qhit hh'
          rw [st2_rest _ hne59 hne60 hnehit]
          exact (start10_read k s.basis zW zc zn q hq q59 q60 qhit).symm
  have st2_out : ∀ q, q ∉ List.range' 1559 34 → q ≠ e0E5 + 6 → q ≠ e0E5 + 7 → st2.basis q = s.basis q := by
    intro q hq _ _
    simp only [List.mem_range'_1] at hq
    exact st2_rest q (by unfold Wire at *; omega) (by unfold Wire at *; omega) (by unfold Wire at *; omega)
  have hprepDom : ∀ o ∈ prepOps10 canonPorts, inDomE5 o.dst ∧ ∀ a ∈ o.args, inDomE5 a := by
    intro o ho
    have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp opE5_in_dom o (List.mem_append_left _ ho))
    exact ⟨of_decide_eq_true h.1, fun a ha => of_decide_eq_true (List.all_eq_true.mp h.2 a ha)⟩
  let uPrep := run ((prepOps10 selPortsE5).map Op.enter) [] st2
  have huPrep_eq : uPrep = ⟨s.phase, fun q => if q ∈ List.range' 1559 34 ∨ q = e0E5 + 6 ∨ q = e0E5 + 7
      then (if q = e0E5 + 6 then symE5 k s.basis 300
            else if q = e0E5 + 7 then symE5 k s.basis 301
            else symE5 k s.basis q)
      else s.basis q⟩ := by
    rw [show uPrep = ⟨st2.phase, trace (prepOps10 selPortsE5) st2.basis⟩ from enter_run _ [] st2]
    apply congrArg₂ State.mk st2_phase
    funext q
    rw [← prepE5_map_eq.1]
    by_cases hmem : q ∈ List.range' 1559 34 ∨ q = e0E5 + 6 ∨ q = e0E5 + 7
    · rw [if_pos hmem]
      have hint := interpreted (fun w => s.basis (σE5 w)) (prepOps10 canonPorts) (start10Sel canonPorts k)
      rcases hmem with h34 | rfl | rfl
      · simp only [List.mem_range'_1] at h34
        have hσ : σE5 q = q := σE5_mid (by unfold Wire at *; omega) (by unfold Wire at *; omega)
        have hqdom : inDomE5 q := Or.inr (Or.inr (Or.inr (Or.inr (by unfold Wire at *; omega))))
        rw [if_neg (by unfold Wire at *; omega), if_neg (by unfold Wire at *; omega)]
        conv_lhs => rw [← hσ]
        rw [Shadow20.LeaveCut20.enter_mapOp σE5 inDomE5 (fun x y hx hy => σE5_inj hx hy) (prepOps10 canonPorts) hprepDom st2.basis q hqdom,
          Shadow20.LeaveCut20.trace_congr (prepOps10 canonPorts) _ _ hprepDom st2_dom q hqdom, ← congrFun hint q]; rfl
      · rw [if_pos rfl]
        have hσ : σE5 300 = e0E5 + 6 := rfl
        have hqdom : inDomE5 300 := Or.inr (Or.inr (Or.inl rfl))
        rw [← hσ, Shadow20.LeaveCut20.enter_mapOp σE5 inDomE5 (fun x y hx hy => σE5_inj hx hy) (prepOps10 canonPorts) hprepDom st2.basis 300 hqdom,
          Shadow20.LeaveCut20.trace_congr (prepOps10 canonPorts) _ _ hprepDom st2_dom 300 hqdom, ← congrFun hint 300]; rfl
      · rw [if_neg (by unfold Wire; omega), if_pos rfl]
        have hσ : σE5 301 = e0E5 + 7 := rfl
        have hqdom : inDomE5 301 := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        rw [← hσ, Shadow20.LeaveCut20.enter_mapOp σE5 inDomE5 (fun x y hx hy => σE5_inj hx hy) (prepOps10 canonPorts) hprepDom st2.basis 301 hqdom,
          Shadow20.LeaveCut20.trace_congr (prepOps10 canonPorts) _ _ hprepDom st2_dom 301 hqdom, ← congrFun hint 301]; rfl
    · rw [if_neg hmem]
      push_neg at hmem
      have hnotDst : ∀ o ∈ (prepOps10 canonPorts).map (Shadow20.LeaveCut20.mapOp σE5), q ≠ o.dst := by
        intro o ho
        obtain ⟨o0, ho0, rfl⟩ := List.mem_map.mp ho
        have hdst := prep10_dst_range o0 ho0
        have eqd : (Shadow20.LeaveCut20.mapOp σE5 o0).dst = σE5 o0.dst := by cases o0 <;> rfl
        rw [eqd]
        rcases hdst with ⟨h1, h2⟩ | h3 | h4
        · rw [σE5_mid (by unfold Wire at *; omega) h2]; intro e; exact hmem.1 (by rw [e]; simp only [List.mem_range'_1]; unfold Wire at *; omega)
        · rw [h3]; exact hmem.2.1
        · rw [h4]; exact hmem.2.2
      have hstay : ∀ (l : List Op) (b : BasisState), (∀ o ∈ l, q ≠ o.dst) → trace l b q = b q := by
        intro l; induction l with
        | nil => intro b _; rfl
        | cons hd tl iht =>
          intro b hne
          change trace tl (hd.step b) q = b q
          rw [iht _ (fun o ho => hne o (List.mem_cons_of_mem _ ho))]
          simp [Op.step, writeBit, hne hd List.mem_cons_self]
      rw [hstay _ _ hnotDst]
      exact st2_out q hmem.1 hmem.2.1 hmem.2.2
  have hpre_state : ∀ m0,
      (run (GateMirror.forward (leaveFix5PreE5 sE5 hE5)) m0 st2).basis (e0E5 + 6) = false ∧
      ∀ r ∈ moveRowsE5,
        (run (GateMirror.forward (leaveFix5PreE5 sE5 hE5)) m0 st2).basis r.1 = true →
          r.2 = a0E5 - 1 + key10 k := by
    intro m0
    have hpre_keep : (run (GateMirror.forward (leaveFix5PreE5 sE5 hE5)) m0 st2).basis (e0E5 + 6) =
        st2.basis (e0E5 + 6) := by
      apply preserved; rw [Shadow20.LeaveCut20.forward_map_dest]; intro hm
      obtain ⟨g, hg', e⟩ := List.mem_map.mp hm
      have h := of_decide_eq_true (List.all_eq_true.mp fix5preE5_dest g hg')
      rw [e] at h; unfold Wire at *; omega
    refine ⟨hpre_keep.trans (by
      have := st2_dom 300 (Or.inr (Or.inr (Or.inl rfl)))
      rw [(start10_fixed k).2.2.1] at this
      simpa [σE5, Expr.read] using this), ?_⟩
    intro r hr hon
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at hi
    have hti := tagsE5_head ⟨i, hi⟩
    have tr := tagsP10_range ⟨i, hi⟩
    dsimp only at hti tr hon ⊢
    rw [hti] at hon
    have htag_unch : uPrep.basis (tagsP10.getD i 0) =
        (run (GateMirror.forward (leaveFix5PreE5 sE5 hE5)) m0 st2).basis (tagsP10.getD i 0) := by
      have hm_eq : run (GateMirror.forward (leaveFix5PreE5 sE5 hE5)) [] st2 =
          run (GateMirror.forward (leaveFix5PreE5 sE5 hE5)) m0 st2 := by
        rw [← run_take _ m0 st2, mc5preE5_zero, List.take_zero]
      rw [show uPrep = run (GateMirror.forward (leaveFix5PostE5 hE5)) []
          (run (MoveChain.mux (e0E5 + 6) moveRowsE5) []
            (run (GateMirror.forward (leaveFix5PreE5 sE5 hE5)) [] st2)) by
          simp only [uPrep, ← fix5E5_move_eq, run_append, run_take, mc5preE5_zero, MoveChain.mux_count,
            List.drop_nil, List.take_nil]]
      let stM := run (MoveChain.mux (e0E5 + 6) moveRowsE5) []
        (run (GateMirror.forward (leaveFix5PreE5 sE5 hE5)) [] st2)
      have hp1 : (run (GateMirror.forward (leaveFix5PostE5 hE5)) [] stM).basis (tagsP10.getD i 0) =
          stM.basis (tagsP10.getD i 0) := by
        apply preserved; rw [Shadow20.LeaveCut20.forward_map_dest]; intro hm
        obtain ⟨g, hg', e⟩ := List.mem_map.mp hm
        have h := of_decide_eq_true (List.all_eq_true.mp fix5postE5_dest g hg')
        rw [e] at h; unfold Wire at *; omega
      rw [hp1]
      exact (MoveChain.mux_frame _ _ _ _ _ (by unfold Wire at *; omega)).trans (by rw [hm_eq])
    rw [huPrep_eq] at htag_unch
    have hmem : tagsP10.getD i 0 ∈ List.range' 1559 34 ∨ tagsP10.getD i 0 = e0E5 + 6 ∨
        tagsP10.getD i 0 = e0E5 + 7 := Or.inl (by simp only [List.mem_range'_1]; unfold Wire at *; omega)
    simp only [if_pos hmem, if_neg (show tagsP10.getD i 0 ≠ e0E5 + 6 by unfold Wire at *; omega),
      if_neg (show tagsP10.getD i 0 ≠ e0E5 + 7 by unfold Wire at *; omega)] at htag_unch
    have hcert := (selector10_certs k).1 ⟨i, by omega⟩
    have hval : symE5 k s.basis (tagsP10.getD i 0) = (enabled10 k && decide (i = key10 k)) := by
      unfold symE5; rw [hcert]; rfl
    rw [hval, hon] at htag_unch
    have heq : i = key10 k := of_decide_eq_true (Bool.and_eq_true_iff.mp htag_unch).2
    rw [heq]
  dsimp only
  rw [← huPrep_eq]
  unfold selPrefixE5 leaveFix5MoveE5
  simp only [forward_app, run_append, run_take, fix34E5_eq.1, fix34E5_eq.2.1, hf3, rowGates_forward]
  change run (GateMirror.forward (leaveFix5PostE5 hE5)) _
    (run (MoveChain.rows (e0E5 + 6) moveRowsE5) _
      (run (GateMirror.forward (leaveFix5PreE5 sE5 hE5)) _ st2)) = _
  obtain ⟨hclean6, hsel⟩ := hpre_state _
  rw [MoveChain.moved _ _ _ _ (a0E5 - 1 + key10 k) moveE5_geom.1 moveE5_geom.2.1 hclean6 hsel,
    MoveChain.commAll _ _ _ moveE5_geom.2.2]
  congr 1
  simp only [uPrep, ← fix5E5_move_eq, run_append, run_take, mc5preE5_zero, MoveChain.mux_count, mc5postE5_zero,
    List.take_zero, List.drop_nil, List.take_nil]
  rw [← run_take _ _ st2, mc5preE5_zero, List.take_zero]
  have hmux_indep : ∀ t1 t2 st, run (MoveChain.mux (e0E5 + 6) moveRowsE5) t1 st =
      run (MoveChain.mux (e0E5 + 6) moveRowsE5) t2 st := fun t1 t2 st => by
    rw [← run_take _ t1, MoveChain.mux_count, List.take_zero, ← run_take _ t2, MoveChain.mux_count, List.take_zero]
  rw [hmux_indep _ []]
  rw [← run_take (GateMirror.forward (leaveFix5PostE5 hE5)), mc5postE5_zero, List.take_zero]

/-! ### Section 3: middle helpers (`TrueMiddleE5` controls, gate runs, geometry) -/

theorem trueControlsE5 (z : SkywalkNat.State) (small : Small10 hE5 z) (odd : z.v % 2 = 1)
    (room : high hE5 10 z + 1 < 2 ^ adjWE5) (v : BasisState)
    (bits : ∀ i : Nat, i < 11 → v (a0E5 - 1 + i) = (TrueMiddleE5.X z).testBit i)
    (par : parityBitsE5 selPortsE5 v = oddBits (letters 10 (TrueMiddleE5.r z))) :
    let k := actualMode10 hE5 z
    symE5 k v 300 = (if far hE5 10 z then !cross17 (TrueMiddleE5.d z) else false) ∧
    symE5 k v 1592 = (symE5 k v 300 && symE5 k v 1591) ∧
    (far hE5 10 z → symE5 k v 1591 =
      (!(decide (2 ^ hE5 ≤ z.u)) && IntegerHigh.negative (oddBits (letters 10 (TrueMiddleE5.r z))))) ∧
    symE5 k v 301 = nearby10 k := by
  have ha0 : a0E5 = 498 := rfl
  have hs : sE5 = 440 := rfl
  have hσu : ∀ i : Nat, i < 11 → σE5 (200 + i) = a0E5 - 1 + i := fun i hi => by
    unfold σE5; unfold Wire; rw [if_neg (by omega), if_pos (by omega)]; omega
  have hσg : ∀ i : Nat, i < 10 → σE5 (100 + i) = sE5 + 16 + i := fun i hi => by
    unfold σE5; unfold Wire; rw [if_pos (by omega)]; omega
  have tc := trueControls10_canon hE5 adjWE5 z small.1 odd room (fun w => v (σE5 w))
    (fun i hi => by simp only []; rw [hσu i hi]; exact bits i hi)
    (by
      rw [← par]; unfold parityBits10 parityBitsE5
      apply List.map_congr_left; intro i hi; rw [List.mem_range] at hi
      simp only [canonPorts, selPortsE5]; rw [hσg i hi])
  exact tc

private theorem run_sign8E5 (a b c d t : Nat) (m : List Bool) (s : State)
    (at' : a ≠ t) (bt : b ≠ t) (ct : c ≠ t) (dt : d ≠ t) (ba : b ≠ a) :
    let u := run [.CX a t, .CX c t, .CX d t, .CX b a] m s
    u.phase = s.phase ∧
    u.basis t = (((s.basis t ^^ s.basis a) ^^ s.basis c) ^^ s.basis d) ∧
    u.basis a = (s.basis a ^^ s.basis b) ∧
    ∀ q : Nat, q ≠ t → q ≠ a → u.basis q = s.basis q := by
  have hat : t ≠ a := at'.symm
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [run, writeBit, Function.update, at', ct, dt, hat]
  · simp [run, writeBit, Function.update, at', bt, ct, dt, hat, ba]
  · intro q hqt hqa; simp [run, writeBit, Function.update, hqt, hqa]

private theorem run_sign10E5 (a b c d t : Nat) (m : List Bool) (s : State)
    (at' : a ≠ t) (bt : b ≠ t) (ct : c ≠ t) (dt : d ≠ t) :
    let u := run [.CX a t, .CX b t, .CX c t, .CX d t] m s
    u.phase = s.phase ∧
    u.basis t = ((((s.basis t ^^ s.basis a) ^^ s.basis b) ^^ s.basis c) ^^ s.basis d) ∧
    ∀ q : Nat, q ≠ t → u.basis q = s.basis q := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [run, writeBit, Function.update, at', bt, ct, dt]
  · intro q hqt; simp [run, writeBit, Function.update, hqt]

private theorem bit1_eq_xorE5 (d : Nat) (sg : Bool)
    (h : d + 1 = (cross17 d).toNat + 2 * (!(cross17 d && sg)).toNat) :
    ((((true ^^ !cross17 d) ^^ sg) ^^ (!cross17 d && sg)) = (d / 2 % 2 == 1)) := by
  cases hc : cross17 d <;> cases sg <;> rw [hc] at h <;>
    simp only [Bool.toNat_false, Bool.toNat_true, Bool.not_false, Bool.not_true,
      Bool.true_and, Bool.false_and, Bool.true_xor, Bool.false_xor] at h ⊢
  · have hd : d = 1 := by omega
    rw [hd]; rfl
  · have hd : d = 1 := by omega
    rw [hd]; rfl
  · have hd : d = 2 := by omega
    rw [hd]; rfl
  · have hd : d = 0 := by omega
    rw [hd]; rfl

private theorem liveE5_row (i : Fin 12) :
    liveE5 i.val = (columnsE5[i.val]'(by simp [columnsE5])).keep := by
  simp only [columnsE5, List.getElem_map, List.getElem_range, Column.keep, liveE5]
  by_cases h : i.val < lowsE5 <;> simp [h]

private theorem clrAllE5_basis_at (ctrl q : Wire) :
    ∀ (rs : List MoveChain.Row) (st : State),
      (∀ r ∈ rs, r.1 ≠ ctrl ∧ r.2 ≠ ctrl ∧ ∀ r' ∈ rs, r.1 ≠ r'.2) →
      (rs.map Prod.snd).Nodup →
      (MoveChain.clrAll ctrl rs st).basis q =
        match rs.find? (fun r => decide (r.2 = q)) with
        | none => st.basis q
        | some r => st.basis q ^^ (st.basis r.1 && st.basis ctrl) := by
  intro rs; induction rs with
  | nil => intro st _ _; rfl
  | cons r rs ih =>
    intro st hsep hnd
    have hnd' := List.nodup_cons.mp hnd
    have hsep_t : ∀ x ∈ rs, x.1 ≠ ctrl ∧ x.2 ≠ ctrl ∧ ∀ x' ∈ rs, x.1 ≠ x'.2 :=
      fun x hx => ⟨(hsep x (List.mem_cons_of_mem _ hx)).1, (hsep x (List.mem_cons_of_mem _ hx)).2.1,
        fun x' hx' => (hsep x (List.mem_cons_of_mem _ hx)).2.2 x' (List.mem_cons_of_mem _ hx')⟩
    show (MoveChain.clrAll _ rs (MoveChain.clr _ r st)).basis _ = _
    rw [ih _ hsep_t hnd'.2]
    by_cases e : r.2 = q
    · have hnone : rs.find? (fun x => decide (x.2 = q)) = none := by
        rw [List.find?_eq_none]; intro x hx; simp only [decide_eq_true_eq]
        intro ex; exact hnd'.1 (List.mem_map.mpr ⟨x, hx, ex.trans e.symm⟩)
      rw [hnone]; simp only [List.find?_cons, e, decide_true, MoveChain.clr, MoveChain.wb_same]
    · simp only [List.find?_cons, decide_eq_false e]
      cases hf : rs.find? (fun x => decide (x.2 = q)) with
      | none => exact MoveChain.wb_other _ _ _ _ (Ne.symm e)
      | some r' =>
        have hr' := List.mem_of_find?_eq_some hf
        simp only [MoveChain.clr, MoveChain.wb_other _ _ _ _ (Ne.symm e),
          MoveChain.wb_other _ _ _ _ ((hsep r' (List.mem_cons_of_mem _ hr')).2.2 r List.mem_cons_self),
          MoveChain.wb_other _ _ _ _ (Ne.symm (hsep r List.mem_cons_self).2.1)]

private instance decApartE5 (r v : Column) : Decidable (Apart r v) := by unfold Apart; infer_instance

theorem coreE5_middle_geo :
    ((e0E5 + 3) :: (ysE5 ++ carriesE5)).Nodup ∧
    WellPlaced scrBE5 columnsE5 ∧ columnsE5.Pairwise Apart ∧
    (∀ i : Fin 12, scrAE5 ≠ bankWE5 i.val ∧ scrBE5 ≠ bankWE5 i.val) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> decide +kernel

private theorem selE5_extra_facts :
    (∀ i : Fin 16, 1560 ≤ (tagsE5.getD i.val 0 : Nat) ∧ (tagsE5.getD i.val 0 : Nat) ≤ 1584) ∧
    (∀ r ∈ moveRowsE5, r.1 ≠ e0E5 + 6 ∧ r.2 ≠ e0E5 + 6 ∧ ∀ r' ∈ moveRowsE5, r.1 ≠ r'.2) ∧
    (moveRowsE5.map Prod.snd).Nodup ∧ (ysE5.length = adjWE5) ∧ (carriesE5.length + 1 = ysE5.length) := by
  decide +kernel

private theorem coreE5_split :
    coreE5Prog =
      GateMirror.forward entryLeaveE5 ++
      (GateMirror.forward selPrefixE5 ++
      (GateMirror.forward leaveAdjustE5 ++
      (barrelE5 false ++
      (GateMirror.forward fix8E5 ++
      (GateMirror.forward glueG3E5 ++
      (GateMirror.forward (keptE5 ++ wordGM scrBE5 columnsE5) ++
      (GateMirror.forward fix10E5 ++
      GateMirror.forward (leaveFix11E5 sE5 hE5 ++ leaveFix12E5 sE5 ++ lowSignE5)))))))) := by
  unfold coreE5Prog beforeE5 entryLeaveE5 selPrefixE5; simp only [forward_app, List.append_assoc]

private theorem leaveAdjustE5_fwd :
    GateMirror.forward leaveAdjustE5 =
      [.CX (e0E5 + 6) (e0E5 + 3)] ++ HighBankAdjust.adjust ysE5 carriesE5 (e0E5 + 3) 1591 := by
  simp only [leaveAdjustE5, leaveAdjustCoreE5, forward_app]; congr 1

private theorem run_cxE5 (a b : Wire) (t : List Bool) (s : State) :
    run [.CX a b] t s = ⟨s.phase, writeBit s.basis b (s.basis b ^^ s.basis a)⟩ := rfl

private theorem mc_cxE5 (a b : Wire) : measurementCount [.CX a b] = 0 := rfl

private theorem fix8E5_fwd :
    GateMirror.forward fix8E5 =
      [.CX (e0E5 + 3) scrAE5, .CX 1591 scrAE5, .CX 1592 scrAE5, .CX (e0E5 + 6) (e0E5 + 3)] := rfl

private theorem fix10E5_fwd :
    GateMirror.forward fix10E5 =
      [.CX (e0E5 + 3) scrAE5, .CX (e0E5 + 6) scrAE5, .CX 1591 scrAE5, .CX 1592 scrAE5] := rfl

theorem glueG3E5_run (s : State) (m : List Bool) :
    let u := run (GateMirror.forward glueG3E5) m s
    u.phase = s.phase ∧
    u.basis (b0E5 - 1) = (s.basis (b0E5 - 1) ^^
      (s.basis (tagsE5.getD 0 0) && (s.basis (bankWE5 0) ^^ s.basis (e0E5 + 6)))) ∧
    ∀ q : Wire, q ≠ b0E5 - 1 → u.basis q = s.basis q := by
  have hbk0 : bankWE5 0 = e0E5 := rfl
  have htg0 : tagsE5.getD 0 0 = 1571 := rfl
  have he0 : e0E5 = 1600 := rfl
  have hb0 : b0E5 = 818 := rfl
  have h1 : (e0E5 + 6 : Wire) ≠ e0E5 := by unfold Wire; omega
  have h2 : (1571 : Wire) ≠ e0E5 := by unfold Wire; omega
  have h3 : (b0E5 - 1 : Wire) ≠ e0E5 := by unfold Wire; omega
  have h4 : (b0E5 - 1 : Wire) ≠ e0E5 + 6 := by unfold Wire; omega
  have h5 : (b0E5 - 1 : Wire) ≠ 1571 := by unfold Wire; omega
  dsimp only [glueG3E5, GateMirror.forward, front, List.map_cons, List.map_nil]
  rw [hbk0, htg0]
  refine ⟨rfl, ?_, ?_⟩
  · simp [run, writeBit, Function.update_apply, h1, h1.symm, h2, h2.symm, h3, h3.symm, h4, h4.symm, h5, h5.symm]
  · intro q hq
    by_cases hqe : q = e0E5
    · subst hqe
      simp only [run, writeBit, Function.update_apply, h1, h1.symm, h2, h2.symm, h3, h3.symm, h4, h4.symm, ↓reduceIte]
      cases s.basis e0E5 <;> cases s.basis (e0E5 + 6) <;> rfl
    · simp [run, writeBit, Function.update_apply, hq, hqe]

-- ---- P1m: (internal note) ----
/-! ### P1m for P1c: retirement of the selector, the first-hit tags and the flags
(`core20_retire_result`, Mixed20D 14721-14888, at e5). Goes at the end of P1c's body, after §2
(uses `σE5`, `symE5`, `fix34E5_eq`, `prepE5_map_eq`, `hitE5_layout`, `swapsE5_at`, `start10_*`). -/

private theorem prepOps10_refs_ok : ∀ (m : Mode10), (List.range' 1559 33).all (fun q =>
    (LeaveSelector.refs (sim (prepOps10 canonPorts) (start10Sel canonPorts m) q)).all
      (fun w => decide (100 ≤ w ∧ w < 110))) = true := by
  have tags : ∀ i : Fin 12, i.val ≠ 1 → ∃ j : Fin 16, tagsP10.getD j.val 0 = 1560 + i.val := by
    decide +kernel
  have other : ∀ (m : Mode10), ([1559, 1561] ++ List.range' 1572 20).all (fun q =>
      (LeaveSelector.refs (sim (prepOps10 canonPorts) (start10Sel canonPorts m) q)).all
        (fun w => decide (100 ≤ w ∧ w < 110))) = true := by
    decide +kernel
  intro m
  apply List.all_eq_true.mpr
  intro q hq
  rw [List.mem_range'_1] at hq
  by_cases tag : 1560 ≤ q ∧ q < 1572 ∧ q ≠ 1561
  · let i : Fin 12 := ⟨q - 1560, by omega⟩
    have hi : i.val ≠ 1 := by dsimp [i]; omega
    obtain ⟨j, hj⟩ := tags i hi
    have hqj : tagsP10.getD j.val 0 = q := hj.trans (Nat.add_sub_of_le (a := 1560) (b := q) tag.1)
    rw [← hqj, (selector10_certs m).1 j]
    rfl
  · exact List.all_eq_true.mp (other m) q (by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1]
      omega)

private theorem signExpr10_refs_ok : ∀ (m : Mode10),
    (LeaveSelector.refs (signExpr10 canonPorts m)).all (fun w => decide (100 ≤ w ∧ w < 110)) = true := by
  decide +kernel

attribute [local irreducible] run in
theorem coreE5_retire (z : SkywalkNat.State) (k : Mode10) (en u10 : State) (n8 : List Bool)
    (hmode : k = farMode10 (en.basis (e0E5 + 3)) (en.basis (e0E5 + 4)) z.u)
    (hhist : ∀ i < 10, u10.basis (sE5 + 16 + i) = en.basis (sE5 + 16 + i))
    (h1592 : u10.basis 1592 = (u10.basis (e0E5 + 6) && u10.basis 1591))
    (h59_591 : ∀ q : Wire, 1559 ≤ q → q ≤ 1591 → u10.basis q = symE5 k en.basis q)
    (hswaps : right10 k = true → ∀ i < 10, i ≤ key10 k → u10.basis (swapsE5 i) = decide (i = key10 k))
    (h3 : u10.basis (e0E5 + 3) = en.basis (e0E5 + 3))
    (h4 : u10.basis (e0E5 + 4) = en.basis (e0E5 + 4)) :
    run (GateMirror.forward (leaveFix11E5 sE5 hE5 ++ leaveFix12E5 sE5 ++ lowSignE5)) n8 u10 =
      ⟨u10.phase, fun q => if 1559 ≤ q ∧ q ≤ 1592 then false else u10.basis q⟩ := by
  obtain ⟨hs, hh, he0, ha0, hb0, -⟩ := geomCutE5
  have hretDom : ∀ o ∈ retireOps10 canonPorts, inDomE5 o.dst ∧ ∀ a ∈ o.args, inDomE5 a := by
    intro o ho
    have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp opE5_in_dom o (List.mem_append_right _ ho))
    exact ⟨of_decide_eq_true h.1, fun a ha => of_decide_eq_true (List.all_eq_true.mp h.2 a ha)⟩
  have hrefs_sel : ∀ (q : Nat), 1559 ≤ q → q ≤ 1591 →
      ∀ w ∈ LeaveSelector.refs (sim (prepOps10 canonPorts) (start10Sel canonPorts k) q), 100 ≤ w ∧ w < 110 := by
    intro q h1 h2 w hw
    have hq := List.all_eq_true.mp (prepOps10_refs_ok k) q (by simp only [List.mem_range'_1]; omega)
    exact of_decide_eq_true (List.all_eq_true.mp hq w hw)
  have hrefs_sign : ∀ w ∈ LeaveSelector.refs (signExpr10 canonPorts k), 100 ≤ w ∧ w < 110 := by
    intro w hw; exact of_decide_eq_true (List.all_eq_true.mp (signExpr10_refs_ok k) w hw)
  have hread_agree : ∀ (e : Expr), (∀ w ∈ LeaveSelector.refs e, 100 ≤ w ∧ w < 110) →
      e.read (fun w => en.basis (σE5 w)) = e.read (fun w => u10.basis (σE5 w)) := by
    intro e he; apply LeaveSelector.readAgree
    intro w hw; obtain ⟨h1, h2⟩ := he w hw
    have hσ : σE5 w = sE5 + 16 + (w - 100) := by unfold σE5; rw [if_pos ⟨h1, h2⟩]
    rw [hσ, hhist (w - 100) (by unfold Wire at *; omega)]
  have hret_match : ∀ q, inDomE5 q →
      u10.basis (σE5 q) = (post10 canonPorts k q).read (fun w => u10.basis (σE5 w)) := by
    intro q hq
    unfold post10
    have hcp300 : canonPorts.crossing = 300 := rfl
    have hcp301 : canonPorts.near = 301 := rfl
    rw [hcp300, hcp301]
    by_cases h300 : q = 300 ∨ q = 301
    · simp only [h300, if_true, Expr.read]
    · simp only [h300, if_false]
      by_cases hq92 : q = 1592
      · subst hq92; simp only [if_true, read_conj, Expr.read]
        have hσ2 : σE5 1592 = 1592 := rfl
        have hσ300 : σE5 300 = e0E5 + 6 := rfl
        rw [hσ2, hσ300, h1592, h59_591 1591 (by decide) (by decide), symE5,
          (selector10_certs k).2.2.2.1, hread_agree _ hrefs_sign]
      · simp only [if_neg hq92]
        by_cases h59 : 1559 ≤ q ∧ q ≤ 1591
        · have hσ : σE5 q = q := σE5_mid h59.1 (by unfold Wire at *; omega)
          rw [hσ, h59_591 q h59.1 h59.2, symE5]
          exact hread_agree _ (hrefs_sel q h59.1 h59.2)
        · have hnotDst : ∀ o ∈ prepOps10 canonPorts, q ≠ o.dst := by
            intro o ho; have := prep10_dst_range o ho; unfold inDomE5 at hq; unfold Wire at *; omega
          rw [LeaveSelector.sim_outside _ _ _ hnotDst,
            start10_out k q (by unfold inDomE5 at hq; unfold Wire at *; omega) (fun e => h300 (Or.inl e))
              (fun e => h300 (Or.inr e))]
          rfl
  have hRet11 := Shadow20.LeaveCut20.exit_mapOp σE5 inDomE5 (fun x y hx hy => σE5_inj hx hy)
    (retireOps10 canonPorts) hretDom u10.basis
    (post10 canonPorts k) (selector10_certs k).2.2.2.2.2.1 u10 n8 hret_match
  rw [prepE5_map_eq.2, ← fix34E5_eq.2.2.1] at hRet11
  generalize hu11 : run (GateMirror.forward (leaveFix11E5 sE5 hE5)) n8 u10 = u11 at hRet11
  let n9 := n8.drop (measurementCount (GateMirror.forward (leaveFix11E5 sE5 hE5)))
  have hret_dst_out : ∀ q : Nat, ¬ (1571 ≤ q ∧ q ≤ 1592) →
      ∀ o ∈ retireOps10 canonPorts, q ≠ σE5 o.dst := by
    intro q hq o ho
    have hd := retire10_dst_range o ho
    have hσ : σE5 o.dst = o.dst := σE5_mid (by unfold Wire at *; omega) hd.2
    rw [hσ]; intro e; exact hq (e ▸ hd)
  have hu11_keep : ∀ q : Nat, ¬ (1571 ≤ q ∧ q ≤ 1592) → u11.basis q = u10.basis q := fun q hq =>
    hRet11.2.2 q (hret_dst_out q hq)
  have hu11_zero : ∀ q : Nat, 1571 ≤ q → q ≤ 1592 → u11.basis q = false := by
    intro q h1 h2
    have hσ : σE5 q = q := σE5_mid (by unfold Wire at *; omega) h2
    rw [← hσ, hRet11.2.1 q (Or.inr (Or.inr (Or.inr (Or.inr ⟨by unfold Wire at *; omega, h2⟩))))]
    have hc := of_decide_eq_true (List.all_eq_true.mp (selector10_certs k).2.2.2.2.2.2 q
      (by simp only [List.mem_range'_1]; omega))
    rw [hc]
    have hm := start10_mid k ⟨q - 1571, by omega⟩
    rw [show 1571 + (q - 1571) = q by omega] at hm
    unfold restored10Sel
    rw [if_neg (show ¬(q = canonPorts.crossing ∨ q = canonPorts.near) by
      change ¬(q = 300 ∨ q = 301); omega), hm]
    rfl
  have hu11_59 : u11.basis 1559 = left10 k := by
    rw [hu11_keep 1559 (by omega), h59_591 1559 (by decide) (by decide), symE5]
    have h59 : sim (prepOps10 canonPorts) (start10Sel canonPorts k) 1559 = .bit (left10 k) := by
      rw [LeaveSelector.sim_outside _ _ _ (fun o ho => by have := prep10_dst_range o ho; unfold Wire at *; omega)]
      exact (start10_fixed k).1
    rw [h59]; rfl
  have hu11_60 : u11.basis 1560 = hot10 k 10 := by
    rw [hu11_keep 1560 (by omega), h59_591 1560 (by decide) (by decide), symE5]
    have h60 : sim (prepOps10 canonPorts) (start10Sel canonPorts k) 1560 = .bit (hot10 k 10) := by
      rw [LeaveSelector.sim_outside _ _ _ (fun o ho => by have := prep10_dst_range o ho; unfold Wire at *; omega)]
      exact (start10_fixed k).2.1
    rw [h60]; rfl
  have hu11_hits : ∀ i < 10, u11.basis (LeaveSelector.tags i) = hot10 k i := by
    intro i hi
    have ht : LeaveSelector.tags i = 1561 + i := rfl
    rw [ht, hu11_keep (1561 + i) (by omega), h59_591 (1561 + i) (by unfold Wire; omega) (by unfold Wire; omega), symE5]
    have hti : sim (prepOps10 canonPorts) (start10Sel canonPorts k) (1561 + i) = .bit (hot10 k i) := by
      rw [LeaveSelector.sim_outside _ _ _ (fun o ho => by have := prep10_dst_range o ho; unfold Wire at *; omega)]
      exact start10_hits k ⟨i, hi⟩
    rw [hti]; rfl
  have hu11_swaps : right10 k = true → ∀ i < 10, i ≤ key10 k → u11.basis (swapsE5 i) = decide (i = key10 k) := by
    intro hr i hi hle
    have sw := (swapsE5_at i hi).2.2.2.2.2.2.2.1
    rw [hu11_keep _ (by unfold Wire at *; omega)]
    exact hswaps hr i hi hle
  have hu12_eq : run (GateMirror.forward (leaveFix12E5 sE5)) n9 u11 =
      ⟨u11.phase, fun q => if q = 1560 then right10 k else if 1561 ≤ q ∧ q ≤ 1570 then false else u11.basis q⟩ := by
    rw [fix34E5_eq.2.2.2.1]
    by_cases hr : right10 k = true
    · have hkey_le : key10 k ≤ 10 := key10_le k
      have hrt := HighBankFirstHit.retire_selected hitE5_layout u11 n9
        (fun i hi r hr' => swapsE5_disj_tags ⟨i, hi⟩ ⟨r, hr'⟩) (key10 k)
        (by simpa [hot10, hr, show (key10 k = 10) = (10 ≤ key10 k) by apply propext; omega] using hu11_60)
        (fun i hi => by simpa [hot10, hr, eq_comm] using hu11_hits i hi) (hu11_swaps hr)
      rw [hrt]; apply congrArg₂ State.mk rfl; funext q
      unfold HighBankFirstHit.retireBasis
      by_cases q60 : q = 1560
      · subst q60; simp [hr]
      · simp only [if_neg q60]
        by_cases qh : 1561 ≤ q ∧ q ≤ 1570
        · rw [if_pos ⟨q - 1561, by unfold Wire at *; omega, by simp [LeaveSelector.tags]; unfold Wire at *; omega⟩, if_pos qh]
        · rw [if_neg (fun ⟨i, hi, e⟩ => qh (by simp [LeaveSelector.tags] at e; unfold Wire at *; omega)), if_neg qh]
    · have hrf : right10 k = false := Bool.eq_false_iff.mpr hr
      have hrt := HighBankFirstHit.retire_inactive hitE5_layout u11 n9
        (by simpa [hot10, hrf] using hu11_60) (fun i hi => by simpa [hot10, hrf] using hu11_hits i hi)
      rw [hrt]; apply congrArg₂ State.mk rfl; funext q
      by_cases q60 : q = 1560
      · subst q60; simpa [hot10, hrf] using hu11_60
      · by_cases qh : 1561 ≤ q ∧ q ≤ 1570
        · simp only [if_neg q60, if_pos qh]
          have := hu11_hits (q - 1561) (by unfold Wire at *; omega)
          simp only [LeaveSelector.tags, show 1561 + (q - 1561) = q by unfold Wire at *; omega, hot10, hrf,
            Bool.false_and] at this
          exact this
        · simp [q60, qh]
  generalize hu12 : run (GateMirror.forward (leaveFix12E5 sE5)) n9 u11 = u12 at hu12_eq
  let n10 := n9.drop (measurementCount (GateMirror.forward (leaveFix12E5 sE5)))
  have hmf := mode10_flags (en.basis (e0E5 + 3)) (en.basis (e0E5 + 4)) z.u
  rw [← hmode] at hmf
  have huFin_eq : run (GateMirror.forward lowSignE5) n10 u12 =
      ⟨u12.phase, fun q => if 1559 ≤ q ∧ q ≤ 1592 then false else u10.basis q⟩ := by
    rw [fix34E5_eq.2.2.2.2]
    refine flag_retire (e0E5 + 3) (e0E5 + 4) true u12 (fun q => if 1559 ≤ q ∧ q ≤ 1592 then false else u10.basis q) n10
      (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega)
      (by simp) (by simp) ?_
    funext q
    rw [hu12_eq]; unfold flagUpdate
    by_cases q59 : q = 1559
    · subst q59
      simp only [if_pos rfl, if_neg (by decide : (1559 : Wire) ≠ 1560), if_neg (by omega : ¬(1561 ≤ 1559 ∧ 1559 ≤ 1570)),
        if_neg (show ¬(1559 ≤ e0E5 + 3 ∧ e0E5 + 3 ≤ 1592) by (try unfold Wire at *); omega),
        if_neg (show ¬(1559 ≤ e0E5 + 4 ∧ e0E5 + 4 ≤ 1592) by (try unfold Wire at *); omega),
        hu11_59, h3, h4]
      exact hmf.1
    · by_cases q60 : q = 1560
      · subst q60
        simp only [if_neg q59, if_pos rfl,
          if_neg (show ¬(1559 ≤ e0E5 + 3 ∧ e0E5 + 3 ≤ 1592) by (try unfold Wire at *); omega),
          if_neg (show ¬(1559 ≤ e0E5 + 4 ∧ e0E5 + 4 ≤ 1592) by (try unfold Wire at *); omega),
          h3, h4]
        exact hmf.2.1
      · simp only [if_neg q59, if_neg q60]
        by_cases qh : 1561 ≤ q ∧ q ≤ 1570
        · simp [qh, show 1559 ≤ q ∧ q ≤ 1592 by unfold Wire at *; omega]
        · by_cases qr : 1571 ≤ q ∧ q ≤ 1592
          · simp [qh, show 1559 ≤ q ∧ q ≤ 1592 by unfold Wire at *; omega, hu11_zero q qr.1 qr.2]
          · simp [qh, show ¬(1559 ≤ q ∧ q ≤ 1592) by (try unfold Wire at *); omega, hu11_keep q qr]
  have hph : u12.phase = u10.phase := by rw [hu12_eq]; exact hRet11.1
  rw [List.append_assoc, forward_app, forward_app, run_append, run_append, run_take, run_take, hu11, hu12,
    huFin_eq, hph]

-- ---- end P1m retire ----

/-! ### Section 4: `coreE5_result` (MainA 14001 `core15E_result` at e5) -/


attribute [local irreducible] run SkywalkNat.step barrelE5 coreE5Prog LeaveSelector.sim
  entryLeaveE5 selPrefixE5 leaveAdjustE5 fix8E5 glueG3E5 keptE5 wordGM
  fix10E5 leaveFix11E5 leaveFix12E5 lowSignE5 in
theorem coreE5_result (s : State) (m : List Bool) (z : SkywalkNat.State)
    (G sg : Bool) (small : Small10 hE5 z) (odd : z.v % 2 = 1)
    (adjTight : high hE5 10 z + 1 < 2 ^ adjWE5)
    (fit : TrueMiddleE5.F z < 2 ^ liveWE5)
    (ready : onRailsE5 10 (SkywalkRails.encode G sg
      (step^[10] (TrueMiddleE5.r z)).u (step^[10] (TrueMiddleE5.r z)).v) s.basis)
    (fresh : s.basis (e0E5 + 5) = false)
    (scratch : ∀ q ∈ 1556 :: 1557 :: 1558 :: fullCE5, s.basis q = false)
    (temp : ∀ p ∈ longPairsE5, s.basis p.2 = false)
    (clean : ∀ q ∈ carriesE5, s.basis q = false)
    (c1613 : s.basis scrAE5 = false) (c1614 : s.basis scrBE5 = false)
    (crtScratch : ∀ k < 10, s.basis (poolWE5 (12 + k)) = false)
    (padding : ∀ i, adjWE5 ≤ i → i < wpE5 + 10 → s.basis (bankWE5 i) = false)
    (bank : regValue ysE5 s.basis = if far hE5 10 z then high hE5 10 z else 0)
    (zero : ∀ q ∈ watchedE5, s.basis q = false)
    (par : oddReadE5 s.basis = oddBits (letters 10 (TrueMiddleE5.r z)))
    (farBit : s.basis (e0E5 + 3) = decide (far hE5 10 z))
    (sideBit : s.basis (e0E5 + 4) = (decide (far hE5 10 z) && decide (2 ^ hE5 ≤ z.u)))
    (events : right10 (actualMode10 hE5 z) = true →
      ∀ i < 10, i ≤ key10 (actualMode10 hE5 z) → s.basis (swapsE5 i) = decide (i = key10 (actualMode10 hE5 z)))
    (flag : (s.basis (e0E5 + 4) ^^ (s.basis (e0E5 + 3) && s.basis (swapsE5 0))) =
      decide (Shadow.far hE5 10 z ∧ farKey10 hE5 z = 0)) :
    let en := run (GateMirror.forward entryLeaveE5) m s
    let out := run coreE5Prog m s
    out.phase = s.phase ∧
    (∀ i < wpE5 + 10, out.basis (liveE5 i) = (TrueMiddleE5.F z).testBit i) ∧
    (∀ i : Fin 12, out.basis (columnsE5[i.val]'(by simp [columnsE5])).free = false) ∧
    (∀ q : Nat, 1559 ≤ q → q ≤ 1592 → out.basis q = false) ∧
    out.basis (e0E5 + 3) = decide (far hE5 10 z) ∧
    out.basis (e0E5 + 4) = (decide (far hE5 10 z) && decide (2 ^ hE5 ≤ z.u)) ∧
    out.basis (e0E5 + 5) = en.basis (e0E5 + 5) ∧
    out.basis (e0E5 + 6) = (decide (far hE5 10 z) && HighBankSum.crossBit (TrueMiddleE5.d z)) ∧
    out.basis (e0E5 + 7) = nearby10 (actualMode10 hE5 z) ∧
    out.basis 1556 = en.basis 1556 ∧ out.basis 1557 = false ∧ out.basis 1558 = false ∧
    out.basis (b0E5 - 1) =
      (((step^[10] z).u - (PortalValues.negative sg (step^[10] z).u).toNat) / 2 ^ hE5).testBit 0 ∧
    regValue fullME5 out.basis = 0 ∧
    (∀ q : Nat, ¬ (1559 ≤ q ∧ q ≤ 1592) → q ≠ e0E5 + 6 → q ≠ e0E5 + 7 → q ≠ b0E5 - 1 →
      HighBankBarrel.outside bankWE5 (wpE5 + 10) q →
      (∀ r ∈ columnsE5, q ≠ r.shadow ∧ q ≠ r.tube) → out.basis q = en.basis q) := by
  obtain ⟨hs, hh, he0, ha0, hb0, hwp, hadj, hlw, hlo, hsA, hsB, hbt⟩ := geomCutE5
  have hmgeo := coreE5_middle_geo
  have hxf := selE5_extra_facts
  -- Step 1: entry
  have front := entryE5_core s m z G sg small ready fresh scratch temp
    (Shadow.far hE5 10 z ∧ farKey10 hE5 z = 0) (glueBoundE5 z sg small) flag
  generalize hen : run (GateMirror.forward entryLeaveE5) m s = en at front
  dsimp only at front
  let n1 := m.drop (measurementCount (GateMirror.forward entryLeaveE5))
  have keptE (q : Nat) (ok : ¬ ((a0E5 - 1 ≤ q ∧ q ≤ a0E5 + 10) ∨ (b0E5 - 1 ≤ q ∧ q ≤ b0E5 + 10) ∨
      (sE5 + 16 ≤ q ∧ q ≤ sE5 + 25) ∨ (1556 ≤ q ∧ q ≤ 1566) ∨ q = e0E5 + 5)) :
      en.basis q = s.basis q := hen ▸ entryE5_keep q ok s m
  have parE : parityBitsE5 selPortsE5 en.basis = oddBits (letters 10 (TrueMiddleE5.r z)) := by
    rw [← hen]; exact (entryE5_parity s m).trans par
  have hX_en : ∀ (i : Nat), i < 12 → en.basis (a0E5 - 1 + i) = (TrueMiddleE5.X z).testBit i := by
    intro i hi
    exact front.2.2.2.2.2.1 i hi
  -- Step 2: selector prefix
  have hmp := actualMode10_props hE5 z
  dsimp only at hmp
  have htc := trueControlsE5 z small odd adjTight en.basis (fun i hi => hX_en i (by ((try unfold Wire at *); omega))) parE
  dsimp only at htc
  set k := actualMode10 hE5 z with hkdef
  have hmodeE : k = farMode10 (en.basis (e0E5 + 3)) (en.basis (e0E5 + 4)) z.u := by
    rw [keptE _ (by ((try unfold Wire at *); omega)), keptE _ (by ((try unfold Wire at *); omega)), farBit, sideBit, hkdef]
    by_cases hf : far hE5 10 z <;> by_cases hu : 2 ^ hE5 ≤ z.u <;>
      simp [actualMode10, farMode10, hf, hu]
  have hzeroE : ∀ q ∈ watchedE5, en.basis q = false := by
    intro q hq; simp only [watchedE5, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_range'_1] at hq
    rcases hq with (rfl | rfl) | ⟨lo, hi⟩
    · exact (keptE _ (by ((try unfold Wire at *); omega))).trans (zero _ (by simp [watchedE5]))
    · exact (keptE _ (by ((try unfold Wire at *); omega))).trans (zero _ (by simp [watchedE5]))
    · by_cases h66 : (q : Nat) ≤ 1566
      · exact (front.2.2.2.2.2.2 q (by
          simp only [List.mem_cons, fullME5, List.mem_map, List.mem_range, not_or, not_exists, not_and]
          exact ⟨by ((try unfold Wire at *); omega), by ((try unfold Wire at *); omega), by ((try unfold Wire at *); omega), fun i hi e => by ((try unfold Wire at *); omega)⟩)
          (Or.inr (by ((try unfold Wire at *); omega))) (by ((try unfold Wire at *); omega)) (fun hm => by
            obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hm; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
            rw [List.mem_range] at hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with e | e <;> ((try unfold Wire at *); omega))).trans
          (zero q (by simp only [watchedE5, List.mem_append, List.mem_range'_1]; right; ((try unfold Wire at *); omega)))
      · exact (keptE q (by ((try unfold Wire at *); omega))).trans
          (zero q (by simp only [watchedE5, List.mem_append, List.mem_range'_1]; right; ((try unfold Wire at *); omega)))
  have hevE : right10 k = true → ∀ i < 10, i ≤ key10 k → en.basis (swapsE5 i) = decide (i = key10 k) :=
    fun hr i hi hle => by
      have sw := swapsE5_at i hi
      have h8 := sw.2.2.2.2.2.2.2.1
      have h9 := sw.2.2.2.2.2.2.2.2.1
      have h10 := sw.2.2.2.2.2.2.2.2.2.1
      have h13 := sw.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h5 := sw.2.2.2.2.1
      rw [keptE _ (by
        intro hc
        rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | c
        · exact h9 ⟨swapsE5 i - (a0E5 - 1), by ((try unfold Wire at *); omega)⟩ (by simp only; ((try unfold Wire at *); omega))
        · exact h10 ⟨swapsE5 i - (b0E5 - 1), by ((try unfold Wire at *); omega)⟩ (by simp only; ((try unfold Wire at *); omega))
        · exact h13 ⟨c1, c2⟩
        · exact h8 ⟨c1, by ((try unfold Wire at *); omega)⟩
        · exact h5 c)]
      exact events hr i hi hle
  have huSel := selPrefixE5_run en n1 z.u k hmodeE hzeroE hevE
  dsimp only at huSel
  generalize huSel_def : run (GateMirror.forward selPrefixE5) n1 en = uSel at huSel
  let ref : State := ⟨en.phase, fun q => if q ∈ List.range' 1559 34 ∨ q = e0E5 + 6 ∨ q = e0E5 + 7
      then (if q = e0E5 + 6 then symE5 k en.basis 300
            else if q = e0E5 + 7 then symE5 k en.basis 301
            else symE5 k en.basis q)
      else en.basis q⟩
  have hclr_out (q : Nat) (hq : ∀ (i : Nat), i < 11 → q ≠ a0E5 - 1 + i) : uSel.basis q = ref.basis q := by
    rw [huSel]
    have aux : ∀ (rs : List MoveChain.Row) (st : State), (∀ r ∈ rs, q ≠ r.2) →
        (MoveChain.clrAll (e0E5 + 6) rs st).basis q = st.basis q := by
      intro rs; induction rs with | nil => intro _ _; rfl | cons r rs ih =>
        intro st h; exact (ih _ (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))).trans
          (MoveChain.wb_other _ _ _ _ (h r List.mem_cons_self))
    exact aux _ _ (fun r hr => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at hi; exact hq i hi)
  have href_def : ∀ q, ref.basis q = if q ∈ List.range' 1559 34 ∨ q = e0E5 + 6 ∨ q = e0E5 + 7
      then (if q = e0E5 + 6 then symE5 k en.basis 300
            else if q = e0E5 + 7 then symE5 k en.basis 301
            else symE5 k en.basis q)
      else en.basis q := fun q => rfl
  have href_out (q : Nat) (h1 : ¬ (1559 ≤ q ∧ q ≤ 1592)) (h6 : q ≠ e0E5 + 6) (h7 : q ≠ e0E5 + 7) :
      ref.basis q = en.basis q := by
    rw [href_def, if_neg (by simp only [List.mem_range'_1]; ((try unfold Wire at *); omega))]
  have href_sym (q : Nat) (h1 : 1559 ≤ q ∧ q ≤ 1592) : ref.basis q = symE5 k en.basis q := by
    rw [href_def, if_pos (Or.inl (by simp only [List.mem_range'_1]; ((try unfold Wire at *); omega))), if_neg (by ((try unfold Wire at *); omega)), if_neg (by ((try unfold Wire at *); omega))]
  have href_6 : ref.basis (e0E5 + 6) = symE5 k en.basis 300 := by
    rw [href_def, if_pos (Or.inr (Or.inl rfl)), if_pos rfl]
  have href_7 : ref.basis (e0E5 + 7) = symE5 k en.basis 301 := by
    rw [href_def, if_pos (Or.inr (Or.inr rfl)), if_neg (by ((try unfold Wire at *); omega)), if_pos rfl]
  have href_tag (r : Nat) (hr : r < 16) : ref.basis (tagsE5.getD r 0) = (enabled10 k && decide (r = key10 k)) := by
    have tr := tagsE5_rng r hr
    rw [href_sym _ ⟨by ((try unfold Wire at *); omega), by ((try unfold Wire at *); omega)⟩]
    unfold symE5
    rw [show tagsE5.getD r 0 = tagsP10.getD r 0 from rfl, (selector10_certs k).1 ⟨r, hr⟩]; rfl
  have huSel_phase : uSel.phase = s.phase := by
    rw [huSel]; have aux : ∀ (rs : List MoveChain.Row) (st : State),
        (MoveChain.clrAll (e0E5 + 6) rs st).phase = st.phase := by
      intro rs; induction rs with | nil => intro _; rfl | cons _ _ ih => intro st; exact ih _
    exact (aux _ _).trans front.1
  have hu3 : uSel.basis (e0E5 + 3) = decide (far hE5 10 z) := by
    rw [hclr_out _ (fun i _ => by ((try unfold Wire at *); omega)), href_out _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)), keptE _ (by ((try unfold Wire at *); omega)), farBit]
  have hu6 : uSel.basis (e0E5 + 6) = if far hE5 10 z then !cross17 (TrueMiddleE5.d z) else false := by
    rw [hclr_out _ (fun i _ => by ((try unfold Wire at *); omega)), href_6]; exact htc.1
  have hu7 : uSel.basis (e0E5 + 7) = nearby10 k := by
    rw [hclr_out _ (fun i _ => by ((try unfold Wire at *); omega)), href_7]; exact htc.2.2.2
  have hu91 : uSel.basis 1591 = symE5 k en.basis 1591 := by
    rw [hclr_out _ (fun i _ => by ((try unfold Wire at *); omega)), href_sym _ ⟨by ((try unfold Wire at *); omega), by ((try unfold Wire at *); omega)⟩]
  have hu92 : uSel.basis 1592 = (uSel.basis (e0E5 + 6) && uSel.basis 1591) := by
    rw [hclr_out _ (fun i _ => by ((try unfold Wire at *); omega)), href_sym _ ⟨by ((try unfold Wire at *); omega), by ((try unfold Wire at *); omega)⟩, htc.2.1, hu91,
      hclr_out _ (fun i _ => by ((try unfold Wire at *); omega)), href_6]
  have href_6v : ref.basis (e0E5 + 6) = if enabled10 k then (TrueMiddleE5.X z).testBit (key10 k) else false := by
    rw [href_6]; unfold symE5
    have hc := (selector10_certs k).2.2.1
    rw [show (canonPorts.crossing : Wire) = 300 from rfl] at hc
    rw [hc]; unfold crossing10
    cases hen' : enabled10 k
    · rfl
    · simp only [↓reduceIte, Expr.read, canonPorts]
      have hkl := key10_le k
      have hσ : σE5 (200 + key10 k) = a0E5 - 1 + key10 k := by
        unfold σE5; unfold Wire; rw [if_neg (by ((try unfold Wire at *); omega)), if_pos (by ((try unfold Wire at *); omega))]; omega
      rw [hσ]; exact hX_en (key10 k) (by ((try unfold Wire at *); omega))
  have hclr_a : ∀ (i : Nat), i < 12 → uSel.basis (a0E5 - 1 + i) =
      if enabled10 k && decide (i = key10 k) then false else (TrueMiddleE5.X z).testBit i := by
    intro i hi
    rw [huSel, clrAllE5_basis_at (e0E5 + 6) (a0E5 - 1 + i) _ _ hxf.2.1 hxf.2.2.1]
    have href_a : ref.basis (a0E5 - 1 + i) = (TrueMiddleE5.X z).testBit i :=
      (href_out _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))).trans (hX_en i hi)
    by_cases hi11 : i < 11
    · have hfind : moveRowsE5.find? (fun r => decide (r.2 = a0E5 - 1 + i)) =
          some (tagsE5.getD i 0, a0E5 - 1 + i) := by
        have hmem : (tagsE5.getD i 0, a0E5 - 1 + i) ∈ moveRowsE5 :=
          List.mem_map.mpr ⟨i, List.mem_range.mpr hi11, rfl⟩
        cases hf : moveRowsE5.find? (fun r => decide (r.2 = a0E5 - 1 + i)) with
        | none => have := (List.find?_eq_none.mp hf) _ hmem; simp at this
        | some r' =>
          have hr' := List.mem_of_find?_eq_some hf
          have heq' : r'.2 = a0E5 - 1 + i :=
            of_decide_eq_true (List.find?_some (p := fun r : MoveChain.Row => decide (r.2 = a0E5 - 1 + i)) hf)
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr'; rw [List.mem_range] at ht
          have : t = i := by dsimp only at heq'; ((try unfold Wire at *); omega)
          subst this; rfl
      rw [hfind]; dsimp only
      change (ref.basis (a0E5 - 1 + i) ^^ (ref.basis (tagsE5.getD i 0) && ref.basis (e0E5 + 6))) = _
      rw [href_a, href_tag i (by ((try unfold Wire at *); omega)), href_6v]
      cases hen' : enabled10 k <;> by_cases hik : i = key10 k <;> simp [hik]
    · have hnone : moveRowsE5.find? (fun r => decide (r.2 = a0E5 - 1 + i)) = none := by
        rw [List.find?_eq_none]; intro r hr; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht
        simp only [decide_eq_true_eq]; ((try unfold Wire at *); omega)
      rw [hnone]; dsimp only
      change ref.basis (a0E5 - 1 + i) = _
      rw [href_a]
      have hne : i ≠ key10 k := by have := key10_le k; omega
      simp [hne]
  -- Step 3: `leaveAdjustE5`
  let n2 := n1.drop (measurementCount (GateMirror.forward selPrefixE5))
  let uPre : State := ⟨uSel.phase, writeBit uSel.basis (e0E5 + 3)
    (uSel.basis (e0E5 + 3) ^^ uSel.basis (e0E5 + 6))⟩
  have hPre_q (q : Nat) (hq : q ≠ e0E5 + 3) : uPre.basis q = uSel.basis q := by simp [uPre, writeBit, hq]
  have hbank_uPre : regValue ysE5 uPre.basis = regValue ysE5 s.basis := by
    rw [regValue_eq_iff]; intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rcases bankE5_cases (i := i) (by ((try unfold Wire at *); omega)) with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩
    · rw [e, hPre_q _ (by ((try unfold Wire at *); omega)), hclr_out _ (fun _ _ => by ((try unfold Wire at *); omega)),
        href_out _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))]; exact keptE _ (by ((try unfold Wire at *); omega))
    · rw [e, hPre_q _ (by ((try unfold Wire at *); omega)), hclr_out _ (fun _ _ => by ((try unfold Wire at *); omega)),
        href_out _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))]; exact keptE _ (by ((try unfold Wire at *); omega))
    · omega
  have hclean_uPre : ∀ q ∈ carriesE5, uPre.basis q = false := by
    intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rcases poolE5_cases i with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;>
    · rw [e, hPre_q _ (by ((try unfold Wire at *); omega)), hclr_out _ (fun _ _ => by ((try unfold Wire at *); omega)), href_out _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))]
      exact (keptE _ (by ((try unfold Wire at *); omega))).trans (clean _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e⟩))
  have habs_91 : (1591 : Wire) ∉ ysE5 := by
    intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
    rcases bankE5_cases (i := i) (by ((try unfold Wire at *); omega)) with ⟨_, ea⟩ | ⟨_, _, ea⟩ | ⟨_, ⟨_, ea⟩ | ⟨_, ea⟩⟩ <;> (rw [ea] at e; ((try unfold Wire at *); omega))
  have hAdj := HighBankAdjust.correct ysE5 carriesE5 (e0E5 + 3) 1591
    hmgeo.1 habs_91 hxf.2.2.2.2 uPre n2 hclean_uPre
  have huAdj_eq : run (GateMirror.forward leaveAdjustE5) n2 uSel =
      run (HighBankAdjust.adjust ysE5 carriesE5 (e0E5 + 3) 1591) n2 uPre := by
    rw [leaveAdjustE5_fwd, run_append, run_take, run_cxE5, mc_cxE5]; rfl
  generalize huAdj_def : run (GateMirror.forward leaveAdjustE5) n2 uSel = uAdj at huAdj_eq
  rw [← huAdj_eq] at hAdj
  let H := HighBankAdjust.adjusted (regValue ysE5 s.basis) adjWE5
    (uSel.basis (e0E5 + 3) ^^ uSel.basis (e0E5 + 6)) (uSel.basis 1591)
  have hH_val : regValue ysE5 uAdj.basis = H := by
    have h := hAdj.2.2; rw [hxf.2.2.2.1, hbank_uPre] at h
    rw [show uPre.basis (e0E5 + 3) = (uSel.basis (e0E5 + 3) ^^ uSel.basis (e0E5 + 6)) by simp [uPre, writeBit],
      hPre_q 1591 (by ((try unfold Wire at *); omega))] at h; exact h
  have hAdj_frame (q : Nat) (hq : q ∉ ysE5) (hq3 : q ≠ e0E5 + 3) : uAdj.basis q = uSel.basis q :=
    (hAdj.2.1 q hq).trans (hPre_q q hq3)
  have hnotYs : ∀ q : Nat, (q < 830 ∨ (858 ≤ q ∧ q < 1600) ∨ 1603 ≤ q) → q ∉ ysE5 := by
    intro q hq hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
    rcases bankE5_cases (i := i) (by ((try unfold Wire at *); omega)) with ⟨_, ea⟩ | ⟨_, _, ea⟩ | ⟨_, ⟨_, ea⟩ | ⟨_, ea⟩⟩ <;> (rw [ea] at e; ((try unfold Wire at *); omega))
  have hH_exact : (far hE5 10 z →
        H = HighBankAdjust.adjusted (high hE5 10 z) adjWE5 (cross17 (TrueMiddleE5.d z)) (TrueMiddleE5.neg z)) ∧
      (¬ far hE5 10 z → H = 0) := by
    constructor
    · intro hf
      simp only [H, bank, hu3, hu6, hu91, if_pos hf, decide_eq_true hf, Bool.true_xor, Bool.not_not,
        htc.2.2.1 hf, TrueMiddleE5.neg]
      exact (HighBankSum.adjusted_gate (high hE5 10 z) adjWE5 (cross17 (TrueMiddleE5.d z))
        (!(decide (2 ^ hE5 ≤ z.u)) && IntegerHigh.negative (oddBits (letters 10 (TrueMiddleE5.r z))))
        (Nat.lt_of_succ_lt adjTight)).symm
    · intro hnf; simp only [H, bank, if_neg hnf, hu3, decide_eq_false hnf, hu6, Bool.false_xor]
      unfold HighBankAdjust.adjusted; cases uSel.basis 1591 <;> simp
  -- Step 4: `barrelE5 false`
  let slot : Fin 17 := if far hE5 10 z then ⟨(TrueMiddleE5.key z).val + 1, by have := (TrueMiddleE5.key z).isLt; omega⟩ else 0
  have hkeyk : far hE5 10 z → key10 k = (TrueMiddleE5.key z).val := by
    intro hf; rw [hmp.2.1 hf]; unfold TrueMiddleE5.key place10; rfl
  have hH_narrow : H < 2 ^ (liveWE5 - (slot.val - 1)) := by
    by_cases hf : far hE5 10 z
    · simp only [slot, if_pos hf, Nat.add_sub_cancel]
      have hlaw := (far_result10 hE5 adjWE5 z (small.1 hf) hf odd adjTight).2
      change TrueMiddleE5.F z = 2 ^ (TrueMiddleE5.key z).val *
        HighBankAdjust.adjusted (high hE5 10 z) adjWE5
          (cross17 (TrueMiddleE5.d z)) (TrueMiddleE5.neg z) + TrueMiddleE5.X z % 2 ^ (TrueMiddleE5.key z).val at hlaw
      rw [← hH_exact.1 hf] at hlaw
      have hkl : (TrueMiddleE5.key z).val ≤ liveWE5 := by have := (TrueMiddleE5.key z).isLt; omega
      have hmul : 2 ^ (TrueMiddleE5.key z).val * H <
          2 ^ (TrueMiddleE5.key z).val * 2 ^ (liveWE5 - (TrueMiddleE5.key z).val) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' hkl]; exact lt_of_le_of_lt (by rw [hlaw]; exact Nat.le_add_right _ _) fit
      exact Nat.lt_of_mul_lt_mul_left hmul
    · rw [hH_exact.2 hf]; exact Nat.two_pow_pos _
  have hH_lt : H < 2 ^ adjWE5 := by
    rw [← hH_val, ← hxf.2.2.2.1]; exact regValue_lt _ _
  have hBar_in : HighBankBarrel.holds bankWE5 liveWE5 (H <<< CRTBarrel.entryShift false slot.val) uAdj := by
    intro i hi; simp only [CRTBarrel.entryShift, Bool.false_eq_true, if_false, Nat.shiftLeft_zero]
    have hget : ysE5.getD i 0 = bankWE5 i := by simp [ysE5, List.getD_eq_getElem?_getD, show i < adjWE5 by ((try unfold Wire at *); omega)]
    rw [← hget, ← hH_val]; exact HighBankAdjust.bit_read ysE5 i uAdj.basis (by simp [ysE5]; omega)
  have hBar_tags : ∀ r : Fin 16, uAdj.basis (tagsE5.getD r.val 1560) = decide (slot.val = r.val + 1) := by
    intro r
    have hdef : tagsE5.getD r.val 1560 = tagsE5.getD r.val 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show r.val < tagsE5.length by simp [tagsE5]),
        Option.getD_some]
    rw [hdef]
    have tr := tagsE5_rng r.val r.isLt
    rw [hAdj_frame _ (hnotYs _ (Or.inr (Or.inl ⟨by ((try unfold Wire at *); omega), by ((try unfold Wire at *); omega)⟩))) (by ((try unfold Wire at *); omega)),
      hclr_out _ (fun i hi => by ((try unfold Wire at *); omega)), href_tag r.val r.isLt]
    by_cases hf : far hE5 10 z
    · rw [hmp.1, decide_eq_true hf, Bool.true_and, hkeyk hf]
      simp only [slot, if_pos hf]
      exact decide_eq_decide.mpr (by ((try unfold Wire at *); omega))
    · rw [hmp.1, decide_eq_false hf, Bool.false_and]
      simp only [slot, if_neg hf]; rfl
  have hBar_scr : ∀ r < 10, uAdj.basis (poolWE5 (12 + r)) = false := by
    intro r hr
    rcases poolE5_cases (12 + r) with ⟨_, ep⟩ | ⟨_, _, ep⟩ | ⟨_, ep⟩
    · omega
    · omega
    · rw [ep, hAdj_frame _ (hnotYs _ (by ((try unfold Wire at *); omega))) (by ((try unfold Wire at *); omega)), hclr_out _ (fun _ _ => by ((try unfold Wire at *); omega)),
        href_out _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))]
      exact (keptE _ (by ((try unfold Wire at *); omega))).trans (ep ▸ crtScratch r hr)
  let n3 := n2.drop (measurementCount (GateMirror.forward leaveAdjustE5))
  have hBar := barrelE5_result false slot H uAdj n3 hH_narrow hBar_in hBar_tags hBar_scr
  generalize huBar_def : run (barrelE5 false) n3 uAdj = uBar at hBar
  have hsl : slot.val - 1 ≤ liveWE5 := by have := slot.isLt; omega
  have hlt_sh : 2 ^ (slot.val - 1) * H < 2 ^ liveWE5 := by
    calc 2 ^ (slot.val - 1) * H < 2 ^ (slot.val - 1) * 2 ^ (liveWE5 - (slot.val - 1)) :=
          Nat.mul_lt_mul_of_pos_left hH_narrow (Nat.two_pow_pos _)
      _ = 2 ^ liveWE5 := by rw [← Nat.pow_add, Nat.add_sub_cancel' hsl]
  have hBar_bits : ∀ (i : Nat), i < wpE5 + 10 → uBar.basis (bankWE5 i) = (2 ^ (slot.val - 1) * H).testBit i := by
    intro i hi
    by_cases hlt : i < liveWE5
    · rw [Nat.mul_comm (2 ^ (slot.val - 1)) H, ← Nat.shiftLeft_eq]
      simpa only [CRTBarrel.exitShift, Bool.false_eq_true, if_false] using hBar.bits i hlt
    · have hout : HighBankBarrel.outside bankWE5 liveWE5 (bankWE5 i) :=
        fun r hr e => by have := bankE5_inj (by ((try unfold Wire at *); omega)) hi e.symm; omega
      rw [Nat.testBit_lt_two_pow (hlt_sh.trans_le (Nat.pow_le_pow_right (by decide) (by ((try unfold Wire at *); omega)))), hBar.frame _ hout]
      rcases bankE5_cases hi with ⟨_, _⟩ | ⟨_, _, eb⟩ | ⟨_, ⟨_, eb⟩ | ⟨_, eb⟩⟩
      · omega
      · rw [hAdj_frame _ (fun hm => by
            obtain ⟨r, hr, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hr
            have := bankE5_inj (by ((try unfold Wire at *); omega)) hi e; omega) (by rw [eb]; ((try unfold Wire at *); omega)),
          hclr_out _ (fun _ _ => by rw [eb]; ((try unfold Wire at *); omega)),
          href_out _ (by rw [eb]; ((try unfold Wire at *); omega)) (by rw [eb]; ((try unfold Wire at *); omega)) (by rw [eb]; ((try unfold Wire at *); omega))]
        exact (keptE _ (by rw [eb]; ((try unfold Wire at *); omega))).trans (padding i (by ((try unfold Wire at *); omega)) hi)
      · rw [hAdj_frame _ (fun hm => by
            obtain ⟨r, hr, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hr
            have := bankE5_inj (by ((try unfold Wire at *); omega)) hi e; omega) (by rw [eb]; ((try unfold Wire at *); omega)),
          hclr_out _ (fun _ _ => by rw [eb]; ((try unfold Wire at *); omega)),
          href_out _ (by rw [eb]; ((try unfold Wire at *); omega)) (by rw [eb]; ((try unfold Wire at *); omega)) (by rw [eb]; ((try unfold Wire at *); omega))]
        exact (keptE _ (by rw [eb]; ((try unfold Wire at *); omega))).trans (padding i (by ((try unfold Wire at *); omega)) hi)
      · rw [hAdj_frame _ (fun hm => by
            obtain ⟨r, hr, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hr
            have := bankE5_inj (by ((try unfold Wire at *); omega)) hi e; omega) (by rw [eb]; ((try unfold Wire at *); omega)),
          hclr_out _ (fun _ _ => by rw [eb]; ((try unfold Wire at *); omega)),
          href_out _ (by rw [eb]; ((try unfold Wire at *); omega)) (by rw [eb]; ((try unfold Wire at *); omega)) (by rw [eb]; ((try unfold Wire at *); omega))]
        exact (keptE _ (by rw [eb]; ((try unfold Wire at *); omega))).trans (padding i (by ((try unfold Wire at *); omega)) hi)
  have hBar_out (q : Nat) (hq : q < 830 ∨ (858 ≤ q ∧ q < 1600) ∨ 1603 ≤ q) :
      HighBankBarrel.outside bankWE5 liveWE5 q := fun i hi e => by
    rcases bankE5_cases (i := i) (by ((try unfold Wire at *); omega)) with ⟨_, ea⟩ | ⟨_, _, ea⟩ | ⟨_, ⟨_, ea⟩ | ⟨_, ea⟩⟩ <;> (rw [ea] at e; ((try unfold Wire at *); omega))
  have hBar_keep (q : Nat) (hq : q < 830 ∨ (858 ≤ q ∧ q < 1600) ∨ 1604 ≤ q) : uBar.basis q = uSel.basis q :=
    (hBar.frame q (hBar_out q (by ((try unfold Wire at *); omega)))).trans (hAdj_frame q (hnotYs q (by ((try unfold Wire at *); omega))) (by ((try unfold Wire at *); omega)))
  -- Step 5: `fix8E5`
  let n4 := n3.drop (measurementCount (barrelE5 false))
  have hsg8 := run_sign8E5 (e0E5 + 3) (e0E5 + 6) 1591 1592 scrAE5 n4 uBar
    (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))
  rw [← fix8E5_fwd] at hsg8
  generalize hu8_def : run (GateMirror.forward fix8E5) n4 uBar = u8 at hsg8
  have huBar3 : uBar.basis (e0E5 + 3) = (uSel.basis (e0E5 + 3) ^^ uSel.basis (e0E5 + 6)) := by
    rw [hBar.frame _ (hBar_out _ (Or.inr (Or.inr (by ((try unfold Wire at *); omega))))), hAdj.2.1 _ (hnotYs _ (Or.inr (Or.inr (by ((try unfold Wire at *); omega)))))]
    simp [uPre, writeBit]
  have huBar13 : uBar.basis scrAE5 = false := by
    rw [hBar_keep scrAE5 (by ((try unfold Wire at *); omega)), hclr_out _ (fun _ _ => by ((try unfold Wire at *); omega)),
      href_out scrAE5 (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)), keptE scrAE5 (by ((try unfold Wire at *); omega)), c1613]
  have hu8_13 : u8.basis scrAE5 = (((uSel.basis (e0E5 + 3) ^^ uSel.basis (e0E5 + 6)) ^^ uSel.basis 1591) ^^
      uSel.basis 1592) := by
    have h := hsg8.2.1
    rw [huBar13, huBar3, hBar_keep 1591 (by ((try unfold Wire at *); omega)), hBar_keep 1592 (by ((try unfold Wire at *); omega)), Bool.false_xor] at h
    exact h
  have hu8_3 : u8.basis (e0E5 + 3) = uSel.basis (e0E5 + 3) := by
    have h := hsg8.2.2.1; rw [huBar3, hBar_keep _ (by ((try unfold Wire at *); omega))] at h
    rw [h]; cases uSel.basis (e0E5 + 3) <;> cases uSel.basis (e0E5 + 6) <;> rfl
  have hu8_keep (q : Nat) (h13 : q ≠ (scrAE5 : Nat)) (h3 : q ≠ e0E5 + 3) : u8.basis q = uBar.basis q :=
    hsg8.2.2.2 q h13 h3
  -- Step 6: kept + join
  have h1613_val : u8.basis scrAE5 =
      if enabled10 k then (((TrueMiddleE5.X z) / 2 ^ key10 k) / 2 % 2 == 1) else false := by
    rw [hu8_13, hu92]
    by_cases hf : far hE5 10 z
    · have hen' : enabled10 k = true := hmp.1.trans (decide_eq_true hf)
      rw [if_pos hen', hu3, decide_eq_true hf, hu6, if_pos hf, hu91, htc.2.2.1 hf, hkeyk hf]
      exact bit1_eq_xorE5 (TrueMiddleE5.d z) _ (far_result10 hE5 adjWE5 z (small.1 hf) hf odd adjTight).1
    · have hen' : enabled10 k = false := hmp.1.trans (decide_eq_false hf)
      have h91_0 : symE5 k en.basis 1591 = false := by
        unfold symE5; rw [(selector10_certs k).2.2.2.1, signExpr10, hmp.2.2.2.1 hf, Bool.false_and, if_neg (by decide)]
        rfl
      rw [if_neg (by simp [hen']), hu3, decide_eq_false hf, hu6, if_neg hf, hu91, h91_0]; rfl
  have hX_bound : enabled10 k = true → TrueMiddleE5.X z / 2 ^ key10 k ≤ 2 := by
    intro hen'; have hf : far hE5 10 z := of_decide_eq_true (hmp.1.symm.trans hen')
    have hlaw := (far_result10 hE5 adjWE5 z (small.1 hf) hf odd adjTight).1
    rw [hkeyk hf]
    change TrueMiddleE5.d z + 1 = (cross17 (TrueMiddleE5.d z)).toNat +
      2 * (!(TrueMiddleE5.neg z)).toNat at hlaw
    change TrueMiddleE5.d z ≤ 2
    cases hc : cross17 (TrueMiddleE5.d z) <;> cases hn : TrueMiddleE5.neg z <;>
      rw [hc, hn] at hlaw <;> simp only [Bool.toNat_true, Bool.toNat_false, Bool.true_and, Bool.false_and,
        Bool.not_true, Bool.not_false] at hlaw <;> omega
  have hX_dead : enabled10 k = true → 5 ≤ key10 k → (TrueMiddleE5.X z / 2 ^ key10 k) / 2 % 2 = 0 := by
    intro hen' hk5; have hf : far hE5 10 z := of_decide_eq_true (hmp.1.symm.trans hen')
    have hr : right10 k = true := by
      unfold right10; unfold key10 at hk5; exact decide_eq_true (by ((try unfold Wire at *); omega))
    have h91_1 : uSel.basis 1591 = true := by
      rw [hu91]; unfold symE5; rw [(selector10_certs k).2.2.2.1, kept5_signExpr _ k hk5 hr]; rfl
    have hv := h1613_val; rw [if_pos hen', hu8_13, hu92, hu3, decide_eq_true hf, h91_1] at hv
    have hfl : (((true ^^ uSel.basis (e0E5 + 6)) ^^ true) ^^ (uSel.basis (e0E5 + 6) && true)) = false := by
      cases uSel.basis (e0E5 + 6) <;> rfl
    rw [hfl] at hv; have hne1 : (TrueMiddleE5.X z / 2 ^ key10 k) / 2 % 2 ≠ 1 := fun eq1 => by rw [eq1] at hv; simp at hv
    omega
  have hu8_tags : ∀ (r : Nat), r < 16 → u8.basis (tagsE5.getD r 0) = (enabled10 k && decide (r = key10 k)) :=
    fun r hr => by
      have tr := tagsE5_rng r hr
      rw [hu8_keep _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)), hBar_keep _ (by ((try unfold Wire at *); omega)), hclr_out _ (fun i _ => by ((try unfold Wire at *); omega)),
        href_tag r hr]
  have hu8_a : ∀ (i : Nat), i < 12 → u8.basis (a0E5 - 1 + i) =
      if enabled10 k && decide (i = key10 k) then false else (TrueMiddleE5.X z).testBit i := fun i hi => by
    rw [hu8_keep _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)), hBar_keep _ (by ((try unfold Wire at *); omega)), hclr_a i hi]
  -- Step 5b: `glueG3E5`
  let n4g := n4.drop (measurementCount (GateMirror.forward fix8E5))
  have hG3 := glueG3E5_run u8 n4g
  generalize huG3_def : run (GateMirror.forward glueG3E5) n4g u8 = uG3 at hG3
  have huG3_keep (q : Nat) (hq : q ≠ b0E5 - 1) : uG3.basis q = u8.basis q := hG3.2.2 q hq
  have huG3_tags (r : Nat) (hr : r < 16) : uG3.basis (tagsE5.getD r 0) = (enabled10 k && decide (r = key10 k)) := by
    have tr := tagsE5_rng r hr
    exact (huG3_keep _ (by ((try unfold Wire at *); omega))).trans (hu8_tags r hr)
  have huG3_a (i : Nat) (hi : i < 12) : uG3.basis (a0E5 - 1 + i) =
      if enabled10 k && decide (i = key10 k) then false else (TrueMiddleE5.X z).testBit i :=
    (huG3_keep _ (by ((try unfold Wire at *); omega))).trans (hu8_a i hi)
  have huG3_1613 : uG3.basis scrAE5 =
      if enabled10 k then (((TrueMiddleE5.X z) / 2 ^ key10 k) / 2 % 2 == 1) else false :=
    (huG3_keep scrAE5 (by ((try unfold Wire at *); omega))).trans h1613_val
  have huG3_bm1 : uG3.basis (b0E5 - 1) =
      (((step^[10] z).u - (PortalValues.negative sg (step^[10] z).u).toNat) / 2 ^ hE5).testBit 0 := by
    have hbm_u8 : u8.basis (b0E5 - 1) =
        (((step^[10] (TrueMiddleE5.r z)).u - (PortalValues.negative sg (step^[10] (TrueMiddleE5.r z)).u).toNat) /
          2 ^ hE5).testBit 0 := by
      rw [hu8_keep _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)), hBar_keep _ (by ((try unfold Wire at *); omega)), hclr_out _ (fun i _ => by ((try unfold Wire at *); omega)),
        href_out _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))]
      exact hen ▸ entryE5_bm1 s m z G sg ready fresh
    have hbk0_u8 : u8.basis (bankWE5 0) = (2 ^ (slot.val - 1) * H).testBit 0 := by
      have h0 : bankWE5 0 = 1600 := rfl
      rw [hu8_keep _ (by rw [h0]; ((try unfold Wire at *); omega)) (by rw [h0]; ((try unfold Wire at *); omega)), hBar_bits 0 (by ((try unfold Wire at *); omega))]
    have htag0_u8 : u8.basis (tagsE5.getD 0 0) = decide (far hE5 10 z ∧ farKey10 hE5 z = 0) := by
      rw [hu8_tags 0 (by decide), hmp.1]
      by_cases hf : far hE5 10 z
      · rw [decide_eq_true hf, Bool.true_and, hkeyk hf]
        simp only [hf, true_and, farKey10, TrueMiddleE5.key]
        by_cases hu : 2 ^ hE5 ≤ z.u <;> simp [hu, eq_comm]
      · simp [hf]
    have he6_u8 : u8.basis (e0E5 + 6) = uSel.basis (e0E5 + 6) :=
      (hu8_keep _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))).trans (hBar_keep _ (by ((try unfold Wire at *); omega)))
    have htr := (truth10 hE5 z small.1 sg).1
    have hmath := g3_math10 hE5 adjWE5 z sg small.1 (by ((try unfold Wire at *); omega))
      (HighBankSum.cross17 (TrueMiddleE5.d z)) (TrueMiddleE5.neg z)
    rw [hG3.2.1, hbm_u8, htag0_u8, hbk0_u8, he6_u8, hu6]
    rw [htr]
    by_cases hfk : far hE5 10 z ∧ farKey10 hE5 z = 0
    · have hk0 : (TrueMiddleE5.key z).val = 0 := by
        unfold TrueMiddleE5.key; have h2 := hfk.2; unfold farKey10 at h2; exact h2
      have hslot1 : slot.val - 1 = 0 := by simp [slot, hfk.1, hk0]
      rw [decide_eq_true hfk, Bool.true_and, hslot1, Nat.pow_zero, Nat.one_mul, hH_exact.1 hfk.1, if_pos hfk.1]
      simpa [decide_eq_true hfk, TrueMiddleE5.r] using hmath
    · rw [decide_eq_false hfk, Bool.false_and]
      simpa [decide_eq_false hfk, TrueMiddleE5.r] using hmath
  let n5 := n4g.drop (measurementCount (GateMirror.forward glueG3E5))
  have hKept := keptE5_run uG3 n5 (TrueMiddleE5.X z) k huG3_1613 (fun r hr => huG3_tags r (by ((try unfold Wire at *); omega))) huG3_a
    hX_bound hX_dead
  generalize huKept_def : run (GateMirror.forward keptE5) n5 uG3 = uKept at hKept
  let n6 := n5.drop (measurementCount (GateMirror.forward keptE5))
  have hKept_1614 : uKept.basis scrBE5 = false := by
    rw [hKept.2.2 scrBE5 (fun r hr => by ((try unfold Wire at *); omega)), huG3_keep scrBE5 (by ((try unfold Wire at *); omega)), hu8_keep scrBE5 (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)),
      hBar_keep scrBE5 (by ((try unfold Wire at *); omega)), hclr_out scrBE5 (fun _ _ => by ((try unfold Wire at *); omega)),
      href_out scrBE5 (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)), keptE scrBE5 (by ((try unfold Wire at *); omega)), c1614]
  let tKey := if enabled10 k then key10 k else 12
  have hColsRead : columnsRead columnsE5 uKept.basis (TrueMiddleE5.X z) H tKey 0 := by
    intro i hi; have hi12 : i < 12 := by simpa [columnsE5] using hi
    simp only [columnsE5, List.getElem_map, List.getElem_range, Nat.zero_add]
    constructor
    · rw [hKept.2.1 i hi12]; cases hen' : enabled10 k
      · simp only [tKey, hen', Bool.false_eq_true, if_false, Nat.testBit_mod_two_pow, decide_eq_true hi12, Bool.true_and]
      · simp only [tKey, hen', if_true]
    · have hbi := bankE5_cases (i := i) (by ((try unfold Wire at *); omega))
      rw [hKept.2.2 _ (fun r _ => by rcases hbi with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩ <;> (rw [e]; ((try unfold Wire at *); omega))),
        huG3_keep _ (by rcases hbi with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩ <;> (rw [e]; ((try unfold Wire at *); omega))),
        hu8_keep _ ((hmgeo.2.2.2 ⟨i, hi12⟩).1.symm) (by rcases hbi with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩ <;> (rw [e]; ((try unfold Wire at *); omega))),
        hBar_bits i (by ((try unfold Wire at *); omega))]
      by_cases hf : far hE5 10 z
      · have htK : tKey = (TrueMiddleE5.key z).val := by
          dsimp only [tKey]; rw [hmp.1, decide_eq_true hf, if_pos rfl, hkeyk hf]
        simp only [slot, if_pos hf, Nat.add_sub_cancel, htK]
      · rw [hH_exact.2 hf]; simp
  have hWord := HighBankReassemble.reassembleM scrBE5 columnsE5 uG3.basis uKept n6
    (TrueMiddleE5.X z) H tKey hmgeo.2.1 hmgeo.2.2.1
    (fun r hr w hw => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at hi; dsimp only at hw; split at hw
      · cases hw; have tr := tagsE5_rng i (by ((try unfold Wire at *); omega))
        exact hKept.2.2 (tagsE5.getD i 0) (fun t ht => by ((try unfold Wire at *); omega))
      · cases hw)
    hKept_1614 (scheduleE5_ok uG3.basis k (fun i hi => huG3_tags i (by ((try unfold Wire at *); omega)))) hColsRead
  have huJoin_eq : run (GateMirror.forward (keptE5 ++ wordGM scrBE5 columnsE5)) n5 uG3 =
      run (wordM scrBE5 columnsE5) n6 uKept := by
    rw [forward_app, run_append, run_take, forward_wordGM, huKept_def]
  generalize huJoin_def : run (GateMirror.forward (keptE5 ++ wordGM scrBE5 columnsE5)) n5 uG3 = uJoin at huJoin_eq
  rw [← huJoin_eq] at hWord
  have hJoin_out (q : Nat) (hq : ∀ r ∈ columnsE5, q ≠ r.shadow ∧ q ≠ r.tube) : uJoin.basis q = uG3.basis q :=
    (hWord.2.2 q hq).trans (hKept.2.2 q (fun i hi => (hq _ (List.mem_map.mpr ⟨i + 1, List.mem_range.mpr (by ((try unfold Wire at *); omega)), rfl⟩)).1))
  have hXlt : TrueMiddleE5.X z < 2 ^ 11 := inputTight10 hE5 z small.1
  have hJoin_live : ∀ i < wpE5 + 10, uJoin.basis (liveE5 i) = (TrueMiddleE5.F z).testBit i := by
    intro i hi
    have hbi := bankE5_cases hi
    have hcol_far : ∀ r ∈ columnsE5, 12 ≤ i → bankWE5 i ≠ r.shadow ∧ bankWE5 i ≠ r.tube := fun r hr h12 => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht
      rcases hbi with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩ <;>
        exact ⟨by dsimp only; rw [e]; ((try unfold Wire at *); omega), fun eq => by have := bankE5_inj hi (by ((try unfold Wire at *); omega)) eq; omega⟩
    by_cases hf : far hE5 10 z
    · have htK : tKey = (TrueMiddleE5.key z).val := by
        dsimp only [tKey]; rw [hmp.1, decide_eq_true hf, if_pos rfl, hkeyk hf]
      have hlaw := (far_result10 hE5 adjWE5 z (small.1 hf) hf odd adjTight).2
      change TrueMiddleE5.F z = 2 ^ (TrueMiddleE5.key z).val *
        HighBankAdjust.adjusted (high hE5 10 z) adjWE5
          (cross17 (TrueMiddleE5.d z)) (TrueMiddleE5.neg z) + TrueMiddleE5.X z % 2 ^ (TrueMiddleE5.key z).val at hlaw
      rw [← hH_exact.1 hf] at hlaw
      by_cases hi12 : i < 12
      · rw [liveE5_row ⟨i, hi12⟩, (hWord.2.1 i (by simp [columnsE5]; exact hi12)).1, htK, hlaw]
      · rw [liveE5, if_neg (by ((try unfold Wire at *); omega)), hJoin_out _ (fun r hr => hcol_far r hr (by ((try unfold Wire at *); omega))),
          huG3_keep _ (by rcases hbi with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩ <;> (rw [e]; ((try unfold Wire at *); omega))),
          hu8_keep _ (by rcases hbi with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩ <;> (rw [e]; ((try unfold Wire at *); omega)))
            (by rcases hbi with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩ <;> (rw [e]; ((try unfold Wire at *); omega))),
          hBar_bits i hi]; simp only [slot, if_pos hf, Nat.add_sub_cancel]; rw [hlaw]
        have zm := HighBankJoin.merged_bits (TrueMiddleE5.X z) H (TrueMiddleE5.key z).val i
        have ha : (TrueMiddleE5.X z % 2 ^ (TrueMiddleE5.key z).val).testBit i = false := by
          simp [zm.1, show (TrueMiddleE5.key z).val ≤ i by have := (TrueMiddleE5.key z).isLt; omega]
        simpa [ha] using zm.2
    · have htK : tKey = 12 := by dsimp only [tKey]; rw [hmp.1, decide_eq_false hf]; rfl
      have hXF : TrueMiddleE5.X z = TrueMiddleE5.F z := by
        unfold TrueMiddleE5.X TrueMiddleE5.F TrueMiddleE5.r; simp [Shadow.reduced, hf]
      by_cases hi12 : i < 12
      · rw [liveE5_row ⟨i, hi12⟩, (hWord.2.1 i (by simp [columnsE5]; exact hi12)).1,
          htK, hH_exact.2 hf, Nat.mul_zero, Nat.zero_add, Nat.mod_eq_of_lt (lt_trans hXlt (by decide)), hXF]
      · rw [liveE5, if_neg (by ((try unfold Wire at *); omega)), hJoin_out _ (fun r hr => hcol_far r hr (by ((try unfold Wire at *); omega))),
          huG3_keep _ (by rcases hbi with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩ <;> (rw [e]; ((try unfold Wire at *); omega))),
          hu8_keep _ (by rcases hbi with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩ <;> (rw [e]; ((try unfold Wire at *); omega)))
            (by rcases hbi with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩ <;> (rw [e]; ((try unfold Wire at *); omega))),
          hBar_bits i hi, hH_exact.2 hf, Nat.mul_zero, Nat.zero_testBit,
          Nat.testBit_lt_two_pow ((hXF ▸ hXlt).trans_le (Nat.pow_le_pow_right (by decide) (by ((try unfold Wire at *); omega))))]
  -- Step 7: `fix10E5`
  let n7 := n5.drop (measurementCount (GateMirror.forward (keptE5 ++ wordGM scrBE5 columnsE5)))
  have hsg10 := run_sign10E5 (e0E5 + 3) (e0E5 + 6) 1591 1592 scrAE5 n7 uJoin
    (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))
  rw [← fix10E5_fwd] at hsg10
  generalize hu10_def : run (GateMirror.forward fix10E5) n7 uJoin = u10 at hsg10
  have haway_col (q : Nat) (hq : (1556 ≤ q ∧ q ≤ 1592) ∨ q = (scrAE5 : Nat) ∨ e0E5 + 3 ≤ q ∨ q < 497) :
      ∀ r ∈ columnsE5, q ≠ r.shadow ∧ q ≠ r.tube := fun r hr => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht
    rcases bankE5_cases (i := t) (by ((try unfold Wire at *); omega)) with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩ <;> (dsimp only; rw [e]; ((try unfold Wire at *); omega))
  have hu10_eq : u10 = ⟨uJoin.phase, writeBit uJoin.basis scrAE5 false⟩ := by
    apply congrArg₂ State.mk hsg10.1; funext q
    by_cases eq : q = scrAE5
    · subst eq
      rw [hsg10.2.1, hJoin_out scrAE5 (haway_col scrAE5 (Or.inr (Or.inl rfl))),
        hJoin_out _ (haway_col _ (Or.inr (Or.inr (Or.inl (by ((try unfold Wire at *); omega)))))),
        hJoin_out _ (haway_col _ (Or.inr (Or.inr (Or.inl (by ((try unfold Wire at *); omega)))))),
        hJoin_out 1591 (haway_col 1591 (Or.inl (by ((try unfold Wire at *); omega)))), hJoin_out 1592 (haway_col 1592 (Or.inl (by ((try unfold Wire at *); omega)))),
        huG3_keep scrAE5 (by ((try unfold Wire at *); omega)), huG3_keep _ (by ((try unfold Wire at *); omega)),
        huG3_keep _ (by ((try unfold Wire at *); omega)), huG3_keep 1591 (by ((try unfold Wire at *); omega)), huG3_keep 1592 (by ((try unfold Wire at *); omega)),
        hu8_13, hu8_3, hu8_keep _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)), hu8_keep 1591 (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)),
        hu8_keep 1592 (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)),
        hBar_keep _ (by ((try unfold Wire at *); omega)), hBar_keep 1591 (by ((try unfold Wire at *); omega)), hBar_keep 1592 (by ((try unfold Wire at *); omega)), writeBit, Function.update_self]
      cases uSel.basis (e0E5 + 3) <;> cases uSel.basis (e0E5 + 6) <;>
        cases uSel.basis 1591 <;> cases uSel.basis 1592 <;> rfl
    · rw [hsg10.2.2 q eq]; simp [writeBit, eq]
  -- common frame back to `uSel` for wires away from bank/columns/scratch
  have hu10_sel (w : Nat) (hw : (1556 ≤ w ∧ w ≤ 1592) ∨ (e0E5 + 4 ≤ w ∧ w ≠ scrAE5) ∨ w < 497) :
      u10.basis w = uSel.basis w := by
    rw [hu10_eq]; simp only [writeBit, Function.update_of_ne (show (w : Nat) ≠ (scrAE5 : Nat) by ((try unfold Wire at *); omega))]
    rw [hJoin_out w (haway_col w (by ((try unfold Wire at *); omega))), huG3_keep w (by ((try unfold Wire at *); omega)), hu8_keep w (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)),
      hBar_keep w (by ((try unfold Wire at *); omega))]
  -- Step 8: retire
  let n8 := n7.drop (measurementCount (GateMirror.forward fix10E5))
  have h3_u10 : u10.basis (e0E5 + 3) = decide (far hE5 10 z) := by
    rw [hu10_eq]; simp only [writeBit, Function.update_of_ne (show (e0E5 + 3 : Nat) ≠ (scrAE5 : Nat) by ((try unfold Wire at *); omega))]
    rw [hJoin_out _ (haway_col _ (Or.inr (Or.inr (Or.inl (by ((try unfold Wire at *); omega)))))), huG3_keep _ (by ((try unfold Wire at *); omega)), hu8_3, hu3]
  have h4_u10 : u10.basis (e0E5 + 4) = (decide (far hE5 10 z) && decide (2 ^ hE5 ≤ z.u)) := by
    rw [hu10_sel _ (Or.inr (Or.inl ⟨by ((try unfold Wire at *); omega), by ((try unfold Wire at *); omega)⟩)), hclr_out _ (fun _ _ => by ((try unfold Wire at *); omega)),
      href_out _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)), keptE _ (by ((try unfold Wire at *); omega)), sideBit]
  have hhist_u10 : ∀ i < 10, u10.basis (sE5 + 16 + i) = en.basis (sE5 + 16 + i) := fun i hi => by
    rw [hu10_sel _ (Or.inr (Or.inr (by ((try unfold Wire at *); omega)))), hclr_out _ (fun _ _ => by ((try unfold Wire at *); omega)),
      href_out _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))]
  have h59_591 : ∀ q : Wire, 1559 ≤ q → q ≤ 1591 → u10.basis q = symE5 k en.basis q := fun q h1 h2 => by
    rw [hu10_sel _ (Or.inl ⟨by ((try unfold Wire at *); omega), by ((try unfold Wire at *); omega)⟩), hclr_out _ (fun _ _ => by ((try unfold Wire at *); omega)), href_sym _ ⟨by ((try unfold Wire at *); omega), by ((try unfold Wire at *); omega)⟩]
  have h1592_u10 : u10.basis 1592 = (u10.basis (e0E5 + 6) && u10.basis 1591) := by
    rw [hu10_sel 1592 (Or.inl (by ((try unfold Wire at *); omega))), hu10_sel _ (Or.inr (Or.inl ⟨by ((try unfold Wire at *); omega), by ((try unfold Wire at *); omega)⟩)),
      hu10_sel 1591 (Or.inl (by ((try unfold Wire at *); omega))), hu92]
  have hsw_u10 : right10 k = true → ∀ i < 10, i ≤ key10 k → u10.basis (swapsE5 i) = decide (i = key10 k) :=
    fun hr i hi hle => by
      have sw := swapsE5_at i hi
      rw [hu10_eq]; simp only [writeBit, Function.update_of_ne sw.1]
      rw [hJoin_out _ (fun r hr' => by
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr'; rw [List.mem_range] at ht
          exact ⟨sw.2.2.2.2.2.2.2.2.1 ⟨t, ht⟩, sw.2.2.2.2.2.2.2.2.2.2.1 ⟨t, by ((try unfold Wire at *); omega)⟩⟩),
        huG3_keep _ sw.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hu8_keep _ sw.1 sw.2.2.1,
        hBar.frame _ (fun t ht e => sw.2.2.2.2.2.2.2.2.2.2.1 ⟨t, by ((try unfold Wire at *); omega)⟩ e),
        hAdj_frame _ (fun hm => by
          obtain ⟨t, ht, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at ht
          exact sw.2.2.2.2.2.2.2.2.2.2.1 ⟨t, by ((try unfold Wire at *); omega)⟩ e.symm) sw.2.2.1,
        hclr_out _ (fun t ht => sw.2.2.2.2.2.2.2.2.1 ⟨t, by ((try unfold Wire at *); omega)⟩),
        href_out _ (fun h => sw.2.2.2.2.2.2.2.1 ⟨by ((try unfold Wire at *); omega), h.2⟩) sw.2.2.2.2.2.1 sw.2.2.2.2.2.2.1]
      exact hevE hr i hi hle
  have hRet := coreE5_retire z k en u10 n8 hmodeE hhist_u10 h1592_u10 h59_591 hsw_u10
    (h3_u10.trans ((keptE _ (by ((try unfold Wire at *); omega))).trans farBit).symm)
    (h4_u10.trans ((keptE _ (by ((try unfold Wire at *); omega))).trans sideBit).symm)
  generalize huFin_def : run (GateMirror.forward (leaveFix11E5 sE5 hE5 ++ leaveFix12E5 sE5 ++ lowSignE5)) n8 u10 = uFin
    at hRet
  have hcore_eq : run coreE5Prog m s = uFin := by
    rw [coreE5_split]; simp only [run_append, run_take, hen]
    change run _ n8 (run _ n7 (run _ n5 (run _ n4g (run _ n4 (run _ n3 (run _ n2 (run _ n1 en))))))) = uFin
    rw [huSel_def, huAdj_def, huBar_def, hu8_def, huG3_def, huJoin_def, hu10_def, huFin_def]
  have hfin_basis (q : Nat) : uFin.basis q = if 1559 ≤ q ∧ q ≤ 1592 then false else u10.basis q := by
    rw [hRet]
  have hout_frame : ∀ q : Nat, ¬ (1559 ≤ q ∧ q ≤ 1592) → q ≠ e0E5 + 6 → q ≠ e0E5 + 7 →
      q ≠ b0E5 - 1 → HighBankBarrel.outside bankWE5 (wpE5 + 10) q →
      (∀ r ∈ columnsE5, q ≠ r.shadow ∧ q ≠ r.tube) → uFin.basis q = en.basis q := by
    intro q hq h6 h7 hbm hbank hcol
    rw [hfin_basis q, if_neg hq]
    by_cases h13 : q = (scrAE5 : Nat)
    · subst h13; rw [hu10_eq]; simp only [writeBit, Function.update_self]
      exact ((keptE scrAE5 (by ((try unfold Wire at *); omega))).trans c1613).symm
    · rw [hu10_eq]; simp only [writeBit, Function.update_of_ne (show (q : Wire) ≠ scrAE5 from h13), hJoin_out q hcol,
        huG3_keep q hbm]
      by_cases h3 : q = e0E5 + 3
      · subst h3; rw [hu8_3, hclr_out _ (fun _ _ => by ((try unfold Wire at *); omega)), href_out _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))]
      · rw [hu8_keep q h13 h3, hBar.frame q (fun i hi e => hbank i (by ((try unfold Wire at *); omega)) e),
          hAdj_frame q (fun hm => by
            obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
            exact hbank i (by ((try unfold Wire at *); omega)) e.symm) h3,
          hclr_out q (fun i hi => (hcol _ (List.mem_map.mpr ⟨i, List.mem_range.mpr (by ((try unfold Wire at *); omega)), rfl⟩)).1),
          href_out q hq h6 h7]
  have hbank_out_easy : ∀ q : Nat, ((1556 ≤ q ∧ q ≤ 1558) ∨
      (b0E5 - 1 ≤ q ∧ q ≤ b0E5 + 10) ∨ (e0E5 + 3 ≤ q ∧ q ≤ e0E5 + 7)) →
      HighBankBarrel.outside bankWE5 (wpE5 + 10) q ∧
      (∀ r ∈ columnsE5, q ≠ r.shadow ∧ q ≠ r.tube) := fun q hq => by
    refine ⟨fun i hi e => ?_, fun r hr => ?_⟩
    · rcases bankE5_cases hi with ⟨_, ea⟩ | ⟨_, _, ea⟩ | ⟨_, ⟨_, ea⟩ | ⟨_, ea⟩⟩ <;> (rw [ea] at e; ((try unfold Wire at *); omega))
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht
      rcases bankE5_cases (i := t) (by ((try unfold Wire at *); omega)) with ⟨_, ea⟩ | ⟨_, _, ea⟩ | ⟨_, ⟨_, ea⟩ | ⟨_, ea⟩⟩ <;> (dsimp only; rw [ea]; ((try unfold Wire at *); omega))
  dsimp only; rw [hcore_eq]
  refine ⟨by rw [hRet, show u10.phase = uJoin.phase by rw [hu10_eq], hWord.1, hKept.1, hG3.1, hsg8.1, hBar.phase,
      hAdj.1, huSel_phase],
    ?_, ?_, fun q h1 h2 => by rw [hfin_basis q, if_pos ⟨h1, h2⟩],
    by rw [hfin_basis _, if_neg (by ((try unfold Wire at *); omega))]; exact h3_u10,
    by rw [hfin_basis _, if_neg (by ((try unfold Wire at *); omega))]; exact h4_u10,
    hout_frame _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (hbank_out_easy _ (by ((try unfold Wire at *); omega))).1 (hbank_out_easy _ (by ((try unfold Wire at *); omega))).2,
    ?_, ?_,
    hout_frame 1556 (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (hbank_out_easy 1556 (by ((try unfold Wire at *); omega))).1
      (hbank_out_easy 1556 (by ((try unfold Wire at *); omega))).2,
    (hout_frame 1557 (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (hbank_out_easy 1557 (by ((try unfold Wire at *); omega))).1
      (hbank_out_easy 1557 (by ((try unfold Wire at *); omega))).2).trans front.2.2.2.2.1.1,
    (hout_frame 1558 (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (hbank_out_easy 1558 (by ((try unfold Wire at *); omega))).1
      (hbank_out_easy 1558 (by ((try unfold Wire at *); omega))).2).trans front.2.2.2.2.1.2,
    by rw [hfin_basis _, if_neg (by ((try unfold Wire at *); omega)), hu10_eq]
       simp only [writeBit, Function.update_of_ne (show (b0E5 - 1 : Wire) ≠ scrAE5 by ((try unfold Wire at *); omega))]
       rw [hJoin_out _ (hbank_out_easy _ (by ((try unfold Wire at *); omega))).2]; exact huG3_bm1,
    ?_, hout_frame⟩
  · intro i hi
    have hlv : ¬ (1559 ≤ (liveE5 i : Nat) ∧ (liveE5 i : Nat) ≤ 1592) ∧ liveE5 i ≠ scrAE5 := by
      unfold liveE5; split
      · ((try unfold Wire at *); omega)
      · rcases bankE5_cases hi with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩ <;> (rw [e]; ((try unfold Wire at *); omega))
    rw [hfin_basis _, if_neg hlv.1, hu10_eq]; simp only [writeBit, Function.update_of_ne hlv.2]; exact hJoin_live i hi
  · intro i
    have hfr : ¬ (1559 ≤ ((columnsE5[i.val]'(by simp [columnsE5])).free : Nat) ∧
        ((columnsE5[i.val]'(by simp [columnsE5])).free : Nat) ≤ 1592) ∧
        (columnsE5[i.val]'(by simp [columnsE5])).free ≠ scrAE5 := by
      simp only [columnsE5, List.getElem_map, List.getElem_range, Column.free]
      split
      · rcases bankE5_cases (i := i.val) (by ((try unfold Wire at *); omega)) with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, ⟨_, e⟩ | ⟨_, e⟩⟩ <;> (rw [e]; ((try unfold Wire at *); omega))
      · ((try unfold Wire at *); omega)
    rw [hfin_basis _, if_neg hfr.1, hu10_eq]; simp only [writeBit, Function.update_of_ne hfr.2]
    exact (hWord.2.1 i.val (by simp [columnsE5])).2
  · rw [hfin_basis _, if_neg (by ((try unfold Wire at *); omega)), hu10_sel _ (Or.inr (Or.inl ⟨by ((try unfold Wire at *); omega), by ((try unfold Wire at *); omega)⟩)), hu6]
    by_cases hf : far hE5 10 z <;> simp [hf, HighBankSum.crossBit]
  · rw [hfin_basis _, if_neg (by ((try unfold Wire at *); omega)), hu10_sel _ (Or.inr (Or.inl ⟨by ((try unfold Wire at *); omega), by ((try unfold Wire at *); omega)⟩)), hu7]
  · rw [regValue_zero]; intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rw [hout_frame _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (hbank_out_easy _ (by ((try unfold Wire at *); omega))).1
      (hbank_out_easy _ (by ((try unfold Wire at *); omega))).2]
    exact (regValue_zero _ _).mp front.2.1 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)

-- ---- P1m: (internal note) ----
/-! ### P1m for P1c / P1a: the barrel's inputs after `beforeE5` (Steps 1-4 of `coreE5_result`), for B2's
`barrelE5_roundtrip`. Goes after `coreE5_result` in P1c's body (uses its `((try unfold Wire at *); omega)` macro and §1-§3 helpers).
Generated by (internal note) from P1c_body.lean. -/

private theorem beforeE5_split :
    GateMirror.forward beforeE5 =
      GateMirror.forward entryLeaveE5 ++ (GateMirror.forward selPrefixE5 ++ GateMirror.forward leaveAdjustE5) := by
  unfold beforeE5 entryLeaveE5 selPrefixE5; simp only [forward_app, List.append_assoc]

attribute [local irreducible] run SkywalkNat.step barrelE5 coreE5Prog LeaveSelector.sim
  entryLeaveE5 selPrefixE5 leaveAdjustE5 fix8E5 glueG3E5 keptE5 wordGM
  fix10E5 leaveFix11E5 leaveFix12E5 lowSignE5 in
private theorem beforeE5_barrelInputs_tape (s : State) (m : List Bool) (z : SkywalkNat.State)
    (G sg : Bool) (small : Small10 hE5 z) (odd : z.v % 2 = 1)
    (adjTight : high hE5 10 z + 1 < 2 ^ adjWE5)
    (fit : TrueMiddleE5.F z < 2 ^ liveWE5)
    (ready : onRailsE5 10 (SkywalkRails.encode G sg
      (step^[10] (TrueMiddleE5.r z)).u (step^[10] (TrueMiddleE5.r z)).v) s.basis)
    (fresh : s.basis (e0E5 + 5) = false)
    (scratch : ∀ q ∈ 1556 :: 1557 :: 1558 :: fullCE5, s.basis q = false)
    (temp : ∀ p ∈ longPairsE5, s.basis p.2 = false)
    (clean : ∀ q ∈ carriesE5, s.basis q = false)
    (c1613 : s.basis scrAE5 = false) (c1614 : s.basis scrBE5 = false)
    (crtScratch : ∀ k < 10, s.basis (poolWE5 (12 + k)) = false)
    (padding : ∀ i, adjWE5 ≤ i → i < wpE5 + 10 → s.basis (bankWE5 i) = false)
    (bank : regValue ysE5 s.basis = if far hE5 10 z then high hE5 10 z else 0)
    (zero : ∀ q ∈ watchedE5, s.basis q = false)
    (par : oddReadE5 s.basis = oddBits (letters 10 (TrueMiddleE5.r z)))
    (farBit : s.basis (e0E5 + 3) = decide (far hE5 10 z))
    (sideBit : s.basis (e0E5 + 4) = (decide (far hE5 10 z) && decide (2 ^ hE5 ≤ z.u)))
    (events : right10 (actualMode10 hE5 z) = true →
      ∀ i < 10, i ≤ key10 (actualMode10 hE5 z) → s.basis (swapsE5 i) = decide (i = key10 (actualMode10 hE5 z)))
    (flag : (s.basis (e0E5 + 4) ^^ (s.basis (e0E5 + 3) && s.basis (swapsE5 0))) =
      decide (Shadow.far hE5 10 z ∧ farKey10 hE5 z = 0)) :
    let uB := run (GateMirror.forward beforeE5) m s
    let k := actualMode10 hE5 z
    let slot : Fin 17 := if enabled10 k then ⟨key10 k + 1, by have := key10_le k; omega⟩ else 0
    let H := regValue ysE5 uB.basis
    uB.phase = s.phase ∧
    H < 2 ^ (liveWE5 - (slot.val - 1)) ∧
    HighBankBarrel.holds bankWE5 liveWE5 (H <<< CRTBarrel.entryShift false slot.val) uB ∧
    (∀ r < 16, uB.basis (tagsE5.getD r 0) = decide (slot.val = r + 1)) ∧
    (∀ r < 10, uB.basis (poolWE5 (12 + r)) = false) := by
  obtain ⟨hs, hh, he0, ha0, hb0, hwp, hadj, hlw, hlo, hsA, hsB, hbt⟩ := geomCutE5
  have hmgeo := coreE5_middle_geo
  have hxf := selE5_extra_facts
  -- Step 1: entry
  have front := entryE5_core s m z G sg small ready fresh scratch temp
    (Shadow.far hE5 10 z ∧ farKey10 hE5 z = 0) (glueBoundE5 z sg small) flag
  generalize hen : run (GateMirror.forward entryLeaveE5) m s = en at front
  dsimp only at front
  let n1 := m.drop (measurementCount (GateMirror.forward entryLeaveE5))
  have keptE (q : Nat) (ok : ¬ ((a0E5 - 1 ≤ q ∧ q ≤ a0E5 + 10) ∨ (b0E5 - 1 ≤ q ∧ q ≤ b0E5 + 10) ∨
      (sE5 + 16 ≤ q ∧ q ≤ sE5 + 25) ∨ (1556 ≤ q ∧ q ≤ 1566) ∨ q = e0E5 + 5)) :
      en.basis q = s.basis q := hen ▸ entryE5_keep q ok s m
  have parE : parityBitsE5 selPortsE5 en.basis = oddBits (letters 10 (TrueMiddleE5.r z)) := by
    rw [← hen]; exact (entryE5_parity s m).trans par
  have hX_en : ∀ (i : Nat), i < 12 → en.basis (a0E5 - 1 + i) = (TrueMiddleE5.X z).testBit i := by
    intro i hi
    exact front.2.2.2.2.2.1 i hi
  -- Step 2: selector prefix
  have hmp := actualMode10_props hE5 z
  dsimp only at hmp
  have htc := trueControlsE5 z small odd adjTight en.basis (fun i hi => hX_en i (by ((try unfold Wire at *); omega))) parE
  dsimp only at htc
  set k := actualMode10 hE5 z with hkdef
  have hmodeE : k = farMode10 (en.basis (e0E5 + 3)) (en.basis (e0E5 + 4)) z.u := by
    rw [keptE _ (by ((try unfold Wire at *); omega)), keptE _ (by ((try unfold Wire at *); omega)), farBit, sideBit, hkdef]
    by_cases hf : far hE5 10 z <;> by_cases hu : 2 ^ hE5 ≤ z.u <;>
      simp [actualMode10, farMode10, hf, hu]
  have hzeroE : ∀ q ∈ watchedE5, en.basis q = false := by
    intro q hq; simp only [watchedE5, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_range'_1] at hq
    rcases hq with (rfl | rfl) | ⟨lo, hi⟩
    · exact (keptE _ (by ((try unfold Wire at *); omega))).trans (zero _ (by simp [watchedE5]))
    · exact (keptE _ (by ((try unfold Wire at *); omega))).trans (zero _ (by simp [watchedE5]))
    · by_cases h66 : (q : Nat) ≤ 1566
      · exact (front.2.2.2.2.2.2 q (by
          simp only [List.mem_cons, fullME5, List.mem_map, List.mem_range, not_or, not_exists, not_and]
          exact ⟨by ((try unfold Wire at *); omega), by ((try unfold Wire at *); omega), by ((try unfold Wire at *); omega), fun i hi e => by ((try unfold Wire at *); omega)⟩)
          (Or.inr (by ((try unfold Wire at *); omega))) (by ((try unfold Wire at *); omega)) (fun hm => by
            obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hm; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
            rw [List.mem_range] at hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
            rcases hq' with e | e <;> ((try unfold Wire at *); omega))).trans
          (zero q (by simp only [watchedE5, List.mem_append, List.mem_range'_1]; right; ((try unfold Wire at *); omega)))
      · exact (keptE q (by ((try unfold Wire at *); omega))).trans
          (zero q (by simp only [watchedE5, List.mem_append, List.mem_range'_1]; right; ((try unfold Wire at *); omega)))
  have hevE : right10 k = true → ∀ i < 10, i ≤ key10 k → en.basis (swapsE5 i) = decide (i = key10 k) :=
    fun hr i hi hle => by
      have sw := swapsE5_at i hi
      have h8 := sw.2.2.2.2.2.2.2.1
      have h9 := sw.2.2.2.2.2.2.2.2.1
      have h10 := sw.2.2.2.2.2.2.2.2.2.1
      have h13 := sw.2.2.2.2.2.2.2.2.2.2.2.2.1
      have h5 := sw.2.2.2.2.1
      rw [keptE _ (by
        intro hc
        rcases hc with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ | c
        · exact h9 ⟨swapsE5 i - (a0E5 - 1), by ((try unfold Wire at *); omega)⟩ (by simp only; ((try unfold Wire at *); omega))
        · exact h10 ⟨swapsE5 i - (b0E5 - 1), by ((try unfold Wire at *); omega)⟩ (by simp only; ((try unfold Wire at *); omega))
        · exact h13 ⟨c1, c2⟩
        · exact h8 ⟨c1, by ((try unfold Wire at *); omega)⟩
        · exact h5 c)]
      exact events hr i hi hle
  have huSel := selPrefixE5_run en n1 z.u k hmodeE hzeroE hevE
  dsimp only at huSel
  generalize huSel_def : run (GateMirror.forward selPrefixE5) n1 en = uSel at huSel
  let ref : State := ⟨en.phase, fun q => if q ∈ List.range' 1559 34 ∨ q = e0E5 + 6 ∨ q = e0E5 + 7
      then (if q = e0E5 + 6 then symE5 k en.basis 300
            else if q = e0E5 + 7 then symE5 k en.basis 301
            else symE5 k en.basis q)
      else en.basis q⟩
  have hclr_out (q : Nat) (hq : ∀ (i : Nat), i < 11 → q ≠ a0E5 - 1 + i) : uSel.basis q = ref.basis q := by
    rw [huSel]
    have aux : ∀ (rs : List MoveChain.Row) (st : State), (∀ r ∈ rs, q ≠ r.2) →
        (MoveChain.clrAll (e0E5 + 6) rs st).basis q = st.basis q := by
      intro rs; induction rs with | nil => intro _ _; rfl | cons r rs ih =>
        intro st h; exact (ih _ (fun r' hr' => h r' (List.mem_cons_of_mem _ hr'))).trans
          (MoveChain.wb_other _ _ _ _ (h r List.mem_cons_self))
    exact aux _ _ (fun r hr => by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at hi; exact hq i hi)
  have href_def : ∀ q, ref.basis q = if q ∈ List.range' 1559 34 ∨ q = e0E5 + 6 ∨ q = e0E5 + 7
      then (if q = e0E5 + 6 then symE5 k en.basis 300
            else if q = e0E5 + 7 then symE5 k en.basis 301
            else symE5 k en.basis q)
      else en.basis q := fun q => rfl
  have href_out (q : Nat) (h1 : ¬ (1559 ≤ q ∧ q ≤ 1592)) (h6 : q ≠ e0E5 + 6) (h7 : q ≠ e0E5 + 7) :
      ref.basis q = en.basis q := by
    rw [href_def, if_neg (by simp only [List.mem_range'_1]; ((try unfold Wire at *); omega))]
  have href_sym (q : Nat) (h1 : 1559 ≤ q ∧ q ≤ 1592) : ref.basis q = symE5 k en.basis q := by
    rw [href_def, if_pos (Or.inl (by simp only [List.mem_range'_1]; ((try unfold Wire at *); omega))), if_neg (by ((try unfold Wire at *); omega)), if_neg (by ((try unfold Wire at *); omega))]
  have href_6 : ref.basis (e0E5 + 6) = symE5 k en.basis 300 := by
    rw [href_def, if_pos (Or.inr (Or.inl rfl)), if_pos rfl]
  have href_7 : ref.basis (e0E5 + 7) = symE5 k en.basis 301 := by
    rw [href_def, if_pos (Or.inr (Or.inr rfl)), if_neg (by ((try unfold Wire at *); omega)), if_pos rfl]
  have href_tag (r : Nat) (hr : r < 16) : ref.basis (tagsE5.getD r 0) = (enabled10 k && decide (r = key10 k)) := by
    have tr := tagsE5_rng r hr
    rw [href_sym _ ⟨by ((try unfold Wire at *); omega), by ((try unfold Wire at *); omega)⟩]
    unfold symE5
    rw [show tagsE5.getD r 0 = tagsP10.getD r 0 from rfl, (selector10_certs k).1 ⟨r, hr⟩]; rfl
  have huSel_phase : uSel.phase = s.phase := by
    rw [huSel]; have aux : ∀ (rs : List MoveChain.Row) (st : State),
        (MoveChain.clrAll (e0E5 + 6) rs st).phase = st.phase := by
      intro rs; induction rs with | nil => intro _; rfl | cons _ _ ih => intro st; exact ih _
    exact (aux _ _).trans front.1
  have hu3 : uSel.basis (e0E5 + 3) = decide (far hE5 10 z) := by
    rw [hclr_out _ (fun i _ => by ((try unfold Wire at *); omega)), href_out _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)), keptE _ (by ((try unfold Wire at *); omega)), farBit]
  have hu6 : uSel.basis (e0E5 + 6) = if far hE5 10 z then !cross17 (TrueMiddleE5.d z) else false := by
    rw [hclr_out _ (fun i _ => by ((try unfold Wire at *); omega)), href_6]; exact htc.1
  have hu7 : uSel.basis (e0E5 + 7) = nearby10 k := by
    rw [hclr_out _ (fun i _ => by ((try unfold Wire at *); omega)), href_7]; exact htc.2.2.2
  have hu91 : uSel.basis 1591 = symE5 k en.basis 1591 := by
    rw [hclr_out _ (fun i _ => by ((try unfold Wire at *); omega)), href_sym _ ⟨by ((try unfold Wire at *); omega), by ((try unfold Wire at *); omega)⟩]
  have hu92 : uSel.basis 1592 = (uSel.basis (e0E5 + 6) && uSel.basis 1591) := by
    rw [hclr_out _ (fun i _ => by ((try unfold Wire at *); omega)), href_sym _ ⟨by ((try unfold Wire at *); omega), by ((try unfold Wire at *); omega)⟩, htc.2.1, hu91,
      hclr_out _ (fun i _ => by ((try unfold Wire at *); omega)), href_6]
  have href_6v : ref.basis (e0E5 + 6) = if enabled10 k then (TrueMiddleE5.X z).testBit (key10 k) else false := by
    rw [href_6]; unfold symE5
    have hc := (selector10_certs k).2.2.1
    rw [show (canonPorts.crossing : Wire) = 300 from rfl] at hc
    rw [hc]; unfold crossing10
    cases hen' : enabled10 k
    · rfl
    · simp only [↓reduceIte, Expr.read, canonPorts]
      have hkl := key10_le k
      have hσ : σE5 (200 + key10 k) = a0E5 - 1 + key10 k := by
        unfold σE5; unfold Wire; rw [if_neg (by ((try unfold Wire at *); omega)), if_pos (by ((try unfold Wire at *); omega))]; omega
      rw [hσ]; exact hX_en (key10 k) (by ((try unfold Wire at *); omega))
  have hclr_a : ∀ (i : Nat), i < 12 → uSel.basis (a0E5 - 1 + i) =
      if enabled10 k && decide (i = key10 k) then false else (TrueMiddleE5.X z).testBit i := by
    intro i hi
    rw [huSel, clrAllE5_basis_at (e0E5 + 6) (a0E5 - 1 + i) _ _ hxf.2.1 hxf.2.2.1]
    have href_a : ref.basis (a0E5 - 1 + i) = (TrueMiddleE5.X z).testBit i :=
      (href_out _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))).trans (hX_en i hi)
    by_cases hi11 : i < 11
    · have hfind : moveRowsE5.find? (fun r => decide (r.2 = a0E5 - 1 + i)) =
          some (tagsE5.getD i 0, a0E5 - 1 + i) := by
        have hmem : (tagsE5.getD i 0, a0E5 - 1 + i) ∈ moveRowsE5 :=
          List.mem_map.mpr ⟨i, List.mem_range.mpr hi11, rfl⟩
        cases hf : moveRowsE5.find? (fun r => decide (r.2 = a0E5 - 1 + i)) with
        | none => have := (List.find?_eq_none.mp hf) _ hmem; simp at this
        | some r' =>
          have hr' := List.mem_of_find?_eq_some hf
          have heq' : r'.2 = a0E5 - 1 + i :=
            of_decide_eq_true (List.find?_some (p := fun r : MoveChain.Row => decide (r.2 = a0E5 - 1 + i)) hf)
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr'; rw [List.mem_range] at ht
          have : t = i := by dsimp only at heq'; ((try unfold Wire at *); omega)
          subst this; rfl
      rw [hfind]; dsimp only
      change (ref.basis (a0E5 - 1 + i) ^^ (ref.basis (tagsE5.getD i 0) && ref.basis (e0E5 + 6))) = _
      rw [href_a, href_tag i (by ((try unfold Wire at *); omega)), href_6v]
      cases hen' : enabled10 k <;> by_cases hik : i = key10 k <;> simp [hik]
    · have hnone : moveRowsE5.find? (fun r => decide (r.2 = a0E5 - 1 + i)) = none := by
        rw [List.find?_eq_none]; intro r hr; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht
        simp only [decide_eq_true_eq]; ((try unfold Wire at *); omega)
      rw [hnone]; dsimp only
      change ref.basis (a0E5 - 1 + i) = _
      rw [href_a]
      have hne : i ≠ key10 k := by have := key10_le k; omega
      simp [hne]
  -- Step 3: `leaveAdjustE5`
  let n2 := n1.drop (measurementCount (GateMirror.forward selPrefixE5))
  let uPre : State := ⟨uSel.phase, writeBit uSel.basis (e0E5 + 3)
    (uSel.basis (e0E5 + 3) ^^ uSel.basis (e0E5 + 6))⟩
  have hPre_q (q : Nat) (hq : q ≠ e0E5 + 3) : uPre.basis q = uSel.basis q := by simp [uPre, writeBit, hq]
  have hbank_uPre : regValue ysE5 uPre.basis = regValue ysE5 s.basis := by
    rw [regValue_eq_iff]; intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rcases bankE5_cases (i := i) (by ((try unfold Wire at *); omega)) with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩
    · rw [e, hPre_q _ (by ((try unfold Wire at *); omega)), hclr_out _ (fun _ _ => by ((try unfold Wire at *); omega)),
        href_out _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))]; exact keptE _ (by ((try unfold Wire at *); omega))
    · rw [e, hPre_q _ (by ((try unfold Wire at *); omega)), hclr_out _ (fun _ _ => by ((try unfold Wire at *); omega)),
        href_out _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))]; exact keptE _ (by ((try unfold Wire at *); omega))
    · omega
  have hclean_uPre : ∀ q ∈ carriesE5, uPre.basis q = false := by
    intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rcases poolE5_cases i with ⟨_, e⟩ | ⟨_, _, e⟩ | ⟨_, e⟩ <;>
    · rw [e, hPre_q _ (by ((try unfold Wire at *); omega)), hclr_out _ (fun _ _ => by ((try unfold Wire at *); omega)), href_out _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))]
      exact (keptE _ (by ((try unfold Wire at *); omega))).trans (clean _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, e⟩))
  have habs_91 : (1591 : Wire) ∉ ysE5 := by
    intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
    rcases bankE5_cases (i := i) (by ((try unfold Wire at *); omega)) with ⟨_, ea⟩ | ⟨_, _, ea⟩ | ⟨_, ⟨_, ea⟩ | ⟨_, ea⟩⟩ <;> (rw [ea] at e; ((try unfold Wire at *); omega))
  have hAdj := HighBankAdjust.correct ysE5 carriesE5 (e0E5 + 3) 1591
    hmgeo.1 habs_91 hxf.2.2.2.2 uPre n2 hclean_uPre
  have huAdj_eq : run (GateMirror.forward leaveAdjustE5) n2 uSel =
      run (HighBankAdjust.adjust ysE5 carriesE5 (e0E5 + 3) 1591) n2 uPre := by
    rw [leaveAdjustE5_fwd, run_append, run_take, run_cxE5, mc_cxE5]; rfl
  generalize huAdj_def : run (GateMirror.forward leaveAdjustE5) n2 uSel = uAdj at huAdj_eq
  rw [← huAdj_eq] at hAdj
  let H := HighBankAdjust.adjusted (regValue ysE5 s.basis) adjWE5
    (uSel.basis (e0E5 + 3) ^^ uSel.basis (e0E5 + 6)) (uSel.basis 1591)
  have hH_val : regValue ysE5 uAdj.basis = H := by
    have h := hAdj.2.2; rw [hxf.2.2.2.1, hbank_uPre] at h
    rw [show uPre.basis (e0E5 + 3) = (uSel.basis (e0E5 + 3) ^^ uSel.basis (e0E5 + 6)) by simp [uPre, writeBit],
      hPre_q 1591 (by ((try unfold Wire at *); omega))] at h; exact h
  have hAdj_frame (q : Nat) (hq : q ∉ ysE5) (hq3 : q ≠ e0E5 + 3) : uAdj.basis q = uSel.basis q :=
    (hAdj.2.1 q hq).trans (hPre_q q hq3)
  have hnotYs : ∀ q : Nat, (q < 830 ∨ (858 ≤ q ∧ q < 1600) ∨ 1603 ≤ q) → q ∉ ysE5 := by
    intro q hq hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi
    rcases bankE5_cases (i := i) (by ((try unfold Wire at *); omega)) with ⟨_, ea⟩ | ⟨_, _, ea⟩ | ⟨_, ⟨_, ea⟩ | ⟨_, ea⟩⟩ <;> (rw [ea] at e; ((try unfold Wire at *); omega))
  have hH_exact : (far hE5 10 z →
        H = HighBankAdjust.adjusted (high hE5 10 z) adjWE5 (cross17 (TrueMiddleE5.d z)) (TrueMiddleE5.neg z)) ∧
      (¬ far hE5 10 z → H = 0) := by
    constructor
    · intro hf
      simp only [H, bank, hu3, hu6, hu91, if_pos hf, decide_eq_true hf, Bool.true_xor, Bool.not_not,
        htc.2.2.1 hf, TrueMiddleE5.neg]
      exact (HighBankSum.adjusted_gate (high hE5 10 z) adjWE5 (cross17 (TrueMiddleE5.d z))
        (!(decide (2 ^ hE5 ≤ z.u)) && IntegerHigh.negative (oddBits (letters 10 (TrueMiddleE5.r z))))
        (Nat.lt_of_succ_lt adjTight)).symm
    · intro hnf; simp only [H, bank, if_neg hnf, hu3, decide_eq_false hnf, hu6, Bool.false_xor]
      unfold HighBankAdjust.adjusted; cases uSel.basis 1591 <;> simp
  -- Step 4: `barrelE5 false`
  let slot : Fin 17 := if enabled10 k then ⟨key10 k + 1, by have := key10_le k; omega⟩ else 0
  have hkeyk : far hE5 10 z → key10 k = (TrueMiddleE5.key z).val := by
    intro hf; rw [hmp.2.1 hf]; unfold TrueMiddleE5.key place10; rfl
  have hH_narrow : H < 2 ^ (liveWE5 - (slot.val - 1)) := by
    by_cases hf : far hE5 10 z
    · have hen' : enabled10 k = true := hmp.1.trans (decide_eq_true hf)
      have hsv : slot.val = (TrueMiddleE5.key z).val + 1 := by
        simp only [slot, hen', if_true]; rw [hkeyk hf]
      rw [hsv, Nat.add_sub_cancel]
      have hlaw := (far_result10 hE5 adjWE5 z (small.1 hf) hf odd adjTight).2
      change TrueMiddleE5.F z = 2 ^ (TrueMiddleE5.key z).val *
        HighBankAdjust.adjusted (high hE5 10 z) adjWE5
          (cross17 (TrueMiddleE5.d z)) (TrueMiddleE5.neg z) + TrueMiddleE5.X z % 2 ^ (TrueMiddleE5.key z).val at hlaw
      rw [← hH_exact.1 hf] at hlaw
      have hkl : (TrueMiddleE5.key z).val ≤ liveWE5 := by have := (TrueMiddleE5.key z).isLt; omega
      have hmul : 2 ^ (TrueMiddleE5.key z).val * H <
          2 ^ (TrueMiddleE5.key z).val * 2 ^ (liveWE5 - (TrueMiddleE5.key z).val) := by
        rw [← Nat.pow_add, Nat.add_sub_cancel' hkl]; exact lt_of_le_of_lt (by rw [hlaw]; exact Nat.le_add_right _ _) fit
      exact Nat.lt_of_mul_lt_mul_left hmul
    · rw [hH_exact.2 hf]; exact Nat.two_pow_pos _
  have hH_lt : H < 2 ^ adjWE5 := by
    rw [← hH_val, ← hxf.2.2.2.1]; exact regValue_lt _ _
  have hBar_in : HighBankBarrel.holds bankWE5 liveWE5 (H <<< CRTBarrel.entryShift false slot.val) uAdj := by
    intro i hi; simp only [CRTBarrel.entryShift, Bool.false_eq_true, if_false, Nat.shiftLeft_zero]
    have hget : ysE5.getD i 0 = bankWE5 i := by simp [ysE5, List.getD_eq_getElem?_getD, show i < adjWE5 by ((try unfold Wire at *); omega)]
    rw [← hget, ← hH_val]; exact HighBankAdjust.bit_read ysE5 i uAdj.basis (by simp [ysE5]; omega)
  have hBar_tags : ∀ r < 16, uAdj.basis (tagsE5.getD r 0) = decide (slot.val = r + 1) := by
    intro r hr
    have tr : 1560 ≤ (tagsE5.getD r 0 : Nat) ∧ (tagsE5.getD r 0 : Nat) ≤ 1584 := hxf.1 ⟨r, hr⟩
    rw [hAdj_frame _ (hnotYs _ (Or.inr (Or.inl ⟨by ((try unfold Wire at *); omega), by ((try unfold Wire at *); omega)⟩))) (by ((try unfold Wire at *); omega)),
      hclr_out _ (fun i hi => by ((try unfold Wire at *); omega)), href_tag r hr]
    by_cases hf : far hE5 10 z
    · have hen' : enabled10 k = true := hmp.1.trans (decide_eq_true hf)
      rw [hen', Bool.true_and]
      simp only [slot, hen', if_true]
      exact decide_eq_decide.mpr (by ((try unfold Wire at *); omega))
    · have hen' : enabled10 k = false := hmp.1.trans (decide_eq_false hf)
      rw [hen', Bool.false_and]
      simp [slot, hen']
  have hBar_scr : ∀ r < 10, uAdj.basis (poolWE5 (12 + r)) = false := by
    intro r hr
    rcases poolE5_cases (12 + r) with ⟨_, ep⟩ | ⟨_, _, ep⟩ | ⟨_, ep⟩
    · omega
    · omega
    · rw [ep, hAdj_frame _ (hnotYs _ (by ((try unfold Wire at *); omega))) (by ((try unfold Wire at *); omega)), hclr_out _ (fun _ _ => by ((try unfold Wire at *); omega)),
        href_out _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))]
      exact (keptE _ (by ((try unfold Wire at *); omega))).trans (ep ▸ crtScratch r hr)
  have huB : run (GateMirror.forward beforeE5) m s = uAdj := by
    rw [beforeE5_split]; simp only [run_append, run_take, hen]
    change run _ n2 (run _ n1 en) = uAdj
    rw [huSel_def, huAdj_def]
  have hphA : uAdj.phase = s.phase := hAdj.1.trans huSel_phase
  dsimp only
  rw [huB, hH_val]
  exact ⟨hphA, hH_narrow, hBar_in, hBar_tags, hBar_scr⟩

theorem beforeE5_barrelInputs (s : State) (m : List Bool) (z : SkywalkNat.State)
    (G sg : Bool) (small : Small10 hE5 z) (odd : z.v % 2 = 1)
    (adjTight : high hE5 10 z + 1 < 2 ^ adjWE5)
    (fit : TrueMiddleE5.F z < 2 ^ liveWE5)
    (ready : onRailsE5 10 (SkywalkRails.encode G sg
      (step^[10] (TrueMiddleE5.r z)).u (step^[10] (TrueMiddleE5.r z)).v) s.basis)
    (fresh : s.basis (e0E5 + 5) = false)
    (scratch : ∀ q ∈ 1556 :: 1557 :: 1558 :: fullCE5, s.basis q = false)
    (temp : ∀ p ∈ longPairsE5, s.basis p.2 = false)
    (clean : ∀ q ∈ carriesE5, s.basis q = false)
    (c1613 : s.basis scrAE5 = false) (c1614 : s.basis scrBE5 = false)
    (crtScratch : ∀ k < 10, s.basis (poolWE5 (12 + k)) = false)
    (padding : ∀ i, adjWE5 ≤ i → i < wpE5 + 10 → s.basis (bankWE5 i) = false)
    (bank : regValue ysE5 s.basis = if far hE5 10 z then high hE5 10 z else 0)
    (zero : ∀ q ∈ watchedE5, s.basis q = false)
    (par : oddReadE5 s.basis = oddBits (letters 10 (TrueMiddleE5.r z)))
    (farBit : s.basis (e0E5 + 3) = decide (far hE5 10 z))
    (sideBit : s.basis (e0E5 + 4) = (decide (far hE5 10 z) && decide (2 ^ hE5 ≤ z.u)))
    (events : right10 (actualMode10 hE5 z) = true →
      ∀ i < 10, i ≤ key10 (actualMode10 hE5 z) → s.basis (swapsE5 i) = decide (i = key10 (actualMode10 hE5 z)))
    (flag : (s.basis (e0E5 + 4) ^^ (s.basis (e0E5 + 3) && s.basis (swapsE5 0))) =
      decide (Shadow.far hE5 10 z ∧ farKey10 hE5 z = 0)) :
    let uB := run (GateMirror.forward beforeE5) m s
    let k := actualMode10 hE5 z
    let slot : Fin 17 := if enabled10 k then ⟨key10 k + 1, by have := key10_le k; omega⟩ else 0
    let H := regValue ysE5 uB.basis
    (∀ t, (run (GateMirror.forward beforeE5) t s).phase = s.phase) ∧
    H < 2 ^ (liveWE5 - (slot.val - 1)) ∧
    HighBankBarrel.holds bankWE5 liveWE5 (H <<< CRTBarrel.entryShift false slot.val) uB ∧
    (∀ r < 16, uB.basis (tagsE5.getD r 0) = decide (slot.val = r + 1)) ∧
    (∀ r < 10, uB.basis (poolWE5 (12 + r)) = false) := by
  have A := fun t => beforeE5_barrelInputs_tape s t z G sg small odd adjTight fit ready fresh scratch temp clean
    c1613 c1614 crtScratch padding bank zero par farBit sideBit events flag
  dsimp only at A ⊢
  exact ⟨fun t => (A t).1, (A m).2⟩
-- ---- end P1m barrelInputs ----

end ECDSAAdd.Entrant.StairPacket.Shadow10End_h31.LeaveCutE5

end Merge_W2A_E5LeaveA

-- ===== MERGED W2A_E5LeaveB1 =====
section Merge_W2A_E5LeaveB1
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairPacket.Shadow10End_h31.LeaveCutE5

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.PortalAnd
open ECDSAAdd.Entrant.StairPacket.RailPair
open ECDSAAdd.Entrant.StairPacket.PortalValues
open ECDSAAdd.Entrant.StairPacket.LeaveReadoutFrame
open ECDSAAdd.Entrant.StairPacket.LeaveCompanion
open ECDSAAdd.Entrant.StairPacket.Shadow10End_h31
open ECDSAAdd.Entrant.StairPacket.Shadow10Math
open ECDSAAdd.Entrant.HighBankJoin
open ECDSAAdd.Entrant.StairPacket.HighBankReassemble
open SkywalkNat IntegerHigh Shadow HighBankSum

set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### Section 1: tail definitions & structural decomposition -/

def smallAE5 : List Wire := (List.range (lowsE5 - 1)).map (a0E5 + ·)
def smallME5 : List Wire := (List.range (lowsE5 - 1)).map (b0E5 + ·)
def smallCE5 : List Wire := (List.range (lowsE5 - 2)).map (1559 + ·)
def borrowG4E5 : Program := [.CX (a0E5 - 1) 1557, .X 1557, .CCX (b0E5 - 1) 1557 1558]
def fullProgE5 : Program :=
  coreE5Prog ++ (borrowG4E5 ++ Companion.restore smallAE5 smallME5 smallCE5 1556 1558)
def beforeStoreE5 : Program :=
  fullProgE5 ++ (releaseMaskPE5 ++ GateMirror.forward leaveStoreMappedE5)
def storeMappedE5 : Program := beforeStoreE5 ++ GateMirror.forward leaveLowCloseE5

def pendingPairsE5 : List (Wire × Wire) :=
  let L := lowsE5; let H := liveWE5 - L
  (List.range (H + 1)).map fun k =>
    (if k = 0 then a0E5 + L - 2 else bankWE5 (L + k - 1), storeWE5 (k + 1))

def clearFlagPairsE5 : List (Wire × Wire) :=
  (List.range lowsE5).map fun k => (b0E5 - 1 + k, 1559 + k)

def lowE5 : List (Wire × Wire) :=
  (List.range lowsE5).map fun i => (a0E5 - 1 + i, b0E5 - 1 + i)

/-- The concrete e5 tail constants. -/
theorem tailNumsE5 :
    sE5 = 440 ∧ hE5 = 31 ∧ nextHE5 = 24 ∧ e0E5 = 1600 ∧ a0E5 = 498 ∧ b0E5 = 818 ∧ wpE5 = 32 ∧ adjWE5 = 31 ∧ liveWE5 = 31 ∧ lowsE5 = 10 ∧
    nextWpE5 = 24 ∧ nextE0E5 = 1598 ∧ (scrAE5 : Nat) = 1613 ∧ (scrBE5 : Nat) = 1614 := by
  decide +kernel

theorem lowStoreE5_parts :
    GateMirror.forward leaveLowStoreE5 =
      GateMirror.forward lowSignE5 ++
      (borrowG4E5 ++ (Companion.restore smallAE5 smallME5 smallCE5 1556 1558 ++ releaseMaskPE5)) := by
  have hc : GateMirror.forward ((List.range (lowsE5 - 1)).map
      fun i => Gate.make 1556 (a0E5 + i) (b0E5 + i)) =
      copyRegister (some 1556) smallAE5 smallME5 := by
    rw [smallAE5, smallME5, LeaveJ7.copy_map]; simp only [GateMirror.forward, List.map_map]; rfl
  simp only [leaveLowStoreE5, lowSignE5, borrowG4E5, releaseMaskPE5, forward_app, forward_addG,
    LeaveJ7.forward_xsG', hc, Companion.restore, HighBankUnit.sub, mappedSub, smallME5, smallCE5, List.append_assoc]
  rfl

private theorem forward_chainGE5 (c seq : Nat → Wire) (out : Wire) : ∀ (i n : Nat),
    GateMirror.forward (chainG c seq [.cx (c (i + n)) out, .x out] i n) =
      PortalAnd.chain true none out (c i) ((List.range n).map fun k => (seq (i + k), c (i + k + 1)))
  | i, 0 => by simp [chainG, PortalAnd.chain, PortalAnd.target, GateMirror.forward, front]
  | i, n + 1 => by
    have ih := forward_chainGE5 c seq out (i + 1) n
    rw [show i + 1 + n = i + (n + 1) by omega] at ih
    have el : (List.range (n + 1)).map (fun k => (seq (i + k), c (i + k + 1))) =
        (seq i, c (i + 1)) :: (List.range n).map (fun k => (seq (i + 1 + k), c (i + 1 + k + 1))) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ List.cons rfl (List.map_congr_left fun k _ => ?_)
      show (seq (i + (k + 1)), c (i + (k + 1) + 1)) = (seq (i + 1 + k), c (i + 1 + k + 1))
      rw [show i + (k + 1) = i + 1 + k by omega]
    show GateMirror.forward (.make (c i) (seq i) (c (i + 1)) ::
      (chainG c seq [.cx (c (i + (n + 1))) out, .x out] (i + 1) n ++ [.pop (c i) (seq i) (c (i + 1))])) = _
    rw [show GateMirror.forward (.make (c i) (seq i) (c (i + 1)) :: _) =
      front (.make (c i) (seq i) (c (i + 1))) :: GateMirror.forward _ from rfl,
      forward_app, ih, el]; rfl

theorem storeMappedE5_parts :
    GateMirror.forward leaveStoreMappedE5 =
      latch true none 1557 1558 pendingPairsE5 ++
        ([.CCX 1556 1557 1558] ++ latch true none 1556 1558 (clearFlagPairsE5.take smallME5.length)) := by
  have hsw0 : storeWE5 0 = 1558 := by decide +kernel
  have ch1 := forward_chainGE5 storeWE5
    (fun i => if i = 0 then a0E5 + lowsE5 - 2 else bankWE5 (lowsE5 + i - 1))
    1557 0 (liveWE5 - lowsE5 + 1)
  simp only [Nat.zero_add, hsw0] at ch1
  change _ = PortalAnd.chain true none 1557 1558 pendingPairsE5 at ch1
  have ch2 := forward_chainGE5 (fun i => (1558 + i : Wire)) (fun i => b0E5 - 1 + i)
    1556 0 (lowsE5 - 1)
  simp only [Nat.zero_add, Nat.add_zero] at ch2
  have e2 : (List.range (lowsE5 - 1)).map (fun k => (b0E5 - 1 + k, (1558 + (k + 1) : Wire))) =
      clearFlagPairsE5.take smallME5.length := by decide +kernel
  rw [e2] at ch2
  have pf : pendingPairsE5.map Prod.fst =
      (a0E5 + lowsE5 - 2) ::
        (List.range (liveWE5 - lowsE5)).map (fun i => bankWE5 (lowsE5 + i)) := by decide +kernel
  have cf : (clearFlagPairsE5.take smallME5.length).map Prod.fst =
      (List.range (lowsE5 - 1)).map (b0E5 - 1 + ·) := by decide +kernel
  have fc (g : Gate) (gs : List Gate) : GateMirror.forward (g :: gs) = front g :: GateMirror.forward gs := rfl
  have fn : GateMirror.forward [] = [] := rfl
  simp only [leaveStoreMappedE5, forward_app, LeaveJ7.forward_xsG', ch1, ch2, PortalAnd.latch, PortalAnd.digits,
    pf, cf, fc, fn, front, GateMirror.erase, notRegister, List.map_cons, List.map_nil,
    List.map_append, List.reverse_cons, List.append_assoc, List.cons_append, List.singleton_append, List.nil_append,
    if_true, ↓reduceIte]

theorem lowCloseE5_parts :
    GateMirror.forward leaveLowCloseE5 =
      notRegister historyE5 ++ RailPair.store (sE5 + 25) (e0E5 + 5) lowE5 [] := by
  have e1 : GateMirror.forward ((List.range lowsE5).map fun i => Gate.cx (e0E5 + 5) (b0E5 - 1 + i)) =
      signComplement (e0E5 + 5) (lowE5.map Prod.snd) := by
    simp only [GateMirror.forward, signComplement, lowE5, List.map_map]; rfl
  have e2 : GateMirror.forward ((List.range lowsE5).flatMap
      fun i => cswapG (sE5 + 25) (b0E5 - 1 + i) (a0E5 - 1 + i)) = exchange (sE5 + 25) lowE5 := by
    simp only [GateMirror.forward, exchange, lowE5, List.map_flatMap, List.flatMap_map]; rfl
  simp only [leaveLowCloseE5, forward_app, LeaveJ7.forward_xsG', e1, e2, RailPair.store, RailPair.transfer,
    List.flatMap_nil, List.nil_append, List.append_assoc]
  rfl

theorem closeE5_parts :
    GateMirror.forward leaveCloseE5 =
      GateMirror.forward closeFlagE5 ++ LeaveRelocation.program movesE5 := by
  have hsw : ∀ ps : List (Wire × Wire), GateMirror.forward (swapsG ps) = LeaveRelocation.program ps := by
    intro ps; induction ps with
    | nil => rfl
    | cons p ps ih =>
      show GateMirror.forward ([.cx p.1 p.2, .cx p.2 p.1, .cx p.1 p.2] ++ swapsG ps) =
        [.CX p.1 p.2, .CX p.2 p.1, .CX p.1 p.2] ++ LeaveRelocation.program ps
      rw [forward_app, ih]; rfl
  unfold leaveCloseE5; rw [forward_app, hsw]

theorem leaveE5_split :
    leaveE5 = storeMappedE5 ++ GateMirror.forward leaveCloseE5 := by
  unfold leaveE5 storeMappedE5 beforeStoreE5 fullProgE5 coreE5Prog afterPartE5
  simp only [forward_app, lowStoreE5_parts, List.append_assoc]

/-! ### Section 2: geometry, next-block flag arithmetic & low close -/

theorem pendingE5_geo :
    (1557 :: (1558 : Wire) :: PortalAnd.sites pendingPairsE5).Nodup ∧
    (1556 :: (1558 : Wire) :: PortalAnd.sites clearFlagPairsE5).Nodup ∧
    Companion.Geometry smallAE5 smallME5 smallCE5 1556 1558 ∧
    RailPair.StoreGeometry (sE5 + 25) (e0E5 + 5) lowE5 [] ∧
    (∀ p ∈ pendingPairsE5, 1559 ≤ (p.2 : Nat) ∧ (p.2 : Nat) ≤ 1592) ∧
    (∀ p ∈ clearFlagPairsE5, 1559 ≤ (p.2 : Nat) ∧ (p.2 : Nat) ≤ 1592) ∧
    (1556 : Wire) ∉ closeRecsE5 ∧ (e0E5 + 4 : Wire) ∉ closeRecsE5 ∧
    (∀ p ∈ movesE5, p.1 ≠ p.2) := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide +kernel

theorem movesE5_targets :
    LeaveRelocation.source movesE5 (nextE0E5 + 3) = 1557 ∧
    LeaveRelocation.source movesE5 (nextE0E5 + 4) = 1558 ∧
    LeaveRelocation.source movesE5 (nextE0E5 + 5) = e0E5 + 5 ∧
    LeaveRelocation.source movesE5 (nextE0E5 + 6) = e0E5 + 3 ∧
    LeaveRelocation.source movesE5 (nextE0E5 + 7) = e0E5 + 7 ∧
    LeaveRelocation.source movesE5 (nextE0E5 + 8) = e0E5 + 6 ∧
    (∀ i : Fin (nextWpE5 - 2),
      LeaveRelocation.source movesE5 (b0E5 + lowsE5 - 1 + i.val) = bankWE5 (lowsE5 + i.val) ∧
      LeaveRelocation.source movesE5 (a0E5 + lowsE5 - 1 + i.val) = a0E5 + lowsE5 - 1 + i.val) ∧
    (∀ i : Fin lowsE5,
      LeaveRelocation.source movesE5 (a0E5 - 1 + i.val) = a0E5 - 1 + i.val ∧
      LeaveRelocation.source movesE5 (b0E5 - 1 + i.val) = b0E5 - 1 + i.val) ∧
    (∀ i : Fin 10, LeaveRelocation.source movesE5 (sE5 + 16 + i.val) = sE5 + 16 + i.val) := by
  decide +kernel

private theorem nextFlagE5_orientation (a : SkywalkNat.State) (sign : Nat) (bit : sign ≤ 1)
    (small : Shadow7.SmallIfFar nextHE5 15 a) (hfar : far nextHE5 15 a) :
    (2 ^ hE5 ≤ a.u - sign) ↔ (2 ^ nextHE5 ≤ a.u) := by
  have hsm := small hfar
  have lower := (Nat.le_div_iff_mul_le (by unfold limb; positivity : 0 < limb nextHE5 15)).mp hfar
  unfold limb at lower
  have hpow : 2 ^ (nextHE5 + 15) = 32768 * 2 ^ nextHE5 := by rw [Nat.pow_add, Nat.mul_comm]
  rw [hpow] at lower
  have p1 : 2 ^ hE5 = 128 * 2 ^ nextHE5 := by
    rw [show hE5 = nextHE5 + 7 from rfl, Nat.pow_add, Nat.mul_comm]
  rw [p1]; generalize 2 ^ nextHE5 = P at *; constructor <;> intro h <;> omega

private theorem nextFlagE5_boundNear (a : SkywalkNat.State) (sign : Nat)
    (near : ¬ far nextHE5 15 a) :
    a.u - sign < (2 * 2 ^ hE5) * 2 ^ (smallME5.length - 1) := by
  have lo : (a.u + a.v) / limb nextHE5 15 < 2 := Nat.lt_of_not_ge near
  have lim := (Nat.div_lt_iff_lt_mul (by unfold limb; positivity)).mp lo
  unfold limb at lim
  have hlen : smallME5.length = 9 := by decide +kernel
  have he : (2 * 2 ^ hE5) * 2 ^ smallME5.length = 4 * 2 ^ (nextHE5 + 15) := by
    rw [hlen, show hE5 = 31 from rfl, show nextHE5 = 24 from rfl]; norm_num
  exact StairPacket.near_one_bit_less _ (2 ^ (nextHE5 + 15)) _ _ (by rw [hlen]; decide) he (by omega)

private theorem clearFlagE5_digits :
    PortalAnd.digits 1558 clearFlagPairsE5 = 1558 :: (b0E5 - 1) :: smallME5 := by
  decide +kernel

private theorem pendingE5_fst :
    ∀ i : Fin (liveWE5 - lowsE5 + 1), (pendingPairsE5.map Prod.fst).getD i.val 0 = liveE5 (lowsE5 - 1 + i.val) := by
  decide +kernel

private theorem pendingE5_eval (v : BasisState) (F : Nat) (hF : F < 2 ^ liveWE5)
    (hbits : ∀ i < liveWE5, v (liveE5 i) = F.testBit i) (h58 : v 1558 = false) :
    (PortalAnd.digits 1558 pendingPairsE5).any v = decide (1 ≤ F / 2 ^ (lowsE5 - 1)) := by
  obtain ⟨hsE, hhE, hnH, he0, ha0, hb0, hwp, hadj, hlw, hlo, hnw, hne0, hsA, hsB⟩ := tailNumsE5
  simp only [PortalAnd.digits, List.any_cons, h58, Bool.false_or]
  have hlen : (pendingPairsE5.map Prod.fst).length = liveWE5 - lowsE5 + 1 := by simp [pendingPairsE5]
  have hval := EnterProof.value_of_bits (pendingPairsE5.map Prod.fst) v (F / 2 ^ (lowsE5 - 1)) (by
    intro i hi
    rw [hlen] at hi
    rw [pendingE5_fst ⟨i, hi⟩, hbits _ (by omega), Nat.testBit_div_two_pow, Nat.add_comm])
  have hlt : F / 2 ^ (lowsE5 - 1) < 2 ^ (pendingPairsE5.map Prod.fst).length := by
    rw [hlen]
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [← Nat.pow_add, show liveWE5 - lowsE5 + 1 + (lowsE5 - 1) = liveWE5 by omega]
    exact hF
  rw [Nat.mod_eq_of_lt hlt] at hval; rw [LeaveCompanion.any_positive, hval]
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)

private theorem pendingE5_far (z : SkywalkNat.State) :
    (1 ≤ TrueMiddleE5.F z / 2 ^ (lowsE5 - 1)) ↔ far nextHE5 15 (step^[10] z) := by
  unfold TrueMiddleE5.F HighBankSum.total far Shadow.high limb
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have e : 2 ^ (hE5 + (lowsE5 - 1)) = 2 * 2 ^ (nextHE5 + 15) := by
    rw [show hE5 + (lowsE5 - 1) = (nextHE5 + 15) + 1 from rfl, Nat.pow_succ, Nat.mul_comm]
  rw [e, Nat.le_div_iff_mul_le (by positivity : 0 < 2 * 2 ^ (nextHE5 + 15)),
    Nat.le_div_iff_mul_le (by positivity : 0 < 2 ^ (nextHE5 + 15))]
  omega

theorem lowCloseE5_result (s v : State) (m : List Bool) (G sign : Bool)
    (sum mag : Nat) (previous : s.basis (sE5 + 25) = G)
    (hist : ∀ q ∈ historyE5, v.basis q = !s.basis q)
    (signed : v.basis (e0E5 + 5) = sign)
    (words : ∀ i : Fin lowsE5,
      v.basis (a0E5 - 1 + i.val) = sum.testBit (hE5 + i.val) ∧
      v.basis (b0E5 - 1 + i.val) = mag.testBit (hE5 + i.val)) :
    let out := run (GateMirror.forward leaveLowCloseE5) m v
    out.phase = v.phase ∧ (∀ q ∈ historyE5, out.basis q = s.basis q) ∧
    (∀ i : Fin lowsE5,
      let pos := sum.testBit (hE5 + i.val)
      let neg := mag.testBit (hE5 + i.val) ^^ sign
      out.basis (a0E5 - 1 + i.val) = (if G then neg else pos) ∧
      out.basis (b0E5 - 1 + i.val) = (if G then pos else neg)) ∧
    ∀ q, q ∉ RailPair.sites lowE5 → q ∉ historyE5 → out.basis q = v.basis q := by
  obtain ⟨hsE, hhE, hnH, he0, ha0, hb0, hwp, hadj, hlw, hlo, hnw, hne0, hsA, hsB⟩ := tailNumsE5
  have hnd : historyE5.Nodup := List.Nodup.map (fun _ _ e => Nat.add_left_cancel e) List.nodup_range
  have act := RailPair.store_run (sE5 + 25) (e0E5 + 5) lowE5 [] pendingE5_geo.2.2.2.1
    ⟨v.phase, fun q => if q ∈ historyE5 then !v.basis q else v.basis q⟩
    (m.drop (measurementCount (notRegister historyE5))) (by simp)
  have inHist : (sE5 + 25 : Wire) ∈ historyE5 := List.mem_map.mpr ⟨9, List.mem_range.mpr (by decide), rfl⟩
  have notHist (q : Nat) (hq : q < sE5 + 16 ∨ sE5 + 25 < q) : (q : Wire) ∉ historyE5 := by
    intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi; unfold Wire at *; omega
  have sep : ∀ a ∈ historyE5, a ∉ RailPair.sites lowE5 := by
    intro a ha hm; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha; rw [List.mem_range] at hi
    obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hm; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp; rw [List.mem_range] at hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with e | e <;> ((try unfold Wire at *); omega)
  dsimp only
  rw [lowCloseE5_parts, run_append, run_take, notRegister_correct _ hnd]
  refine ⟨act.1, ?_, ?_, fun q lo hn => (act.2.1 q lo (by simp [RailPair.sites])).trans (if_neg hn)⟩
  · intro q hq; rw [act.2.1 q (sep q hq) (by simp [RailPair.sites])]; dsimp only; rw [if_pos hq, hist q hq, Bool.not_not]
  · intro i
    have mem : (a0E5 - 1 + i.val, b0E5 - 1 + i.val) ∈ lowE5 :=
      List.mem_map.mpr ⟨i.val, List.mem_range.mpr i.isLt, rfl⟩
    have l := act.2.2.2 _ mem
    have hi := i.isLt
    simp only [if_pos inHist, hist _ inHist, Bool.not_not, previous,
      if_neg (notHist (e0E5 + 5) (by omega)), signed,
      if_neg (notHist (a0E5 - 1 + i.val) (by omega)),
      if_neg (notHist (b0E5 - 1 + i.val) (by omega)),
      (words i).1, (words i).2] at l
    exact l

/-! ### Section 3: `beforeStoreE5_raw` & `wholeE5_raw` -/

private theorem run_ccx_b1bE5 (a b c : Wire) (t : List Bool) (s : State) :
    run [.CCX a b c] t s = ⟨s.phase, writeBit s.basis c (s.basis c ^^ (s.basis a && s.basis b))⟩ := rfl

private theorem run_borrowG4E5 (mm : List Bool) (c : State)
    (h1 : (a0E5 - 1 : Wire) ≠ 1557) (h2 : (b0E5 - 1 : Wire) ≠ 1557)
    (h3 : (b0E5 - 1 : Wire) ≠ 1558) (h57 : c.basis 1557 = false) (h58 : c.basis 1558 = false) :
    run borrowG4E5 mm c = ⟨c.phase, writeBit (writeBit c.basis 1557 (!c.basis (a0E5 - 1))) 1558
      (c.basis (b0E5 - 1) && !c.basis (a0E5 - 1))⟩ := by
  dsimp only [borrowG4E5, run]
  apply congrArg₂ State.mk rfl; funext q
  by_cases q8 : q = 1558
  · subst q8; simp [writeBit, Function.update_apply, h1, h2, h3, h57, h58]
  · by_cases q7 : q = 1557
    · subst q7; simp [writeBit, Function.update_apply, h1, h2, h3, h57, h58]
    · simp [writeBit, Function.update_apply, q8, q7]

private theorem liveE5_away : ∀ i : Fin 42,
    liveE5 i.val ∉ smallME5 ∧ liveE5 i.val ≠ 1557 ∧ liveE5 i.val ≠ 1558 ∧ liveE5 i.val ≠ 1556 := by
  decide +kernel

private theorem histE5_away : ∀ i : Fin 10,
    (∀ t : Fin 42, (sE5 + 16 + i.val : Wire) ≠ bankWE5 t.val) ∧
    (∀ r ∈ columnsE5, (sE5 + 16 + i.val : Wire) ≠ r.shadow ∧ (sE5 + 16 + i.val : Wire) ≠ r.tube) := by
  decide +kernel

private theorem previousE5 : sE5 + 25 = windowNetE5 (IntegerPacket.ports shapeE5 10).previous := by
  decide +kernel

attribute [local irreducible] run SkywalkNat.step barrelE5 coreE5Prog fullProgE5 beforeStoreE5 storeMappedE5 leaveE5
  entryLeaveE5 leaveStoreMappedE5 in
theorem beforeStoreE5_result (s : State) (m : List Bool) (z : SkywalkNat.State)
    (G sg : Bool) (small : Small10 hE5 z) (odd : z.v % 2 = 1)
    (adjTight : high hE5 10 z + 1 < 2 ^ adjWE5)
    (fit : TrueMiddleE5.F z < 2 ^ liveWE5)
    (nextSmall : Shadow7.SmallIfFar nextHE5 15 (step^[10] z))
    (ready : onRailsE5 10 (SkywalkRails.encode G sg
      (step^[10] (TrueMiddleE5.r z)).u (step^[10] (TrueMiddleE5.r z)).v) s.basis)
    (fresh : s.basis (e0E5 + 5) = false)
    (scratch : ∀ q ∈ 1556 :: 1557 :: 1558 :: fullCE5, s.basis q = false)
    (temp : ∀ p ∈ longPairsE5, s.basis p.2 = false)
    (clean : ∀ q ∈ carriesE5, s.basis q = false)
    (crtScratch : ∀ k < 10, s.basis (poolWE5 (12 + k)) = false)
    (padding : ∀ i, adjWE5 ≤ i → i < wpE5 + 10 → s.basis (bankWE5 i) = false)
    (bank : regValue ysE5 s.basis = if far hE5 10 z then high hE5 10 z else 0)
    (zero : ∀ q ∈ watchedE5, s.basis q = false)
    (par : oddReadE5 s.basis = oddBits (letters 10 (TrueMiddleE5.r z)))
    (farBit : s.basis (e0E5 + 3) = decide (far hE5 10 z))
    (sideBit : s.basis (e0E5 + 4) = (decide (far hE5 10 z) && decide (2 ^ hE5 ≤ z.u)))
    (events : right10 (actualMode10 hE5 z) = true →
      ∀ i < 10, i ≤ key10 (actualMode10 hE5 z) → s.basis (swapsE5 i) = decide (i = key10 (actualMode10 hE5 z)))
    (flag : (s.basis (e0E5 + 4) ^^ (s.basis (e0E5 + 3) && s.basis (swapsE5 0))) =
      decide (Shadow.far hE5 10 z ∧ farKey10 hE5 z = 0)) :
    let a := step^[10] z
    let sign := PortalValues.negative sg a.u
    let mag := a.u - sign.toNat
    let nf := decide (far nextHE5 15 a)
    let c := run coreE5Prog m s
    let f := run fullProgE5 m s
    let out := run beforeStoreE5 m s
    out.phase = s.phase ∧ out.basis 1556 = false ∧ out.basis 1557 = nf ∧
    out.basis 1558 = (nf && decide (2 ^ nextHE5 ≤ a.u)) ∧
    regValue smallME5 out.basis = (mag / 2 ^ (hE5 + 1)) % 2 ^ (lowsE5 - 1) ∧
    (∀ i < wpE5 + 10, out.basis (liveE5 i) = (TrueMiddleE5.F z).testBit i) ∧
    out.basis (e0E5 + 5) = sign ∧
    (∀ q ∈ historyE5, out.basis q = !s.basis q) ∧
    (∀ i : Fin lowsE5,
      out.basis (a0E5 - 1 + i.val) = (a.u + a.v).testBit (hE5 + i.val) ∧
      out.basis (b0E5 - 1 + i.val) = mag.testBit (hE5 + i.val)) ∧
    (∀ q, q ≠ 1556 → q ≠ 1557 → q ≠ 1558 → out.basis q = f.basis q) ∧
    (∀ q, q ≠ 1557 → q ≠ 1558 → q ∉ smallME5 → f.basis q = c.basis q) := by
  obtain ⟨hsE, hhE, hnH, he0, ha0, hb0, hwp, hadj, hlw, hlo, hnw, hne0, hsA, hsB⟩ := tailNumsE5
  have hpgeo := pendingE5_geo
  have hc := coreE5_result s m z G sg small odd adjTight fit ready fresh scratch temp clean
    (clean scrAE5 (List.mem_map.mpr ⟨10, List.mem_range.mpr (by omega), rfl⟩))
    (clean scrBE5 (List.mem_map.mpr ⟨11, List.mem_range.mpr (by omega), rfl⟩)) crtScratch
    padding bank zero par farBit sideBit events flag
  have hfront := entryE5_core s m z G sg small ready fresh scratch temp
    (Shadow.far hE5 10 z ∧ farKey10 hE5 z = 0) (glueBoundE5 z sg small) flag
  have hpar := entryE5_parity s m
  have htr := truth10 hE5 z small.1 sg
  have hrest := restored10 hE5 (lowsE5 - 1) z small.2 sg
  dsimp only at hc hfront htr hrest
  let c := run coreE5Prog m s
  let m1 := m.drop (measurementCount coreE5Prog)
  let a := step^[10] z
  let sign := PortalValues.negative sg a.u
  let mag := a.u - sign.toNat
  let nf := decide (far nextHE5 15 a)
  let nside := nf && decide (2 ^ nextHE5 ≤ a.u)
  have ndM : [a0E5 - 1, b0E5 - 1, (1557 : Wire), 1558].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or,
      not_false_eq_true]; (try unfold Wire); omega
  let cb : State := ⟨c.phase, writeBit (writeBit c.basis 1557 (!c.basis (a0E5 - 1))) 1558
    (c.basis (b0E5 - 1) && !c.basis (a0E5 - 1))⟩
  have hcb_run (mm : List Bool) : run borrowG4E5 mm c = cb :=
    run_borrowG4E5 mm c (by (try unfold Wire); omega) (by (try unfold Wire); omega)
      (by (try unfold Wire); omega) hc.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.1
  have hcb_keep (q : Wire) (h7 : q ≠ 1557) (h8 : q ≠ 1558) : cb.basis q = c.basis q := by
    simp only [cb, writeBit, Function.update_of_ne h8, Function.update_of_ne h7]
  let f := run fullProgE5 m s
  have hf_eq : f = run (Companion.restore smallAE5 smallME5 smallCE5 1556 1558) m1 cb := by
    have hmc : measurementCount borrowG4E5 = 0 := rfl
    simp only [f, fullProgE5, run_append, run_take, c, m1, hcb_run, hmc, List.drop_zero]
  have hsc : ∀ q ∈ smallCE5, cb.basis q = false := by
    intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rw [hcb_keep _ (by (try unfold Wire); omega) (by (try unfold Wire); omega)]
    exact hc.2.2.2.1 _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)
  have hsm0 : regValue smallME5 cb.basis = 0 := by
    apply (regValue_zero _ _).mpr; intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rw [hcb_keep _ (by (try unfold Wire); omega) (by (try unfold Wire); omega)]
    exact (regValue_zero _ _).mp hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
      (List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
  have hcomp := Companion.write smallAE5 smallME5 smallCE5 1556 1558 hpgeo.2.2.1 cb m1 hsc hsm0
  rw [← hf_eq] at hcomp
  have hf_keep (q : Wire) (h7 : q ≠ 1557) (h8 : q ≠ 1558) (hm : q ∉ smallME5) : f.basis q = c.basis q :=
    (hcomp.2.1 q hm).trans (hcb_keep q h7 h8)
  have hsmA : regValue smallAE5 cb.basis = ((a.u + a.v) / 2 ^ (hE5 + 1)) % 2 ^ (lowsE5 - 1) := by
    have hv := EnterProof.value_of_bits smallAE5 cb.basis ((a.u + a.v) / 2 ^ (hE5 + 1)) (by
      intro i hi; rw [show smallAE5.length = lowsE5 - 1 by simp [smallAE5]] at hi
      have hget : smallAE5.getD i 0 = liveE5 (i + 1) := by
        simp [smallAE5, List.getD_eq_getElem?_getD, hi, liveE5, show i + 1 < lowsE5 by omega]; (try unfold Wire); omega
      have ha := liveE5_away ⟨i + 1, by omega⟩
      rw [hget, hcb_keep _ ha.2.1 ha.2.2.1]
      have hbit := hc.2.1 (i + 1) (by omega)
      rw [hbit, TrueMiddleE5.F, HighBankSum.total, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]; congr 1)
    simpa [smallAE5] using hv
  have h1556_c : c.basis 1556 = decide (2 ^ hE5 ≤ mag) := by
    rw [hc.2.2.2.2.2.2.2.2.2.1, hfront.2.2.2.1]
    dsimp only [mag, sign, a]; rw [htr.1]
    simpa only [Bool.or_eq_decide, decide_eq_true_eq] using htr.2.1
  have hborrow_cb : (cb.basis 1558).toNat = upperBorrow (2 ^ hE5) a.u a.v sign.toNat := by
    simp only [cb, writeBit, Function.update_self]
    have ha_bit : c.basis (a0E5 - 1) = ((a.u + a.v) / 2 ^ hE5).testBit 0 := by
      have h0 := hc.2.1 0 (by omega)
      simpa only [liveE5, if_pos (by omega : 0 < lowsE5), Nat.add_zero, TrueMiddleE5.F, HighBankSum.total] using h0
    have hb_bit : c.basis (b0E5 - 1) = (mag / 2 ^ hE5).testBit 0 := hc.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [ha_bit, hb_bit]
    exact LeaveCompanion.borrowBit (2 ^ hE5) a.u a.v sign.toNat (Nat.two_pow_pos _)
  have hsmM_val : regValue smallME5 f.basis = (mag / 2 ^ (hE5 + 1)) % 2 ^ (lowsE5 - 1) := by
    rw [hcomp.2.2, show smallME5.length = lowsE5 - 1 by simp [smallME5], hsmA, hborrow_cb]
    simp only [copyValue, hcb_keep 1556 (by decide) (by decide), h1556_c, decide_eq_true_eq]
    exact hrest
  have notInSmallM (q : Wire) (hq : q < b0E5 ∨ b0E5 + (lowsE5 - 1) ≤ q) : q ∉ smallME5 := by
    intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi; unfold Wire at *; omega
  let u : State := ⟨f.phase, writeBit (writeBit f.basis 1557 false) 1558 false⟩
  have hu_run (mm : List Bool) : run releaseMaskPE5 mm f = u := by
    have f57 : f.basis 1557 = !f.basis (a0E5 - 1) := by
      rw [hcomp.2.1 1557 (notInSmallM _ (by (try unfold Wire); omega)),
        hf_keep _ (by (try unfold Wire); omega) (by (try unfold Wire); omega) (notInSmallM _ (by (try unfold Wire); omega))]
      simp only [cb, writeBit, Function.update_of_ne (by decide : (1557 : Wire) ≠ 1558), Function.update_self]
    have f58 : f.basis 1558 = (f.basis (b0E5 - 1) && f.basis 1557) := by
      rw [hcomp.2.1 1558 (notInSmallM _ (by (try unfold Wire); omega)), hcomp.2.1 1557 (notInSmallM _ (by (try unfold Wire); omega)),
        hf_keep _ (by (try unfold Wire); omega) (by (try unfold Wire); omega) (notInSmallM _ (by (try unfold Wire); omega))]
      simp only [cb, writeBit, Function.update_self, Function.update_of_ne (by decide : (1557 : Wire) ≠ 1558)]
    exact LeaveCompanion.mask_close (a0E5 - 1) (b0E5 - 1) 1557 1558 f mm ndM f57 f58
  have hu_keep (q : Wire) (h7 : q ≠ 1557) (h8 : q ≠ 1558) : u.basis q = f.basis q := by
    simp only [u, writeBit, Function.update_of_ne h8, Function.update_of_ne h7]
  have h1556_u : u.basis 1556 = decide (2 ^ hE5 ≤ mag) :=
    (hu_keep 1556 (by decide) (by decide)).trans ((hf_keep 1556 (by decide) (by decide)
      (notInSmallM _ (by (try unfold Wire); omega))).trans h1556_c)
  have hlive_away : ∀ i < wpE5 + 10, liveE5 i ∉ smallME5 ∧ liveE5 i ≠ 1557 ∧ liveE5 i ≠ 1558 ∧ liveE5 i ≠ 1556 :=
    fun i hi => liveE5_away ⟨i, by omega⟩
  -- Step 1 of leaveStoreMappedE5: pendingPairsE5 latch into 1557
  have hp_clean : ∀ p ∈ pendingPairsE5, u.basis p.2 = false := fun ⟨p1, p2⟩ hp => by
    have hpr := hpgeo.2.2.2.2.1 ⟨p1, p2⟩ hp
    change Nat at p2
    dsimp only at hpr ⊢
    have h1' : 1559 ≤ p2 := hpr.1; have h2' : p2 ≤ 1592 := hpr.2
    rw [hu_keep p2 (show p2 ≠ 1557 by omega) (show p2 ≠ 1558 by omega),
      hf_keep p2 (show p2 ≠ 1557 by omega) (show p2 ≠ 1558 by omega)
        (notInSmallM p2 (show p2 < b0E5 ∨ b0E5 + (lowsE5 - 1) ≤ p2 by omega))]
    exact hc.2.2.2.1 p2 h1' h2'
  have hu57 : u.basis 1557 = false := by simp [u, writeBit]
  have hu58 : u.basis 1558 = false := by simp [u, writeBit]
  have hst1 (tp : List Bool) : run (latch true none 1557 1558 pendingPairsE5) tp u =
      ⟨u.phase, writeBit u.basis 1557 nf⟩ := by
    have hr := PortalAnd.run_latch true none 1557 1558 pendingPairsE5 hpgeo.1 (by simp) u tp hp_clean
    simp only [PortalAnd.active, Option.elim_none, Bool.true_and] at hr
    have hval : (PortalAnd.digits 1558 pendingPairsE5).any u.basis = nf := by
      rw [pendingE5_eval u.basis (TrueMiddleE5.F z) fit (fun i hi => by
        have ha := hlive_away i (by omega)
        rw [hu_keep _ ha.2.1 ha.2.2.1, hf_keep _ ha.2.1 ha.2.2.1 ha.1]; exact hc.2.1 i (by omega)) hu58]
      exact decide_eq_decide.mpr (pendingE5_far z)
    rw [hr, hu57, hval, Bool.false_xor]
  -- Step 2 of leaveStoreMappedE5: [.CCX 1556 1557 1558]
  let b1 := writeBit u.basis 1557 nf
  have hside : (u.basis 1556 && nf) = nside := by
    rw [h1556_u]
    by_cases hf : far nextHE5 15 a
    · simp only [nf, nside, decide_eq_true hf, Bool.and_true, Bool.true_and]
      exact decide_eq_decide.mpr (nextFlagE5_orientation a sign.toNat (by cases sign <;> decide) nextSmall hf)
    · simp only [nf, nside, decide_eq_false hf, Bool.and_false, Bool.false_and]
  let b2 := writeBit b1 1558 nside
  have hst2 (tp : List Bool) : run [.CCX 1556 1557 1558] tp ⟨u.phase, b1⟩ = ⟨u.phase, b2⟩ := by
    rw [run_ccx_b1bE5]
    simp only [writeBit, b1, b2, Function.update_of_ne (by decide : (1556 : Wire) ≠ 1557),
      Function.update_self, Function.update_of_ne (by decide : (1558 : Wire) ≠ 1557), hu58, Bool.false_xor, hside]
  -- Step 3 of leaveStoreMappedE5: clearFlagPairsE5 clears 1556
  have hcf_clean : ∀ p ∈ clearFlagPairsE5, b2 p.2 = false := fun ⟨p1, p2⟩ hp => by
    have hr := hpgeo.2.2.2.2.2.1 ⟨p1, p2⟩ hp
    change Nat at p2
    dsimp only at hr ⊢
    have h1' : 1559 ≤ p2 := hr.1; have h2' : p2 ≤ 1592 := hr.2
    simp only [b2, b1, writeBit, Function.update_of_ne (show p2 ≠ 1558 by omega),
      Function.update_of_ne (show p2 ≠ 1557 by omega)]
    rw [hu_keep p2 (show p2 ≠ 1557 by omega) (show p2 ≠ 1558 by omega),
      hf_keep p2 (show p2 ≠ 1557 by omega) (show p2 ≠ 1558 by omega)
        (notInSmallM p2 (show p2 < b0E5 ∨ b0E5 + (lowsE5 - 1) ≤ p2 by omega))]
    exact hc.2.2.2.1 p2 h1' h2'
  have hb2_keep (q : Wire) (h7 : q ≠ 1557) (h8 : q ≠ 1558) : b2 q = u.basis q := by
    simp only [b2, b1, writeBit, Function.update_of_ne h8, Function.update_of_ne h7]
  have hst3 (tp : List Bool) : run (latch true none 1556 1558 (clearFlagPairsE5.take smallME5.length)) tp
      ⟨u.phase, b2⟩ = ⟨u.phase, writeBit b2 1556 false⟩ := by
    have htwo : 2 * 2 ^ hE5 = 2 ^ (hE5 + 1) := (Nat.mul_comm _ _).trans (pow_succ 2 hE5).symm
    have hlen : smallME5.length = lowsE5 - 1 := by simp [smallME5]
    have hbot : b2 (b0E5 - 1) = decide (2 ^ hE5 ≤ mag % (2 * 2 ^ hE5)) := by
      rw [hb2_keep _ (by (try unfold Wire); omega) (by (try unfold Wire); omega),
        hu_keep _ (by (try unfold Wire); omega) (by (try unfold Wire); omega),
        hf_keep _ (by (try unfold Wire); omega) (by (try unfold Wire); omega) (notInSmallM _ (by (try unfold Wire); omega)),
        hc.2.2.2.2.2.2.2.2.2.2.2.2.1,
        LeaveCompanion.thresholdBit _ _ (Nat.two_pow_pos _)]
    have hup : regValue smallME5 b2 = (mag / (2 * 2 ^ hE5)) % 2 ^ smallME5.length := by
      have hreg : regValue smallME5 b2 = regValue smallME5 f.basis :=
        (regValue_eq_iff _ _ _).mpr (fun q hq' => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq'; rw [List.mem_range] at hi
          exact (hb2_keep _ (by (try unfold Wire); omega) (by (try unfold Wire); omega)).trans
            (hu_keep _ (by (try unfold Wire); omega) (by (try unfold Wire); omega)))
      rw [hreg, hsmM_val, htwo, hlen]
    have h57b : b2 1557 = nf := by
      simp only [b2, b1, writeBit, Function.update_of_ne (by decide : (1557 : Wire) ≠ 1558), Function.update_self]
    have h56b : b2 1556 = decide (2 ^ hE5 ≤ mag) := (hb2_keep 1556 (by decide) (by decide)).trans h1556_u
    have h58b : b2 1558 = (b2 1556 && b2 1557) := by
      rw [show b2 1558 = nside by simp only [b2, writeBit, Function.update_self], h56b, h57b, ← h1556_u, hside]
    have hnear : b2 1557 = false → mag < (2 * 2 ^ hE5) * 2 ^ (smallME5.length - 1) := fun hf' =>
      nextFlagE5_boundNear a sign.toNat (by rw [h57b] at hf'; exact of_decide_eq_false hf')
    exact StairPacket.shorten_flag_latch 1556 1558 1557 (b0E5 - 1) smallME5 clearFlagPairsE5
      ⟨u.phase, b2⟩ tp (2 ^ hE5) mag (Nat.two_pow_pos _) (by decide +kernel)
      hpgeo.2.1 clearFlagE5_digits hcf_clean hnear h56b h58b hbot hup
  have hout_eq : run beforeStoreE5 m s = ⟨u.phase, writeBit b2 1556 false⟩ := by
    rw [beforeStoreE5, run_append, run_take, run_append, run_take, hu_run,
      storeMappedE5_parts, run_append, run_take, hst1, run_append, run_take, hst2, hst3]
  have hframe (q : Wire) (h6 : q ≠ 1556) (h7 : q ≠ 1557) (h8 : q ≠ 1558) :
      (run beforeStoreE5 m s).basis q = f.basis q := by
    rw [hout_eq]; simp only [writeBit, b2, b1, Function.update_of_ne h6, Function.update_of_ne h8,
      Function.update_of_ne h7, hu_keep q h7 h8]
  have hhist_away : ∀ i < 10, HighBankBarrel.outside bankWE5 (wpE5 + 10) (sE5 + 16 + i) ∧
      (∀ r ∈ columnsE5, (sE5 + 16 + i : Wire) ≠ r.shadow ∧ (sE5 + 16 + i : Wire) ≠ r.tube) := fun i hi =>
    ⟨fun t ht => (histE5_away ⟨i, hi⟩).1 ⟨t, by omega⟩, (histE5_away ⟨i, hi⟩).2⟩
  dsimp only
  refine ⟨by rw [hout_eq, show u.phase = f.phase from rfl, hcomp.1, hc.1],
    by rw [hout_eq]; simp only [writeBit, Function.update_self],
    by rw [hout_eq]; simp only [writeBit, b2, b1, Function.update_of_ne (by decide : (1557 : Wire) ≠ 1556),
      Function.update_of_ne (by decide : (1557 : Wire) ≠ 1558), Function.update_self]; rfl,
    by rw [hout_eq]; simp only [writeBit, b2, Function.update_of_ne (by decide : (1558 : Wire) ≠ 1556),
      Function.update_self]; rfl,
    ?_, ?_, ?_, ?_, ?_, hframe, hf_keep⟩
  · exact ((regValue_eq_iff smallME5 _ f.basis).mpr (fun q hq => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
      exact hframe _ (by (try unfold Wire); omega) (by (try unfold Wire); omega) (by (try unfold Wire); omega))).trans hsmM_val
  · intro i hi
    have ha := hlive_away i hi
    exact (hframe _ ha.2.2.2 ha.2.1 ha.2.2.1).trans ((hf_keep _ ha.2.1 ha.2.2.1 ha.1).trans (hc.2.1 i hi))
  · rw [hframe _ (by (try unfold Wire); omega) (by (try unfold Wire); omega) (by (try unfold Wire); omega),
      hf_keep _ (by (try unfold Wire); omega) (by (try unfold Wire); omega) (notInSmallM _ (by (try unfold Wire); omega)),
      hc.2.2.2.2.2.2.1, hfront.2.2.1, ← htr.1]
  · intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rw [hframe _ (by (try unfold Wire); omega) (by (try unfold Wire); omega) (by (try unfold Wire); omega),
      hf_keep _ (by (try unfold Wire); omega) (by (try unfold Wire); omega) (notInSmallM _ (by (try unfold Wire); omega))]
    have ha := hhist_away i hi
    rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by omega) (by omega) (by omega) (by omega) ha.1 ha.2]
    have hp := congrArg (fun l => l[i]?) hpar
    simp only [parityBitsE5, oddReadE5, selPortsE5, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.some.injEq] at hp
    exact hp
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      simp only [Nat.add_zero]
      have ha0_c := hc.2.1 0 (by omega)
      simp only [liveE5, if_pos (by omega : 0 < lowsE5), Nat.add_zero, TrueMiddleE5.F, HighBankSum.total,
        Nat.testBit_div_two_pow, Nat.zero_add] at ha0_c
      exact ⟨by rw [hframe _ (by (try unfold Wire); omega) (by (try unfold Wire); omega) (by (try unfold Wire); omega),
            hf_keep _ (by (try unfold Wire); omega) (by (try unfold Wire); omega)
              (notInSmallM _ (by (try unfold Wire); omega)), ha0_c],
        by rw [hframe _ (by (try unfold Wire); omega) (by (try unfold Wire); omega) (by (try unfold Wire); omega),
            hf_keep _ (by (try unfold Wire); omega) (by (try unfold Wire); omega) (notInSmallM _ (by (try unfold Wire); omega)),
            hc.2.2.2.2.2.2.2.2.2.2.2.2.1, Nat.testBit_div_two_pow, Nat.zero_add]⟩
    | succ k =>
      have hk' : k < lowsE5 - 1 := by omega
      rw [show a0E5 - 1 + (k + 1) = a0E5 + k by omega,
        show b0E5 - 1 + (k + 1) = b0E5 + k by omega,
        show hE5 + (k + 1) = k + (hE5 + 1) by omega]
      constructor
      · have hp := hc.2.1 (k + 1) (by omega)
        unfold liveE5 TrueMiddleE5.F HighBankSum.total at hp
        rw [if_pos (by omega : k + 1 < lowsE5), show a0E5 - 1 + (k + 1) = a0E5 + k by omega,
          Nat.testBit_div_two_pow] at hp
        rw [hframe _ (by (try unfold Wire); omega) (by (try unfold Wire); omega) (by (try unfold Wire); omega),
          hf_keep _ (by (try unfold Wire); omega) (by (try unfold Wire); omega) (notInSmallM _ (by (try unfold Wire); omega)), hp]
        congr 1
      · have hbr := HighBankAdjust.bit_read smallME5 k (run beforeStoreE5 m s).basis (by simp [smallME5, hk'])
        have hreg : regValue smallME5 (run beforeStoreE5 m s).basis = (mag / 2 ^ (hE5 + 1)) % 2 ^ (lowsE5 - 1) :=
          ((regValue_eq_iff smallME5 _ f.basis).mpr (fun q hq => by
            obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
            exact hframe _ (by (try unfold Wire); omega) (by (try unfold Wire); omega) (by (try unfold Wire); omega))).trans hsmM_val
        rw [show smallME5.getD k 0 = b0E5 + k by simp [smallME5, List.getD_eq_getElem?_getD, hk'],
          hreg, Nat.testBit_mod_two_pow, decide_eq_true hk', Bool.true_and, Nat.testBit_div_two_pow] at hbr
        exact hbr

private theorem bankRowsE5 : ∀ i : Fin 22, (bankWE5 (lowsE5 + i.val) : Nat) = 837 + i.val := by
  decide +kernel

attribute [local irreducible] run SkywalkNat.step barrelE5 coreE5Prog fullProgE5 beforeStoreE5 storeMappedE5 leaveE5
  entryLeaveE5 leaveStoreMappedE5 in
/-- Forward semantics of the whole (unreduced = v0) e5 leave `leaveE5`, landing in the stock 450 frame. -/
theorem wholeE5_result (s : State) (m : List Bool) (z : SkywalkNat.State)
    (G sg : Bool) (small : Small10 hE5 z) (odd : z.v % 2 = 1)
    (adjTight : high hE5 10 z + 1 < 2 ^ adjWE5)
    (fit : TrueMiddleE5.F z < 2 ^ liveWE5)
    (nextSmall : Shadow7.SmallIfFar nextHE5 15 (step^[10] z))
    (ready : onRailsE5 10 (SkywalkRails.encode G sg
      (step^[10] (TrueMiddleE5.r z)).u (step^[10] (TrueMiddleE5.r z)).v) s.basis)
    (fresh : s.basis (e0E5 + 5) = false)
    (scratch : ∀ q ∈ 1556 :: 1557 :: 1558 :: fullCE5, s.basis q = false)
    (temp : ∀ p ∈ longPairsE5, s.basis p.2 = false)
    (clean : ∀ q ∈ carriesE5, s.basis q = false)
    (cPool : ∀ q : Nat, 1613 ≤ q → q ≤ 1614 → s.basis q = false)
    (crtScratch : ∀ k < 10, s.basis (poolWE5 (12 + k)) = false)
    (padding : ∀ i, adjWE5 ≤ i → i < wpE5 + 10 → s.basis (bankWE5 i) = false)
    (bank : regValue ysE5 s.basis = if far hE5 10 z then high hE5 10 z else 0)
    (zero : ∀ q ∈ watchedE5, s.basis q = false)
    (par : oddReadE5 s.basis = oddBits (letters 10 (TrueMiddleE5.r z)))
    (farBit : s.basis (e0E5 + 3) = decide (far hE5 10 z))
    (sideBit : s.basis (e0E5 + 4) = (decide (far hE5 10 z) && decide (2 ^ hE5 ≤ z.u)))
    (events : right10 (actualMode10 hE5 z) = true →
      ∀ i < 10, i ≤ key10 (actualMode10 hE5 z) → s.basis (swapsE5 i) = decide (i = key10 (actualMode10 hE5 z)))
    (flag : (s.basis (e0E5 + 4) ^^ (s.basis (e0E5 + 3) && s.basis (swapsE5 0))) =
      decide (Shadow.far hE5 10 z ∧ farKey10 hE5 z = 0)) :
    let a := step^[10] z
    let sign := PortalValues.negative sg a.u
    let mag := a.u - sign.toNat
    let nf := decide (far nextHE5 15 a)
    let active := decide (far hE5 10 z)
    let v := run storeMappedE5 m s
    let out := run leaveE5 m s
    out.phase = s.phase ∧
    out.basis (nextE0E5 + 3) = nf ∧
    out.basis (nextE0E5 + 4) = (nf && decide (2 ^ nextHE5 ≤ a.u)) ∧
    out.basis (nextE0E5 + 5) = sign ∧
    out.basis (nextE0E5 + 6) = active ∧
    out.basis (nextE0E5 + 7) = (active && decide (2 ^ hE5 ≤ z.u)) ∧
    out.basis (nextE0E5 + 8) = (active && crossE5 z) ∧
    (∀ q ∈ historyE5, out.basis q = s.basis q) ∧
    (∀ i : Fin lowsE5,
      let pos := (a.u + a.v).testBit (hE5 + i.val)
      let neg := mag.testBit (hE5 + i.val) ^^ sign
      out.basis (a0E5 - 1 + i.val) = (if G then neg else pos) ∧
      out.basis (b0E5 - 1 + i.val) = (if G then pos else neg)) ∧
    (∀ i : Fin (nextWpE5 - 2),
      out.basis (b0E5 + lowsE5 - 1 + i.val) = (a.u + a.v).testBit (hE5 + lowsE5 + i.val)) ∧
    (∀ q, out.basis q = writeBit v.basis (e0E5 + 4) false (LeaveRelocation.source movesE5 q)) := by
  obtain ⟨hsE, hhE, hnH, he0, ha0, hb0, hwp, hadj, hlw, hlo, hnw, hne0, hsA, hsB⟩ := tailNumsE5
  have hpgeo := pendingE5_geo
  have hmt := movesE5_targets
  have hc := coreE5_result s m z G sg small odd adjTight fit ready fresh scratch temp clean
    (clean scrAE5 (List.mem_map.mpr ⟨10, List.mem_range.mpr (by omega), rfl⟩))
    (clean scrBE5 (List.mem_map.mpr ⟨11, List.mem_range.mpr (by omega), rfl⟩)) crtScratch
    padding bank zero par farBit sideBit events flag
  have hbs := beforeStoreE5_result s m z G sg small odd adjTight fit nextSmall ready fresh scratch temp clean
    crtScratch padding bank zero par farBit sideBit events flag
  dsimp only at hc hbs
  have hprev : s.basis (sE5 + 25) = G := by
    have h := ready.2.2.1
    rw [previousE5]; cases G <;> exact h
  have hlc := lowCloseE5_result s (run beforeStoreE5 m s) (m.drop (measurementCount beforeStoreE5))
    G (PortalValues.negative sg (step^[10] z).u) ((step^[10] z).u + (step^[10] z).v)
    ((step^[10] z).u - (PortalValues.negative sg (step^[10] z).u).toNat)
    hprev hbs.2.2.2.2.2.2.2.1 hbs.2.2.2.2.2.2.1 hbs.2.2.2.2.2.2.2.2.1
  dsimp only at hlc
  let v := run storeMappedE5 m s
  have hv_eq : v = run (GateMirror.forward leaveLowCloseE5) (m.drop (measurementCount beforeStoreE5))
      (run beforeStoreE5 m s) := by simp only [v, storeMappedE5, run_append, run_take]
  have notLow (q : Wire) (hq : (q < a0E5 - 1 ∨ a0E5 + lowsE5 - 1 ≤ q) ∧
      (q < b0E5 - 1 ∨ b0E5 + lowsE5 - 1 ≤ q)) : q ∉ RailPair.sites lowE5 := by
    intro hm; obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hm; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
    rw [List.mem_range] at hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with rfl | rfl <;> (unfold Wire at *; omega)
  have notHist (q : Wire) (hq : q < sE5 + 16 ∨ sE5 + 25 < q) : q ∉ historyE5 := by
    intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi; unfold Wire at *; omega
  have notSM (q : Wire) (hq : q < b0E5 ∨ b0E5 + (lowsE5 - 1) ≤ q) : q ∉ smallME5 := by
    intro hm; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hi; unfold Wire at *; omega
  have hv_bs (q : Wire) (hl : (q < a0E5 - 1 ∨ a0E5 + lowsE5 - 1 ≤ q) ∧
      (q < b0E5 - 1 ∨ b0E5 + lowsE5 - 1 ≤ q))
      (hh : q < sE5 + 16 ∨ sE5 + 25 < q) : v.basis q = (run beforeStoreE5 m s).basis q := by
    rw [hv_eq]; exact hlc.2.2.2 q (notLow q hl) (notHist q hh)
  have hv_c (q : Wire) (h6 : q ≠ 1556) (h7 : q ≠ 1557) (h8 : q ≠ 1558)
      (hl : (q < a0E5 - 1 ∨ a0E5 + lowsE5 - 1 ≤ q) ∧ (q < b0E5 - 1 ∨ b0E5 + lowsE5 - 1 ≤ q))
      (hh : q < sE5 + 16 ∨ sE5 + 25 < q) : v.basis q = (run coreE5Prog m s).basis q :=
    (hv_bs q hl hh).trans ((hbs.2.2.2.2.2.2.2.2.2.1 q h6 h7 h8).trans
      (hbs.2.2.2.2.2.2.2.2.2.2 q h7 h8 (notSM q (by unfold Wire at hl ⊢; omega))))
  have hv3 : v.basis (e0E5 + 3) = decide (far hE5 10 z) :=
    (hv_c _ (by (try unfold Wire); omega) (by (try unfold Wire); omega) (by (try unfold Wire); omega)
      (by (try unfold Wire); omega) (by (try unfold Wire); omega)).trans hc.2.2.2.2.1
  have hv4 : v.basis (e0E5 + 4) = (decide (far hE5 10 z) && decide (2 ^ hE5 ≤ z.u)) :=
    (hv_c _ (by (try unfold Wire); omega) (by (try unfold Wire); omega) (by (try unfold Wire); omega)
      (by (try unfold Wire); omega) (by (try unfold Wire); omega)).trans hc.2.2.2.2.2.1
  have hv6 : v.basis (e0E5 + 6) = (decide (far hE5 10 z) && HighBankSum.crossBit (TrueMiddleE5.d z)) :=
    (hv_c _ (by (try unfold Wire); omega) (by (try unfold Wire); omega) (by (try unfold Wire); omega)
      (by (try unfold Wire); omega) (by (try unfold Wire); omega)).trans hc.2.2.2.2.2.2.2.1
  have hnear := (actualMode10_props hE5 z).2.2.2.2.2
  have hv7 : v.basis (e0E5 + 7) = (decide (far hE5 10 z) && decide (2 ^ hE5 ≤ z.u)) :=
    ((hv_c _ (by (try unfold Wire); omega) (by (try unfold Wire); omega) (by (try unfold Wire); omega)
      (by (try unfold Wire); omega) (by (try unfold Wire); omega)).trans hc.2.2.2.2.2.2.2.2.1).trans hnear
  have hv1556 : v.basis 1556 = false :=
    (hv_bs 1556 (by (try unfold Wire); omega) (by (try unfold Wire); omega)).trans hbs.2.1
  have hval4 : v.basis (e0E5 + 4) = (v.basis (e0E5 + 7) && !HighBankControl.parity v.basis closeRecsE5) := by
    have hp0 : HighBankControl.parity v.basis closeRecsE5 = false := rfl
    rw [hp0, Bool.not_false, Bool.and_true, hv4, hv7]
  have hclose : run leaveE5 m s =
      ⟨v.phase, fun q => writeBit v.basis (e0E5 + 4) false (LeaveRelocation.source movesE5 q)⟩ := by
    rw [leaveE5_split, run_append, run_take, closeE5_parts, run_append, run_take,
      closeFlagE5, Shadow7.parity_run (e0E5 + 7) (e0E5 + 4) 1556 closeRecsE5 v _
        (by (try unfold Wire); omega) (by (try unfold Wire); omega) (by (try unfold Wire); omega)
        hpgeo.2.2.2.2.2.2.1 hpgeo.2.2.2.2.2.2.2.1 hv1556 hval4,
      LeaveRelocation.actual _ hpgeo.2.2.2.2.2.2.2.2]
  have wb_ne (q : Wire) (hq : q ≠ e0E5 + 4) : writeBit v.basis (e0E5 + 4) false q = v.basis q := by
    simp [writeBit, Function.update, hq]
  dsimp only
  refine ⟨by rw [hclose, hv_eq, hlc.1, hbs.1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun q => by rw [hclose]⟩
  · rw [hclose]; dsimp only; rw [hmt.1, wb_ne _ (by (try unfold Wire); omega),
      hv_bs _ (by (try unfold Wire); omega) (by (try unfold Wire); omega)]; exact hbs.2.2.1
  · rw [hclose]; dsimp only; rw [hmt.2.1, wb_ne _ (by (try unfold Wire); omega),
      hv_bs _ (by (try unfold Wire); omega) (by (try unfold Wire); omega)]; exact hbs.2.2.2.1
  · rw [hclose]; dsimp only; rw [hmt.2.2.1, wb_ne _ (by (try unfold Wire); omega),
      hv_bs _ (by (try unfold Wire); omega) (by (try unfold Wire); omega)]; exact hbs.2.2.2.2.2.2.1
  · rw [hclose]; dsimp only; rw [hmt.2.2.2.1, wb_ne _ (by (try unfold Wire); omega)]; exact hv3
  · rw [hclose]; dsimp only; rw [hmt.2.2.2.2.1, wb_ne _ (by (try unfold Wire); omega)]; exact hv7
  · rw [hclose]; dsimp only; rw [hmt.2.2.2.2.2.1, wb_ne _ (by (try unfold Wire); omega)]; exact hv6
  · intro q hq; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    rw [hclose]; dsimp only; rw [hmt.2.2.2.2.2.2.2.2 ⟨i, hi⟩, wb_ne _ (by (try unfold Wire); omega), hv_eq]
    exact hlc.2.1 _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  · intro i
    have hi := i.isLt
    rw [hclose]; dsimp only; rw [(hmt.2.2.2.2.2.2.2.1 i).1, (hmt.2.2.2.2.2.2.2.1 i).2,
      wb_ne _ (by (try unfold Wire); omega), wb_ne _ (by (try unfold Wire); omega), hv_eq]
    exact hlc.2.2.1 i
  · intro i
    have hi := i.isLt
    have hbw := bankRowsE5 ⟨i.val, by omega⟩
    dsimp only at hbw
    rw [hclose]; dsimp only; rw [(hmt.2.2.2.2.2.2.1 i).1]
    have hidx : lowsE5 + i.val < wpE5 + 10 := by omega
    rw [wb_ne _ (by (try unfold Wire at *); omega),
      hv_bs _ (by (try unfold Wire at *); omega) (by (try unfold Wire at *); omega)]
    have hlv := hbs.2.2.2.2.2.1 (lowsE5 + i.val) hidx
    have hle : liveE5 (lowsE5 + i.val) = bankWE5 (lowsE5 + i.val) := if_neg (by omega)
    have hF : (TrueMiddleE5.F z).testBit (lowsE5 + i.val) =
        ((step^[10] z).u + (step^[10] z).v).testBit (lowsE5 + i.val + hE5) := by
      unfold TrueMiddleE5.F HighBankSum.total; exact Nat.testBit_div_two_pow ..
    rw [hle] at hlv
    rw [hlv, hF]
    exact congrArg _ (by omega)


end ECDSAAdd.Entrant.StairPacket.Shadow10End_h31.LeaveCutE5


namespace ECDSAAdd.Entrant.StairPacket.Shadow10End_h31.LeaveCutE5

open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket ECDSAAdd.Entrant.StairPacket.Partial ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.Shadow ECDSAAdd.Entrant.StairPacket.LeaveSelector
open ECDSAAdd.Entrant.StairPacket.Shadow10End ECDSAAdd.Entrant.StairPacket.Shadow10Math
open ECDSAAdd.Entrant.StairPacket.CRTBarrel.LeaveSplice
open SkywalkNat IntegerHigh

set_option maxRecDepth 8000
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ### Section 1: tape independence and `barrelE5_roundtrip` -/

private theorem run_basis_anyE5 (p : Program) : ∀ (m n : List Bool) (s s' : State), s.basis = s'.basis →
    (run p m s).basis = (run p n s').basis := by
  induction p with
  | nil => intro _ _ _ _ h; exact h
  | cons i p ih =>
    intro m n s s' h
    cases i <;> simp only [run, measureAndCorrect] <;> apply ih <;> simp [correct_basis, h]

private theorem state_eq_of_pbE5 {a b : State} (hp : a.phase = b.phase) (hb : a.basis = b.basis) : a = b := by
  cases a; cases b; simp only at hp hb; subst hp hb; rfl

private theorem phase_step_anyE5 (P Q : Program) (s : State)
    (hP : ∀ t, (run P t s).phase = s.phase)
    (hPQ : ∀ t, (run (P ++ Q) t s).phase = s.phase) :
    ∀ m n, (run Q n (run P m s)).phase = (run P m s).phase := by
  intro m n
  have h1 : run P (m.take (measurementCount P) ++ List.replicate (measurementCount P - m.length) false) s = run P m s :=
    state_eq_of_pbE5 ((hP _).trans (hP m).symm) (run_basis_anyE5 P _ m s s rfl)
  let t0 := m.take (measurementCount P) ++ List.replicate (measurementCount P - m.length) false
  have hlen : t0.length = measurementCount P := by simp only [t0, List.length_append, List.length_take, List.length_replicate]; omega
  have hrun := hPQ (t0 ++ n)
  rw [run_append, ← hlen, List.take_left, List.drop_left, h1] at hrun
  exact hrun.trans (hP m).symm

private theorem tagsE5_rangeB2 : ∀ k < 16, 1560 ≤ (tagsE5.getD k 0 : Nat) ∧ (tagsE5.getD k 0 : Nat) ≤ 1584 := by
  intro k hk
  have : ∀ r : Fin 16, 1560 ≤ (tagsE5.getD r.val 0 : Nat) ∧ (tagsE5.getD r.val 0 : Nat) ≤ 1584 := by decide
  exact this ⟨k, hk⟩

private theorem tagsE5_def : ∀ k : Fin 16, tagsE5.getD k.val 1560 = tagsE5.getD k.val 0 := by decide

/-- Two barrel results from the same state and value agree. -/
private theorem result_unique {w : Nat → Wire} {len x : Nat} {s t t' : State}
    (h : HighBankBarrel.Result w len x s t) (h' : HighBankBarrel.Result w len x s t') : t = t' := by
  apply state_eq_of_pbE5 (h.phase.trans h'.phase.symm)
  funext q
  by_cases hm : ∃ i < len, w i = q
  · obtain ⟨i, hi, rfl⟩ := hm; rw [h.bits i hi, h'.bits i hi]
  · have hout : HighBankBarrel.outside w len q := fun i hi e => hm ⟨i, hi, e.symm⟩
    rw [h.frame q hout, h'.frame q hout]

private theorem bankE5_out_of_range (q : Wire) (hq : (1556 ≤ (q : Nat) ∧ (q : Nat) ≤ 1599) ∨ (1603 ≤ (q : Nat) ∧ (q : Nat) ≤ 1700)) :
    HighBankBarrel.outside bankWE5 liveWE5 q := fun i hi e => by
  have hlw : liveWE5 = 31 := rfl
  rcases bankE5_cases (i := i) (by have : wpE5 = 32 := rfl; omega) with ⟨_, eb⟩ | ⟨_, _, eb⟩ | ⟨h29, ⟨_, _⟩ | ⟨_, _⟩⟩
  · rw [eb] at e; unfold Wire at *; omega
  · rw [eb] at e; unfold Wire at *; omega
  · omega
  · omega

attribute [local irreducible] run barrelE5 in
theorem barrelE5_roundtrip (slot : Fin 17) (v : Nat) (u : State) (m n : List Bool)
    (small : v < 2 ^ (liveWE5 - (slot.val - 1)))
    (input : HighBankBarrel.holds bankWE5 liveWE5 (v <<< CRTBarrel.entryShift false slot.val) u)
    (tag : ∀ k < 16, u.basis (tagsE5.getD k 0) = decide (slot.val = k + 1))
    (scratch : ∀ k < 10, u.basis (poolWE5 (12 + k)) = false) :
    run (barrelE5 true) n (run (barrelE5 false) m u) = u := by
  have hf := barrelE5_result false slot v u m small input
    (fun k => by rw [tagsE5_def k]; exact tag k.val k.isLt) scratch
  have htag_out : ∀ k < 16, HighBankBarrel.outside bankWE5 liveWE5 (tagsE5.getD k 0) := fun k hk =>
    bankE5_out_of_range _ (Or.inl (by have := tagsE5_rangeB2 k hk; unfold Wire at *; omega))
  have hscr_out : ∀ k < 10, HighBankBarrel.outside bankWE5 liveWE5 (poolWE5 (12 + k)) := by
    intro k hk i hi e
    have hlw : liveWE5 = 31 := rfl
    rcases poolE5_cases (12 + k) with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, ep⟩
    · omega
    · omega
    · rw [ep] at e
      rcases bankE5_cases (i := i) (by have : wpE5 = 32 := rfl; omega) with ⟨_, eb⟩ | ⟨_, _, eb⟩ | ⟨h29, ⟨_, _⟩ | ⟨_, _⟩⟩
      · rw [eb] at e; unfold Wire at *; omega
      · rw [eb] at e; unfold Wire at *; omega
      · omega
      · omega
  have hshift : CRTBarrel.exitShift false slot.val = CRTBarrel.entryShift true slot.val := by
    simp [CRTBarrel.exitShift, CRTBarrel.entryShift]
  have hshift0 : CRTBarrel.exitShift true slot.val = CRTBarrel.entryShift false slot.val := by
    simp [CRTBarrel.exitShift, CRTBarrel.entryShift]
  have hb := barrelE5_result true slot v (run (barrelE5 false) m u) n small
    (hshift ▸ hf.bits)
    (fun k => by rw [tagsE5_def k]; exact (hf.frame _ (htag_out k.val k.isLt)).trans (tag k.val k.isLt))
    (fun k hk => (hf.frame _ (hscr_out k hk)).trans (scratch k hk))
  apply state_eq_of_pbE5 (hb.phase.trans hf.phase)
  funext q
  by_cases hmem : ∃ i < liveWE5, bankWE5 i = q
  · obtain ⟨i, hi, rfl⟩ := hmem; rw [hb.bits i hi, hshift0, input i hi]
  · have hout : HighBankBarrel.outside bankWE5 liveWE5 q := fun i hi e => hmem ⟨i, hi, e.symm⟩
    exact (hb.frame q hout).trans (hf.frame q hout)

/-! ### Section 2: `bitCheck` certificates and the validity of `beforeE5` / `afterPartE5` -/

private def maskSubE5 (a b : Nat) : Bool := (a ||| b) == b

private theorem masked_subE5 {s : State} {a b : Nat} (hsub : maskSubE5 a b = true)
    (hb : Masked s b) : Masked s a := by
  intro q hq
  have heq : a ||| b = b := of_decide_eq_true hsub
  have htb : (a ||| b).testBit q = b.testBit q := congrArg (fun n : Nat => n.testBit q) heq
  rw [Nat.testBit_or, hq, Bool.true_or] at htb
  exact hb q htb.symm

private theorem tb_shlE5 (a q : Nat) : (1 <<< a).testBit q = decide (a = q) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : a ≤ q
  · by_cases he : a = q
    · subst he; simp
    · have hdiv : 1 / 2 ^ (q - a) = 0 := Nat.div_eq_of_lt (Nat.one_lt_two_pow (by omega))
      rw [decide_eq_true h, Bool.true_and, decide_eq_false he, Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
  · rw [decide_eq_false h, Bool.false_and]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Bool.false_eq_true, false_iff]; omega)

private theorem tb_intE5 (lo w q : Nat) :
    (GateMirror.interval lo w).testBit q = decide (lo ≤ q ∧ q < lo + w) := by
  unfold GateMirror.interval; rw [Nat.testBit_shiftLeft]
  by_cases h1 : lo ≤ q
  · simp only [decide_eq_true h1, Bool.true_and, Nat.testBit_two_pow_sub_one, ge_iff_le]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)
  · simp only [decide_eq_false h1, Bool.false_and]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, Bool.false_eq_true, false_iff, not_and]; omega)

private def chkMaskE5 (gs : List Gate) (post allow : Nat) : Bool :=
  match bitCheck gs post with
  | some pre => maskSubE5 pre allow
  | none => false

private theorem ready_chkE5 (gs : List Gate) (s : State) (post allow : Nat)
    (hc : chkMaskE5 gs post allow = true) (hallow : Masked s allow) :
    Ready s gs ∧ Masked (run (GateMirror.forward gs) [] s) post := by
  unfold chkMaskE5 at hc
  cases hx : bitCheck gs post with
  | none => simp [hx] at hc
  | some pre =>
    simp only [hx] at hc
    have hs := bit_sound gs s pre post hx (masked_subE5 hc hallow)
    exact ⟨hs.2.1, hs.2.2⟩

def afterHeadE5 : List Gate :=
  fix8E5 ++ glueG3E5 ++ (keptE5 ++ wordGM scrBE5 columnsE5) ++
  fix10E5 ++ leaveFix11E5 sE5 hE5 ++ leaveFix12E5 sE5 ++ lowSignE5

def lowRestE5 : List Gate :=
  let L := lowsE5 - 1
  let bs := (List.range L).map (b0E5 + ·)
  [.cx (a0E5 - 1) 1557, .x 1557, .make (b0E5 - 1) 1557 1558] ++
  ((List.range L).map fun i => .make 1556 (a0E5 + i) (b0E5 + i)) ++ xsG bs ++
  addG bs ((List.range (L - 1)).map (1559 + ·)) 1558 ++ xsG bs ++
  [.pop (b0E5 - 1) 1557 1558, .cx (a0E5 - 1) 1557, .x 1557]

private def storePart1MidE5 : List Gate :=
  let L := lowsE5; let top := a0E5 + L - 2; let H := liveWE5 - L
  let hi := (List.range H).map fun i => bankWE5 (L + i)
  let seq := fun i => if i = 0 then top else bankWE5 (L + i - 1)
  [.x top] ++ xsG hi ++ chainG storeWE5 seq [.cx (storeWE5 (H + 1)) 1557, .x 1557] 0 (H + 1) ++
  xsG hi.reverse ++ [.x top]

private def storePart1E5 : List Gate := [.x 1558] ++ storePart1MidE5 ++ [.x 1558]

private def storePart2E5 : List Gate :=
  let L := lowsE5; let seq2 := (List.range (L - 1)).map (b0E5 - 1 + ·)
  [.x 1558] ++ xsG seq2 ++
  chainG (1558 + ·) (b0E5 - 1 + ·) [.cx (1558 + (L - 1)) 1556, .x 1556] 0 (L - 1) ++
  xsG seq2.reverse ++ [.x 1558]

/-- 1556..1592 (scratch, selector, tags with the five dummies, chain, sign/product) and the controls. -/
private def preMaskE5 : Nat :=
  GateMirror.interval 1556 37 ||| (1 <<< (e0E5 + 6)) ||| (1 <<< (e0E5 + 7))

private theorem unredE5_proper :
    beforeE5.all proper = true ∧ afterPartE5.all proper = true := by
  decide +kernel

private theorem unredE5_checks :
    chkMaskE5 (entryLeaveE5 ++ selPrefixE5) 0 preMaskE5 = true ∧
    chkMaskE5 afterHeadE5 0 (1 <<< (scrBE5 : Nat)) = true ∧
    chkMaskE5 lowRestE5 (1 <<< 1558) (GateMirror.interval b0E5 (lowsE5 - 1) ||| GateMirror.interval 1557 36) = true ∧
    chkMaskE5 storePart1E5 (GateMirror.interval 1559 34) (GateMirror.interval 1559 34) = true ∧
    chkMaskE5 storePart2E5 0 (GateMirror.interval 1559 34) = true ∧
    (entryLeaveE5 ++ selPrefixE5).all (fun g =>
      decide ((GateMirror.target g < 1593 ∨ (e0E5 ≤ GateMirror.target g ∧ GateMirror.target g ≤ e0E5 + 9)) ∧
        (GateMirror.target g < a0E5 + 12 ∨ a0E5 + 29 < GateMirror.target g))) = true ∧
    storePart1MidE5.all (fun g => decide (GateMirror.target g ≠ 1558)) = true := by
  decide +kernel

private theorem beforeE5_splitB2 :
    beforeE5 = (entryLeaveE5 ++ selPrefixE5) ++ leaveAdjustE5 := by
  simp only [beforeE5, entryLeaveE5, selPrefixE5, List.append_assoc]

private theorem afterPartE5_split4 :
    afterPartE5 = afterHeadE5 ++ (lowRestE5 ++ (leaveStoreMappedE5 ++ (leaveLowCloseE5 ++ leaveCloseE5))) := by
  simp only [afterPartE5, afterHeadE5, lowRestE5, leaveLowStoreE5, lowSignE5, keptE5, List.append_assoc,
    List.cons_append, List.nil_append]

private theorem storeMappedE5_split3 :
    leaveStoreMappedE5 = storePart1E5 ++ ([.make 1556 1557 1558] ++ storePart2E5) := by
  simp only [leaveStoreMappedE5, storePart1E5, storePart1MidE5, storePart2E5, List.append_assoc,
    List.cons_append, List.nil_append]

private theorem leaveAdjustE5_fwdB2 :
    GateMirror.forward leaveAdjustE5 =
      [.CX (e0E5 + 6) (e0E5 + 3)] ++ HighBankAdjust.adjust ysE5 carriesE5 (e0E5 + 3) 1591 := by
  simp only [leaveAdjustE5, leaveAdjustCoreE5, forward_app]; congr 1

private theorem coreE5_split_b2 :
    coreE5Prog = (GateMirror.forward beforeE5 ++ barrelE5 false) ++ GateMirror.forward afterHeadE5 := by
  simp only [coreE5Prog, afterHeadE5, keptE5, forward_app, List.append_assoc]

private theorem full_rel_splitE5 :
    fullProgE5 ++ releaseMaskPE5 = coreE5Prog ++ GateMirror.forward lowRestE5 := by
  have hls := lowStoreE5_parts
  have hls2 : GateMirror.forward leaveLowStoreE5 =
      GateMirror.forward lowSignE5 ++ GateMirror.forward lowRestE5 := by
    unfold leaveLowStoreE5 lowSignE5 lowRestE5
    simp only [GateMirror.forward, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.cons_append, List.nil_append]
  rw [hls2] at hls
  have htail := List.append_cancel_left hls
  simp only [fullProgE5, List.append_assoc]; rw [← htail]

private theorem lowCloseE5_noMake : NoMake leaveLowCloseE5 := by
  unfold leaveLowCloseE5
  exact noMake_append (noMake_append (noMake_xsG _) (noMake_map _ _ (fun _ _ => rfl)))
    (noMake_flatMap _ _ (fun _ _ => noMake_cswapG _ _ _))

private theorem tailCloseE5_noMake : NoMake (leaveLowCloseE5 ++ leaveCloseE5) := by
  unfold leaveCloseE5 closeFlagE5
  exact noMake_append lowCloseE5_noMake (noMake_append (Shadow7.noMake_parityG _ _ _ _) (noMake_swapsG _))

private theorem relMaskE5_notDst (q : Wire) (h1 : q ≠ 1558) (h2 : q ≠ 1557) :
    q ∉ releaseMaskPE5.map LeaveReadoutFrame.destination := by
  intro hm; simp only [releaseMaskPE5, GateMirror.forward, front, GateMirror.erase, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false, LeaveReadoutFrame.destination] at hm
  rcases hm with rfl | rfl | rfl <;> contradiction

private theorem run_cxB2 (a b : Wire) (t : List Bool) (s : State) :
    run [.CX a b] t s = ⟨s.phase, writeBit s.basis b (s.basis b ^^ s.basis a)⟩ := rfl
private theorem mc_cxB2 (a b : Wire) : measurementCount [.CX a b] = 0 := rfl
private theorem run_xE5 (a : Wire) (t : List Bool) (s : State) :
    run [.X a] t s = ⟨s.phase, writeBit s.basis a (!s.basis a)⟩ := rfl
private theorem run_ccxE5 (a b c : Wire) (t : List Bool) (s : State) :
    run [.CCX a b c] t s = ⟨s.phase, writeBit s.basis c (s.basis c ^^ (s.basis a && s.basis b))⟩ := rfl
private theorem forward_makeE5 (a b t : Wire) : GateMirror.forward [.make a b t] = [.CCX a b t] := rfl
private theorem forward_map_destE5 (gs : List Gate) :
    (GateMirror.forward gs).map LeaveReadoutFrame.destination = gs.map GateMirror.target := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases g <;> (change _ :: (GateMirror.forward gs).map LeaveReadoutFrame.destination = _; rw [ih]; rfl)

private theorem storePart1_fwdE5 :
    GateMirror.forward storePart1E5 = [.X 1558] ++ GateMirror.forward storePart1MidE5 ++ [.X 1558] := by
  simp only [storePart1E5, forward_app]; rfl

private theorem leaveE5_def :
    leaveE5 = (GateMirror.forward beforeE5 ++ barrelE5 false) ++ GateMirror.forward afterPartE5 := rfl

private theorem leaveInvE5_def :
    leaveInvE5 = (inverse afterPartE5 ++ barrelE5 true) ++ inverse beforeE5 := rfl

private theorem middle_geoE5 : ((e0E5 + 3) :: (ysE5 ++ carriesE5)).Nodup := by decide +kernel

private theorem ys_not_1591 : (1591 : Wire) ∉ ysE5 := by decide +kernel

private theorem carriesE5_len : carriesE5.length + 1 = ysE5.length := by decide

section RoundtripE5

attribute [local irreducible] run SkywalkNat.step Shadow.far LeaveSelector.sim barrelE5 coreE5Prog fullProgE5
  beforeStoreE5 storeMappedE5 leaveE5 leaveInvE5 beforeE5 afterPartE5
  GateMirror.forward entryLeaveE5 selPrefixE5 leaveAdjustE5 leaveAdjustCoreE5 afterHeadE5 lowRestE5 glueG3E5
  leaveStoreMappedE5 storePart1E5 storePart1MidE5 storePart2E5 leaveLowCloseE5 leaveCloseE5
  HighBankAdjust.adjust

/-- The pool (adjust carries) is untouched by the entry and the selector. -/
private theorem hcar_afterE5 (s : State) (clean : ∀ q ∈ carriesE5, s.basis q = false) :
    ∀ q ∈ carriesE5, (run (GateMirror.forward (entryLeaveE5 ++ selPrefixE5)) [] s).basis q = false := by
  have hchk := unredE5_checks.2.2.2.2.2.1
  intro q hq
  have hnotDst : q ∉ (GateMirror.forward (entryLeaveE5 ++ selPrefixE5)).map LeaveReadoutFrame.destination := by
    rw [forward_map_destE5]; intro hm; obtain ⟨g, hg', e⟩ := List.mem_map.mp hm
    have ht := of_decide_eq_true (List.all_eq_true.mp hchk g hg'); rw [e] at ht
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
    have hadj : adjWE5 = 31 := rfl
    have he0 : e0E5 = 1600 := rfl
    have ha0 : a0E5 = 498 := rfl
    rcases poolE5_cases i with ⟨_, ep⟩ | ⟨_, _, ep⟩ | ⟨_, ep⟩ <;> (rw [ep] at ht; unfold Wire at *; omega)
  exact (LeaveReadoutFrame.preserved _ _ _ _ hnotDst).trans (clean q hq)

/-- The state just before the adjust (after the `cx (e0+6) (e0+3)` that opens `leaveAdjustE5`). -/
private def uPreE5 (s : State) (m : List Bool) : State :=
  let u := run (GateMirror.forward (entryLeaveE5 ++ selPrefixE5)) m s
  ⟨u.phase, writeBit u.basis (e0E5 + 3) (u.basis (e0E5 + 3) ^^ u.basis (e0E5 + 6))⟩

/-- The adjust at the end of `beforeE5`, and its clean carries. -/
private theorem beforeE5_adjust (s : State) (m : List Bool) (clean : ∀ q ∈ carriesE5, s.basis q = false) :
    run (GateMirror.forward beforeE5) m s =
      run (HighBankAdjust.adjust ysE5 carriesE5 (e0E5 + 3) 1591)
        (m.drop (measurementCount (GateMirror.forward (entryLeaveE5 ++ selPrefixE5)))) (uPreE5 s m) ∧
    (∀ q ∈ carriesE5, (uPreE5 s m).basis q = false) := by
  constructor
  · rw [beforeE5_splitB2, forward_app, run_append, run_take, leaveAdjustE5_fwdB2, run_append, run_take, run_cxB2,
      mc_cxB2, List.drop_zero]; rfl
  · intro q hq
    have hne3 : q ≠ e0E5 + 3 := by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq; rw [List.mem_range] at hi
      have hadj : adjWE5 = 31 := rfl
      have he0 : e0E5 = 1600 := rfl
      rcases poolE5_cases i with ⟨_, ep⟩ | ⟨_, _, ep⟩ | ⟨_, ep⟩ <;> (rw [ep]; unfold Wire at *; omega)
    have hba := run_basis_anyE5 (GateMirror.forward (entryLeaveE5 ++ selPrefixE5)) m [] s s rfl
    simp only [uPreE5, writeBit, Function.update_of_ne hne3]
    rw [congrFun hba q]; exact hcar_afterE5 s clean q hq

private theorem beforeE5_valid (s : State) (z : SkywalkNat.State) (g0 s0 : Bool) (h : InputsE5 s z g0 s0) :
    Valid s beforeE5 ∧ (∀ t, (run (GateMirror.forward beforeE5) t s).phase = s.phase) := by
  have he0 : e0E5 = 1600 := rfl
  have hbf_clean : Masked s preMaskE5 := by
    intro q hq; unfold preMaskE5 at hq
    rw [Nat.testBit_or, Nat.testBit_or, tb_intE5, tb_shlE5, tb_shlE5] at hq
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hq
    rcases hq with (⟨h1, h2⟩ | h6) | h7
    · by_cases h59 : q < 1559
      · have hq' : q = 1556 ∨ q = 1557 ∨ q = 1558 := by omega
        rcases hq' with rfl | rfl | rfl <;> exact h.scratch _ (by simp)
      · exact h.zero q (by simp only [watchedE5, List.mem_append, List.mem_range'_1]; right; omega)
    · rw [← h6]; exact h.zero _ (by simp [watchedE5])
    · rw [← h7]; exact h.zero _ (by simp [watchedE5])
  have hbf1 := ready_chkE5 _ s 0 preMaskE5 unredE5_checks.1 hbf_clean
  have hbf2 : Ready (run (GateMirror.forward (entryLeaveE5 ++ selPrefixE5)) [] s) leaveAdjustE5 := by
    have hys_out : ∀ y ∈ ysE5, y ∉ carriesE5 := by
      have hnd := middle_geoE5
      intro y hy hc
      exact (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2 y hy y hc rfl
    have h3_out : (e0E5 + 3 : Wire) ∉ carriesE5 := by
      have hnd := middle_geoE5
      intro hc; exact (List.nodup_cons.mp hnd).1 (List.mem_append_right _ hc)
    have hcar_nd : carriesE5.Nodup := (List.nodup_append.mp (List.nodup_cons.mp middle_geoE5).2).2.1
    have hadj_safe : Safe leaveAdjustE5 (fun q => q ∈ carriesE5) (fun q => q ∈ carriesE5) := by
      unfold leaveAdjustE5 leaveAdjustCoreE5 adjustG
      exact safe_append (safe_lit (fun g hg' => by simp at hg'; subst hg'; rfl)
        (fun g hg' => by simp at hg'; subst hg'; exact h3_out))
        (safe_append (safe_frame' (noMake_cxsG _ _) (allAT_cxsG _ _ trivial hys_out))
          (safe_append (safe_addG _ _ _ _ (fun _ h => h) hcar_nd hys_out)
            (safe_frame' (noMake_cxsG _ _) (allAT_cxsG _ _ trivial hys_out))))
    exact (hadj_safe _ (hcar_afterE5 s h.clean)).1
  have hbf_ready : Ready s beforeE5 := by rw [beforeE5_splitB2]; exact ready_append _ _ s hbf1.1 hbf2
  have hph := (beforeE5_barrelInputs s [] z (flagsE5 z g0 s0).1 (flagsE5 z g0 s0).2 ⟨h.farSmall, h.endSmall⟩ h.odd
    h.adjTight h.fit h.ready h.fresh h.scratch h.temp h.clean (h.cPool _ (by decide) (by decide))
    (h.cPool _ (by decide) (by decide)) h.crtScratch h.padding h.bank h.zero
    (recordedParityE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record) h.far h.side
    (recordedEventsE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record).2
    (recordedFlagE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record h.far h.side)).1
  have hprop : ∀ g ∈ beforeE5, proper g = true := List.all_eq_true.mp unredE5_proper.1
  exact ⟨⟨hprop, all_prepared _ s hprop hph, hbf_ready⟩, hph⟩

/-- The barrel in the middle of the leave: roundtrip, phase and frame. -/
private theorem barrelE5_mid_rt (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : InputsE5 s z g0 s0) :
    let uB := run (GateMirror.forward beforeE5) m s
    let uA := run (barrelE5 false) (m.drop (measurementCount (GateMirror.forward beforeE5))) uB
    (∀ t, run (barrelE5 true) t uA = uB ∧ run (barrelE5 false) t uB = uA) ∧
    (∀ q, HighBankBarrel.outside bankWE5 liveWE5 q → uA.basis q = uB.basis q) ∧ uA.phase = uB.phase := by
  intro uB uA
  obtain ⟨_, hsmall, hholds, htag, hscr⟩ := beforeE5_barrelInputs s m z (flagsE5 z g0 s0).1 (flagsE5 z g0 s0).2
    ⟨h.farSmall, h.endSmall⟩ h.odd h.adjTight h.fit h.ready h.fresh h.scratch h.temp h.clean
    (h.cPool _ (by decide) (by decide)) (h.cPool _ (by decide) (by decide)) h.crtScratch h.padding h.bank h.zero
    (recordedParityE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record) h.far h.side
    (recordedEventsE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record).2
    (recordedFlagE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record h.far h.side)
  have res (t : List Bool) := barrelE5_result false _ _ uB t hsmall hholds
    (fun r => by rw [tagsE5_def r]; exact htag r.val r.isLt) hscr
  have hA (t : List Bool) : run (barrelE5 false) t uB = uA := result_unique (res t) (res _)
  refine ⟨fun t => ⟨?_, hA t⟩, fun q hq => (res _).frame q hq, (res _).phase⟩
  rw [← hA []]
  exact barrelE5_roundtrip _ _ uB [] t hsmall hholds htag hscr

private theorem afterPartE5_valid (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : InputsE5 s z g0 s0) :
    let uB := run (GateMirror.forward beforeE5) m s
    let uA := run (barrelE5 false) (m.drop (measurementCount (GateMirror.forward beforeE5))) uB
    Valid uA afterPartE5 := by
  intro uB uA
  have he0 : e0E5 = 1600 := rfl
  have hb0 : b0E5 = 818 := rfl
  have ha0 : a0E5 = 498 := rfl
  let G := (flagsE5 z g0 s0).1
  let sg := (flagsE5 z g0 s0).2
  have par := recordedParityE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have ev := recordedEventsE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have hflag := recordedFlagE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record h.far h.side
  have c13 : s.basis scrAE5 = false := h.cPool _ (by decide) (by decide)
  have c14 : s.basis scrBE5 = false := h.cPool _ (by decide) (by decide)
  have hwhole (t : List Bool) := wholeE5_result s t z G sg ⟨h.farSmall, h.endSmall⟩ h.odd h.adjTight h.fit
    h.nextFarSmall h.ready h.fresh h.scratch h.temp h.clean h.cPool h.crtScratch h.padding h.bank h.zero par
    h.far h.side ev.2 hflag
  have hcore := coreE5_result s m z G sg ⟨h.farSmall, h.endSmall⟩ h.odd h.adjTight h.fit h.ready h.fresh h.scratch
    h.temp h.clean c13 c14 h.crtScratch h.padding h.bank h.zero par h.far h.side ev.2 hflag
  have hbs := beforeStoreE5_result s m z G sg ⟨h.farSmall, h.endSmall⟩ h.odd h.adjTight h.fit h.nextFarSmall
    h.ready h.fresh h.scratch h.temp h.clean h.crtScratch h.padding h.bank h.zero par h.far h.side ev.2 hflag
  have hbf_ph := (beforeE5_valid s z g0 s0 h).2
  obtain ⟨hmid, hbar_fr, hAp⟩ := barrelE5_mid_rt s m z g0 s0 h
  -- phase of the after part, from the whole leave's phase
  have haf_phase : ∀ t, (run (GateMirror.forward afterPartE5) t uA).phase = uA.phase := fun t => by
    have hP : ∀ t', (run (GateMirror.forward beforeE5 ++ barrelE5 false) t' s).phase = s.phase := fun t' => by
      rw [run_append, run_take]
      have hbe : run (GateMirror.forward beforeE5) t' s = uB :=
        state_eq_of_pbE5 ((hbf_ph t').trans (hbf_ph m).symm) (run_basis_anyE5 _ t' m s s rfl)
      rw [hbe, (hmid _).2]
      exact hAp.trans (hbf_ph m)
    have hPQ : ∀ t', (run ((GateMirror.forward beforeE5 ++ barrelE5 false) ++
        GateMirror.forward afterPartE5) t' s).phase = s.phase := fun t' => by
      rw [← leaveE5_def]; exact (hwhole t').1
    have hp := phase_step_anyE5 _ _ s hP hPQ m t
    rwa [show run (GateMirror.forward beforeE5 ++ barrelE5 false) m s = uA by simp only [uA, uB, run_append, run_take]] at hp
  -- 1614 is clean at uA
  have h1614_uA : uA.basis scrBE5 = false := by
    have hout14 : HighBankBarrel.outside bankWE5 liveWE5 scrBE5 :=
      bankE5_out_of_range _ (Or.inr ⟨by decide, by decide⟩)
    rw [hbar_fr scrBE5 hout14]
    obtain ⟨heq, hcarPre⟩ := beforeE5_adjust s m h.clean
    change (run (GateMirror.forward beforeE5) m s).basis scrBE5 = false
    rw [heq]
    have hnout : (scrBE5 : Wire) ∉ ysE5 := by decide +kernel
    have h14_mem : (scrBE5 : Wire) ∈ carriesE5 := by decide +kernel
    have hadj := HighBankAdjust.correct ysE5 carriesE5 (e0E5 + 3) 1591 middle_geoE5 ys_not_1591 carriesE5_len
      (uPreE5 s m) (m.drop (measurementCount (GateMirror.forward (entryLeaveE5 ++ selPrefixE5)))) hcarPre
    exact (hadj.2.1 scrBE5 hnout).trans (hcarPre scrBE5 h14_mem)
  have h14_mask : Masked uA (1 <<< (scrBE5 : Nat)) := fun q hq => by
    rw [tb_shlE5] at hq; rw [← of_decide_eq_true hq]; exact h1614_uA
  have hrA1 := ready_chkE5 afterHeadE5 uA 0 (1 <<< (scrBE5 : Nat)) unredE5_checks.2.1 h14_mask
  let uCore := run (GateMirror.forward afterHeadE5) [] uA
  have huCore_basis : uCore.basis = (run coreE5Prog m s).basis := by
    rw [coreE5_split_b2, run_append, run_take,
      show run (GateMirror.forward beforeE5 ++ barrelE5 false) m s = uA by simp only [uA, uB, run_append, run_take]]
    exact run_basis_anyE5 _ [] _ uA uA rfl
  have hrA2 := ready_chkE5 lowRestE5 uCore (1 <<< 1558)
    (GateMirror.interval b0E5 (lowsE5 - 1) ||| GateMirror.interval 1557 36)
    unredE5_checks.2.2.1 (fun q hq => by
      rw [Nat.testBit_or, tb_intE5, tb_intE5, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hq
      rw [huCore_basis]
      have hlows : lowsE5 = 10 := rfl
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hm : regValue fullME5 (run coreE5Prog m s).basis = 0 := hcore.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        exact (regValue_zero _ _).mp hm q
          (List.mem_map.mpr ⟨q - b0E5, List.mem_range.mpr (by omega), by (try unfold Wire); omega⟩)
      · by_cases h57 : (q : Nat) = 1557
        · rw [h57]; exact hcore.2.2.2.2.2.2.2.2.2.2.1
        · by_cases h58 : (q : Nat) = 1558
          · rw [h58]; exact hcore.2.2.2.2.2.2.2.2.2.2.2.1
          · exact hcore.2.2.2.1 q (by unfold Wire at *; omega) (by unfold Wire at *; omega))
  let uLowR := run (GateMirror.forward lowRestE5) [] uCore
  have huLowR_eq : uLowR.basis = (run (fullProgE5 ++ releaseMaskPE5) m s).basis := by
    rw [full_rel_splitE5, run_append, run_take]; exact run_basis_anyE5 _ [] _ uCore _ huCore_basis
  have hrA3a := ready_chkE5 storePart1E5 uLowR (GateMirror.interval 1559 34)
    (GateMirror.interval 1559 34) unredE5_checks.2.2.2.1 (fun q hq => by
      rw [tb_intE5, decide_eq_true_eq] at hq
      rw [huLowR_eq, run_append, run_take, LeaveReadoutFrame.preserved _ _ _ _
        (relMaskE5_notDst q (by unfold Wire at *; omega) (by unfold Wire at *; omega))]
      have hnotSM : (q : Wire) ∉ smallME5 := by
        intro hm'; obtain ⟨i, hi, e⟩ := List.mem_map.mp hm'; rw [List.mem_range] at hi
        have hl : lowsE5 = 10 := rfl
        unfold Wire at *; omega
      exact (hbs.2.2.2.2.2.2.2.2.2.2 q (by unfold Wire at *; omega) (by unfold Wire at *; omega) hnotSM).trans
        (hcore.2.2.2.1 q hq.1 (by unfold Wire at *; omega)))
  let uP1 := run (GateMirror.forward storePart1E5) [] uLowR
  have huP1_1558 : uP1.basis 1558 = false := by
    have hlow58 : uLowR.basis 1558 = false := hrA2.2 1558 (by rw [tb_shlE5]; decide)
    have hnotMid : (1558 : Wire) ∉ (GateMirror.forward storePart1MidE5).map LeaveReadoutFrame.destination := by
      rw [forward_map_destE5]; intro hm'; obtain ⟨g, hg', e⟩ := List.mem_map.mp hm'
      exact of_decide_eq_true (List.all_eq_true.mp unredE5_checks.2.2.2.2.2.2 g hg') e
    simp only [uP1, storePart1_fwdE5, run_append, run_take, run_xE5, writeBit, Function.update_self]
    rw [LeaveReadoutFrame.preserved _ _ _ _ hnotMid]; simp only [run_xE5, writeBit, Function.update_self, Bool.not_not, hlow58]
  have hrA3c := ready_chkE5 storePart2E5 (run (GateMirror.forward [.make 1556 1557 1558]) [] uP1) 0
    (GateMirror.interval 1559 34) unredE5_checks.2.2.2.2.1 (fun q hq => by
      rw [tb_intE5, decide_eq_true_eq] at hq
      have hb : (run (GateMirror.forward [.make 1556 1557 1558]) [] uP1).basis q = uP1.basis q := by
        simp only [forward_makeE5, run_ccxE5, writeBit, Function.update_of_ne (show q ≠ 1558 by omega)]
      rw [hb]; exact hrA3a.2 q (by rw [tb_intE5, decide_eq_true_eq]; exact hq))
  have hrA3 : Ready uLowR leaveStoreMappedE5 := by
    rw [storeMappedE5_split3]; exact ready_append _ _ uLowR hrA3a.1 (ready_append _ _ uP1 ⟨huP1_1558, trivial⟩ hrA3c.1)
  have hrA4 : Ready (run (GateMirror.forward leaveStoreMappedE5) [] uLowR) (leaveLowCloseE5 ++ leaveCloseE5) :=
    (safe_drop tailCloseE5_noMake _ (fun _ h => h)).1
  have hrTail : Ready uCore (lowRestE5 ++ (leaveStoreMappedE5 ++ (leaveLowCloseE5 ++ leaveCloseE5))) :=
    ready_append _ _ uCore hrA2.1 (ready_append _ _ uLowR hrA3 hrA4)
  have hpO : ∀ g ∈ afterPartE5, proper g = true := List.all_eq_true.mp unredE5_proper.2
  have hrO : Ready uA afterPartE5 := by rw [afterPartE5_split4]; exact ready_append _ _ uA hrA1.1 hrTail
  exact ⟨hpO, all_prepared _ uA hpO haf_phase, hrO⟩

/-- v0: `leaveE5` is the unreduced leave, so the pair is the roundtrip only (INTERFACES v1.2). -/
theorem leaveE5_pair (s : State) (z : SkywalkNat.State) (g0 s0 : Bool) (h : InputsE5 s z g0 s0) :
    ∀ m n, run leaveInvE5 n (run leaveE5 m s) = s := by
  intro m n
  have vBef := (beforeE5_valid s z g0 s0 h).1
  obtain ⟨hmid, _, _⟩ := barrelE5_mid_rt s [] z g0 s0 h
  have vAft := afterPartE5_valid s [] z g0 s0 h
  let uB := run (GateMirror.forward beforeE5) [] s
  let uA := run (barrelE5 false) ([].drop (measurementCount (GateMirror.forward beforeE5))) uB
  change Valid uA afterPartE5 at vAft
  rw [leaveE5_def, leaveInvE5_def]
  simp only [run_append, run_take]
  rw [vBef.default_run m, (hmid _).2, vAft.undo_run, (hmid _).1]
  exact vBef.undo_run [] _

end RoundtripE5

end ECDSAAdd.Entrant.StairPacket.Shadow10End_h31.LeaveCutE5

end Merge_W2A_E5LeaveB1

-- ===== MERGED W2A_E5LeaveB2 =====
section Merge_W2A_E5LeaveB2
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.StairPacket.Shadow10End_h31.LeaveCutE5

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.Shadow
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.Shadow10End_h31
open ECDSAAdd.Entrant.StairPacket.Shadow10Math
open SkywalkNat IntegerHigh

set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-- The e5 constants for `omega` (they are `abbrev`/`def` atoms otherwise); one `obtain` per use. -/
private theorem e5numsFrame :
    sE5 = 440 ∧
    hE5 = 31 ∧
    nextHE5 = 24 ∧
    hEnterE5 = 26 ∧
    e0E5 = 1600 ∧
    a0E5 = 498 ∧
    b0E5 = 818 ∧
    wpE5 = 32 ∧
    adjWE5 = 31 ∧
    liveWE5 = 31 ∧
    lowsE5 = 10 ∧
    nextWpE5 = 24 ∧
    nextE0E5 = 1598 ∧
    railP sE5 = 73 ∧
    railP (sE5 + 9) = 64 ∧
    railP (sE5 + 10) = 63 ∧
    bTopP sE5 = 858 ∧
    bTopP (sE5 + 10) = 848 ∧
    W.narrowSkywalkRouteWidth sE5 = 73 ∧
    W.narrowSkywalkRouteWidth (sE5 + 9) = 64 ∧
    W.narrowSkywalkRouteWidth (sE5 + 10) = 63 :=
  ⟨rfl,
   rfl,
   rfl,
   rfl,
   rfl,
   rfl,
   rfl,
   (by decide),
   (by decide),
   rfl,
   rfl,
   (by decide),
   rfl,
   (by decide),
   (by decide),
   (by decide),
   (by decide),
   (by decide),
   (by rw [WideReference.route_eq _ (by decide)]; decide),
   (by rw [WideReference.route_eq _ (by decide)]; decide),
   (by rw [WideReference.route_eq _ (by decide)]; decide)⟩

/-! ### Wide and short coordinates at the hand-off tick 450 -/

def LE5 : SkywalkIntegerLayout := W.compactSkywalkTickLayout base (sE5 + 10)
def shortLE5 : SkywalkIntegerLayout := IntegerPacket.ports shapeE5 10

theorem widthE5 : W.compactSkywalkTickPreWidth (sE5 + 10) = railP (sE5 + 10) := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20, _n21⟩ := e5numsFrame
  unfold W.compactSkywalkTickPreWidth W.narrowSkywalkRouteWidth railP; split_ifs <;> omega

theorem railE5_vals : railP sE5 = 73 ∧ railP (sE5 + 9) = 64 ∧ railP (sE5 + 10) = 63 := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20, _n21⟩ := e5numsFrame
  unfold railP; decide

theorem wideMappingE5 (i : Nat) (hi : i < railP (sE5 + 10)) :
    LE5.a.getD i 0 = OB5.sig (sE5 + 9) (sE5 + 26 + i) ∧
    LE5.b.getD i 0 = OB5.sig (sE5 + 9) (786 + i) := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20, _n21⟩ := e5numsFrame
  have hw := widthE5
  have r := railE5_vals
  have hi' : i < W.compactSkywalkTickPreWidth (sE5 + 10) := by omega
  rw [LE5, W.compactSkywalkTick_a base (sE5 + 10) (by omega),
    W.compactSkywalkTick_b base (sE5 + 10) (by omega),
    W.wireBlock_getD base (sE5 + 10) _ i hi', W.wireBlock_getD base 770 _ i hi']
  unfold OB5.sig base
  constructor <;> (rw [if_neg (by (try unfold Wire); omega)]; (try unfold Wire); omega)

private theorem shortMapE5_tab : ∀ i : Fin hE5,
    windowNetE5 (shortLE5.a.getD i.val 0) = sE5 + 26 + i.val ∧
    windowNetE5 (shortLE5.b.getD i.val 0) = 786 + i.val := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20, _n21⟩ := e5numsFrame
  decide +kernel

theorem shortMappingE5 (i : Nat) (hi : i < hE5) :
    windowNetE5 (shortLE5.a.getD i 0) = sE5 + 26 + i ∧
    windowNetE5 (shortLE5.b.getD i 0) = 786 + i :=
  shortMapE5_tab ⟨i, hi⟩

theorem wideE5 (a : SkywalkNat.State) (G sg : Bool) (raw : State)
    (input : SkywalkIntegerInput LE5 (SkywalkRails.encode G sg a.u a.v).a (SkywalkRails.encode G sg a.u a.v).b G raw.basis)
    (i : Fin (railP (sE5 + 10))) :
    let o := pullState (OB5.sig (sE5 + 9)) raw
    let e := PortalValues.negative sg a.u
    let pos := (a.u + a.v).testBit i.val
    let neg := (a.u - e.toNat).testBit i.val ^^ e
    o.basis (sE5 + 26 + i.val) = (if G then neg else pos) ∧ o.basis (786 + i.val) = (if G then pos else neg) := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20, _n21⟩ := e5numsFrame
  have hw := widthE5
  have r := railE5_vals
  have maxA : railP (sE5 + 10) ≤ LE5.a.length := by
    rw [LE5, W.compactSkywalkTick_a base (sE5 + 10) (by omega), wireBlock_length]; omega
  have maxB : railP (sE5 + 10) ≤ LE5.b.length := by
    rw [LE5, W.compactSkywalkTick_b base (sE5 + 10) (by omega), wireBlock_length]; omega
  have h := LeaveSignedCoordinates.pair LE5 G sg a.u a.v i.val raw.basis input.1 input.2.1 input.2.2.1
    (Nat.lt_of_lt_of_le i.isLt maxA) (Nat.lt_of_lt_of_le i.isLt maxB)
  rw [(wideMappingE5 i.val i.isLt).1, (wideMappingE5 i.val i.isLt).2] at h; exact h

theorem shortE5 (a : SkywalkNat.State) (G sg : Bool) (s : State)
    (ready : onRailsE5 10 (SkywalkRails.encode G sg a.u a.v) s.basis) (i : Fin hE5) :
    let e := PortalValues.negative sg a.u
    let pos := (a.u + a.v).testBit i.val
    let neg := (a.u - e.toNat).testBit i.val ^^ e
    s.basis (sE5 + 26 + i.val) = (if G then neg else pos) ∧ s.basis (786 + i.val) = (if G then pos else neg) := by
  have maxA : hE5 ≤ shortLE5.a.length := by decide
  have maxB : hE5 ≤ shortLE5.b.length := by decide
  have prev : mappedBasisE5 s.basis shortLE5.previous = G := by cases G <;> exact ready.2.2.1
  have h := LeaveSignedCoordinates.pair shortLE5 G sg a.u a.v i.val (mappedBasisE5 s.basis) ready.1 ready.2.1 prev
    (Nat.lt_of_lt_of_le i.isLt maxA) (Nat.lt_of_lt_of_le i.isLt maxB)
  unfold mappedBasisE5 at h; dsimp only at h
  rw [(shortMappingE5 i.val i.isLt).1, (shortMappingE5 i.val i.isLt).2] at h; exact h

/-! ### Retired wires (`zerosE5`), released sites and leftovers -/

/-- The wires that are `false` after `leaveE5`: carries/flags below the 450 frame's flags, the tail between the
450 pending cells and e5's history partners (`1620 .. 1629 = 2069 - 440 - k`), and the B-top band retired by
the narrower 450 rails. (15E: `zeros15E`; the tail bound is `2070 - 10 - s` instead of `2070 - 15 - s`.) -/
def zerosE5 : List Nat :=
  List.range' 1556 (nextE0E5 + 3 - 1556) ++
  List.range' (nextE0E5 + 9) (2060 - sE5 - (nextE0E5 + 9)) ++
  List.range' (bTopP (sE5 + 10) + 1) (bTopP sE5 - bTopP (sE5 + 10))

def releasedSiteE5 (q : Nat) : Prop :=
  (q = sE5 + 26 + railP (sE5 + 10)) ∨
  (785 + railP (sE5 + 10) < q ∧ q ≤ 785 + railP sE5) ∨
  (1301 ≤ q ∧ q ≤ 1044 + (sE5 + 9))

def leftoversE5 (q : Wire) : Prop :=
  (sE5 + 15 ≤ q ∧ q < sE5 + 26) ∨
  (1044 + sE5 ≤ q ∧ q < 1044 + sE5 + 10) ∨
  releasedSiteE5 q ∨
  (2060 ≤ q + sE5 ∧ q + sE5 ≤ 2069 ∧ q ≤ 1812)

theorem zerosE5_vals : zerosE5 = List.range' 1556 45 ++ List.range' 1607 13 ++ List.range' 849 10 := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20, _n21⟩ := e5numsFrame
  decide

private theorem pool_originE5 {s prevLen x p : Nat} (hprev : prevLen ≤ s)
    (limit : s + 10 ≤ 512) (good : Bounds x p) (raw history : State) (dom : Domain s x p raw)
    (q : Nat) (hq1 : s + 10 + 16 ≤ q) (hq2 : q < 1044)
    (rel : q ∈ (W.compactSkywalkSignPoolA base (s + 10)).released ∨
           q ∈ (W.compactSkywalkSignPoolB base (s + 10)).released) :
    (Shadow20.WideReference20.origin s prevLen 10 raw history).basis q = false := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20, _n21⟩ := e5numsFrame
  have ident : OB5.sig (s + 9) q = q := by unfold OB5.sig; rw [if_neg (by unfold Wire; omega)]
  have clear : q ∉ Shadow20.WideReference20.sites s prevLen 10 := by
    intro hit; have old := (Shadow20.WideReference20.mem_sites (by omega) q).mp hit
    rw [show s + 10 - 1 = s + 9 by omega, ident] at old
    obtain ⟨r, _, lt, h | h⟩ := Shadow20.WideReference20.old_cell old <;> omega
  rw [Shadow20.WideReference20.outside s prevLen 10 raw history q clear, show s + 10 - 1 = s + 9 by omega, ident]
  obtain ⟨ref, coh, valid⟩ := dom
  have stepCoh := coherent_span s 10 limit raw ref coh []
  have stepVal := full_span s 10 x p limit good.positive good.nonzero good.odd good.cap good.gap good.small good.coprime ref [] valid
  have notE : ¬ Earlier (s + 10) q := by rintro ⟨r, hr, h | h⟩ <;> simp only [base, Wire] at * <;> omega
  rw [stepCoh.2 q notE]; rcases rel with rA | rB; exact stepVal.2.1 q rA; exact stepVal.2.2 q rB

private theorem band_originE5 {s prevLen x p : Nat} (hprev : prevLen ≤ s)
    (limit : s + 10 ≤ 512) (good : Bounds x p) (raw history : State) (dom : Domain s x p raw)
    (q : Nat) (low : 1301 ≤ q) (high : q ≤ 1044 + (s + 9)) :
    (Shadow20.WideReference20.origin s prevLen 10 raw history).basis q = false := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20, _n21⟩ := e5numsFrame
  have map : OB5.sig (s + 9) q = (3113 - q : Nat) := by unfold OB5.sig; rw [if_pos (by unfold Wire; omega)]
  have clear : q ∉ Shadow20.WideReference20.sites s prevLen 10 := by
    intro hit; have old := (Shadow20.WideReference20.mem_sites (by omega) q).mp hit
    rw [show s + 10 - 1 = s + 9 by omega, map] at old
    obtain ⟨r, _, lt, h | h⟩ := Shadow20.WideReference20.old_cell old <;> omega
  rw [Shadow20.WideReference20.outside s prevLen 10 raw history q clear, show s + 10 - 1 = s + 9 by omega, map]
  exact full_carry s 10 x p limit good raw dom [] _ (by omega) (by omega)

theorem releasedOriginE5 (x p : Nat) (good : Bounds x p) (raw history : State)
    (dom : Domain sE5 x p raw) (q : Nat) (site : releasedSiteE5 q) :
    (Shadow20.WideReference20.origin sE5 15 10 raw history).basis q = false := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20, _n21⟩ := e5numsFrame
  have r := railE5_vals
  unfold releasedSiteE5 at site
  rcases site with rfl | ⟨lo, hi⟩ | ⟨lo, hi⟩
  · exact pool_originE5 (by decide) (by decide) good raw history dom _ (by omega) (by omega)
      (Or.inl (poolA_released _ _ (by rw [WideReference.route_eq _ (by decide)]; decide) (by omega) (by omega)))
  · exact pool_originE5 (by decide) (by decide) good raw history dom _ (by omega) (by omega)
      (Or.inr (poolB_released _ _ (by rw [WideReference.route_eq _ (by decide)]; decide) (by omega) (by omega)))
  · exact band_originE5 (by decide) (by decide) good raw history dom q lo (by omega)

attribute [local irreducible] run SkywalkNat.step leaveE5 in
theorem releasedActualE5 (x p : Nat) (good : Bounds x p) (raw v : State)
    (dom : Domain sE5 x p raw) (m : List Bool)
    (pre : ∀ q : Wire, (q = sE5 + 26 + railP (sE5 + 10)) ∨ (1301 ≤ q ∧ q ≤ 1044 + (sE5 + 9)) → v.basis q = false)
    (clear : ∀ q ∈ zerosE5, (run leaveE5 m v).basis q = false) :
    ∀ q : Wire, releasedSiteE5 q →
      (run leaveE5 m v).basis q = (Shadow20.WideReference20.origin sE5 15 10 raw v).basis q := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20, _n21⟩ := e5numsFrame
  have r := railE5_vals
  have hbt : bTopP sE5 = 858 ∧ bTopP (sE5 + 10) = 848 := by unfold bTopP railP; decide
  intro q site
  rw [releasedOriginE5 x p good raw v dom q site]
  rcases site with hq | ⟨lo, hi⟩ | ⟨lo, hi⟩
  · rw [leaveE5_keeps q (by unfold leaveBoxE5 a0E5 b0E5; rw [hbt.1]; unfold Wire at *; omega) m v]
    exact pre q (Or.inl hq)
  · exact clear q (by rw [zerosE5_vals]; simp only [List.mem_append, List.mem_range'_1]; right; unfold Wire at *; omega)
  · rw [leaveE5_keeps q (by unfold leaveBoxE5 a0E5 b0E5; rw [hbt.1]; unfold Wire at *; omega) m v]
    exact pre q (Or.inr ⟨lo, hi⟩)

/-! ### Frame history: the recorded cells and the stock reference agree -/

private theorem cellsE5_map_tab : ∀ k : Fin 10,
    windowNetE5 (IntegerPacket.ports shapeE5 k.val).a0 = sE5 + 16 + k.val ∧
    windowNetE5 (IntegerPacket.ports shapeE5 k.val).history = swapsE5 k.val := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20, _n21⟩ := e5numsFrame
  decide +kernel

theorem cellsE5_eq_local (b : BasisState) :
    readCells shapeE5 0 10 (mappedBasisE5 b) =
      (List.range 10).map (fun k => (b (sE5 + 16 + k), b (swapsE5 k))) := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20, _n21⟩ := e5numsFrame
  have aux : ∀ i n, i + n ≤ 10 → readCells shapeE5 i n (mappedBasisE5 b) =
      (List.range' i n).map (fun k => (b (sE5 + 16 + k), b (swapsE5 k))) := by
    intro i n; induction n generalizing i with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn; simp only [readCells, List.range'_succ, List.map_cons]
      have h0 := cellsE5_map_tab ⟨i, by omega⟩
      congr 1
      · change (b (windowNetE5 (IntegerPacket.ports shapeE5 i).a0),
            b (windowNetE5 (IntegerPacket.ports shapeE5 i).history)) = _
        rw [h0.1, h0.2]
      · exact ih (i + 1) (by omega)
  simpa [List.range_eq_range'] using aux 0 10 (by decide)

attribute [local irreducible] run span in
private theorem recorded_equalE5 (x p : Nat) (good : Bounds x p) (raw history : State)
    (dom : Domain sE5 x p raw) (g sg : Bool)
    (input : InputAt sE5 (SkywalkRails.encode g sg (unsigned sE5 x p).u (unsigned sE5 x p).v) raw)
    (record : physicalCellsE5 history = SkywalkTrace.trace 10 (SkywalkRails.encode g sg (unsigned sE5 x p).u (unsigned sE5 x p).v))
    (k : Fin 10) :
    (history.basis (sE5 + 16 + k.val), history.basis (swapsE5 k.val)) =
      ((Shadow20.WideReference20.origin sE5 15 10 raw history).basis (sE5 + 16 + k.val),
       (Shadow20.WideReference20.origin sE5 15 10 raw history).basis (swapsE5 k.val)) := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20, _n21⟩ := e5numsFrame
  have eqCan := unique_input input (fixed_input _ _ _ (by decide) good raw dom)
  rw [eqCan] at record
  have hcell : (history.basis (sE5 + 16 + k.val), history.basis (swapsE5 k.val)) =
      SkywalkTrace.code (WideReference.canonical (sE5 + k.val) x p) := by
    have hc := congrArg (fun l : List (Bool × Bool) => StairArchiveRaw.read l k.val) record
    have hread : StairArchiveRaw.read (physicalCellsE5 history) k.val =
        (history.basis (sE5 + 16 + k.val), history.basis (swapsE5 k.val)) := by
      unfold physicalCellsE5 StairArchiveRaw.read; rw [cellsE5_eq_local history.basis]
      have hlt : k.val < ((List.range 10).map (fun r => (history.basis (sE5 + 16 + r), history.basis (swapsE5 r)))).length := by simp [k.isLt]
      rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map, List.getElem_range]
    dsimp only at hc; rw [hread, WideReference.read_trace _ _ k.isLt] at hc
    have reorder : WideReference.canonical (sE5 + k.val) x p =
        SkywalkTrace.next^[k.val] (WideReference.canonical sE5 x p) := by
      rw [Nat.add_comm]; exact Function.iterate_add_apply _ _ _ _
    exact hc.trans (congrArg _ reorder.symm)
  have hspan := WideReference.trace_sites sE5 10 x p (by decide) good raw [] dom
    (sE5 + k.val) (by omega) (by have := k.isLt; omega)
  have h9 : sE5 + 10 - 1 = sE5 + 9 := rfl
  have h1out : (sE5 + 16 + k.val : Wire) ∉ Shadow20.WideReference20.sites sE5 15 10 := by
    intro hm; have old := (Shadow20.WideReference20.mem_sites (by decide) _).mp hm; rw [h9] at old
    rw [NativeJ7.sig_kept (sE5 + 9) _ (by (try unfold Wire); omega) (by (try unfold Wire); omega)] at old
    obtain ⟨r, _, lt, h | h⟩ := Shadow20.WideReference20.old_cell old <;> omega
  have h2out : swapsE5 k.val ∉ Shadow20.WideReference20.sites sE5 15 10 := by
    intro hm; have old := (Shadow20.WideReference20.mem_sites (by decide) _).mp hm; rw [h9] at old
    unfold swapsE5 at old; rw [OB5.sig_invol (sE5 + 9) (by decide)] at old
    obtain ⟨r, _, lt, h | h⟩ := Shadow20.WideReference20.old_cell old <;> omega
  have hfix1 : OB5.sig (sE5 + 9) (sE5 + 16 + k.val) = base (sE5 + k.val) := by
    rw [NativeJ7.sig_kept (sE5 + 9) _ (by (try unfold Wire); omega) (by (try unfold Wire); omega)]; simp only [base, Wire]; omega
  have hinv2 : OB5.sig (sE5 + 9) (swapsE5 k.val) = base (1028 + (sE5 + k.val)) := by
    have hi := OB5.sig_invol (sE5 + 9) (by decide) (sE5 + 1044 + k.val)
    change OB5.sig (sE5 + 9) (swapsE5 k.val) = 1028 + (sE5 + k.val) + 16
    exact hi.trans (by (try unfold Wire); omega)
  rw [Shadow20.WideReference20.outside _ _ _ _ _ _ h1out, Shadow20.WideReference20.outside _ _ _ _ _ _ h2out, h9, hfix1, hinv2]
  dsimp only at hspan
  rw [hspan.1, hspan.2]
  exact hcell.trans Prod.mk.eta.symm

attribute [local irreducible] run SkywalkNat.step leaveE5 in
theorem frameHistoryE5 (x p : Nat) (good : Bounds x p) (raw s : State) (m : List Bool) (g sg : Bool)
    (domain : Domain sE5 x p raw)
    (input : InputAt sE5 (SkywalkRails.encode g sg (unsigned sE5 x p).u (unsigned sE5 x p).v) raw)
    (record : physicalCellsE5 s = SkywalkTrace.trace 10 (SkywalkRails.encode g sg (unsigned sE5 x p).u (unsigned sE5 x p).v))
    (kept : physicalCellsE5 (run leaveE5 m s) = physicalCellsE5 s)
    (extra : ∀ q : Wire, releasedSiteE5 q →
      (run leaveE5 m s).basis q = (Shadow20.WideReference20.origin sE5 15 10 raw s).basis q) :
    ∀ q, leftoversE5 q →
      (run leaveE5 m s).basis q = (Shadow20.WideReference20.origin sE5 15 10 raw s).basis q := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20, _n21⟩ := e5numsFrame
  -- abstract states (a `let` here makes the kernel unfold `run leaveE5` / `origin` while matching the cells)
  obtain ⟨out, hout⟩ : ∃ t, t = run leaveE5 m s := ⟨_, rfl⟩
  rw [← hout] at kept extra ⊢
  obtain ⟨o, ho⟩ : ∃ t, t = Shadow20.WideReference20.origin sE5 15 10 raw s := ⟨_, rfl⟩
  rw [← ho] at extra ⊢
  have agree (k : Fin 10) : out.basis (sE5 + 16 + k.val) = o.basis (sE5 + 16 + k.val) ∧
      out.basis (swapsE5 k.val) = o.basis (swapsE5 k.val) := by
    have old := recorded_equalE5 x p good raw s domain g sg input record k
    rw [← ho] at old
    have hnow := congrArg (fun l : List (Bool × Bool) => l[k.val]?) kept
    dsimp only at hnow; unfold physicalCellsE5 at hnow
    rw [cellsE5_eq_local out.basis, cellsE5_eq_local s.basis] at hnow
    have hlt1 : k.val < ((List.range 10).map (fun r => (out.basis (sE5 + 16 + r), out.basis (swapsE5 r)))).length := by simp [k.isLt]
    have hlt2 : k.val < ((List.range 10).map (fun r => (s.basis (sE5 + 16 + r), s.basis (swapsE5 r)))).length := by simp [k.isLt]
    rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hnow
    simp only [Option.some.injEq, List.getElem_map, List.getElem_range] at hnow
    exact Prod.mk.inj (hnow.trans old)
  have inSites : (sE5 + 15 : Wire) ∈ Shadow20.WideReference20.sites sE5 15 10 := by
    rw [Shadow20.WideReference20.mem_sites (by decide), show sE5 + 10 - 1 = sE5 + 9 from rfl,
      NativeJ7.sig_kept (sE5 + 9) _ (by (try unfold Wire); omega) (by (try unfold Wire); omega)]
    unfold Shadow20.WideReference20.oldSites
    refine List.mem_flatMap.mpr ⟨sE5 - 1, List.mem_range'_1.mpr ⟨by decide, by decide⟩, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, base]; left; (try unfold Wire); omega
  have previous : out.basis (sE5 + 15) = o.basis (sE5 + 15) := by
    rw [ho, show (Shadow20.WideReference20.origin sE5 15 10 raw s).basis (sE5 + 15) = s.basis (sE5 + 15) from
      Shadow20.WideReference20.inside _ _ _ _ _ _ inSites, hout]
    exact leaveE5_keeps _ (by unfold leaveBoxE5 a0E5 b0E5; (try unfold Wire); omega) m s
  intro q residual; unfold leftoversE5 at residual; unfold Wire at residual
  rcases residual with ⟨lo, hi⟩ | ⟨lo, hi⟩ | rel | ⟨lo, hi, top⟩
  · by_cases e : (q : Nat) = sE5 + 15
    · rw [e]; exact previous
    · have a := (agree ⟨q - (sE5 + 16), by unfold Wire at *; omega⟩).1; dsimp only at a
      rwa [show sE5 + 16 + ((q : Nat) - (sE5 + 16)) = q by unfold Wire at *; omega] at a
  · exact extra q (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact extra q rel
  · have a := (agree ⟨2069 - sE5 - q, by unfold Wire at *; omega⟩).2; dsimp only at a
    rwa [show swapsE5 (2069 - sE5 - (q : Nat)) = q by
      unfold swapsE5 OB5.sig; rw [if_pos (by unfold Wire at *; omega)]; unfold Wire at *; omega] at a

/-! ### Box, phase and flag helpers -/

theorem boxE5_of_leaveBoxE5 (q : Wire) (h : leaveBoxE5 q)
    (nm : ¬ (2070 ≤ (q : Nat) + sE5 ∧ (q : Nat) ≤ 1812)) :
    Shadow20.WideReference20.Box20 sE5 10 q := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20, _n21⟩ := e5numsFrame
  have hbt : bTopP sE5 = 858 := by unfold bTopP railP; decide
  unfold leaveBoxE5 at h; unfold Shadow20.WideReference20.Box20
  rw [show sE5 + 10 - 1 = 449 from rfl,
    WideReference.route_eq sE5 (by decide), WideReference.route_eq 449 (by decide)]
  simp only [show ¬(449 < 225) by decide, show ¬(449 < 257) by decide,
    show ¬(sE5 < 225) by decide, show ¬(sE5 < 257) by decide, ↓reduceIte]
  rw [hbt] at h
  unfold a0E5 b0E5 Wire at *
  rcases h with h | h | h | h
  · left; omega
  · left; omega
  · right; left; omega
  · right; right; left; omega

private theorem origin_phase_eqE5 (s prevLen n : Nat) (raw history : State) :
    (Shadow20.WideReference20.origin s prevLen n raw history).phase = (run (span s n) [] raw).phase := rfl

attribute [local irreducible] run span in
theorem origin_phaseE5 (s prevLen x p : Nat) (lim : s + 10 ≤ 512) (good : Bounds x p)
    (raw history : State) (dom : Domain s x p raw) :
    (Shadow20.WideReference20.origin s prevLen 10 raw history).phase = raw.phase := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20, _n21⟩ := e5numsFrame
  rw [origin_phase_eqE5]
  obtain ⟨ref, same, stage⟩ := dom
  have match' := fixed_span s s 10 (Nat.le_refl _) lim raw ref [] same
  exact match'.1.trans ((span_phase s 10 x p lim good ref [] stage).trans same.1.symm)

theorem bothE5 (P Q : Prop) [Decidable P] [Decidable Q] : (decide P && decide Q) = decide (P ∧ Q) := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20, _n21⟩ := e5numsFrame
  by_cases a : P <;> by_cases b : Q <;> simp [a, b]

theorem flagEqE5 (g sg : Bool) (u v : Int) : (SkywalkRails.encode g sg u v).g = g := by cases g <;> rfl

/-! ### The exit-450 cut (`assembleCutE5_exit450`, the 450 instance of `assembleCut15E_exit440`) -/

theorem assembleCutE5_exit450 (s o : State) (neg far long : Bool)
    (phase : s.phase = o.phase)
    (sign : s.basis 1603 = neg) (mode : s.basis 1601 = far) (side : s.basis 1602 = long)
    (low : ∀ i : Fin 41, s.basis (466 + i.val) = o.basis (466 + i.val) ∧ s.basis (786 + i.val) = o.basis (786 + i.val))
    (high : ∀ i : Fin 22, s.basis (507 + i.val) = false ∧
      s.basis (827 + i.val) = (if o.basis 465 then o.basis (827 + i.val) else o.basis (507 + i.val)))
    (ext : ∀ q : Wire, ¬ Shadow20.WideReference20.Box20 440 10 q → ¬ leftoversE5 q →
      ¬ (2070 ≤ (q : Nat) + 440 ∧ (q : Nat) ≤ 1812) → s.basis q = o.basis q)
    (mirror : ∀ q : Nat, 2070 ≤ q + 440 → q ≤ 1812 → s.basis q = o.basis q)
    (left : ∀ q, leftoversE5 q → s.basis q = o.basis q)
    (clear : ∀ q ∈ zerosE5, s.basis q = false)
    (carry : ∀ q : Nat, 1556 ≤ q → q + 440 ≤ 2059 → q ≤ 1812 → o.basis q = false) :
    PackedCut Portal450Flag.loPairs Portal450Flag.hiPairs 465 1603 1601 1602 neg far long o
      (eraseSites ParkEndpoint450.src s) := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20, _n21⟩ := e5numsFrame
  have hlp : Portal450Flag.loPairs = [(505, 825), (506, 826)] := by decide
  have hhp : Portal450Flag.hiPairs = (List.range 22).map (fun i => (507 + i, 827 + i)) := by decide
  have hsrc : ParkEndpoint450.src = [1604, 1605, 1606] := rfl
  have away (q : Wire) (small : q < 1556) : (eraseSites ParkEndpoint450.src s).basis q = s.basis q := by
    have no : q ∉ ParkEndpoint450.src := by rw [hsrc]; simp only [List.mem_cons, List.not_mem_nil, or_false, Wire] at *; omega
    simp only [eraseSites, if_neg no]
  have flagOff (q : Wire) (hq : q = 1603 ∨ q = 1601 ∨ q = 1602) : (eraseSites ParkEndpoint450.src s).basis q = s.basis q := by
    have no : q ∉ ParkEndpoint450.src := by rw [hsrc]; rcases hq with rfl | rfl | rfl <;> decide
    simp only [eraseSites, if_neg no]
  refine ⟨phase, by rw [flagOff _ (Or.inl rfl)]; exact sign, by rw [flagOff _ (Or.inr (Or.inl rfl))]; exact mode,
    by rw [flagOff _ (Or.inr (Or.inr rfl))]; exact side, ?_, ?_, ?_⟩
  · intro pair mem; rw [hlp] at mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> dsimp only
    · rw [away _ (by decide), away _ (by decide)]; exact low ⟨39, by decide⟩
    · rw [away _ (by decide), away _ (by decide)]; exact low ⟨40, by decide⟩
  · intro pair mem; rw [hhp] at mem; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem; rw [List.mem_range] at hi; dsimp only
    rw [away _ (by unfold Wire; omega), away _ (by unfold Wire; omega)]; exact high ⟨i, hi⟩
  · intro q notN notF notU notLo notHi
    by_cases pend : q ∈ ParkEndpoint450.src
    · have r : 1556 ≤ (q : Nat) ∧ (q : Nat) + 440 ≤ 2059 ∧ (q : Nat) ≤ 1812 := by
        rw [hsrc] at pend; simp only [List.mem_cons, List.not_mem_nil, or_false] at pend
        rcases pend with rfl | rfl | rfl <;> (unfold Wire at *; omega)
      simp only [eraseSites, if_pos pend]
      exact (carry q r.1 r.2.1 r.2.2).symm
    simp only [eraseSites, if_neg pend]
    by_cases lf : leftoversE5 q
    · exact left q lf
    have lf' := lf; unfold leftoversE5 releasedSiteE5 at lf'
    have hr440 : railP 440 = 73 := by decide
    have hr450 : railP 450 = 63 := by decide
    rw [show sE5 = 440 from rfl, show sE5 + 10 = 450 from rfl, hr440, hr450] at lf'
    simp only [not_or, not_and] at lf'
    by_cases inBox : Shadow20.WideReference20.Box20 440 10 q
    · have inBox' := inBox; unfold Shadow20.WideReference20.Box20 at inBox'
      rw [show (440 : Nat) + 10 - 1 = 449 by decide,
        WideReference.route_eq 440 (by decide), WideReference.route_eq 449 (by decide)] at inBox'
      simp only [show ¬(440 < 225) by decide, show ¬(440 < 257) by decide,
        show ¬(449 < 225) by decide, show ¬(449 < 257) by decide, ↓reduceIte] at inBox'
      by_cases hc : 1556 ≤ (q : Nat)
      · have top : (q : Nat) + 440 ≤ 2059 ∧ (q : Nat) ≤ 1812 := by unfold Wire at *; rcases inBox' with h | h | h | h <;> omega
        rw [carry q hc top.1 top.2]
        apply clear q; rw [zerosE5_vals]; simp only [List.mem_append, List.mem_range'_1]
        rw [hsrc] at pend; simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at pend
        unfold Wire at hc top notN notF notU pend
        rcases Nat.lt_or_ge q 1601 with hlt | hlt
        · left; left; omega
        · left; right; omega
      · have hrails : (466 ≤ (q : Nat) ∧ (q : Nat) < 529) ∨ (786 ≤ (q : Nat) ∧ (q : Nat) < 849) := by
          unfold Wire at *; rcases inBox' with h | h | h | h <;> omega
        rcases hrails with ⟨a1, a2⟩ | ⟨b1, b2⟩
        · by_cases lo : (q : Nat) < 507
          · have l := (low ⟨q - 466, by unfold Wire at *; omega⟩).1; dsimp only at l
            rwa [show 466 + ((q : Nat) - 466) = q by unfold Wire at *; omega] at l
          · exfalso; apply notHi; rw [hhp]; simp only [RailPair.sites, List.mem_flatMap, List.mem_map, List.mem_range]
            exact ⟨_, ⟨q - 507, by unfold Wire at *; omega, rfl⟩, by simp only [List.mem_cons]; left; unfold Wire at *; omega⟩
        · by_cases lo : (q : Nat) < 827
          · have l := (low ⟨q - 786, by unfold Wire at *; omega⟩).2; dsimp only at l
            rwa [show 786 + ((q : Nat) - 786) = q by unfold Wire at *; omega] at l
          · exfalso; apply notHi; rw [hhp]; simp only [RailPair.sites, List.mem_flatMap, List.mem_map, List.mem_range]
            exact ⟨_, ⟨q - 827, by unfold Wire at *; omega, rfl⟩, by simp only [List.mem_cons, List.mem_singleton]; right; unfold Wire at *; omega⟩
    · by_cases mi : 2070 ≤ (q : Nat) + 440 ∧ (q : Nat) ≤ 1812
      · exact mirror q mi.1 mi.2
      · exact ext q inBox lf mi

end ECDSAAdd.Entrant.StairPacket.Shadow10End_h31.LeaveCutE5


namespace ECDSAAdd.Entrant.StairPacket.Shadow10End_h31.LeaveCutE5

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.Shadow
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.Shadow10End_h31
open ECDSAAdd.Entrant.StairPacket.Shadow10Math
open SkywalkNat IntegerHigh

set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 650
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false


/-- The e5 constants for `omega` (they are `abbrev`/`def` atoms otherwise); one `obtain` per use. -/
private theorem e5numsC1 :
    sE5 = 440 ∧
    hE5 = 31 ∧
    nextHE5 = 24 ∧
    hEnterE5 = 26 ∧
    e0E5 = 1600 ∧
    a0E5 = 498 ∧
    b0E5 = 818 ∧
    wpE5 = 32 ∧
    adjWE5 = 31 ∧
    liveWE5 = 31 ∧
    lowsE5 = 10 ∧
    nextWpE5 = 24 ∧
    nextE0E5 = 1598 ∧
    railP sE5 = 73 ∧
    railP (sE5 + 9) = 64 ∧
    railP (sE5 + 10) = 63 ∧
    bTopP sE5 = 858 ∧
    bTopP (sE5 + 10) = 848 ∧
    scrAE5 = 1613 ∧
    scrBE5 = 1614 :=
  ⟨rfl,
   rfl,
   rfl,
   rfl,
   rfl,
   rfl,
   rfl,
   (by decide),
   (by decide),
   rfl,
   rfl,
   (by decide),
   rfl,
   (by decide),
   (by decide),
   (by decide),
   (by decide),
   (by decide),
   (by decide),
   (by decide)⟩

/-! ### Geometry tables (`decide` on P1a's definitions) -/

private theorem bankE5_range : ∀ j : Fin (wpE5 + 10),
    (j.val < 3 ∧ bankWE5 j.val = e0E5 + j.val) ∨
    (3 ≤ j.val ∧ j.val < wpE5 ∧ bankWE5 j.val = 827 + j.val) ∨
    (wpE5 ≤ j.val ∧ bankWE5 j.val = poolWE5 (j.val - wpE5) ∧
      ((j.val < 39 ∧ (bankWE5 j.val : Nat) = 1561 + j.val) ∨ (39 ≤ j.val ∧ (bankWE5 j.val : Nat) = 1571 + j.val))) := by
  decide +kernel

private theorem bankE5_casesC {j : Nat} (hj : j < wpE5 + 10) :
    (j < 3 ∧ bankWE5 j = e0E5 + j) ∨ (3 ≤ j ∧ j < wpE5 ∧ bankWE5 j = 827 + j) ∨
    (wpE5 ≤ j ∧ bankWE5 j = poolWE5 (j - wpE5) ∧
      ((j < 39 ∧ (bankWE5 j : Nat) = 1561 + j) ∨ (39 ≤ j ∧ (bankWE5 j : Nat) = 1571 + j))) :=
  bankE5_range ⟨j, hj⟩

private theorem poolE5_range : ∀ i : Fin 30,
    (i.val < 7 ∧ (poolWE5 i.val : Nat) = 1593 + i.val) ∨
    (7 ≤ i.val ∧ i.val < 12 ∧ (poolWE5 i.val : Nat) = 1603 + i.val) ∨
    (12 ≤ i.val ∧ (poolWE5 i.val : Nat) = 498 + i.val) := by
  decide +kernel

private theorem poolE5_casesC {i : Nat} (hi : i < 30) :
    (i < 7 ∧ (poolWE5 i : Nat) = 1593 + i) ∨ (7 ≤ i ∧ i < 12 ∧ (poolWE5 i : Nat) = 1603 + i) ∨
    (12 ≤ i ∧ (poolWE5 i : Nat) = 498 + i) :=
  poolE5_range ⟨i, hi⟩

/-- Wires off the barrel's bank and off the join columns (the hypotheses of `coreE5_result`'s frame clause). -/
private theorem offBankE5 (q : Nat) (h1 : ¬ (1600 ≤ q ∧ q ≤ 1602)) (h2 : ¬ (830 ≤ q ∧ q ≤ 858))
    (h3 : ¬ ((1593 ≤ q ∧ q ≤ 1599) ∨ (1610 ≤ q ∧ q ≤ 1612))) (h4 : ¬ (497 ≤ q ∧ q ≤ 508)) :
    HighBankBarrel.outside bankWE5 (wpE5 + 10) q ∧ (∀ r ∈ columnsE5, q ≠ r.shadow ∧ q ≠ r.tube) := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20⟩ := e5numsC1
  refine ⟨fun t ht e => ?_, fun r hr => ?_⟩
  · rcases bankE5_casesC ht with ⟨_, eb⟩ | ⟨_, _, eb⟩ | ⟨_, _, ⟨_, eb⟩ | ⟨_, eb⟩⟩ <;> (rw [eb] at e; unfold Wire at *; omega)
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr; rw [List.mem_range] at ht
    rcases bankE5_casesC (j := t) (by ((try unfold Wire at *); omega)) with ⟨_, eb⟩ | ⟨_, _, eb⟩ | ⟨_, _, ⟨_, eb⟩ | ⟨_, eb⟩⟩ <;>
      (dsimp only; rw [eb]; unfold Wire at *; omega)

private theorem entryE5_destC : entryLeaveE5.all (fun g =>
    (decide (a0E5 - 1 ≤ GateMirror.target g) && decide (GateMirror.target g ≤ a0E5 + 10)) ||
    (decide (b0E5 - 1 ≤ GateMirror.target g) && decide (GateMirror.target g ≤ b0E5 + 10)) ||
    (decide (sE5 + 16 ≤ GateMirror.target g) && decide (GateMirror.target g ≤ sE5 + 25)) ||
    (decide (1556 ≤ GateMirror.target g) && decide (GateMirror.target g ≤ 1570)) ||
    decide (GateMirror.target g = e0E5 + 5)) = true := by
  decide +kernel

/-- The leave entry (`fix0 ++ fix1 ++ fix2`) writes only its scan rows, history rows, low scratch and `e0+5`. -/
theorem entryE5_keepP (q : Nat)
    (hq : ¬ ((a0E5 - 1 ≤ q ∧ q ≤ a0E5 + 10) ∨ (b0E5 - 1 ≤ q ∧ q ≤ b0E5 + 10) ∨
      (sE5 + 16 ≤ q ∧ q ≤ sE5 + 25) ∨ (1556 ≤ q ∧ q ≤ 1570) ∨ q = e0E5 + 5)) (s : State) (m : List Bool) :
    (run (GateMirror.forward entryLeaveE5) m s).basis q = s.basis q := by
  apply LeaveReadoutFrame.preserved
  intro hm
  rw [LeaveJ7.dest_forward] at hm
  obtain ⟨g, hg, e⟩ := List.mem_map.mp hm
  have h := List.all_eq_true.mp entryE5_destC g hg
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [e] at h; exact hq (by unfold Wire at *; omega)

private theorem movesE5_low : ∀ i : Fin (nextWpE5 - 2),
    LeaveRelocation.source movesE5 (a0E5 + lowsE5 - 1 + i.val) = a0E5 + lowsE5 - 1 + i.val := by
  decide +kernel

private theorem prevE5_port : sE5 + 25 = windowNetE5 (IntegerPacket.ports shapeE5 10).previous := by
  decide +kernel

private theorem carryE5_tab : ∀ k : Fin 42, (1556 + k.val : Wire) ∈ (IntegerPacket.ports shapeE5 10).carry := by
  decide +kernel

private theorem savedE5_split : EnterJE5.saved = ysE5 ++ [858] := by decide

/-! ### Section 1: envelope bounds (`NumericE5`, `actualNumbersE5`) -/

/-- The numbers e5 needs at its start tick. `farSmall` is the entry cut `(29, 15)` (what `EnterJE5`'s
PackedCut and the exit archive use); `nativeSmall`/`endSmall` are the native cut `(34, 10)`. -/
structure NumericE5 (z : SkywalkNat.State) : Prop where
  odd : z.v % 2 = 1
  farSmall : Shadow7.SmallIfFar hE5 10 z
  nativeSmall : Shadow7.SmallIfFar hE5 10 z
  endSmall : EndSmall10 hE5 z
  nextFarSmall : Shadow7.SmallIfFar nextHE5 15 (step^[10] z)
  adjTight : Shadow.high hE5 10 z + 1 < 2 ^ adjWE5
  fit : TrueMiddleE5.F z < 2 ^ liveWE5

theorem actualNumbersE5 (x p : Nat) (good : Bounds x p) : NumericE5 (unsigned sE5 x p) := by
  have hx : x < 2 ^ 256 := lt_trans good.small good.cap
  have hnow := Shadow10Math.inputs10 x p 440 31 hx good.cap (by decide)
  have hnext : Shadow7.SmallIfFar nextHE5 15 (step^[10] (unsigned sE5 x p)) := by
    show Shadow7.SmallIfFar 24 15 (step^[10] (step^[440] (init x p)))
    rw [← Function.iterate_add_apply]
    exact smallIfFar_env x p 450 24 15 hx good.cap (by decide)
  have hadj : Shadow.high hE5 10 (unsigned sE5 x p) + 1 < 2 ^ adjWE5 :=
    TruncatedAdjust.high_tight_of_bounds x p 440 31 10 31 good (Or.inr ⟨by decide, by decide, by decide, by decide⟩)
  have hfit : TrueMiddleE5.F (unsigned sE5 x p) < 2 ^ liveWE5 := by
    unfold TrueMiddleE5.F HighBankSum.total unsigned
    rw [← Function.iterate_add_apply, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact LeaveJ7.scaled_sum_strict x p 450 good (by decide)
  exact ⟨(iter_valid 440 (init x p) good.positive good.odd).2.1, hnow.1, hnow.1, hnow.2, hnext, hadj, hfit⟩

/-! ### Section 2: `assembleE5` (state facts after the e5 window → `InputsE5`) -/

theorem native_carryE5 (z : SkywalkRails.State) (s : State)
    (ready : onRailsE5 10 z s.basis) (top : s.basis (e0E5 - 1) = false)
    (top2 : s.basis (e0E5 - 2) = false) :
    ∀ q : Wire, 1556 ≤ q → q < e0E5 → s.basis q = false := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20⟩ := e5numsC1
  intro q lo hi
  by_cases htop : (q : Nat) + 2 < e0E5
  · have hmem : q ∈ (IntegerPacket.ports shapeE5 10).carry := by
      have := carryE5_tab ⟨q - 1556, by unfold Wire at *; omega⟩
      rwa [show 1556 + ((q : Nat) - 1556) = q by unfold Wire at *; omega] at this
    have hfix : windowNetE5 q = q :=
      NativeJ7.sig_kept (sE5 + 9) q (by unfold Wire at *; omega) (by unfold Wire at *; omega)
    have hzero := (regValue_zero _ _).mp ready.2.2.2.1 q hmem
    change s.basis (windowNetE5 q) = false at hzero
    rwa [hfix] at hzero
  · by_cases h1 : (q : Nat) = e0E5 - 1
    · have eq : q = e0E5 - 1 := h1
      rw [eq]; exact top
    · have eq : q = e0E5 - 2 := by unfold Wire at *; omega
      rw [eq]; exact top2

/-- The saved high register of the entry cut (29 bits, `EnterJE5.saved`) is the 28-bit `ysE5` plus the wire 858,
which is `0` because `high + 1 < 2^28`. -/
private theorem savedE5_bank (b : BasisState) (z : SkywalkNat.State)
    (tight : Shadow.high hE5 10 z + 1 < 2 ^ adjWE5)
    (saved : regValue EnterJE5.saved b = if Shadow.far hE5 10 z then Shadow.high hE5 10 z else 0) :
    regValue ysE5 b = (if Shadow.far hE5 10 z then Shadow.high hE5 10 z else 0) ∧ b 858 = false := by
  have hlen : ysE5.length = 31 := by decide
  rw [savedE5_split, ECDSAAdd.Entrant.StairCodec.regValue_snoc_spec, hlen] at saved
  have hval : (if Shadow.far hE5 10 z then Shadow.high hE5 10 z else 0) < 2 ^ 31 := by
    have ht : Shadow.high hE5 10 z + 1 < 2 ^ 31 := tight
    split_ifs <;> [exact lt_trans (Nat.lt_succ_self _) ht; exact Nat.two_pow_pos _]
  have hb : b 858 = false := by
    cases h858 : b 858
    · rfl
    · rw [h858] at saved; simp at saved; omega
  refine ⟨?_, hb⟩
  rw [hb] at saved; simp only [Bool.toNat_false, Nat.mul_zero, Nat.add_zero] at saved
  exact saved

theorem assembleE5 (s : State) (z : SkywalkNat.State) (g0 s0 : Bool)
    (numbers : NumericE5 z)
    (rails : onRailsE5 10 (SkywalkTrace.next^[10] (SkywalkRails.encode g0 s0
      (TrueMiddleE5.r z).u (TrueMiddleE5.r z).v)) s.basis)
    (record : physicalCellsE5 s = SkywalkTrace.trace 10 (SkywalkRails.encode g0 s0 z.u z.v))
    (saved : regValue EnterJE5.saved s.basis =
        (if Shadow.far hE5 10 z then Shadow.high hE5 10 z else 0) ∧
      s.basis (e0E5 + 5) = false ∧
      s.basis (e0E5 + 3) = decide (Shadow.far hE5 10 z) ∧
      s.basis (e0E5 + 4) = decide (Shadow.far hE5 10 z ∧ 2 ^ hE5 ≤ z.u))
    (flag6 : s.basis (e0E5 + 6) = false)
    (flag7 : s.basis (e0E5 + 7) = false)
    (tail : ∀ q : Nat, e0E5 + 9 ≤ q → q < 1620 → s.basis q = false)
    (upper : ∀ q : Nat, a0E5 + 11 ≤ q → q ≤ 528 → s.basis q = false)
    (top : s.basis (e0E5 - 1) = false)
    (top2 : s.basis (e0E5 - 2) = false)
    (parked : s.basis (b0E5 + 11) = false) :
    InputsE5 s z g0 s0 := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20⟩ := e5numsC1
  have hready : onRailsE5 10 (SkywalkRails.encode (flagsE5 z g0 s0).1 (flagsE5 z g0 s0).2
      (step^[10] (Shadow.reduced hE5 10 z)).u (step^[10] (Shadow.reduced hE5 10 z)).v) s.basis := by
    have lifted := SharedSigned.lift 10 g0 s0 (Shadow.reduced hE5 10 z)
      (shadow_odd10 hE5 z numbers.nativeSmall numbers.odd)
    rw [true_records10 hE5 z numbers.nativeSmall numbers.odd g0 s0] at lifted
    exact lifted ▸ rails
  have cl := native_carryE5 _ s hready top top2
  have hbank := savedE5_bank s.basis z numbers.adjTight saved.1
  refine ⟨numbers.odd, numbers.nativeSmall, numbers.endSmall, numbers.nextFarSmall, numbers.adjTight, numbers.fit,
    hready, record, saved.2.1, ?_, ?_, ?_, ?_, ?_, ?_, parked, hbank.1, ?_, ?_, ?_, ?_⟩
  · intro q hq
    simp only [fullCE5, List.mem_cons, List.mem_map, List.mem_range] at hq
    rcases hq with rfl | rfl | rfl | ⟨i, hi, rfl⟩ <;> exact cl _ (by (try unfold Wire); ((try unfold Wire at *); omega)) (by (try unfold Wire); ((try unfold Wire at *); omega))
  · intro p hp; simp only [longPairsE5, List.mem_map, List.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact cl _ (by dsimp only; (try unfold Wire); ((try unfold Wire at *); omega)) (by dsimp only; (try unfold Wire); ((try unfold Wire at *); omega))
  · intro q hq; simp only [carriesE5, List.mem_map, List.mem_range] at hq
    obtain ⟨i, hi, rfl⟩ := hq
    rcases poolE5_casesC (i := i) (by ((try unfold Wire at *); omega)) with ⟨_, ep⟩ | ⟨_, _, ep⟩ | ⟨_, ep⟩
    · exact cl _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)
    · exact tail (poolWE5 i) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))
    · exact upper (poolWE5 i) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))
  · intro q h1 h2; exact tail q (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))
  · intro k hk
    rcases poolE5_casesC (i := 12 + k) (by ((try unfold Wire at *); omega)) with ⟨h, _⟩ | ⟨_, h, _⟩ | ⟨_, ep⟩
    · omega
    · omega
    · exact upper _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))
  · intro i h1 h2
    rcases bankE5_casesC (j := i) h2 with ⟨_, _⟩ | ⟨_, h3, eb⟩ | ⟨_, _, ⟨_, eb⟩ | ⟨_, eb⟩⟩
    · omega
    · have hi : i = 31 := by ((try unfold Wire at *); omega)
      subst hi; rw [eb]; exact hbank.2
    · exact cl _ (by unfold Wire at *; omega) (by unfold Wire at *; omega)
    · exact tail (bankWE5 i) (by unfold Wire at *; omega) (by unfold Wire at *; omega)
  · intro q hq
    simp only [watchedE5, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_range'_1] at hq
    rcases hq with (rfl | rfl) | ⟨h1, h2⟩
    · exact flag6
    · exact flag7
    · exact cl q (by (try unfold Wire); ((try unfold Wire at *); omega)) (by (try unfold Wire); ((try unfold Wire at *); omega))
  · exact saved.2.2.1
  · rw [saved.2.2.2, ← bothE5]
  · intro q h1 h2; exact cl q (by (try unfold Wire); ((try unfold Wire at *); omega)) (by (try unfold Wire); ((try unfold Wire at *); omega))

/-! ### Section 3: archive cut (`archiveCutE5_core`) -/

private theorem swapsE5_ge : ∀ k : Fin 10, 1620 ≤ (swapsE5 k.val : Nat) := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem swapsE5_not_target :
    beforeE5.all (fun g => decide ((GateMirror.target g : Nat) < 1620)) = true ∧
    afterPartE5.all (fun g => decide ((GateMirror.target g : Nat) < 1620)) = true ∧
    (List.finRange 10).all (fun k =>
      let q := swapsE5 k.val
      (List.finRange liveWE5).all (fun i => decide (q ≠ bankWE5 i.val)) &&
      (List.finRange 10).all (fun i => decide (q ≠ poolWE5 (12 + i.val))) &&
      tagsE5.all (fun w => decide (q ≠ w))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem swapsE5_kept_leaveE5 (k : Fin 10) (m : List Bool) (s : State) :
    (run leaveE5 m s).basis (swapsE5 k.val) = s.basis (swapsE5 k.val) := by
  have hnt := swapsE5_not_target
  have hge := swapsE5_ge k
  have hbef : swapsE5 k.val ∉ (GateMirror.forward beforeE5).map LeaveReadoutFrame.destination := by
    rw [LeaveJ7.dest_forward]; intro hm; obtain ⟨g, hg, eq⟩ := List.mem_map.mp hm
    exact Nat.not_le.mpr (eq ▸ of_decide_eq_true (List.all_eq_true.mp hnt.1 g hg)) hge
  have haft : swapsE5 k.val ∉ (GateMirror.forward afterPartE5).map LeaveReadoutFrame.destination := by
    rw [LeaveJ7.dest_forward]; intro hm; obtain ⟨g, hg, eq⟩ := List.mem_map.mp hm
    exact Nat.not_le.mpr (eq ▸ of_decide_eq_true (List.all_eq_true.mp hnt.2.1 g hg)) hge
  have hbar : swapsE5 k.val ∉ wires (barrelE5 false) := fun hw => by
    have hk' := List.all_eq_true.mp hnt.2.2 k (List.mem_finRange k)
    simp only [Bool.and_eq_true] at hk'
    rcases barrelE5_wires false _ hw with ⟨i, hi, eq⟩ | ⟨i, hi, eq⟩ | ht
    · exact of_decide_eq_true (List.all_eq_true.mp hk'.1.1 ⟨i, hi⟩ (List.mem_finRange _)) eq
    · exact of_decide_eq_true (List.all_eq_true.mp hk'.1.2 ⟨i, hi⟩ (List.mem_finRange _)) eq
    · exact of_decide_eq_true (List.all_eq_true.mp hk'.2 _ ht) rfl
  simp only [leaveE5, run_append, run_take]
  rw [LeaveReadoutFrame.preserved _ _ _ _ haft, run_preserves_outside _ _ _ _ hbar,
    LeaveReadoutFrame.preserved _ _ _ _ hbef]

attribute [local irreducible] run SkywalkNat.step leaveE5 in
/-- The recorded cells survive the leave and the three pending flags land at `nextE0E5 + 6 .. 8 = 1604 .. 1606`
(the stock 450 frame's park sources): far, far ∧ (v < u) (orientation at 440, no early records), far ∧ cross. -/
theorem archiveCutE5_core (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : InputsE5 s z g0 s0) :
    let out := run leaveE5 m s
    physicalCellsE5 out = SkywalkTrace.trace 10 (SkywalkRails.encode g0 s0 z.u z.v) ∧
    out.basis (nextE0E5 + 6) = decide (Shadow.far hE5 10 z) ∧
    out.basis (nextE0E5 + 7) = (decide (Shadow.far hE5 10 z) && decide (z.v < z.u)) ∧
    out.basis (nextE0E5 + 8) = (decide (Shadow.far hE5 10 z) && crossE5 z) := by
  let u := flagsE5 z g0 s0
  have par := recordedParityE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have ev := recordedEventsE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have fl := recordedFlagE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record h.far h.side
  have w := wholeE5_result s m z u.1 u.2 ⟨h.farSmall, h.endSmall⟩ h.odd h.adjTight h.fit h.nextFarSmall
    h.ready h.fresh h.scratch h.temp h.clean h.cPool h.crtScratch h.padding h.bank h.zero par h.far h.side ev.2 fl
  have hkept : physicalCellsE5 (run leaveE5 m s) = SkywalkTrace.trace 10 (SkywalkRails.encode g0 s0 z.u z.v) := by
    unfold physicalCellsE5
    rw [cellsE5_eq_local, show SkywalkTrace.trace 10 (SkywalkRails.encode g0 s0 z.u z.v) =
      readCells shapeE5 0 10 (mappedBasisE5 s.basis) from h.record.symm, cellsE5_eq_local]
    apply List.map_congr_left; intro k hk; rw [List.mem_range] at hk
    have ha : (run leaveE5 m s).basis (sE5 + 16 + k) = s.basis (sE5 + 16 + k) :=
      w.2.2.2.2.2.2.2.1 _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩)
    have hb : (run leaveE5 m s).basis (swapsE5 k) = s.basis (swapsE5 k) := swapsE5_kept_leaveE5 ⟨k, hk⟩ m s
    exact Prod.ext ha hb
  dsimp only
  refine ⟨hkept, w.2.2.2.2.1, ?_, w.2.2.2.2.2.2.1⟩
  rw [w.2.2.2.2.2.1]
  by_cases hf : Shadow.far hE5 10 z
  · rw [orient10 hE5 z ⟨h.farSmall, h.endSmall⟩ hf]
  · simp [hf]

/-! ### Section 4: `highZeroE5`, `boundaryRailsE5` -/

set_option maxRecDepth 30000 in
attribute [local irreducible] run SkywalkNat.step barrelE5 coreE5Prog fullProgE5 beforeStoreE5 storeMappedE5 leaveE5 in
theorem highZeroE5 (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : InputsE5 s z g0 s0)
    (top : ∀ q : Nat, a0E5 + 11 ≤ q → q ≤ sE5 + 25 + railP (sE5 + 10) → s.basis q = false) :
    ∀ i : Fin (nextWpE5 - 2), (run leaveE5 m s).basis (a0E5 + lowsE5 - 1 + i.val) = false := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20⟩ := e5numsC1
  let u := flagsE5 z g0 s0
  have par := recordedParityE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have ev := recordedEventsE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have fl := recordedFlagE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record h.far h.side
  have w := wholeE5_result s m z u.1 u.2 ⟨h.farSmall, h.endSmall⟩ h.odd h.adjTight h.fit h.nextFarSmall
    h.ready h.fresh h.scratch h.temp h.clean h.cPool h.crtScratch h.padding h.bank h.zero par h.far h.side ev.2 fl
  have hc := coreE5_result s m z u.1 u.2 ⟨h.farSmall, h.endSmall⟩ h.odd h.adjTight h.fit h.ready
    h.fresh h.scratch h.temp h.clean (by rw [show scrAE5 = 1613 by decide]; exact h.cPool 1613 (by decide) (by decide))
    (by rw [show scrBE5 = 1614 by decide]; exact h.cPool 1614 (by decide) (by decide)) h.crtScratch h.padding h.bank h.zero par h.far h.side ev.2 fl
  have hbs := beforeStoreE5_result s m z u.1 u.2 ⟨h.farSmall, h.endSmall⟩ h.odd h.adjTight h.fit h.nextFarSmall
    h.ready h.fresh h.scratch h.temp h.clean h.crtScratch h.padding h.bank h.zero par h.far h.side ev.2 fl
  have hprev : s.basis (sE5 + 25) = u.1 := by
    have hr := h.ready.2.2.1
    rw [prevE5_port]; cases hu : (flagsE5 z g0 s0).1 <;> simpa only [u, hu, mappedBasisE5, SkywalkRails.encode] using hr
  have hlc := lowCloseE5_result s (run beforeStoreE5 m s) (m.drop (measurementCount beforeStoreE5))
    u.1 (PortalValues.negative u.2 (step^[10] z).u) ((step^[10] z).u + (step^[10] z).v)
    ((step^[10] z).u - (PortalValues.negative u.2 (step^[10] z).u).toNat)
    hprev hbs.2.2.2.2.2.2.2.1 hbs.2.2.2.2.2.2.1 hbs.2.2.2.2.2.2.2.2.1
  intro i
  have hi := i.isLt
  have hwb := w.2.2.2.2.2.2.2.2.2.2 (a0E5 + lowsE5 - 1 + i.val)
  rw [movesE5_low i, writeBit, Function.update_of_ne (by (try unfold Wire); ((try unfold Wire at *); omega))] at hwb
  rw [hwb, show run storeMappedE5 m s =
      run (GateMirror.forward leaveLowCloseE5) (m.drop (measurementCount beforeStoreE5)) (run beforeStoreE5 m s) by
    simp only [storeMappedE5, run_append, run_take]]
  have hnotLow : (a0E5 + lowsE5 - 1 + i.val : Wire) ∉ RailPair.sites lowE5 := by
    intro hm; obtain ⟨p, hp, hq⟩ := List.mem_flatMap.mp hm; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp
    rw [List.mem_range] at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with e | e <;> (unfold Wire at *; omega)
  have hnotHist : (a0E5 + lowsE5 - 1 + i.val : Wire) ∉ historyE5 := by
    intro hm; obtain ⟨k, hk, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hk; unfold Wire at *; omega
  have hnotSM : (a0E5 + lowsE5 - 1 + i.val : Wire) ∉ smallME5 := by
    intro hm; obtain ⟨k, hk, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hk; unfold Wire at *; omega
  rw [hlc.2.2.2 _ hnotLow hnotHist,
    hbs.2.2.2.2.2.2.2.2.2.1 _ (by (try unfold Wire); ((try unfold Wire at *); omega)) (by (try unfold Wire); ((try unfold Wire at *); omega)) (by (try unfold Wire); ((try unfold Wire at *); omega)),
    hbs.2.2.2.2.2.2.2.2.2.2 _ (by (try unfold Wire); ((try unfold Wire at *); omega)) (by (try unfold Wire); ((try unfold Wire at *); omega)) hnotSM]
  by_cases h12 : lowsE5 + i.val < 12
  · have hfr : (columnsE5[lowsE5 + i.val]'(by simp [columnsE5]; exact h12)).free =
        a0E5 + lowsE5 - 1 + i.val := by
      simp only [columnsE5, List.getElem_map, List.getElem_range, HighBankJoin.Column.free, decide_eq_true_eq]
      rw [if_neg (by ((try unfold Wire at *); omega))]; (try unfold Wire); omega
    have hcf := hc.2.2.1 ⟨lowsE5 + i.val, h12⟩; dsimp only at hcf; rwa [hfr] at hcf
  · have haway := offBankE5 (a0E5 + lowsE5 - 1 + i.val) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))
    rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) haway.1 haway.2,
      entryE5_keepP _ (by ((try unfold Wire at *); omega)) s m]
    exact top _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))

attribute [local irreducible] run SkywalkNat.step leaveE5 in
theorem boundaryRailsE5 (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : InputsE5 s z g0 s0)
    (top : ∀ q : Nat, a0E5 + 11 ≤ q → q ≤ sE5 + 25 + railP (sE5 + 10) → s.basis q = false)
    (raw : State)
    (input : let a := step^[10] z; let u := flagsE5 z g0 s0
      SkywalkIntegerInput LE5 (SkywalkRails.encode u.1 u.2 a.u a.v).a
        (SkywalkRails.encode u.1 u.2 a.u a.v).b u.1 raw.basis) :
    let o := pullState (OB5.sig (sE5 + 9)) raw
    let out := run leaveE5 m s
    (∀ i : Fin (hE5 + lowsE5),
      out.basis (sE5 + 26 + i.val) = o.basis (sE5 + 26 + i.val) ∧
      out.basis (786 + i.val) = o.basis (786 + i.val)) ∧
    ∀ i : Fin (nextWpE5 - 2),
      out.basis (a0E5 + lowsE5 - 1 + i.val) = false ∧
      out.basis (b0E5 + lowsE5 - 1 + i.val) =
        (if o.basis (sE5 + 25) then o.basis (b0E5 + lowsE5 - 1 + i.val)
         else o.basis (a0E5 + lowsE5 - 1 + i.val)) := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20⟩ := e5numsC1
  let a := step^[10] z
  let r10 := step^[10] (TrueMiddleE5.r z)
  let u := flagsE5 z g0 s0
  let o := pullState (OB5.sig (sE5 + 9)) raw
  have par := recordedParityE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have ev := recordedEventsE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have fl := recordedFlagE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record h.far h.side
  have w := wholeE5_result s m z u.1 u.2 ⟨h.farSmall, h.endSmall⟩ h.odd h.adjTight h.fit h.nextFarSmall
    h.ready h.fresh h.scratch h.temp h.clean h.cPool h.crtScratch h.padding h.bank h.zero par h.far h.side ev.2 fl
  have hz := highZeroE5 s m z g0 s0 h top
  have orient : o.basis (sE5 + 25) = u.1 := by
    have geo : LE5.previous = OB5.sig (sE5 + 9) (sE5 + 25) := by decide +kernel
    change raw.basis (OB5.sig (sE5 + 9) (sE5 + 25)) = u.1; rw [← geo]; exact input.2.2.1
  have law := truth10 hE5 z h.farSmall u.2
  dsimp only
  constructor
  · intro i
    have fit : i.val < railP (sE5 + 10) := by have := i.isLt; omega
    have ref := wideE5 a u.1 u.2 raw input ⟨i.val, fit⟩
    by_cases low : i.val < hE5
    · have hw := shortE5 r10 u.1 u.2 s h.ready ⟨i.val, low⟩
      have u1 : (run leaveE5 m s).basis (sE5 + 26 + i.val) = s.basis (sE5 + 26 + i.val) :=
        leaveE5_keeps _ (by unfold leaveBoxE5; (try unfold Wire); ((try unfold Wire at *); omega)) m s
      have u2 : (run leaveE5 m s).basis (786 + i.val) = s.basis (786 + i.val) :=
        leaveE5_keeps _ (by unfold leaveBoxE5; (try unfold Wire); ((try unfold Wire at *); omega)) m s
      have spos := LeaveJ7.BoundaryRails.sharedDigitLow _ _ hE5 i.val law.2.2.2 low
      have smag := LeaveJ7.BoundaryRails.sharedDigitLow _ _ hE5 i.val law.2.2.1 low
      dsimp only at ref hw; rw [law.1, spos, smag] at ref
      exact ⟨u1.trans (hw.1.trans ref.1.symm), u2.trans (hw.2.trans ref.2.symm)⟩
    · have hk : i.val - hE5 < lowsE5 := by have := i.isLt; omega
      have vals := w.2.2.2.2.2.2.2.2.1 ⟨i.val - hE5, hk⟩
      dsimp only at ref vals
      rw [show hE5 + (i.val - hE5) = i.val by omega,
        show a0E5 - 1 + (i.val - hE5) = sE5 + 26 + i.val by omega,
        show b0E5 - 1 + (i.val - hE5) = 786 + i.val by omega] at vals
      exact ⟨vals.1.trans ref.1.symm, vals.2.trans ref.2.symm⟩
  · intro i
    have hi := i.isLt
    have ref := wideE5 a u.1 u.2 raw input ⟨hE5 + lowsE5 + i.val, by omega⟩
    dsimp only at ref
    rw [show sE5 + 26 + (hE5 + lowsE5 + i.val) = a0E5 + lowsE5 - 1 + i.val by omega,
      show 786 + (hE5 + lowsE5 + i.val) = b0E5 + lowsE5 - 1 + i.val by omega] at ref
    refine ⟨hz i, ?_⟩
    rw [orient, w.2.2.2.2.2.2.2.2.2.1 i]
    cases hu : u.1 <;> rw [hu] at ref <;>
      simpa only [Bool.false_eq_true, ite_false, ite_true] using (by first | exact ref.1.symm | exact ref.2.symm)

/-! ### Section 5: retired wires are clean (`boundaryCleanE5`) -/

/-- Where each retired wire's value comes from (`LeaveRelocation.source movesE5`), by class. -/
private theorem srcE5_zeros_class : ∀ q ∈ zerosE5,
    let p : Nat := LeaveRelocation.source movesE5 q
    p = e0E5 + 4 ∨ p = 1556 ∨ (1559 ≤ p ∧ p ≤ 1592) ∨ ((1593 ≤ p ∧ p < e0E5) ∨ (1610 ≤ p ∧ p ≤ 1612)) ∨
    (e0E5 ≤ p ∧ p < e0E5 + 3) ∨ (e0E5 + 8 ≤ p ∧ p < 1620 ∧ ¬ (1610 ≤ p ∧ p ≤ 1612)) ∨
    (b0E5 + lowsE5 - 1 ≤ p ∧ p < b0E5 + 19) := by
  decide +kernel

set_option maxRecDepth 30000 in
attribute [local irreducible] run SkywalkNat.step barrelE5 coreE5Prog fullProgE5 beforeStoreE5 storeMappedE5 leaveE5 in
theorem boundaryCleanE5 (s : State) (m : List Bool) (z : SkywalkNat.State) (g0 s0 : Bool)
    (h : InputsE5 s z g0 s0)
    (quiet : ∀ q : Nat, e0E5 + 8 ≤ q → q < 1620 → s.basis q = false) :
    ∀ q ∈ zerosE5, (run leaveE5 m s).basis q = false := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18, _n19, _n20⟩ := e5numsC1
  let u := flagsE5 z g0 s0
  have par := recordedParityE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have ev := recordedEventsE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record
  have fl := recordedFlagE5 s z g0 s0 ⟨h.farSmall, h.endSmall⟩ h.odd h.record h.far h.side
  have w := wholeE5_result s m z u.1 u.2 ⟨h.farSmall, h.endSmall⟩ h.odd h.adjTight h.fit h.nextFarSmall
    h.ready h.fresh h.scratch h.temp h.clean h.cPool h.crtScratch h.padding h.bank h.zero par h.far h.side ev.2 fl
  have hc := coreE5_result s m z u.1 u.2 ⟨h.farSmall, h.endSmall⟩ h.odd h.adjTight h.fit h.ready
    h.fresh h.scratch h.temp h.clean (by rw [show scrAE5 = 1613 by decide]; exact h.cPool 1613 (by decide) (by decide))
    (by rw [show scrBE5 = 1614 by decide]; exact h.cPool 1614 (by decide) (by decide)) h.crtScratch h.padding h.bank h.zero par h.far h.side ev.2 fl
  have hbs := beforeStoreE5_result s m z u.1 u.2 ⟨h.farSmall, h.endSmall⟩ h.odd h.adjTight h.fit h.nextFarSmall
    h.ready h.fresh h.scratch h.temp h.clean h.crtScratch h.padding h.bank h.zero par h.far h.side ev.2 fl
  have hprev : s.basis (sE5 + 25) = u.1 := by
    have hr := h.ready.2.2.1
    rw [prevE5_port]; cases hu : (flagsE5 z g0 s0).1 <;> simpa only [u, hu, mappedBasisE5, SkywalkRails.encode] using hr
  have hlc := lowCloseE5_result s (run beforeStoreE5 m s) (m.drop (measurementCount beforeStoreE5))
    u.1 (PortalValues.negative u.2 (step^[10] z).u) ((step^[10] z).u + (step^[10] z).v)
    ((step^[10] z).u - (PortalValues.negative u.2 (step^[10] z).u).toNat)
    hprev hbs.2.2.2.2.2.2.2.1 hbs.2.2.2.2.2.2.1 hbs.2.2.2.2.2.2.2.2.1
  let v := run storeMappedE5 m s
  have hv_eq : v = run (GateMirror.forward leaveLowCloseE5) (m.drop (measurementCount beforeStoreE5))
      (run beforeStoreE5 m s) := by
    simp only [v, storeMappedE5, run_append, run_take]
  have notLow (p : Wire) (hp : (p < a0E5 - 1 ∨ a0E5 + lowsE5 - 1 ≤ p) ∧ (p < b0E5 - 1 ∨ b0E5 + lowsE5 - 1 ≤ p)) :
      p ∉ RailPair.sites lowE5 := by
    intro hm; obtain ⟨pr, hpr, hq'⟩ := List.mem_flatMap.mp hm; obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hpr
    rw [List.mem_range] at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
    rcases hq' with e | e <;> (unfold Wire at *; omega)
  have notHist (p : Wire) (hp : p < sE5 + 16 ∨ sE5 + 25 < p) : p ∉ historyE5 := by
    intro hm; obtain ⟨k, hk, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hk; unfold Wire at *; omega
  have notSM (p : Wire) (hp : p < b0E5 ∨ b0E5 + (lowsE5 - 1) ≤ p) : p ∉ smallME5 := by
    intro hm; obtain ⟨k, hk, e⟩ := List.mem_map.mp hm; rw [List.mem_range] at hk; unfold Wire at *; omega
  -- every class except `e0+4` and `1556` reads the value left by `coreE5Prog`
  have toCore (p : Nat) (hp : 1559 ≤ p) (hp' : p ≠ 1607) (hL : (p < 497 ∨ 507 ≤ p) ∧ (p < 817 ∨ 827 ≤ p))
      (hH : p < 456 ∨ 465 < p) (hS : p < 818 ∨ 827 ≤ p) :
      v.basis p = (run coreE5Prog m s).basis p := by
    rw [hv_eq, hlc.2.2.2 p (notLow p (by ((try unfold Wire at *); omega))) (notHist p (by ((try unfold Wire at *); omega))),
      hbs.2.2.2.2.2.2.2.2.2.1 p (by unfold Wire; ((try unfold Wire at *); omega)) (by unfold Wire; ((try unfold Wire at *); omega)) (by unfold Wire; ((try unfold Wire at *); omega)),
      hbs.2.2.2.2.2.2.2.2.2.2 p (by unfold Wire; ((try unfold Wire at *); omega)) (by unfold Wire; ((try unfold Wire at *); omega)) (notSM p (by ((try unfold Wire at *); omega)))]
  rw [show run leaveE5 m s = run leaveE5 m s from rfl]
  intro q hq
  rw [w.2.2.2.2.2.2.2.2.2.2 q]
  have hcl := srcE5_zeros_class q hq
  dsimp only at hcl
  generalize LeaveRelocation.source movesE5 q = p at hcl ⊢
  rcases hcl with hp | hp | ⟨h1, h2⟩ | hpool | ⟨h1, h2⟩ | ⟨h1, h2, hnp⟩ | ⟨h1, h2⟩
  · rw [hp]; simp [writeBit]
  · rw [hp, writeBit, Function.update_of_ne (by unfold Wire; ((try unfold Wire at *); omega))]
    change v.basis 1556 = false
    rw [hv_eq, hlc.2.2.2 1556 (notLow 1556 (by ((try unfold Wire at *); omega))) (notHist 1556 (by ((try unfold Wire at *); omega)))]; exact hbs.2.1
  · rw [writeBit, Function.update_of_ne (by unfold Wire; ((try unfold Wire at *); omega))]
    change v.basis p = false
    rw [toCore p (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))]
    exact hc.2.2.2.1 p h1 h2
  · -- carries `poolWE5 0..9` = bank cells `32..41`: bits of `F` above `liveWE5`
    rw [writeBit, Function.update_of_ne (by unfold Wire; rcases hpool with ⟨_, _⟩ | ⟨_, _⟩ <;> ((try unfold Wire at *); omega))]
    change v.basis p = false
    rcases hpool with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · let k := p - 1561
      have hql : (p : Wire) = liveE5 k := by
        have hb := bankE5_casesC (j := k) (by ((try unfold Wire at *); omega))
        unfold liveE5; rw [if_neg (by ((try unfold Wire at *); omega))]
        rcases hb with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, ⟨_, eb⟩ | ⟨_, eb⟩⟩ <;> ((try rw [eb]); unfold Wire at *; omega)
      rw [hql, hv_eq, hlc.2.2.2 _ (notLow _ (by rw [← hql]; (try unfold Wire); ((try unfold Wire at *); omega))) (notHist _ (by rw [← hql]; (try unfold Wire); ((try unfold Wire at *); omega))),
        hbs.2.2.2.2.2.1 k (by ((try unfold Wire at *); omega))]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h.fit (Nat.pow_le_pow_right (by decide) (by ((try unfold Wire at *); omega))))
    · let k := p - 1571
      have hql : (p : Wire) = liveE5 k := by
        have hb := bankE5_casesC (j := k) (by ((try unfold Wire at *); omega))
        unfold liveE5; rw [if_neg (by ((try unfold Wire at *); omega))]
        rcases hb with ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, ⟨_, eb⟩ | ⟨_, eb⟩⟩ <;> ((try rw [eb]); unfold Wire at *; omega)
      rw [hql, hv_eq, hlc.2.2.2 _ (notLow _ (by rw [← hql]; (try unfold Wire); ((try unfold Wire at *); omega))) (notHist _ (by rw [← hql]; (try unfold Wire); ((try unfold Wire at *); omega))),
        hbs.2.2.2.2.2.1 k (by ((try unfold Wire at *); omega))]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h.fit (Nat.pow_le_pow_right (by decide) (by ((try unfold Wire at *); omega))))
  · -- bank cells 0..2 = low columns' free wires
    rw [writeBit, Function.update_of_ne (by unfold Wire; ((try unfold Wire at *); omega))]
    change v.basis p = false
    rw [toCore p (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))]
    have hk : p - e0E5 < 12 := by ((try unfold Wire at *); omega)
    have hfr : (columnsE5[p - e0E5]'(by simp [columnsE5]; exact hk)).free = p := by
      simp only [columnsE5, List.getElem_map, List.getElem_range, HighBankJoin.Column.free, decide_eq_true_eq]
      rw [if_pos (by ((try unfold Wire at *); omega))]; unfold bankWE5; rw [if_pos (by ((try unfold Wire at *); omega))]; (try unfold Wire); omega
    have hcf := hc.2.2.1 ⟨p - e0E5, hk⟩; dsimp only at hcf; rwa [hfr] at hcf
  · -- `e0+8 .. 1619`: untouched by the leave core, quiet after the window
    rw [writeBit, Function.update_of_ne (by unfold Wire; ((try unfold Wire at *); omega))]
    change v.basis p = false
    rw [toCore p (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))]
    have haway := offBankE5 p (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))
    rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2 p (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) haway.1 haway.2,
      entryE5_keepP p (by ((try unfold Wire at *); omega)) s m]
    exact quiet p h1 h2
  · -- `b0+6 .. b0+15`: `fullME5` (b0..b0+10), the parked wire b0+11, low columns 3..6 (b0+12..b0+15)
    rw [writeBit, Function.update_of_ne (by unfold Wire; ((try unfold Wire at *); omega))]
    change v.basis p = false
    rw [hv_eq, hlc.2.2.2 p (notLow p (by ((try unfold Wire at *); omega))) (notHist p (by ((try unfold Wire at *); omega))),
      hbs.2.2.2.2.2.2.2.2.2.1 p (by unfold Wire; ((try unfold Wire at *); omega)) (by unfold Wire; ((try unfold Wire at *); omega)) (by unfold Wire; ((try unfold Wire at *); omega)),
      hbs.2.2.2.2.2.2.2.2.2.2 p (by unfold Wire; ((try unfold Wire at *); omega)) (by unfold Wire; ((try unfold Wire at *); omega)) (notSM p (by ((try unfold Wire at *); omega)))]
    by_cases h11 : p < b0E5 + 11
    · have hmem : (p : Wire) ∈ fullME5 :=
        List.mem_map.mpr ⟨p - b0E5, List.mem_range.mpr (by ((try unfold Wire at *); omega)), by (try unfold Wire); omega⟩
      exact (regValue_zero _ _).mp hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hmem
    · by_cases hpk : p = b0E5 + 11
      · subst hpk
        have haway := offBankE5 (b0E5 + 11) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega))
        rw [hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) (by ((try unfold Wire at *); omega)) haway.1 haway.2,
          entryE5_keepP _ (by ((try unfold Wire at *); omega)) s m]
        exact h.parked
      · have h833 : 830 ≤ p := by ((try unfold Wire at *); omega)
        have hk : p - 827 < 10 := by ((try unfold Wire at *); omega)
        have hfr : (columnsE5[p - 827]'(by simp [columnsE5]; ((try unfold Wire at *); omega))).free = p := by
          simp only [columnsE5, List.getElem_map, List.getElem_range, HighBankJoin.Column.free, decide_eq_true_eq]
          rw [if_pos (by ((try unfold Wire at *); omega))]; unfold bankWE5; rw [if_neg (by ((try unfold Wire at *); omega)), if_pos (by ((try unfold Wire at *); omega))]
          rw [show bTopP sE5 = 858 by decide, show wpE5 = 32 by decide]; ((try unfold Wire at *); omega)
        have hcf := hc.2.2.1 ⟨p - 827, by omega⟩; dsimp only at hcf; rwa [hfr] at hcf

end ECDSAAdd.Entrant.StairPacket.Shadow10End_h31.LeaveCutE5


namespace ECDSAAdd.Entrant.StairPacket.Shadow10End_h31.LeaveCutE5

open ECDSAAdd.Arithmetic
open ECDSAAdd.Arithmetic.MappedCompressed
open ECDSAAdd.Entrant.IntegerPacket
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.Shadow
open ECDSAAdd.Entrant.StairPacket.WideReference
open ECDSAAdd.Entrant.StairPacket.ArchivePortAction
open ECDSAAdd.Entrant.StairPacket.Shadow10End_h31
open ECDSAAdd.Entrant.StairPacket.Shadow10End_h31.NativeJE5
open ECDSAAdd.Entrant.StairPacket.Shadow10Math
open ECDSAAdd.Entrant.StairPacket.Shadow15End
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow
open SkywalkNat IntegerHigh

set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false


/-- The e5 constants for `omega` (they are `abbrev`/`def` atoms otherwise); one `obtain` per use. -/
private theorem e5numsC2end :
    sE5 = 440 ∧
    hE5 = 31 ∧
    nextHE5 = 24 ∧
    hEnterE5 = 26 ∧
    e0E5 = 1600 ∧
    a0E5 = 498 ∧
    b0E5 = 818 ∧
    wpE5 = 32 ∧
    adjWE5 = 31 ∧
    liveWE5 = 31 ∧
    lowsE5 = 10 ∧
    nextWpE5 = 24 ∧
    nextE0E5 = 1598 ∧
    railP sE5 = 73 ∧
    railP (sE5 + 9) = 64 ∧
    railP (sE5 + 10) = 63 ∧
    bTopP sE5 = 858 ∧
    bTopP (sE5 + 10) = 848 :=
  ⟨rfl,
   rfl,
   rfl,
   rfl,
   rfl,
   rfl,
   rfl,
   (by decide),
   (by decide),
   rfl,
   rfl,
   (by decide),
   rfl,
   (by decide),
   (by decide),
   (by decide),
   (by decide),
   (by decide)⟩

/-! ### The state-level endpoint (`endpointE5_core`) -/

attribute [local irreducible] run span SkywalkNat.step leaveE5 in
/-- From `InputsE5` after any e5 window and the window's frame facts, the leave lands the exit-450 cut
(the 450 instance of AtExit440's cut), keeps the ten records, parks the three e5 flags on 1604..1606
(far5, far5 ∧ (v < u), far5 ∧ cross5) and is undone by `leaveInvE5`. -/
theorem endpointE5_core (x p : Nat) (good : Bounds x p) (raw v : State) (n : List Bool)
    (domain : Domain 440 x p raw) (G S : Bool)
    (inputs : InputsE5 v (unsigned 440 x p) G S)
    (origIn : InputAt 440 (StockWindowTicket.signedAt 440 x p G S) raw)
    (phase : v.phase = raw.phase)
    (quiet : ∀ q : Nat, e0E5 + 8 ≤ q → q < 1620 → v.basis q = false)
    (upper : ∀ q : Nat, a0E5 + 11 ≤ q → q ≤ 529 → v.basis q = false)
    (band : ∀ q : Nat, 1301 ≤ q → q ≤ 1044 + (sE5 + 9) → v.basis q = false)
    (agree : ∀ q : Wire, ¬ Shadow20.WideReference20.Box20 sE5 10 q →
      ¬ (1301 ≤ (q : Nat) ∧ (q : Nat) ≤ 1044 + (sE5 + 9)) →
      ¬ (2069 ≤ (q : Nat) + (sE5 + 9) ∧ (q : Nat) ≤ 1812) →
      v.basis q = (Shadow20.WideReference20.origin sE5 prevLenE5 10 raw v).basis q)
    (mirror : ∀ q : Wire, 2070 ≤ (q : Nat) + sE5 → (q : Nat) ≤ 1812 →
      v.basis q = (Shadow20.WideReference20.origin sE5 prevLenE5 10 raw v).basis q) :
    let out := run leaveE5 n v
    PackedCut Portal450Flag.loPairs Portal450Flag.hiPairs 465 1603 1601 1602
      (PortalValues.negative (flagsE5 (unsigned 440 x p) G S).2 (unsigned 450 x p).u)
      (decide (2 * 2 ^ 39 ≤ (unsigned 450 x p).u + (unsigned 450 x p).v))
      (decide (2 * 2 ^ 39 ≤ (unsigned 450 x p).u + (unsigned 450 x p).v ∧ 2 ^ 24 ≤ (unsigned 450 x p).u))
      (pullState (OB5.sig 449) (Shadow20.WideReference20.endRaw 440 prevLenE5 10 raw v))
      (eraseSites ParkEndpoint450.src out) ∧
    physicalCellsE5 out = SkywalkTrace.trace 10 (SkywalkRails.encode G S (unsigned 440 x p).u (unsigned 440 x p).v) ∧
    out.basis 1604 = decide (Shadow.far 31 10 (unsigned 440 x p)) ∧
    out.basis 1605 = (decide (Shadow.far 31 10 (unsigned 440 x p)) &&
      decide ((unsigned 440 x p).v < (unsigned 440 x p).u)) ∧
    out.basis 1606 = (decide (Shadow.far 31 10 (unsigned 440 x p)) && crossE5 (unsigned 440 x p)) ∧
    (∀ t, run leaveInvE5 t out = v) := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18⟩ := e5numsC2end
  have hpl : prevLenE5 = 15 := rfl
  let z := unsigned 440 x p
  let u := flagsE5 z G S
  have carried := Shadow20.WideReference20.stepInput10 440 15 x p (by decide) (by decide)
    good raw v G S domain origIn
  have endpointState : step^[10] (unsigned 440 x p) = unsigned 450 x p := by
    show step^[10] (step^[440] (init x p)) = step^[450] (init x p)
    rw [← Function.iterate_add_apply]
  have nextInput : SkywalkIntegerInput LE5
      (SkywalkRails.encode u.1 u.2 (step^[10] z).u (step^[10] z).v).a
      (SkywalkRails.encode u.1 u.2 (step^[10] z).u (step^[10] z).v).b
      u.1 (Shadow20.WideReference20.endRaw 440 15 10 raw v).basis := by
    have c2 := carried.2; unfold InputAt StockWindowTicket.signedAt at c2; rw [flagEqE5] at c2
    rw [endpointState]; exact c2
  have hrails := boundaryRailsE5 v n z G S inputs
    (fun q lo hi => upper q lo (by ((try unfold Wire at *); omega))) _ nextInput
  have eo : pullState (OB5.sig 449) (Shadow20.WideReference20.endRaw 440 15 10 raw v) =
      Shadow20.WideReference20.origin 440 15 10 raw v :=
    Shadow20.WideReference20.endpoint 440 15 10 (by decide) raw v
  dsimp only at hrails; rw [show sE5 + 9 = 449 from rfl, eo] at hrails
  have harch := archiveCutE5_core v n z G S inputs
  have hkept : physicalCellsE5 (run leaveE5 n v) = physicalCellsE5 v := harch.1.trans inputs.record.symm
  have hclear := boundaryCleanE5 v n z G S inputs quiet
  have hrel := releasedActualE5 x p good raw v domain n (fun q hq => by
    rcases hq with hq | ⟨lo, hi⟩
    · exact upper q (by unfold Wire at *; omega) (by unfold Wire at *; omega)
    · exact band q lo hi) hclear
  have hleft := frameHistoryE5 x p good raw v n G S domain origIn inputs.record hkept hrel
  have par := recordedParityE5 v z G S ⟨inputs.farSmall, inputs.endSmall⟩ inputs.odd inputs.record
  have ev := recordedEventsE5 v z G S ⟨inputs.farSmall, inputs.endSmall⟩ inputs.odd inputs.record
  have fl := recordedFlagE5 v z G S ⟨inputs.farSmall, inputs.endSmall⟩ inputs.odd inputs.record inputs.far inputs.side
  have w := wholeE5_result v n z u.1 u.2 ⟨inputs.farSmall, inputs.endSmall⟩ inputs.odd inputs.adjTight inputs.fit
    inputs.nextFarSmall inputs.ready inputs.fresh inputs.scratch inputs.temp inputs.clean inputs.cPool inputs.crtScratch
    inputs.padding inputs.bank inputs.zero par inputs.far inputs.side ev.2 fl
  have hpair := leaveE5_pair v z G S inputs
  have hfar450 : Shadow.far nextHE5 15 (unsigned 450 x p) ↔
      2 * 2 ^ 39 ≤ (unsigned 450 x p).u + (unsigned 450 x p).v := by
    unfold Shadow.far Shadow.high Shadow.limb
    rw [show nextHE5 + 15 = 39 from rfl]
    exact Nat.le_div_iff_mul_le (by positivity)
  dsimp only
  refine ⟨?_, harch.1, ?_, ?_, ?_, fun t => hpair n t⟩
  · rw [hpl, eo]
    refine assembleCutE5_exit450 (run leaveE5 n v) (Shadow20.WideReference20.origin 440 15 10 raw v) _ _ _
      (w.1.trans (phase.trans (origin_phaseE5 440 15 x p (by decide) good raw v domain).symm))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hleft hclear ?_
    · rw [show (1603 : Wire) = nextE0E5 + 5 from rfl, w.2.2.2.1, endpointState]
    · rw [show (1601 : Wire) = nextE0E5 + 3 from rfl, w.2.1]
      exact decide_eq_decide.mpr (by rw [endpointState]; exact hfar450)
    · rw [show (1602 : Wire) = nextE0E5 + 4 from rfl, w.2.2.1, bothE5]
      exact decide_eq_decide.mpr (by rw [endpointState]; exact and_congr hfar450 Iff.rfl)
    · intro i
      have r := hrails.1 ⟨i.val, i.isLt⟩
      -- match the literal rails syntactically (a defeq fallback here unfolds `origin` and costs ~25 s of kernel time)
      rw [show (466 : Nat) = sE5 + 26 from rfl]; exact r
    · intro i
      have r := hrails.2 ⟨i.val, i.isLt⟩
      rw [show (507 : Nat) = a0E5 + lowsE5 - 1 from rfl, show (827 : Nat) = b0E5 + lowsE5 - 1 from rfl,
        show (465 : Wire) = sE5 + 25 from rfl]; exact r
    · intro q nb nl nm
      rw [leaveE5_keeps q (fun hb => nb (boxE5_of_leaveBoxE5 q hb nm)) n v]
      unfold leftoversE5 releasedSiteE5 at nl; simp only [not_or, not_and] at nl
      exact agree q nb (by unfold Wire at *; omega) (by unfold Wire at *; omega)
    · intro q lo hi
      rw [leaveE5_keeps q (by unfold leaveBoxE5; unfold Wire at *; omega) n v]
      exact mirror q lo hi
    · intro q lo hs' hi
      exact Shadow20.WideReference20.carry_origin20 (upper := 1619) (by decide) (by decide) (by decide) (by decide)
        good raw v domain
        (fun q' l u' => NativeJ7.sig_kept 449 q' (by unfold Wire at *; omega) (by unfold Wire at *; omega)) q lo (by ((try unfold Wire at *); omega))
  · exact harch.2.1
  · exact harch.2.2.1
  · exact harch.2.2.2

/-! ### Admission over a pack prefix (`admittedE5G`) -/

attribute [local irreducible] run SkywalkNat.step nextWindowE5G windowE5G enterE5 bodyE5 in
/-- The e5 window `enterE5 ++ bodyE5 (pk ++ archLoadE5 d)` (any pack prefix with `PackSpecE5 pk pr`) lands
`InputsE5` at the block-start numbers, plus the frame facts `endpointE5_core` consumes. -/
theorem admittedE5G {pk pr : Program} (spec : PackSpecE5 pk pr) (d : Bool) (x p : Nat) (good : Bounds x p)
    (raw s : State) (m : List Bool) (domain : Domain 440 x p raw) (G S : Bool)
    (cut : EntryCut raw s (PortalValues.negative S (unsigned 440 x p).u)
      (decide (Shadow.far 31 10 (unsigned 440 x p)))
      (decide (Shadow.far 31 10 (unsigned 440 x p) ∧ 2 ^ 31 ≤ (unsigned 440 x p).u)))
    (input : SkywalkIntegerInput EnterJE5.lay
      (SkywalkRails.encode G S (unsigned 440 x p).u (unsigned 440 x p).v).a
      (SkywalkRails.encode G S (unsigned 440 x p).u (unsigned 440 x p).v).b G raw.basis)
    (scratch : ∀ r : Fin 157, 23 ≤ r.val →
      let pre := run enterE5 m s
      let tape := m.drop (measurementCount enterE5)
      (run pk (tape.drop (measurementCount (routedE5 0 1)))
        (run (routedE5 0 1) tape pre)).basis (prevRawPortsE5 r) = false)
    (past : SkywalkNat.State) (pg ps cross : Bool) (po : past.v % 2 = 1)
    (pm : PrevSmallE5 past) (prior : PrevPastE5 past pg ps cross s) :
    let out := run (nextWindowE5G pk d) m s
    InputsE5 out (unsigned 440 x p) G S ∧
    out.phase = s.phase ∧
    (∀ q : Nat, e0E5 + 8 ≤ q → q < 1620 → out.basis q = false) ∧
    (∀ q : Nat, a0E5 + 11 ≤ q → q ≤ 529 → out.basis q = false) ∧
    (∀ q : Nat, 1301 ≤ q → q ≤ 1044 + (sE5 + 9) → out.basis q = false) ∧
    (∀ q : Wire, ¬ Shadow20.WideReference20.Box20 sE5 10 q →
      ¬ (1301 ≤ (q : Nat) ∧ (q : Nat) ≤ 1044 + (sE5 + 9)) →
      ¬ (2069 ≤ (q : Nat) + (sE5 + 9) ∧ (q : Nat) ≤ 1812) →
      out.basis q = (Shadow20.WideReference20.origin sE5 prevLenE5 10 raw out).basis q) ∧
    (∀ q : Wire, 2070 ≤ (q : Nat) + sE5 → (q : Nat) ≤ 1812 →
      out.basis q = (Shadow20.WideReference20.origin sE5 prevLenE5 10 raw out).basis q) ∧
    (∀ t, run (nextUnwindE5G pr d) t out = s) := by
  obtain ⟨_n1, _n2, _n3, _n4, _n5, _n6, _n7, _n8, _n9, _n10, _n11, _n12, _n13, _n14, _n15, _n16, _n17, _n18⟩ := e5numsC2end
  let z := unsigned 440 x p
  have numbers := actualNumbersE5 x p good
  have hist := pulled_historyE5 domain
  have win := next_windowE5G spec d raw s m z G S numbers.odd numbers.farSmall cut input hist scratch
    past pg ps cross po pm prior
  have clH := cleared_holesE5G spec d raw s m z G S numbers.odd numbers.farSmall cut input hist scratch
    past pg ps cross po pm prior
  let pre := run enterE5 m s
  let tape := m.drop (measurementCount enterE5)
  have runEq : run (nextWindowE5G pk d) m s = run (windowE5G pk d) tape pre := by
    simp only [nextWindowE5G, run_append, run_take, pre, tape]
  have sv := saved_with_pendingE5G spec d raw s z G S m tape numbers.farSmall cut input
  have pk' := parked_cleanE5G spec d raw s z G S m tape numbers.farSmall cut input
  have up := upper_clearE5G spec d raw s x p domain m tape _ _ _ cut
  let T := Shadow.reduced hE5 10 z
  let Z := SkywalkRails.encode G S T.u T.v
  have to' : T.v % 2 = 1 := Shadow10Math.shadow_odd10 hE5 _ numbers.farSmall numbers.odd
  have parity : (Z.a + Z.b) % 2 = 1 := SkywalkRails.encode_odd_sum G S _ _ (by ((try unfold Wire at *); omega))
  have ready0 := EnterJE5.ready_pending_at raw s z G S m numbers.farSmall cut input hist
  obtain ⟨ok, row, limit, frame⟩ := admitsE5G spec s m tape (tape.drop (measurementCount (routedE5 0 1)))
    Z parity ready0.2.1 scratch past pg ps cross po pm prior
  have cframe : Frame prevCodePortsE5 (code d) row
      (run (pk ++ archLoadE5 d) (tape.drop (measurementCount (routedE5 0 1))) (run (routedE5 0 1) tape pre)) :=
    (adminE5G spec d _ _ ok row limit frame (fun k hk _ => scratch k hk)).2
  have tl := tail_cleanE5G spec d x p raw s domain m tape _ _ _ cut row cframe
  have tp := top_cleanE5G (pk ++ archLoadE5 d) d s m tape row cframe
  have tp2 := top2_cleanE5G (pk ++ archLoadE5 d) d s m tape row cframe
  have psc := prevScratch_cleanE5G (pk ++ archLoadE5 d) d s m tape row cframe
  have hband := band_cleanE5G spec d x p good raw s m domain _ _ _ cut
  have htail : ∀ q : Nat, e0E5 + 9 ≤ q → q < 1620 → (run (windowE5G pk d) tape pre).basis q = false := by
    intro q lo hi; exact tl q (by simp only [tailTempsE5, List.mem_range'_1]; ((try unfold Wire at *); omega))
  have hwin : run (bodyE5 (pk ++ archLoadE5 d)) tape (run enterE5 m s) = run (windowE5G pk d) tape pre := by
    rw [windowE5G]
  dsimp only
  rw [runEq]
  refine ⟨?_, ?_, ?_, fun q lo hi => up q lo (by ((try unfold Wire at *); omega)), ?_, ?_, ?_, ?_⟩
  · apply assembleE5 _ z G S numbers
    · have r := win.2.1; rw [runEq] at r; exact r
    · have r := win.2.2.1; rw [runEq] at r; exact r
    · have eN : e0E5 + 5 = EnterJE5.flagN := by decide
      have eF : e0E5 + 3 = EnterJE5.flagF := by decide
      have eU : e0E5 + 4 = EnterJE5.flagU := by decide
      rw [eN, eF, eU]; exact sv
    · have r := clH.1 0; rw [runEq] at r; simpa using r
    · have r := clH.1 1; rw [runEq] at r; simpa using r
    · exact htail
    · exact fun q lo hi => up q lo (by ((try unfold Wire at *); omega))
    · rw [← hwin]; exact tp
    · rw [← hwin]; exact tp2
    · have epk : b0E5 + 11 = EnterJE5.parked := by decide
      rw [epk]; exact pk'
  · rw [← runEq]; exact win.1
  · intro q lo hi
    by_cases h8 : q = e0E5 + 8
    · have r := clH.1 2; rw [runEq] at r; rw [h8]; simpa using r
    · exact htail q (by ((try unfold Wire at *); omega)) hi
  · intro q lo hi; rw [← runEq]; exact hband q lo (by ((try unfold Wire at *); omega))
  · intro q ext still mir
    exact agree_originE5G spec d x p raw s domain m tape _ _ _ cut (fun w hw hlt => by rw [← hwin]; exact psc w hw hlt) q ext still mir
  · intro q lo hi
    exact mirror_originE5G spec d raw s m tape _ _ _ cut q lo hi
  · intro t; have r := win.2.2.2 t; rw [runEq] at r; exact r

/-! ### The walk endpoint (`endpointE5_exit450`, INTERFACES; analog of `endpoint15E_exit440`) -/

private theorem nextWindowE5_walk (d : Bool) : nextWindowE5 d = nextWindowE5G (packProgE5 d) d := rfl
private theorem nextUnwindE5_walk (d : Bool) : nextUnwindE5 d = nextUnwindE5G (packRevE5 d) d := rfl

attribute [local irreducible] run span SkywalkNat.step nextWindowE5 nextWindowE5G leaveE5 in
theorem endpointE5_exit450 (d : Bool) (x p : Nat) (good : Bounds x p)
    (raw s : State) (m n : List Bool) (domain : Domain 440 x p raw) (G S : Bool)
    (cut : PackedCut EnterJE5.lowerPairs EnterJE5.upperPairs EnterJE5.gate EnterJE5.flagN EnterJE5.flagF
      EnterJE5.flagU (PortalValues.negative S (unsigned 440 x p).u)
      (decide (Shadow.far 31 10 (unsigned 440 x p)))
      (decide (Shadow.far 31 10 (unsigned 440 x p) ∧ 2 ^ 31 ≤ (unsigned 440 x p).u))
      (pullState EnterJE5.pull raw) (eraseSites EnterJE5.pending s))
    (input : SkywalkIntegerInput EnterJE5.lay
      (SkywalkRails.encode G S (unsigned 440 x p).u (unsigned 440 x p).v).a
      (SkywalkRails.encode G S (unsigned 440 x p).u (unsigned 440 x p).v).b G raw.basis)
    (scratch : ∀ r : Fin 157, 23 ≤ r.val →
      let pre := run enterE5 m s
      let tape := m.drop (measurementCount enterE5)
      (run (packProgE5 d) (tape.drop (measurementCount (routedE5 0 1)))
        (run (routedE5 0 1) tape pre)).basis (prevRawPortsE5 r) = false)
    (past : SkywalkNat.State) (pg ps cross : Bool) (po : past.v % 2 = 1)
    (pm : PrevSmallE5 past) (prior : PrevPastE5 past pg ps cross s) :
    let v := run (nextWindowE5 d) m s
    let out := run leaveE5 n v
    PackedCut Portal450Flag.loPairs Portal450Flag.hiPairs 465 1603 1601 1602
      (PortalValues.negative (flagsE5 (unsigned 440 x p) G S).2 (unsigned 450 x p).u)
      (decide (2 * 2 ^ 39 ≤ (unsigned 450 x p).u + (unsigned 450 x p).v))
      (decide (2 * 2 ^ 39 ≤ (unsigned 450 x p).u + (unsigned 450 x p).v ∧ 2 ^ 24 ≤ (unsigned 450 x p).u))
      (pullState (OB5.sig 449) (Shadow20.WideReference20.endRaw 440 prevLenE5 10 raw v))
      (eraseSites ParkEndpoint450.src out) ∧
    physicalCellsE5 out = SkywalkTrace.trace 10 (SkywalkRails.encode G S (unsigned 440 x p).u (unsigned 440 x p).v) ∧
    out.basis 1604 = decide (Shadow.far 31 10 (unsigned 440 x p)) ∧
    out.basis 1605 = (decide (Shadow.far 31 10 (unsigned 440 x p)) &&
      decide ((unsigned 440 x p).v < (unsigned 440 x p).u)) ∧
    out.basis 1606 = (decide (Shadow.far 31 10 (unsigned 440 x p)) && crossE5 (unsigned 440 x p)) ∧
    (∀ t, run leaveInvE5 t out = v) ∧ (∀ t, run (nextUnwindE5 d) t v = s) := by
  have adm := admittedE5G (packSpecE5_walk d) d x p good raw s m domain G S cut input scratch
    past pg ps cross po pm prior
  rw [← nextWindowE5_walk d] at adm
  dsimp only at adm ⊢
  have origIn : InputAt 440 (StockWindowTicket.signedAt 440 x p G S) raw := by
    unfold InputAt StockWindowTicket.signedAt; rw [flagEqE5]; exact input
  have core := endpointE5_core x p good raw (run (nextWindowE5 d) m s) n domain G S adm.1 origIn
    (adm.2.1.trans cut.phase) adm.2.2.1 adm.2.2.2.1 adm.2.2.2.2.1 adm.2.2.2.2.2.1 adm.2.2.2.2.2.2.1
  exact ⟨core.1, core.2.1, core.2.2.1, core.2.2.2.1, core.2.2.2.2.1, core.2.2.2.2.2,
    fun t => by rw [nextUnwindE5_walk d]; exact adm.2.2.2.2.2.2.2 t⟩

/-- `endpointE5_exit450` with its inputs in the literal shape of `AtExit440` (P2's `AtE5`). -/
theorem endpointE5_exit450_at440 (d : Bool) (x p : Nat) (good : Bounds x p)
    (raw s : State) (m n : List Bool) (domain : Domain 440 x p raw) (G S : Bool)
    (cut : PackedCut EnterJE5.lowerPairs EnterJE5.upperPairs 455 1605 1603 1604
      (PortalValues.negative S (unsigned 440 x p).u)
      (decide (2 * 2 ^ 41 ≤ (unsigned 440 x p).u + (unsigned 440 x p).v))
      (decide (2 * 2 ^ 41 ≤ (unsigned 440 x p).u + (unsigned 440 x p).v ∧ 2 ^ 31 ≤ (unsigned 440 x p).u))
      (pullState (OB5.sig 439) raw) (eraseSites EnterJE5.pending s))
    (input : SkywalkIntegerInput EnterJE5.lay
      (SkywalkRails.encode G S (unsigned 440 x p).u (unsigned 440 x p).v).a
      (SkywalkRails.encode G S (unsigned 440 x p).u (unsigned 440 x p).v).b G raw.basis)
    (scratch : ∀ r : Fin 157, 23 ≤ r.val →
      let pre := run enterE5 m s
      let tape := m.drop (measurementCount enterE5)
      (run (packProgE5 d) (tape.drop (measurementCount (routedE5 0 1)))
        (run (routedE5 0 1) tape pre)).basis (prevRawPortsE5 r) = false)
    (past : SkywalkNat.State) (pg ps cross : Bool) (po : past.v % 2 = 1)
    (pm : PrevSmallE5 past) (prior : PrevPastE5 past pg ps cross s) :
    let v := run (nextWindowE5 d) m s
    let out := run leaveE5 n v
    PackedCut Portal450Flag.loPairs Portal450Flag.hiPairs 465 1603 1601 1602
      (PortalValues.negative (flagsE5 (unsigned 440 x p) G S).2 (unsigned 450 x p).u)
      (decide (2 * 2 ^ 39 ≤ (unsigned 450 x p).u + (unsigned 450 x p).v))
      (decide (2 * 2 ^ 39 ≤ (unsigned 450 x p).u + (unsigned 450 x p).v ∧ 2 ^ 24 ≤ (unsigned 450 x p).u))
      (pullState (OB5.sig 449) (Shadow20.WideReference20.endRaw 440 prevLenE5 10 raw v))
      (eraseSites ParkEndpoint450.src out) ∧
    physicalCellsE5 out = SkywalkTrace.trace 10 (SkywalkRails.encode G S (unsigned 440 x p).u (unsigned 440 x p).v) ∧
    out.basis 1604 = decide (Shadow.far 31 10 (unsigned 440 x p)) ∧
    out.basis 1605 = (decide (Shadow.far 31 10 (unsigned 440 x p)) &&
      decide ((unsigned 440 x p).v < (unsigned 440 x p).u)) ∧
    out.basis 1606 = (decide (Shadow.far 31 10 (unsigned 440 x p)) && crossE5 (unsigned 440 x p)) ∧
    (∀ t, run leaveInvE5 t out = v) ∧ (∀ t, run (nextUnwindE5 d) t v = s) := by
  have hfar : Shadow.far 31 10 (unsigned 440 x p) ↔ 2 * 2 ^ 41 ≤ (unsigned 440 x p).u + (unsigned 440 x p).v := by
    unfold Shadow.far Shadow.high Shadow.limb
    exact Nat.le_div_iff_mul_le (by positivity)
  have hd1 : decide (2 * 2 ^ 41 ≤ (unsigned 440 x p).u + (unsigned 440 x p).v) =
      decide (Shadow.far 31 10 (unsigned 440 x p)) := decide_eq_decide.mpr hfar.symm
  have hd2 : decide (2 * 2 ^ 41 ≤ (unsigned 440 x p).u + (unsigned 440 x p).v ∧ 2 ^ 31 ≤ (unsigned 440 x p).u) =
      decide (Shadow.far 31 10 (unsigned 440 x p) ∧ 2 ^ 31 ≤ (unsigned 440 x p).u) :=
    decide_eq_decide.mpr (and_congr hfar.symm Iff.rfl)
  rw [hd1, hd2] at cut
  exact endpointE5_exit450 d x p good raw s m n domain G S cut input scratch past pg ps cross po pm prior

end ECDSAAdd.Entrant.StairPacket.Shadow10End_h31.LeaveCutE5

end Merge_W2A_E5LeaveB2

-- ===== MERGED W2A_Mixed450 =====
section Merge_W2A_Mixed450
namespace ECDSAAdd.Entrant.StairPacket.Shadow20

namespace MixedWindow450_h31

open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed ECDSAAdd.Challenge
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.Shadow15End
open ECDSAAdd.Entrant.StairPacket.Shadow15End.EnterJ15E
open ECDSAAdd.Entrant.StairPacket.Shadow15End.E4_h31 hiding e4
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow425
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedFredCut425
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow450
open ECDSAAdd.Entrant.StairPacket.Shadow10End_h31
open ECDSAAdd.Entrant.StairPacket.ArchiveE5_h31

set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ### Uncut lists -/

def blockE4F_h31 (d : Bool) : List Program :=
  [enterP15E e4, routed15E e4 0 1, packW d (start15E e4) (start15E e4 - 10),
   archiveLoadP15E ⟨3, by decide⟩ d, routed15E e4 1 14, leaveE4_h31]

def blockE4R_h31 (d : Bool) : List Program :=
  [leaveInvE4_h31, TickCut15E.unrouted15EHigh e4 1 14, archiveRestoreP15E ⟨3, by decide⟩ d,
   unpackW d (start15E e4) (start15E e4 - 10), unrouted15E e4 0 1, enterInvP15E e4]

def blockE5F_h31 (d : Bool) : List Program :=
  [enterE5, routedE5 0 1, packW d 440 430, archiveLoadE5 d, routedE5 1 9, leaveE5]

def blockE5R_h31 (d : Bool) : List Program :=
  [leaveInvE5, unroutedE5High 1 9, archiveRestoreE5 d, unpackW d 440 430, unroutedE5 0 1, enterInvE5]

def headF_h31 : List Program := sharedF ++ blockE4F_h31 false
def tailR_h31 : List Program := blockE4R_h31 false ++ sharedR

def forwardL450_h31 : List Program := headF_h31 ++ (blockE5F_h31 false ++ exitF450)
def reverseL450_h31 : List Program := exitR450 ++ (blockE5R_h31 false ++ tailR_h31)

def forward450_h31 : Program := forwardL450_h31.flatten
def reverse450_h31 : Program := reverseL450_h31.flatten

/-! ### FredCut layer (e4->e5 and e5->exit450 seams) -/

def EblkE5_h31 : Program := S2 465 825 505 826 506
def DblkE5_h31 : Program := S2 465 826 506 825 505
theorem EblkE5_h31_S2 : EblkE5_h31 = S2 465 825 505 826 506 := rfl
theorem DblkE5_h31_S2 : DblkE5_h31 = S2 465 826 506 825 505 := rfl

def KE5_h31 : Nat := (GateMirror.forward leaveCloseE5).length

def leaveE5C_h31 : Program :=
  leaveE5.take (leaveE5.length - KE5_h31 - 6) ++ leaveE5.drop (leaveE5.length - KE5_h31)

def unleaveE5C_h31 : Program :=
  leaveInvE5.take KE5_h31 ++ leaveInvE5.drop (KE5_h31 + 6)

theorem leaveE5_h31_tail :
    leaveE5.drop (leaveE5.length - (6 + KE5_h31)) = EblkE5_h31 ++ GateMirror.forward leaveCloseE5 := by
  decide +kernel

theorem unleaveE5_h31_head :
    leaveInvE5.take (KE5_h31 + 6) = inverse leaveCloseE5 ++ DblkE5_h31 := by
  decide +kernel

theorem inv_leaveCloseE5_h31_len : (inverse leaveCloseE5).length = KE5_h31 := by decide +kernel

theorem leaveE5_h31_shape : ∃ X, leaveE5 = X ++ (EblkE5_h31 ++ GateMirror.forward leaveCloseE5) :=
  ⟨leaveE5.take (leaveE5.length - (6 + KE5_h31)),
    by rw [← leaveE5_h31_tail]; exact (List.take_append_drop _ _).symm⟩

theorem unleaveE5_h31_shape : ∃ R, leaveInvE5 = inverse leaveCloseE5 ++ (DblkE5_h31 ++ R) :=
  ⟨leaveInvE5.drop (KE5_h31 + 6), by
    rw [← List.append_assoc, ← unleaveE5_h31_head]; exact (List.take_append_drop _ _).symm⟩

private theorem cut_mid_eq (L X E M : Program) (hE : E.length = 6) (hL : L = X ++ (E ++ M)) :
    L.take (L.length - M.length - 6) ++ L.drop (L.length - M.length) = X ++ M := by
  rw [hL]; simp only [List.length_append, hE]
  rw [show X.length + (6 + M.length) - M.length - 6 = X.length by omega,
    show X.length + (6 + M.length) - M.length = X.length + 6 by omega,
    List.take_left' rfl, ← List.append_assoc, List.drop_left' (by simp [hE])]

private theorem cut_inv_eq (L M D R : Program) (hD : D.length = 6) (hL : L = M ++ (D ++ R)) :
    L.take M.length ++ L.drop (M.length + 6) = M ++ R := by
  rw [hL, List.take_left' rfl, show M.length + 6 = (M ++ D).length by simp [hD],
    ← List.append_assoc, List.drop_left' rfl]

theorem leaveE5C_h31_eq (X : Program) (hX : leaveE5 = X ++ (EblkE5_h31 ++ GateMirror.forward leaveCloseE5)) :
    leaveE5C_h31 = X ++ GateMirror.forward leaveCloseE5 := by
  unfold leaveE5C_h31 KE5_h31; exact cut_mid_eq _ X _ _ rfl hX

theorem unleaveE5C_h31_eq (R : Program) (hR : leaveInvE5 = inverse leaveCloseE5 ++ (DblkE5_h31 ++ R)) :
    unleaveE5C_h31 = inverse leaveCloseE5 ++ R := by
  unfold unleaveE5C_h31; rw [← inv_leaveCloseE5_h31_len]; exact cut_inv_eq _ _ _ R rfl hR

def e4FC_h31 : List Program :=
  [enter15EC e4, routed15E e4 0 1, packW false (start15E e4) (start15E e4 - 10),
   archiveLoadP15E ⟨3, by decide⟩ false, routed15E e4 1 14, leaveE4C_h31]

def e4RC_h31 : List Program :=
  [unleaveE4C_h31, TickCut15E.unrouted15EHigh e4 1 14, archiveRestoreP15E ⟨3, by decide⟩ false,
   unpackW false (start15E e4) (start15E e4 - 10), unrouted15E e4 0 1, enterInv15EC e4]

def blockE5FC_h31 : List Program :=
  [enterE5C, routedE5 0 1, packW false 440 430, archiveLoadE5 false, routedE5 1 9, leaveE5C_h31]

def blockE5RC_h31 : List Program :=
  [unleaveE5C_h31, unroutedE5High 1 9, archiveRestoreE5 false, unpackW false 440 430, unroutedE5 0 1, enterInvE5C]

def forwardL450C_h31 : List Program := headFC ++ (e4FC_h31 ++ (blockE5FC_h31 ++ exitF450C))
def reverseL450C_h31 : List Program := exitR450C ++ (blockE5RC_h31 ++ (e4RC_h31 ++ tailRC))

def forward450Cut_h31 : Program := forwardL450C_h31.flatten
def reverse450Cut_h31 : Program := reverseL450C_h31.flatten

/-! ### Exact counts -/

private theorem toffoli_flatten (ls : List Program) :
    toffoliCount ls.flatten = (ls.map toffoliCount).sum := by
  induction ls with | nil => rfl | cons p ps ih => simp [toffoliCount_append, ih]

private theorem meas_flatten (ls : List Program) :
    measurementCount ls.flatten = (ls.map measurementCount).sum := by
  induction ls with | nil => rfl | cons p ps ih => simp [measurementCount_append, ih]

private theorem slots_flatten (ls : List Program) :
    gateSlots ls.flatten = (ls.map gateSlots).sum := by
  induction ls with | nil => rfl | cons p ps ih => simp [gateSlots_append, ih]

private theorem split_sum (P A : List Program) (f : Program → Nat) :
    ((P ++ A).map f).sum = (P.map f).sum + (A.map f).sum := by
  simp only [List.map_append, List.sum_append]

section
attribute [local irreducible] toffoliCount measurementCount gateSlots
  enterP15E enterInvP15E routed15E unrouted15E TickCut15E.unrouted15EHigh
  leaveP15E leaveInvP15E leaveE4_h31 leaveInvE4_h31
  packW unpackW archiveLoadP15E archiveRestoreP15E
  Shadow7.portalP Shadow7.portalInvP Shadow7.exitLoadP Shadow7.exitRestoreP
  ParkEndpoint425.parkP425 ParkEndpoint425.parkInvP425
  EndTick425.physP EndTick425.physQ ParkEndpoint450.parkP450 ParkEndpoint450.parkInvP450
  EndTick450.physP EndTick450.physQ sharedF sharedR exitF450 exitR450
  enterE5 enterInvE5 routedE5 unroutedE5 unroutedE5High leaveE5 leaveInvE5
  archiveLoadE5 archiveRestoreE5
  Shadow10End.enterE5 Shadow10End.enterInvE5 Shadow10End.routedE5 Shadow10End.unroutedE5
  Shadow10End.unroutedE5High Shadow10End.leaveE5 Shadow10End.leaveInvE5
  ArchiveE5.archiveLoadE5 ArchiveE5.archiveRestoreE5

private theorem sum6_last_list (f : Program → Nat) (a b c d e x y : Program) (n : Nat)
    (h : f x + n = f y) :
    ([a, b, c, d, e, x].map f).sum + n = ([a, b, c, d, e, y].map f).sum := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

private theorem sum6_first_list (f : Program → Nat) (x y b c d e g : Program) (n : Nat)
    (h : f x + n = f y) :
    ([x, b, c, d, e, g].map f).sum + n = ([y, b, c, d, e, g].map f).sum := by
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

private theorem blockE4F_h31_def : blockE4F_h31 false =
    [enterP15E e4, routed15E e4 0 1, packW false (start15E e4) (start15E e4 - 10),
     archiveLoadP15E ⟨3, by decide⟩ false, routed15E e4 1 14, leaveE4_h31] := rfl

private theorem block15EF_e4_def : block15EF false ⟨3, by decide⟩ e4 =
    [enterP15E e4, routed15E e4 0 1, packW false (start15E e4) (start15E e4 - 10),
     archiveLoadP15E ⟨3, by decide⟩ false, routed15E e4 1 14, leaveP15E e4] := rfl

private theorem blockE4R_h31_def : blockE4R_h31 false =
    [leaveInvE4_h31, TickCut15E.unrouted15EHigh e4 1 14, archiveRestoreP15E ⟨3, by decide⟩ false,
     unpackW false (start15E e4) (start15E e4 - 10), unrouted15E e4 0 1, enterInvP15E e4] := rfl

private theorem block15ER_e4_def : block15ER false ⟨3, by decide⟩ e4 =
    [leaveInvP15E e4, TickCut15E.unrouted15EHigh e4 1 14, archiveRestoreP15E ⟨3, by decide⟩ false,
     unpackW false (start15E e4) (start15E e4 - 10), unrouted15E e4 0 1, enterInvP15E e4] := rfl

private theorem blockE5F_old_def : blockE5F false =
    [Shadow10End.enterE5, Shadow10End.routedE5 0 1, packW false 440 430,
     ArchiveE5.archiveLoadE5 false, Shadow10End.routedE5 1 9, Shadow10End.leaveE5] := rfl

private theorem blockE5R_old_def : blockE5R false =
    [Shadow10End.leaveInvE5, Shadow10End.unroutedE5High 1 9, ArchiveE5.archiveRestoreE5 false,
     unpackW false 440 430, Shadow10End.unroutedE5 0 1, Shadow10End.enterInvE5] := rfl

private theorem blockE5F_h31_def : blockE5F_h31 false =
    [enterE5, routedE5 0 1, packW false 440 430,
     archiveLoadE5 false, routedE5 1 9, leaveE5] := rfl

private theorem blockE5R_h31_def : blockE5R_h31 false =
    [leaveInvE5, unroutedE5High 1 9, archiveRestoreE5 false,
     unpackW false 440 430, unroutedE5 0 1, enterInvE5] := rfl

theorem e4block_h31_counts :
    ((blockE4F_h31 false).map toffoliCount).sum = 1872 ∧
    ((blockE4F_h31 false).map measurementCount).sum = 1015 ∧
    ((blockE4R_h31 false).map toffoliCount).sum = 1878 ∧
    ((blockE4R_h31 false).map measurementCount).sum = 1000 := by
  have ho := e4block_counts
  have hrel := leaveE4_h31_counts_rel
  have he4 : E4_h31.e4 = e4 := rfl
  rw [he4] at hrel
  have hFT : ((blockE4F_h31 false).map toffoliCount).sum + 9 =
      ((block15EF false ⟨3, by decide⟩ e4).map toffoliCount).sum := by
    rw [blockE4F_h31_def, block15EF_e4_def]; exact sum6_last_list toffoliCount _ _ _ _ _ _ _ 9 hrel.1
  have hFM : ((blockE4F_h31 false).map measurementCount).sum + 3 =
      ((block15EF false ⟨3, by decide⟩ e4).map measurementCount).sum := by
    rw [blockE4F_h31_def, block15EF_e4_def]; exact sum6_last_list measurementCount _ _ _ _ _ _ _ 3 hrel.2.2.1
  have hRT : ((blockE4R_h31 false).map toffoliCount).sum + 6 =
      ((block15ER false ⟨3, by decide⟩ e4).map toffoliCount).sum := by
    rw [blockE4R_h31_def, block15ER_e4_def]; exact sum6_first_list toffoliCount _ _ _ _ _ _ _ 6 hrel.2.1
  have hRM : ((blockE4R_h31 false).map measurementCount).sum + 6 =
      ((block15ER false ⟨3, by decide⟩ e4).map measurementCount).sum := by
    rw [blockE4R_h31_def, block15ER_e4_def]; exact sum6_first_list measurementCount _ _ _ _ _ _ _ 6 hrel.2.2.2.1
  rw [ho.1] at hFT; rw [ho.2.1] at hFM; rw [ho.2.2.1] at hRT; rw [ho.2.2.2] at hRM
  exact ⟨by clear * - hFT; omega, by clear * - hFM; omega, by clear * - hRT; omega, by clear * - hRM; omega⟩

theorem e4block_h31_slots_rel :
    ((blockE4F_h31 false).map gateSlots).sum + 21 =
      ((block15EF false ⟨3, by decide⟩ e4).map gateSlots).sum ∧
    ((blockE4R_h31 false).map gateSlots).sum + 24 =
      ((block15ER false ⟨3, by decide⟩ e4).map gateSlots).sum := by
  have hrel := leaveE4_h31_counts_rel
  have he4 : E4_h31.e4 = e4 := rfl
  rw [he4] at hrel
  exact ⟨by rw [blockE4F_h31_def, block15EF_e4_def]; exact sum6_last_list gateSlots _ _ _ _ _ _ _ 21 hrel.2.2.2.2.1,
    by rw [blockE4R_h31_def, block15ER_e4_def]; exact sum6_first_list gateSlots _ _ _ _ _ _ _ 24 hrel.2.2.2.2.2⟩

theorem mixed450_h31_counts :
    toffoliCount forward450_h31 = 130170 ∧
    toffoliCount reverse450_h31 = 130039 ∧
    measurementCount forward450_h31 = 67228 ∧
    measurementCount reverse450_h31 = 67097 := by
  have h450 := mixed450_counts
  have he4o := e4block_counts
  have he4n := e4block_h31_counts
  have e5o := Shadow10End.e5_counts
  have e5n := e5_counts
  have aro := ArchiveE5.archiveE5_counts false
  have arn := archiveE5_counts false
  simp only [Bool.false_eq_true, ↓reduceIte] at aro arn
  have hsum6 : ∀ (f : Program → Nat) (p1 p2 p3 p4 p5 p6 : Program) (v1 v2 v4 v5 v6 : Nat),
      f p1 = v1 → f p2 = v2 → f p4 = v4 → f p5 = v5 → f p6 = v6 →
      ([p1, p2, p3, p4, p5, p6].map f).sum = v1 + v2 + f p3 + v4 + v5 + v6 := by
    intro f p1 p2 p3 p4 p5 p6 v1 v2 v4 v5 v6 h1 h2 h4 h5 h6
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, h2, h4, h5, h6]; omega
  have hsum6r : ∀ (f : Program → Nat) (p1 p2 p3 p4 p5 p6 : Program) (v1 v2 v3 v5 v6 : Nat),
      f p1 = v1 → f p2 = v2 → f p3 = v3 → f p5 = v5 → f p6 = v6 →
      ([p1, p2, p3, p4, p5, p6].map f).sum = v1 + v2 + v3 + f p4 + v5 + v6 := by
    intro f p1 p2 p3 p4 p5 p6 v1 v2 v3 v5 v6 h1 h2 h3 h5 h6
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, h2, h3, h5, h6]; omega
  have hF_old_eq : forward450 = ((sharedF ++ block15EF false ⟨3, by decide⟩ e4) ++ (blockE5F false ++ exitF450)).flatten := by
    change forwardL450.flatten = _; rw [forwardL450, headF_split]
  have hR_old_eq : reverse450 = (exitR450 ++ (blockE5R false ++ (block15ER false ⟨3, by decide⟩ e4 ++ sharedR))).flatten := by
    change reverseL450.flatten = _; rw [reverseL450, tailR_split]
  have hF_new_eq : forward450_h31 = ((sharedF ++ blockE4F_h31 false) ++ (blockE5F_h31 false ++ exitF450)).flatten := rfl
  have hR_new_eq : reverse450_h31 = (exitR450 ++ (blockE5R_h31 false ++ (blockE4R_h31 false ++ sharedR))).flatten := rfl
  have hF_old : toffoliCount forward450 = (sharedF.map toffoliCount).sum +
      ((block15EF false ⟨3, by decide⟩ e4).map toffoliCount).sum +
      ((blockE5F false).map toffoliCount).sum + (exitF450.map toffoliCount).sum := by
    rw [hF_old_eq, toffoli_flatten, split_sum, split_sum, split_sum]; ac_rfl
  have mF_old : measurementCount forward450 = (sharedF.map measurementCount).sum +
      ((block15EF false ⟨3, by decide⟩ e4).map measurementCount).sum +
      ((blockE5F false).map measurementCount).sum + (exitF450.map measurementCount).sum := by
    rw [hF_old_eq, meas_flatten, split_sum, split_sum, split_sum]; ac_rfl
  have hR_old : toffoliCount reverse450 = (exitR450.map toffoliCount).sum +
      ((blockE5R false).map toffoliCount).sum +
      ((block15ER false ⟨3, by decide⟩ e4).map toffoliCount).sum + (sharedR.map toffoliCount).sum := by
    rw [hR_old_eq, toffoli_flatten, split_sum, split_sum, split_sum]; ac_rfl
  have mR_old : measurementCount reverse450 = (exitR450.map measurementCount).sum +
      ((blockE5R false).map measurementCount).sum +
      ((block15ER false ⟨3, by decide⟩ e4).map measurementCount).sum + (sharedR.map measurementCount).sum := by
    rw [hR_old_eq, meas_flatten, split_sum, split_sum, split_sum]; ac_rfl
  have hF_new : toffoliCount forward450_h31 = (sharedF.map toffoliCount).sum +
      ((blockE4F_h31 false).map toffoliCount).sum +
      ((blockE5F_h31 false).map toffoliCount).sum + (exitF450.map toffoliCount).sum := by
    rw [hF_new_eq, toffoli_flatten, split_sum, split_sum, split_sum]; ac_rfl
  have mF_new : measurementCount forward450_h31 = (sharedF.map measurementCount).sum +
      ((blockE4F_h31 false).map measurementCount).sum +
      ((blockE5F_h31 false).map measurementCount).sum + (exitF450.map measurementCount).sum := by
    rw [hF_new_eq, meas_flatten, split_sum, split_sum, split_sum]; ac_rfl
  have hR_new : toffoliCount reverse450_h31 = (exitR450.map toffoliCount).sum +
      ((blockE5R_h31 false).map toffoliCount).sum +
      ((blockE4R_h31 false).map toffoliCount).sum + (sharedR.map toffoliCount).sum := by
    rw [hR_new_eq, toffoli_flatten, split_sum, split_sum, split_sum]; ac_rfl
  have mR_new : measurementCount reverse450_h31 = (exitR450.map measurementCount).sum +
      ((blockE5R_h31 false).map measurementCount).sum +
      ((blockE4R_h31 false).map measurementCount).sum + (sharedR.map measurementCount).sum := by
    rw [hR_new_eq, meas_flatten, split_sum, split_sum, split_sum]; ac_rfl
  have hB5F : ((blockE5F false).map toffoliCount).sum = 6 + 90 + toffoliCount (packW false 440 430) + 41 + 810 + 195 ∧
      ((blockE5F false).map measurementCount).sum = 2 + 45 + measurementCount (packW false 440 430) + 49 + 405 + 128 ∧
      ((blockE5R false).map toffoliCount).sum = 210 + 792 + 51 + toffoliCount (unpackW false 440 430) + 89 + 6 ∧
      ((blockE5R false).map measurementCount).sum = 113 + 414 + 44 + measurementCount (unpackW false 440 430) + 45 + 3 := by
    obtain ⟨a1, a2, _, a3, a4, _, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, _, a15, a16, _⟩ := e5o
    exact ⟨by rw [blockE5F_old_def]; exact hsum6 _ _ _ _ _ _ _ _ _ _ _ _ a1 a5 aro.1 a7 a13,
      by rw [blockE5F_old_def]; exact hsum6 _ _ _ _ _ _ _ _ _ _ _ _ a2 a6 aro.2.1 a8 a14,
      by rw [blockE5R_old_def]; exact hsum6r _ _ _ _ _ _ _ _ _ _ _ _ a15 a11 aro.2.2.1 a9 a3,
      by rw [blockE5R_old_def]; exact hsum6r _ _ _ _ _ _ _ _ _ _ _ _ a16 a12 aro.2.2.2 a10 a4⟩
  have hB5N : ((blockE5F_h31 false).map toffoliCount).sum = 6 + 84 + toffoliCount (packW false 440 430) + 41 + 756 + 216 ∧
      ((blockE5F_h31 false).map measurementCount).sum = 2 + 42 + measurementCount (packW false 440 430) + 49 + 378 + 137 ∧
      ((blockE5R_h31 false).map toffoliCount).sum = 228 + 738 + 51 + toffoliCount (unpackW false 440 430) + 83 + 6 ∧
      ((blockE5R_h31 false).map measurementCount).sum = 125 + 387 + 44 + measurementCount (unpackW false 440 430) + 42 + 3 := by
    obtain ⟨a1, a2, _, a3, a4, _, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, _, a15, a16, _⟩ := e5n
    exact ⟨by rw [blockE5F_h31_def]; exact hsum6 _ _ _ _ _ _ _ _ _ _ _ _ a1 a5 arn.1 a7 a13,
      by rw [blockE5F_h31_def]; exact hsum6 _ _ _ _ _ _ _ _ _ _ _ _ a2 a6 arn.2.1 a8 a14,
      by rw [blockE5R_h31_def]; exact hsum6r _ _ _ _ _ _ _ _ _ _ _ _ a15 a11 arn.2.2.1 a9 a3,
      by rw [blockE5R_h31_def]; exact hsum6r _ _ _ _ _ _ _ _ _ _ _ _ a16 a12 arn.2.2.2 a10 a4⟩
  rw [he4o.1, hB5F.1, h450.1] at hF_old
  rw [he4o.2.1, hB5F.2.1, h450.2.2.1] at mF_old
  rw [he4o.2.2.1, hB5F.2.2.1, h450.2.1] at hR_old
  rw [he4o.2.2.2, hB5F.2.2.2, h450.2.2.2] at mR_old
  rw [he4n.1, hB5N.1] at hF_new
  rw [he4n.2.1, hB5N.2.1] at mF_new
  rw [he4n.2.2.1, hB5N.2.2.1] at hR_new
  rw [he4n.2.2.2, hB5N.2.2.2] at mR_new
  exact ⟨by clear * - hF_old hF_new; omega, by clear * - hR_old hR_new; omega,
    by clear * - mF_old mF_new; omega, by clear * - mR_old mR_new; omega⟩

theorem mixed450_h31_slots_split :
    gateSlots forward450_h31 = (sharedF.map gateSlots).sum +
      ((blockE4F_h31 false).map gateSlots).sum +
      ((blockE5F_h31 false).map gateSlots).sum + (exitF450.map gateSlots).sum ∧
    gateSlots reverse450_h31 = (exitR450.map gateSlots).sum +
      ((blockE5R_h31 false).map gateSlots).sum +
      ((blockE4R_h31 false).map gateSlots).sum + (sharedR.map gateSlots).sum := by
  have hF_new_eq : forward450_h31 = ((sharedF ++ blockE4F_h31 false) ++ (blockE5F_h31 false ++ exitF450)).flatten := rfl
  have hR_new_eq : reverse450_h31 = (exitR450 ++ (blockE5R_h31 false ++ (blockE4R_h31 false ++ sharedR))).flatten := rfl
  constructor
  · rw [hF_new_eq, slots_flatten, split_sum, split_sum, split_sum]; ac_rfl
  · rw [hR_new_eq, slots_flatten, split_sum, split_sum, split_sum]; ac_rfl

end

/-! ### FredCut proofs -/

theorem bnd_fwdE5_h31
    (hhead : enterE5.take 6 = EblkE4)
    (havoid : ∀ q ∈ wires EblkE4, q ∉ wires (GateMirror.forward leaveCloseE4 ++ []))
    (inv : ∀ u (a b : List Bool), run EblkE4 b (run EblkE4 a u) = u)
    {n : Nat} {ps ps' : List Program} (h : Cut n ps ps') :
    Cut (n + 1) (leaveE4_h31 :: enterE5 :: ps) (leaveE4C_h31 :: enterE5C :: ps') := by
  obtain ⟨X, hX⟩ := leaveE4_shape
  have hC := leaveE4C_eq X hX
  have hEn : enterE5 = [] ++ (EblkE4 ++ enterE5C) := by
    rw [← hhead]; simp only [List.nil_append, enterE5C, List.take_append_drop]
  have hEnC : enterE5C = [] ++ enterE5C := rfl
  rw [hX, hC, hEn]; conv_rhs => rw [hEnC]
  exact Cut.pair X _ _ [] _ _ (wires EblkE4) (Finset.Subset.refl _) (Finset.Subset.refl _)
    havoid rfl rfl rfl rfl inv h

theorem bnd_revE5_h31
    (htail : enterInvE5.drop (enterInvE5.length - 6) = DblkE4)
    (havoid : ∀ q ∈ wires DblkE4, q ∉ wires ([] ++ inverse leaveCloseE4))
    (inv : ∀ u (a b : List Bool), run DblkE4 b (run DblkE4 a u) = u)
    {n : Nat} {ps ps' : List Program} (h : Cut n ps ps') :
    Cut (n + 1) (enterInvE5 :: leaveInvE4_h31 :: ps) (enterInvE5C :: unleaveE4C_h31 :: ps') := by
  obtain ⟨R, hR⟩ := unleaveE4_shape
  have hC := unleaveE4C_eq R hR
  have h1 : enterInvE5 = enterInvE5C ++ (DblkE4 ++ []) := by
    rw [← htail]; simp only [enterInvE5C, List.append_nil, List.take_append_drop]
  have h2 : enterInvE5C = enterInvE5C ++ [] := by simp
  rw [h1, hR, hC]; conv_rhs => rw [h2]
  exact Cut.pair _ _ [] _ _ R (wires DblkE4) (Finset.Subset.refl _) (Finset.Subset.refl _)
    havoid rfl rfl rfl rfl inv h

theorem bnd_exit450_h31
    (havoid : ∀ q ∈ wires EblkE5_h31,
      q ∉ wires (GateMirror.forward leaveCloseE5 ++ (ParkEndpoint450.parkP450 ++ [])))
    (hsub : wires ((Shadow7.portalInvP 450).take 6) ⊆ wires EblkE5_h31)
    (inv : ∀ u (a b : List Bool), run ((Shadow7.portalInvP 450).take 6) b (run EblkE5_h31 a u) = u)
    (mD : measurementCount ((Shadow7.portalInvP 450).take 6) = 0)
    (tD : toffoliCount ((Shadow7.portalInvP 450).take 6) = 2)
    {n : Nat} {ps ps' : List Program} (h : Cut n ps ps') :
    Cut (n + 1) (leaveE5 :: ParkEndpoint450.parkP450 :: Shadow7.portalInvP 450 :: ps)
      (leaveE5C_h31 :: ParkEndpoint450.parkP450 :: portalInvC 450 :: ps') := by
  obtain ⟨X, hX⟩ := leaveE5_h31_shape
  have hC := leaveE5C_h31_eq X hX
  have hPI : Shadow7.portalInvP 450 = [] ++ ((Shadow7.portalInvP 450).take 6 ++ portalInvC 450) := by
    rw [List.nil_append]; unfold portalInvC; exact (List.take_append_drop 6 _).symm
  have hPIC : portalInvC 450 = [] ++ portalInvC 450 := (List.nil_append _).symm
  rw [hX, hC, hPI]; conv_rhs => rw [hPIC]
  exact Cut.triple X _ _ ParkEndpoint450.parkP450 [] _ _ (wires EblkE5_h31)
    (Finset.Subset.refl _) hsub havoid rfl mD rfl tD inv h

theorem bnd_rev_exit450_h31
    (htail : (Shadow7.portalP 450).drop ((Shadow7.portalP 450).length - 6) = EblkE5_h31)
    (havoid : ∀ q ∈ wires EblkE5_h31,
      q ∉ wires ([] ++ (ParkEndpoint450.parkInvP450 ++ inverse leaveCloseE5)))
    (hsub : wires DblkE5_h31 ⊆ wires EblkE5_h31)
    (inv : ∀ u (a b : List Bool), run DblkE5_h31 b (run EblkE5_h31 a u) = u)
    {n : Nat} {ps ps' : List Program} (h : Cut n ps ps') :
    Cut (n + 1) (Shadow7.portalP 450 :: ParkEndpoint450.parkInvP450 :: leaveInvE5 :: ps)
      (portalC 450 :: ParkEndpoint450.parkInvP450 :: unleaveE5C_h31 :: ps') := by
  obtain ⟨R, hR⟩ := unleaveE5_h31_shape
  have hC := unleaveE5C_h31_eq R hR
  have h1 : Shadow7.portalP 450 = portalC 450 ++ (EblkE5_h31 ++ []) := by
    rw [← htail, List.append_nil]; unfold portalC; exact (List.take_append_drop _ _).symm
  have h2 : portalC 450 = portalC 450 ++ [] := (List.append_nil _).symm
  rw [h1, hR, hC]; conv_rhs => rw [h2]
  exact Cut.triple _ _ [] ParkEndpoint450.parkInvP450 _ _ R (wires EblkE5_h31)
    (Finset.Subset.refl _) hsub havoid rfl rfl rfl rfl inv h

theorem fwd_mixed450_h31_cut : Cut 25 forwardL450_h31 forwardL450C_h31 := by
  have h1 : forwardL450_h31 = fwdPrefix22 false ++
      ([leaveP15E e3] ++ blockE4F_h31 false ++ (blockE5F_h31 false ++ exitF450)) := by
    simp only [forwardL450_h31, headF_h31, sharedF, fwdPrefix22, suffix15EPairs, block15EF,
      List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_assoc]
  have h2 : forwardL450C_h31 = fwdPrefix22C false ++
      ([leave15EC e3] ++ e4FC_h31 ++ (blockE5FC_h31 ++ exitF450C)) := by
    simp only [forwardL450C_h31, headFC, fwdPrefix22C, suffix15EPairs, block15EFC,
      List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.append_assoc]
  rw [h1, h2]
  apply fwd_prefix22_cut false
  simp only [blockE4F_h31, e4FC_h31, blockE5F_h31, blockE5FC_h31, exitF450, exitF450C,
    List.cons_append, List.nil_append]
  apply bnd_fwd15E 3 (by decide) (by decide +kernel) (by decide +kernel)
    (avoid_of_check _ _ (by decide +kernel)) (inv_of_eq _ _ _ _ _ _ (Eblk15E_S2 _) (by decide +kernel))
  apply Cut.keep; apply Cut.keep; apply Cut.keep; apply Cut.keep
  apply bnd_fwdE5_h31 (by decide +kernel)
    (avoid_of_check _ _ (by decide +kernel))
    (inv_of_eq _ 455 827 497 828 498 rfl (by decide +kernel))
  apply Cut.keep; apply Cut.keep; apply Cut.keep; apply Cut.keep
  apply bnd_exit450_h31 (avoid_of_check _ _ (by decide +kernel)) (sub_of_check _ _ (by decide +kernel))
    (inv_swap_of_eq _ _ 465 825 505 826 506 EblkE5_h31_S2 (by decide +kernel) (by decide +kernel))
    (S2_measure0 _ 465 826 506 825 505 (by decide +kernel)) (by decide +kernel)
  apply Cut.keep; apply Cut.keep
  exact Cut.nil

theorem rev_mixed450_h31_cut : Cut 25 reverseL450_h31 reverseL450C_h31 := by
  have h1 : reverseL450_h31 =
      (exitR450 ++ blockE5R_h31 false ++ blockE4R_h31 false ++
       [leaveInvP15E e3, TickCut15E.unrouted15EHigh e3 1 14, archiveRestoreP15E ⟨2, by decide⟩ false,
        unpackW false (start15E e3) (start15E e3 - 10), unrouted15E e3 0 1]) ++ revSuffix22 false := by
    simp only [reverseL450_h31, tailR_h31, sharedR, revSuffix22, suffix15EPairs, block15ER,
      List.reverse_cons, List.reverse_nil, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, List.append_assoc]
  have h2 : reverseL450C_h31 =
      (exitR450C ++ blockE5RC_h31 ++ e4RC_h31 ++
       [unleave15EC e3, TickCut15E.unrouted15EHigh e3 1 14, archiveRestoreP15E ⟨2, by decide⟩ false,
        unpackW false (start15E e3) (start15E e3 - 10), unrouted15E e3 0 1]) ++ revSuffix22C false := by
    simp only [reverseL450C_h31, tailRC, revSuffix22C, suffix15EPairs, block15ERC,
      List.reverse_cons, List.reverse_nil, List.flatMap_cons, List.flatMap_nil,
      List.cons_append, List.nil_append, List.append_assoc]
  rw [h1, h2]
  simp only [exitR450, exitR450C, blockE5R_h31, blockE5RC_h31, blockE4R_h31, e4RC_h31,
    List.cons_append, List.nil_append, List.append_assoc]
  apply Cut.keep; apply Cut.keep
  apply bnd_rev_exit450_h31 (by decide +kernel) (avoid_of_check _ _ (by decide +kernel))
    (sub_of_check _ _ (by decide +kernel))
    (inv_swap_of_eq _ _ _ _ _ _ _ EblkE5_h31_S2 DblkE5_h31_S2 (by decide +kernel))
  apply Cut.keep; apply Cut.keep; apply Cut.keep; apply Cut.keep
  apply bnd_revE5_h31 (by decide +kernel)
    (avoid_of_check _ _ (by decide +kernel))
    (inv_of_eq _ 455 828 498 827 497 rfl (by decide +kernel))
  apply Cut.keep; apply Cut.keep; apply Cut.keep; apply Cut.keep
  apply bnd_rev15E 3 (by decide) (by decide +kernel) (by decide +kernel)
    (avoid_of_check _ _ (by decide +kernel)) (inv_of_eq _ _ _ _ _ _ (Dblk15E_S2 _) (by decide +kernel))
  apply Cut.keep; apply Cut.keep; apply Cut.keep; apply Cut.keep
  exact rev_suffix22_cut false

theorem mixedCut450_h31_run_eq :
    run forward450Cut_h31 = run forward450_h31 ∧
    run reverse450Cut_h31 = run reverse450_h31 :=
  ⟨funext fun m => funext fun s => fwd_mixed450_h31_cut.run_eq m s,
   funext fun m => funext fun s => rev_mixed450_h31_cut.run_eq m s⟩

theorem mixedCut450_h31_counts :
    toffoliCount forward450Cut_h31 = 130070 ∧
    toffoliCount reverse450Cut_h31 = 129939 ∧
    measurementCount forward450Cut_h31 = 67228 ∧
    measurementCount reverse450Cut_h31 = 67097 := by
  have hmc := mixed450_h31_counts
  have htf := fwd_mixed450_h31_cut.tc_eq
  have htr := rev_mixed450_h31_cut.tc_eq
  have hmf := fwd_mixed450_h31_cut.mc_eq
  have hmr := rev_mixed450_h31_cut.mc_eq
  change toffoliCount forward450Cut_h31 + 4 * 25 = toffoliCount forward450_h31 at htf
  change toffoliCount reverse450Cut_h31 + 4 * 25 = toffoliCount reverse450_h31 at htr
  change measurementCount forward450Cut_h31 = measurementCount forward450_h31 at hmf
  change measurementCount reverse450Cut_h31 = measurementCount reverse450_h31 at hmr
  exact ⟨by omega, by omega, by omega, by omega⟩

/-! ### Physical, coverage, slots -/

private theorem flatP {ls : List Program} (h : ∀ p ∈ ls, GatePhysical p) : GatePhysical ls.flatten := by
  induction ls with
  | nil => intro i hi; cases hi
  | cons p ps ih =>
    exact WindowPhysicalW.appP (h p (List.mem_cons_self ..)) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem unflatP {ls : List Program} (h : GatePhysical ls.flatten) : ∀ p ∈ ls, GatePhysical p :=
  fun p hp i hi => h i (List.mem_flatten.mpr ⟨p, hp, hi⟩)

private theorem flatC {ls : List Program} (h : ∀ p ∈ ls, WindowCovered.CoveredW p) :
    WindowCovered.CoveredW ls.flatten := by
  induction ls with
  | nil => intro q hq; simp [wires] at hq
  | cons p ps ih =>
    intro q hq
    rw [List.flatten_cons, wires_append, Finset.mem_union] at hq
    rcases hq with hq | hq
    · exact h p (List.mem_cons_self ..) q hq
    · exact ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) q hq

private theorem unflatC {ls : List Program} (h : WindowCovered.CoveredW ls.flatten) :
    ∀ p ∈ ls, WindowCovered.CoveredW p := by
  induction ls with
  | nil => intro p hp; cases hp
  | cons p ps ih =>
    intro r hr q hq
    have h1 : WindowCovered.CoveredW p ∧ WindowCovered.CoveredW ps.flatten :=
      ⟨fun w hw => h w (by rw [List.flatten_cons, wires_append]; exact Finset.mem_union_left _ hw),
       fun w hw => h w (by rw [List.flatten_cons, wires_append]; exact Finset.mem_union_right _ hw)⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact h1.1 q hq
    · exact ih h1.2 r hr q hq

theorem mixed450_h31_phys : GatePhysical forward450_h31 ∧ GatePhysical reverse450_h31 := by
  have h450 := mixed450_phys
  have hF := unflatP h450.1
  have hR := unflatP h450.2
  have hF_sh : ∀ p ∈ sharedF, GatePhysical p := fun p hp =>
    hF p (by rw [forwardL450, headF_split]; exact List.mem_append_left _ (List.mem_append_left _ hp))
  have hR_sh : ∀ p ∈ sharedR, GatePhysical p := fun p hp =>
    hR p (by rw [reverseL450, tailR_split]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hp)))
  have hF_ex : ∀ p ∈ exitF450, GatePhysical p := fun p hp =>
    hF p (by rw [forwardL450]; exact List.mem_append_right _ (List.mem_append_right _ hp))
  have hR_ex : ∀ p ∈ exitR450, GatePhysical p := fun p hp =>
    hR p (by rw [reverseL450]; exact List.mem_append_left _ hp)
  have hF_e4o : ∀ p ∈ block15EF false ⟨3, by decide⟩ e4, GatePhysical p := fun p hp =>
    hF p (by rw [forwardL450, headF_split]; exact List.mem_append_left _ (List.mem_append_right _ hp))
  have hR_e4o : ∀ p ∈ block15ER false ⟨3, by decide⟩ e4, GatePhysical p := fun p hp =>
    hR p (by rw [reverseL450, tailR_split]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hp)))
  have hF_pw440 : GatePhysical (packW false 440 430) :=
    hF _ (by rw [forwardL450]; exact List.mem_append_right _ (List.mem_append_left _ (show packW false 440 430 ∈ blockE5F false from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  have hR_pw440 : GatePhysical (unpackW false 440 430) :=
    hR _ (by rw [reverseL450]; exact List.mem_append_right _ (List.mem_append_left _ (show unpackW false 440 430 ∈ blockE5R false from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
  have hl4 := leaveE4_h31_phys
  have en := enterE5_phys
  have r0 := routedE5_phys 0 1 (by decide)
  have r1 := routedE5_phys 1 9 (by decide)
  have lv := leaveE5_phys
  have ar := archiveE5_phys false
  refine ⟨flatP fun p hp => ?_, flatP fun p hp => ?_⟩
  · unfold forwardL450_h31 headF_h31 at hp
    rcases List.mem_append.mp hp with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hF_sh p h
      · simp only [blockE4F_h31, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hF_e4o _ (List.mem_cons_self ..)
        · exact hF_e4o _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        · exact hF_e4o _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        · exact hF_e4o _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        · exact hF_e4o _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
        · exact hl4.1
    · rcases List.mem_append.mp h with h | h
      · simp only [blockE5F_h31, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [en.1, r0.1, hF_pw440, ar.1, r1.1, lv.1]
      · exact hF_ex p h
  · unfold reverseL450_h31 tailR_h31 at hp
    rcases List.mem_append.mp hp with h | h
    · exact hR_ex p h
    · rcases List.mem_append.mp h with h | h
      · simp only [blockE5R_h31, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [lv.2, TickCutE5.tailE5_physical, ar.2, hR_pw440, r0.2, en.2]
      · rcases List.mem_append.mp h with h | h
        · simp only [blockE4R_h31, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hl4.2
          · exact hR_e4o _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          · exact hR_e4o _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          · exact hR_e4o _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
          · exact hR_e4o _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
          · exact hR_e4o _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
        · exact hR_sh p h

theorem mixed450_h31_cov : WindowCovered.CoveredW forward450_h31 ∧ WindowCovered.CoveredW reverse450_h31 := by
  have h450 := mixed450_cov
  have hF := unflatC h450.1
  have hR := unflatC h450.2
  have hF_sh : ∀ p ∈ sharedF, WindowCovered.CoveredW p := fun p hp =>
    hF p (by rw [forwardL450, headF_split]; exact List.mem_append_left _ (List.mem_append_left _ hp))
  have hR_sh : ∀ p ∈ sharedR, WindowCovered.CoveredW p := fun p hp =>
    hR p (by rw [reverseL450, tailR_split]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hp)))
  have hF_ex : ∀ p ∈ exitF450, WindowCovered.CoveredW p := fun p hp =>
    hF p (by rw [forwardL450]; exact List.mem_append_right _ (List.mem_append_right _ hp))
  have hR_ex : ∀ p ∈ exitR450, WindowCovered.CoveredW p := fun p hp =>
    hR p (by rw [reverseL450]; exact List.mem_append_left _ hp)
  have hF_e4o : ∀ p ∈ block15EF false ⟨3, by decide⟩ e4, WindowCovered.CoveredW p := fun p hp =>
    hF p (by rw [forwardL450, headF_split]; exact List.mem_append_left _ (List.mem_append_right _ hp))
  have hR_e4o : ∀ p ∈ block15ER false ⟨3, by decide⟩ e4, WindowCovered.CoveredW p := fun p hp =>
    hR p (by rw [reverseL450, tailR_split]; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hp)))
  have hF_pw440 : WindowCovered.CoveredW (packW false 440 430) :=
    hF _ (by rw [forwardL450]; exact List.mem_append_right _ (List.mem_append_left _ (show packW false 440 430 ∈ blockE5F false from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  have hR_pw440 : WindowCovered.CoveredW (unpackW false 440 430) :=
    hR _ (by rw [reverseL450]; exact List.mem_append_right _ (List.mem_append_left _ (show unpackW false 440 430 ∈ blockE5R false from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
  have hl4 := leaveE4_h31_cov
  have en := enterE5_cov
  have r0 := routedE5_cov 0 1 (by decide)
  have r1 := routedE5_cov 1 9 (by decide)
  have lv := leaveE5_cov
  have ar := archiveE5_cov false
  refine ⟨flatC fun p hp => ?_, flatC fun p hp => ?_⟩
  · unfold forwardL450_h31 headF_h31 at hp
    rcases List.mem_append.mp hp with h | h
    · rcases List.mem_append.mp h with h | h
      · exact hF_sh p h
      · simp only [blockE4F_h31, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hF_e4o _ (List.mem_cons_self ..)
        · exact hF_e4o _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        · exact hF_e4o _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        · exact hF_e4o _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
        · exact hF_e4o _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
        · exact hl4.1
    · rcases List.mem_append.mp h with h | h
      · simp only [blockE5F_h31, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [en.1, r0.1, hF_pw440, ar.1, r1.1, lv.1]
      · exact hF_ex p h
  · unfold reverseL450_h31 tailR_h31 at hp
    rcases List.mem_append.mp hp with h | h
    · exact hR_ex p h
    · rcases List.mem_append.mp h with h | h
      · simp only [blockE5R_h31, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [lv.2, TickCutE5.tailE5_covered, ar.2, hR_pw440, r0.2, en.2]
      · rcases List.mem_append.mp h with h | h
        · simp only [blockE4R_h31, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hl4.2
          · exact hR_e4o _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          · exact hR_e4o _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          · exact hR_e4o _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
          · exact hR_e4o _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
          · exact hR_e4o _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))))
        · exact hR_sh p h

theorem mixedCut450_h31_phys : GatePhysical forward450Cut_h31 ∧ GatePhysical reverse450Cut_h31 :=
  ⟨fun i h => mixed450_h31_phys.1 i (fwd_mixed450_h31_cut.mem i h),
   fun i h => mixed450_h31_phys.2 i (rev_mixed450_h31_cut.mem i h)⟩

section
attribute [local irreducible] wires
theorem mixedCut450_h31_cov :
    WindowCovered.CoveredW forward450Cut_h31 ∧ WindowCovered.CoveredW reverse450Cut_h31 :=
  ⟨fun q h => mixed450_h31_cov.1 q (fwd_mixed450_h31_cut.wires_sub h),
   fun q h => mixed450_h31_cov.2 q (rev_mixed450_h31_cut.wires_sub h)⟩
end

theorem mixedCut450_h31_slots_le :
    gateSlots forward450Cut_h31 ≤ gateSlots forward450_h31 ∧
    gateSlots reverse450Cut_h31 ≤ gateSlots reverse450_h31 :=
  ⟨fwd_mixed450_h31_cut.slots_le, rev_mixed450_h31_cut.slots_le⟩

end MixedWindow450_h31

end ECDSAAdd.Entrant.StairPacket.Shadow20

end Merge_W2A_Mixed450

-- ===== MERGED W2A_MergeCutA =====
section Merge_W2A_MergeCutA
namespace ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut_h31

open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Challenge
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow15End ECDSAAdd.Entrant.StairPacket.Shadow15End.EnterJ15E
open ECDSAAdd.Entrant.StairPacket.Shadow15End.E4_h31 hiding e4
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow425
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow450_h31
open ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut
open ECDSAAdd.Entrant.StairPacket.Shadow10End_h31
open ECDSAAdd.Entrant.StairPacket.ArchiveE5_h31

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

/-! ### (1) Merge (a): e5_h31 enter merged with its first routed tick (`Rel 2` each way) -/

def swE5_h31 : Program :=
  renameProgram (netE5 0)
    (swapRegisters (ECDSAAdd.Entrant.IntegerPacket.ports shapeE5 0).a0
      (ECDSAAdd.Entrant.IntegerPacket.ports shapeE5 0).ah
      (ECDSAAdd.Entrant.IntegerPacket.ports shapeE5 0).bh)

/-- `port15E` at the tightened e5 enter frame `(s, h) = (440, 26)`. -/
def portE5_h31 (q : Wire) : Wire := [455, 456, 497, 827, 498, 828, 1605, 829, 1602].getD q 0

def nPE5_h31 : Nat := hE5 + 11

def goodE5_h31 : Bool :=
  goodF enterE5C swE5_h31 nPE5_h31 portE5_h31 &&
  goodR swE5_h31 enterInvE5C nPE5_h31 portE5_h31 && (swE5_h31.length == 3 * nPE5_h31)

theorem gE5_h31 : goodE5_h31 = true := by decide +kernel

abbrev eE5_h31 := enterM enterE5C
abbrev rE5_h31 := routedM (routedE5 0 1) nPE5_h31 portE5_h31
abbrev uE5_h31 := unroutedM (unroutedE5 0 1) nPE5_h31
abbrev iE5_h31 := enterInvM enterInvE5C portE5_h31

theorem routedE5_h31_split : ∃ Q : Program, routedE5 0 1 = swE5_h31 ++ Q := by
  have h : routedE5 0 1 = renameProgram (netE5 0)
      (skywalkIntegerTick (ECDSAAdd.Entrant.IntegerPacket.ports shapeE5 0)) ++ [] := rfl
  exact ⟨_, h.trans ((List.append_nil _).trans
    ((congrArg (renameProgram (netE5 0)) (tick_split _)).trans (rename_app _ _ _)))⟩

theorem unroutedE5_h31_split : ∃ P : Program, unroutedE5 0 1 = P ++ swE5_h31 := by
  obtain ⟨X, hX⟩ := untick_split (ECDSAAdd.Entrant.IntegerPacket.ports shapeE5 0)
    (ECDSAAdd.Entrant.IntegerPacket.ports shapeE5 0).half.length
  have h : unroutedE5 0 1 = renameProgram (netE5 0)
      (ECDSAAdd.Entrant.W.ReverseCarry.receiverUntick (ECDSAAdd.Entrant.IntegerPacket.ports shapeE5 0)
        (ECDSAAdd.Entrant.IntegerPacket.ports shapeE5 0).half.length) := rfl
  exact ⟨renameProgram (netE5 0) X,
    h.trans ((congrArg (renameProgram (netE5 0)) hX).trans (rename_app _ _ _))⟩

theorem pairFE5_h31 : Rel 2 (eE5_h31 ++ rE5_h31) (enterE5C ++ routedE5 0 1) := by
  have hg := gE5_h31
  simp only [goodE5_h31, Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨Q, hQ⟩ := routedE5_h31_split
  have h1 : goodF enterE5C (routedE5 0 1) nPE5_h31 portE5_h31 = true := by
    rw [hQ, goodF_prefix _ _ _ _ _ (by decide) hg.2]; exact hg.1.1
  exact fwd_pair _ _ _ _ h1

theorem pairRE5_h31 : Rel 2 (uE5_h31 ++ iE5_h31) (unroutedE5 0 1 ++ enterInvE5C) := by
  have hg := gE5_h31
  simp only [goodE5_h31, Bool.and_eq_true, beq_iff_eq] at hg
  obtain ⟨P, hP⟩ := unroutedE5_h31_split
  have h1 : goodR (unroutedE5 0 1) enterInvE5C nPE5_h31 portE5_h31 = true := by
    rw [hP, goodR_suffix _ _ _ _ _ (by decide) hg.2]; exact hg.1.2
  exact rev_pair _ _ _ _ h1

/-! ### (2) `edge45P_h31` (`PEdge`, count = 5, pairs `(492..496, 822..826)`) -/

def edge45P_h31 : PEdge :=
  ⟨leaveE4C_h31, unleaveE4C_h31, leaveCloseE4,
   eE5_h31, iE5_h31, rE5_h31, uE5_h31, 440, nPE5_h31, 35, 5⟩

set_option maxRecDepth 100000 in
theorem edge45_h31_fwd : edge45P_h31.FwdFacts := by unfold PEdge.FwdFacts; decide +kernel
set_option maxRecDepth 100000 in
theorem edge45_h31_cost : edge45P_h31.CostFacts := by unfold PEdge.CostFacts; decide +kernel
set_option maxRecDepth 100000 in
theorem edge45_h31_rev : edge45P_h31.RevFacts := by unfold PEdge.RevFacts; decide +kernel

theorem edge45_h31_localF : LRel 5 edge45P_h31.newF edge45P_h31.oldF :=
  edge45P_h31.localF edge45_h31_fwd edge45_h31_cost

theorem edge45_h31_localR : LRel 5 edge45P_h31.newR edge45P_h31.oldR :=
  edge45P_h31.localR edge45_h31_fwd edge45_h31_rev

def newF45_h31 : List Program := edge45P_h31.newF
def newR45_h31 : List Program := edge45P_h31.newR

theorem edge45F_h31 : Rel 5 newF45_h31.flatten [leaveE4C_h31, eE5_h31, rE5_h31].flatten := edge45_h31_localF
theorem edge45R_h31 : Rel 5 newR45_h31.flatten [uE5_h31, iE5_h31, unleaveE4C_h31].flatten := edge45_h31_localR

/-! ### (3) Lower-8 exit merge at 450 (`Rel 8` each way, `-3 T` extra each way over old lower-5) -/

def ps88 : List (Wire × Wire) := (List.range 8).map fun k => (497 + k, 817 + k)
def other30 : List (Wire × Wire) := (List.range 30).map fun k => (467 + k, 787 + k)

def leaveA_lenE5_h31 : Nat := leaveE5C_h31.length - KE5_h31 - 24
def leaveAE5_h31 : Program := leaveE5C_h31.take leaveA_lenE5_h31
def leaveBE5_h31 : Program := leaveE5C_h31.drop (leaveA_lenE5_h31 + 24)
def leaveXE5_h31 : Program := leaveAE5_h31 ++ leaveBE5_h31

def nmX450_h31 : Program :=
  other30.flatMap (fR 466) ++ (([.CX 465 466] ++ fE 466 ps88 ++ [.CX 465 466]) ++ tailX450)
def tickWX450_h31 : Program := nmX450_h31 ++ EndTick450.physP.drop (3 * 61)

def midYE5_h31 : Program := leaveBE5_h31 ++ (ParkEndpoint450.parkP450 ++ (portalInvM450 ++ other30.flatMap (fR 466)))

theorem other_splitE5_h31 : otherF450 = other30 ++ ps88 := by decide

theorem leave_factsE5_h31 :
    (leaveE5C_h31.drop leaveA_lenE5_h31).take 24 = fE 465 ps88 ∧
    avoidP (fE 465 ps88) midYE5_h31 = true := by
  decide +kernel

theorem leave_splitE5_h31 : leaveE5C_h31 = leaveAE5_h31 ++ (fE 465 ps88 ++ leaveBE5_h31) := by
  have h3 : (leaveE5C_h31.drop leaveA_lenE5_h31).drop 24 = leaveBE5_h31 := by
    simp only [leaveBE5_h31, List.drop_drop, Nat.add_comm]
  have e : leaveE5C_h31.drop leaveA_lenE5_h31 = fE 465 ps88 ++ leaveBE5_h31 := by
    rw [← List.take_append_drop 24 (leaveE5C_h31.drop leaveA_lenE5_h31), leave_factsE5_h31.1, h3]
  conv_lhs => rw [← List.take_append_drop leaveA_lenE5_h31 leaveE5C_h31]
  rw [e]; rfl

theorem midY_disjE5_h31 : Disjoint (wires (fE 465 ps88)) (wires midYE5_h31) := disj_mask _ _ leave_factsE5_h31.2
theorem mc_L88 : measurementCount (fE 465 ps88) = 0 := by decide
theorem tc_L88 : toffoliCount (fE 465 ps88) = 8 := by decide
theorem good88 : Good [465, 466] ps88 := by unfold Good; decide
theorem good88a : Good [465] ps88 := by unfold Good; decide

theorem nmF_splitE5_h31 : nmF450 = other30.flatMap (fR 466) ++ (ps88.flatMap (fR 466) ++ tailX450) := by
  simp only [nmF450, other_splitE5_h31, List.flatMap_append, List.append_assoc, tailX450]

theorem exit_eqvE5_h31 (R : Program) :
    Eqv (leaveXE5_h31 ++ (ParkEndpoint450.parkP450 ++ (portalInvM450 ++ (nmX450_h31 ++ R))))
      (leaveE5C_h31 ++ (ParkEndpoint450.parkP450 ++ (portalInvM450 ++ (nmF450 ++ R)))) := by
  rw [leave_splitE5_h31, nmF_splitE5_h31]
  have gL : GateOnly (fE 465 ps88) := gate_ce _ _
  have gO : GateOnly (ps88.flatMap (fR 466)) := gate_csl _ _
  have gC : GateOnly [Instr.CX 465 466] := by intro k hk; simp at hk; subst hk; rfl
  have gM : GateOnly ([.CX 465 466] ++ fE 466 ps88 ++ [.CX 465 466]) :=
    gate_app.mpr ⟨gate_app.mpr ⟨gC, gate_ce _ _⟩, gC⟩
  have hcomm := eqv_comm_disj (fE 465 ps88) midYE5_h31 mc_L88 midY_disjE5_h31
  have hmerge := merge_fwd 465 466 ps88 good88
  have h1 : (leaveAE5_h31 ++ (fE 465 ps88 ++ leaveBE5_h31)) ++
      (ParkEndpoint450.parkP450 ++ (portalInvM450 ++ ((other30.flatMap (fR 466) ++ (ps88.flatMap (fR 466) ++ tailX450)) ++ R))) =
      leaveAE5_h31 ++ (((fE 465 ps88 ++ midYE5_h31) ++ (ps88.flatMap (fR 466) ++ (tailX450 ++ R)))) := by
    simp [midYE5_h31, List.append_assoc]
  have h2 : (leaveAE5_h31 ++ leaveBE5_h31) ++
      (ParkEndpoint450.parkP450 ++ (portalInvM450 ++ (nmX450_h31 ++ R))) =
      leaveAE5_h31 ++ (midYE5_h31 ++ (([.CX 465 466] ++ fE 466 ps88 ++ [.CX 465 466]) ++ (tailX450 ++ R))) := by
    simp [midYE5_h31, nmX450_h31, List.append_assoc]
  unfold leaveXE5_h31; rw [h1, h2]
  have hm : measurementCount (fE 465 ps88 ++ midYE5_h31) = measurementCount (midYE5_h31 ++ fE 465 ps88) := by
    simp [measurementCount_append, Nat.add_comm]
  have step1 := Eqv.appLm (Q := ps88.flatMap (fR 466) ++ (tailX450 ++ R)) hcomm hm
  have step2 : Eqv ((midYE5_h31 ++ fE 465 ps88) ++ (ps88.flatMap (fR 466) ++ (tailX450 ++ R)))
      (midYE5_h31 ++ (([.CX 465 466] ++ fE 466 ps88 ++ [.CX 465 466]) ++ (tailX450 ++ R))) := by
    have e3 : (midYE5_h31 ++ fE 465 ps88) ++ (ps88.flatMap (fR 466) ++ (tailX450 ++ R)) =
        midYE5_h31 ++ ((fE 465 ps88 ++ ps88.flatMap (fR 466)) ++ (tailX450 ++ R)) := by simp [List.append_assoc]
    rw [e3]
    exact Eqv.appR (Eqv.appL hmerge (gate_app.mpr ⟨gL, gO⟩) gM)
  exact (Eqv.appR (step1.trans step2)).symm

theorem nm_factsE5_h31 :
    toffoliCount nmX450_h31 = toffoliCount nmF450 ∧ measurementCount nmX450_h31 = 0 ∧
    measurementCount nmF450 = 0 ∧ gateSlots nmX450_h31 ≤ gateSlots nmF450 + gateSlots (fE 465 ps88) ∧
    insideP nmX450_h31 nmF450 = true ∧ nmX450_h31.all physicalGateCheck = true := by
  decide +kernel

attribute [local irreducible] leaveE5C_h31 unleaveE5C_h31 in
theorem exit_relE5_h31 (R : Program) :
    Rel 8 (leaveXE5_h31 ++ (ParkEndpoint450.parkP450 ++ (portalInvM450 ++ (nmX450_h31 ++ R))))
      (leaveE5C_h31 ++ (ParkEndpoint450.parkP450 ++ (portalInvM450 ++ (nmF450 ++ R)))) where
  run_eq := exit_eqvE5_h31 R
  mc_eq := by
    have hl : measurementCount leaveE5C_h31 = measurementCount leaveXE5_h31 := by
      rw [leave_splitE5_h31]; simp [leaveXE5_h31, measurementCount_append, mc_L88]
    simp only [measurementCount_append, hl, nm_factsE5_h31.2.1, nm_factsE5_h31.2.2.1]
  tc_eq := by
    have hl : toffoliCount leaveE5C_h31 = toffoliCount leaveXE5_h31 + 8 := by
      rw [leave_splitE5_h31]; simp [leaveXE5_h31, toffoliCount_append, tc_L88]; omega
    simp only [toffoliCount_append, hl, nm_factsE5_h31.1]; omega
  wires_sub := by
    have hl : wires leaveXE5_h31 ⊆ wires leaveE5C_h31 := by
      rw [leave_splitE5_h31]; intro q hq
      simp only [leaveXE5_h31, wires_append, Finset.mem_union] at hq ⊢; tauto
    have hn := sub_mask _ _ nm_factsE5_h31.2.2.2.2.1
    intro q hq; simp only [wires_append, Finset.mem_union] at hq ⊢
    rcases hq with h | h | h | h | h
    exacts [Or.inl (hl h), Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
      Or.inr (Or.inr (Or.inr (Or.inl (hn h)))), Or.inr (Or.inr (Or.inr (Or.inr h)))]
  slots_le := by
    have hlg : gateSlots leaveXE5_h31 + gateSlots (fE 465 ps88) = gateSlots leaveE5C_h31 := by
      rw [leave_splitE5_h31]; simp [leaveXE5_h31, gateSlots_append]; omega
    have hng := nm_factsE5_h31.2.2.2.1
    simp only [gateSlots_append]; omega
  phys h := by
    have hlp : GatePhysical leaveE5C_h31 → GatePhysical leaveXE5_h31 := by
      rw [leave_splitE5_h31]; intro hp; simp only [gatePhysical_append, leaveXE5_h31] at hp ⊢; exact ⟨hp.1, hp.2.2⟩
    have hnp : GatePhysical nmX450_h31 := physicalGateCheck_correct _ nm_factsE5_h31.2.2.2.2.2
    simp only [gatePhysical_append] at h ⊢
    exact ⟨hlp h.1, h.2.1, h.2.2.1, hnp, h.2.2.2.2⟩

def recvAE5_h31 : Program := recvWM450.take (recvWM450.length - 24)
def mergedXE5_h31 : Program := [.CX 465 466] ++ fE 466 ps88 ++ [.CX 465 466]
def recvXE5_h31 : Program := recvAE5_h31 ++ mergedXE5_h31
def unAE5_h31 : Program := unleaveE5C_h31.take KE5_h31
def unBE5_h31 : Program := unleaveE5C_h31.drop (KE5_h31 + 24)
def unleaveXE5_h31 : Program := unAE5_h31 ++ unBE5_h31
def midRE5_h31 : Program := portBE5 ++ (ParkEndpoint450.parkInvP450 ++ unAE5_h31)

theorem rexit_factsE5_h31 :
    recvWM450.drop (recvWM450.length - 24) = ps88.flatMap (fR 466) ∧
    (unleaveE5C_h31.drop KE5_h31).take 24 = fE 465 ps88.reverse ∧
    avoidP (fE 465 ps88.reverse) midRE5_h31 = true ∧
    insideP mergedXE5_h31 (ps88.flatMap (fR 466) ++ fE 465 ps88.reverse) = true := by
  decide +kernel

theorem rexit_smallE5_h31 :
    allNI portAE5 (fE 465 ps88.reverse) = true ∧
    portAE5.all isGate = true ∧
    measurementCount mergedXE5_h31 = 0 ∧
    toffoliCount mergedXE5_h31 = 8 ∧
    toffoliCount (ps88.flatMap (fR 466)) = 8 ∧
    toffoliCount (fE 465 ps88.reverse) = 8 ∧
    gateSlots mergedXE5_h31 ≤ gateSlots (ps88.flatMap (fR 466)) + gateSlots (fE 465 ps88.reverse) ∧
    mergedXE5_h31.all physicalGateCheck = true := by
  decide +kernel

theorem portA_nonintE5_h31 : ∀ i ∈ portAE5, ∀ j ∈ fE 465 ps88.reverse, NonInt i j :=
  allNI_sound _ _ rexit_smallE5_h31.1

theorem recv_splitE5_h31 : recvWM450 = recvAE5_h31 ++ ps88.flatMap (fR 466) := by
  have h := (List.take_append_drop (recvWM450.length - 24) recvWM450).symm
  rw [rexit_factsE5_h31.1] at h; exact h

theorem unleave_splitE5_h31 : unleaveE5C_h31 = unAE5_h31 ++ (fE 465 ps88.reverse ++ unBE5_h31) := by
  have h1 := (List.take_append_drop KE5_h31 unleaveE5C_h31).symm
  have h2 := (List.take_append_drop 24 (unleaveE5C_h31.drop KE5_h31)).symm
  rw [rexit_factsE5_h31.2.1, List.drop_drop] at h2
  rw [h2] at h1; exact h1

theorem rexit_eqvE5_h31 (R : Program) :
    Eqv (recvXE5_h31 ++ (portalCM450 ++ (ParkEndpoint450.parkInvP450 ++ (unleaveXE5_h31 ++ R))))
      (recvWM450 ++ (portalCM450 ++ (ParkEndpoint450.parkInvP450 ++ (unleaveE5C_h31 ++ R)))) := by
  rw [recv_splitE5_h31, unleave_splitE5_h31, portal_splitE5]
  have gO : GateOnly (ps88.flatMap (fR 466)) := gate_csl _ _
  have gL : GateOnly (fE 465 ps88.reverse) := gate_ce _ _
  have gPA : GateOnly portAE5 := fun i hi => List.all_eq_true.mp rexit_smallE5_h31.2.1 i hi
  have gC : GateOnly [Instr.CX 465 466] := by intro k hk; simp at hk; subst hk; rfl
  have gM : GateOnly mergedXE5_h31 := gate_app.mpr ⟨gate_app.mpr ⟨gC, gate_ce _ _⟩, gC⟩
  have hcomm1 := (eqv_comm_disj (fE 465 ps88.reverse) midRE5_h31 (gate_mc gL) (disj_mask _ _ rexit_factsE5_h31.2.2.1)).symm
  have hcomm2 := commP portAE5 (fE 465 ps88.reverse) gPA gL portA_nonintE5_h31
  have hrev := fE_rev 465 ps88 good88a
  have hmg := merge_rev 465 466 ps88 good88
  have h1 : (recvAE5_h31 ++ ps88.flatMap (fR 466)) ++ ((portAE5 ++ portBE5) ++
      (ParkEndpoint450.parkInvP450 ++ ((unAE5_h31 ++ (fE 465 ps88.reverse ++ unBE5_h31)) ++ R))) =
      recvAE5_h31 ++ (ps88.flatMap (fR 466) ++ (portAE5 ++ ((midRE5_h31 ++ fE 465 ps88.reverse) ++ (unBE5_h31 ++ R)))) := by
    simp [midRE5_h31, List.append_assoc]
  have h2 : (recvAE5_h31 ++ mergedXE5_h31) ++ ((portAE5 ++ portBE5) ++
      (ParkEndpoint450.parkInvP450 ++ ((unAE5_h31 ++ unBE5_h31) ++ R))) =
      recvAE5_h31 ++ (mergedXE5_h31 ++ (portAE5 ++ (midRE5_h31 ++ (unBE5_h31 ++ R)))) := by
    simp [midRE5_h31, List.append_assoc]
  unfold recvXE5_h31 unleaveXE5_h31; rw [h1, h2]
  have hm1 : measurementCount (midRE5_h31 ++ fE 465 ps88.reverse) =
      measurementCount (fE 465 ps88.reverse ++ midRE5_h31) := by
    simp [measurementCount_append, Nat.add_comm]
  have s1 := Eqv.appR (P := ps88.flatMap (fR 466)) (Eqv.appR (P := portAE5)
    (Eqv.appLm (Q := unBE5_h31 ++ R) hcomm1 hm1))
  have s2 : Eqv (ps88.flatMap (fR 466) ++ (portAE5 ++ ((fE 465 ps88.reverse ++ midRE5_h31) ++ (unBE5_h31 ++ R))))
      (ps88.flatMap (fR 466) ++ ((fE 465 ps88.reverse ++ portAE5) ++ (midRE5_h31 ++ (unBE5_h31 ++ R)))) := by
    have e1 : portAE5 ++ ((fE 465 ps88.reverse ++ midRE5_h31) ++ (unBE5_h31 ++ R)) =
        (portAE5 ++ fE 465 ps88.reverse) ++ (midRE5_h31 ++ (unBE5_h31 ++ R)) := by simp [List.append_assoc]
    rw [e1]
    exact Eqv.appR (Eqv.appL hcomm2 (gate_app.mpr ⟨gPA, gL⟩) (gate_app.mpr ⟨gL, gPA⟩))
  have s3 : Eqv (ps88.flatMap (fR 466) ++ ((fE 465 ps88.reverse ++ portAE5) ++ (midRE5_h31 ++ (unBE5_h31 ++ R))))
      (mergedXE5_h31 ++ (portAE5 ++ (midRE5_h31 ++ (unBE5_h31 ++ R)))) := by
    have e2 : ps88.flatMap (fR 466) ++ ((fE 465 ps88.reverse ++ portAE5) ++ (midRE5_h31 ++ (unBE5_h31 ++ R))) =
        (ps88.flatMap (fR 466) ++ fE 465 ps88.reverse) ++ (portAE5 ++ (midRE5_h31 ++ (unBE5_h31 ++ R))) := by
      simp [List.append_assoc]
    rw [e2]
    have hpair : Eqv (ps88.flatMap (fR 466) ++ fE 465 ps88.reverse) mergedXE5_h31 :=
      (Eqv.appR (P := ps88.flatMap (fR 466)) hrev).trans hmg
    exact Eqv.appL hpair (gate_app.mpr ⟨gO, gL⟩) gM
  exact (Eqv.appR ((s1.trans s2).trans s3)).symm

attribute [local irreducible] leaveE5C_h31 unleaveE5C_h31 in
theorem rexit_relE5_h31 (R : Program) :
    Rel 8 (recvXE5_h31 ++ (portalCM450 ++ (ParkEndpoint450.parkInvP450 ++ (unleaveXE5_h31 ++ R))))
      (recvWM450 ++ (portalCM450 ++ (ParkEndpoint450.parkInvP450 ++ (unleaveE5C_h31 ++ R)))) where
  run_eq := rexit_eqvE5_h31 R
  mc_eq := by
    have gO : GateOnly (ps88.flatMap (fR 466)) := gate_csl _ _
    have gL : GateOnly (fE 465 ps88.reverse) := gate_ce _ _
    rw [recv_splitE5_h31, unleave_splitE5_h31]
    simp only [recvXE5_h31, unleaveXE5_h31, measurementCount_append, rexit_smallE5_h31.2.2.1, gate_mc gO, gate_mc gL]; omega
  tc_eq := by
    rw [recv_splitE5_h31, unleave_splitE5_h31]
    have h1 := rexit_smallE5_h31.2.2.2.1
    have h2 := rexit_smallE5_h31.2.2.2.2.1
    have h3 := rexit_smallE5_h31.2.2.2.2.2.1
    simp only [recvXE5_h31, unleaveXE5_h31, toffoliCount_append, h1, h2, h3]; omega
  wires_sub := by
    have hs := sub_mask _ _ rexit_factsE5_h31.2.2.2
    rw [recv_splitE5_h31, unleave_splitE5_h31]
    intro q hq
    simp only [recvXE5_h31, unleaveXE5_h31, wires_append, Finset.mem_union] at hq hs ⊢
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
    rw [recv_splitE5_h31, unleave_splitE5_h31]
    have hgs := rexit_smallE5_h31.2.2.2.2.2.2.1
    simp only [recvXE5_h31, unleaveXE5_h31, gateSlots_append]; omega
  phys h := by
    rw [recv_splitE5_h31, unleave_splitE5_h31] at h
    have hp := physicalGateCheck_correct _ rexit_smallE5_h31.2.2.2.2.2.2.2
    simp only [recvXE5_h31, unleaveXE5_h31, gatePhysical_append] at h ⊢
    exact ⟨⟨h.1.1, hp⟩, h.2.1, h.2.2.1, ⟨h.2.2.2.1.1, h.2.2.2.1.2.2⟩, h.2.2.2.2⟩

end ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut_h31
end Merge_W2A_MergeCutA

-- ===== MERGED W2A_MergeCutB =====
section Merge_W2A_MergeCutB
namespace ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut_h31

open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Challenge
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket ECDSAAdd.Entrant.StairPacket.Shadow20
open ECDSAAdd.Entrant.StairPacket.Shadow15End ECDSAAdd.Entrant.StairPacket.Shadow15End.EnterJ15E
open ECDSAAdd.Entrant.StairPacket.Shadow15End.E4_h31 hiding e4
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow425
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow450_h31
open ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut
open private InteriorEdge.newR reverseLowerRel revFacts_of from ECDSAAdd.Submission.Entrant.MainM0
open ECDSAAdd.Entrant.StairPacket.Shadow10End_h31
open ECDSAAdd.Entrant.StairPacket.ArchiveE5_h31

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

/-! ### (4) Full merged `d = false` 450 window (`forward450MP_h31` / `reverse450MP_h31`) -/

section
attribute [local irreducible] leaveE5C_h31 unleaveE5C_h31 leaveE4C_h31 unleaveE4C_h31

def forwardSuffix450_h31 : List Program :=
  [MixedFredCut425.leave15EC e3, e15E e4, r15E e4, MixedWindow.packW false 425 415,
   archiveLoadP15E ⟨3, by decide⟩ false, routed15E e4 1 14, leaveE4C_h31] ++
  ([eE5_h31, rE5_h31, MixedWindow.packW false 440 430, archiveLoadE5 false, routedE5 1 9,
    leaveE5C_h31] ++ exitFM450)

def forwardLC450_h31 : List Program := forwardPreX false ++ forwardSuffix450_h31

def interiorFC450_h31 : List Program :=
  interiorPrefixF false ++
    (interiorEdges.flatMap (fun e => e.newF ++ interiorBodyF false e.right) ++ forwardSuffix450_h31)

def forward450M_h31 : Program := interiorFC450_h31.flatten

theorem forward_rel450_h31 : LRel 71 forwardLC450_h31 forwardL450C_h31 := by
  have hL : forwardL450C_h31 =
      ([MixedFredCut425.portalC 45, MixedFredCut425.enter15C MixedWindow.j0, Shadow7.routed MixedWindow.j0 0 1,
        MixedWindow.packW false 45 45, Shadow7.routed MixedWindow.j0 1 14, MixedFredCut425.leave15C MixedWindow.j0] ++
       (MixedWindow.prefixPairs.flatMap fun p => MixedFredCut425.block15FC false p.1 p.2) ++
       [MixedFredCut425.enter15C MixedWindow.j7, Shadow7.routed MixedWindow.j7 0 1, MixedWindow.packW false 150 140,
        Shadow7.archiveLoadP MixedWindow.j6 false, Shadow7.routed MixedWindow.j7 1 14, MixedFredCut425.leave150C] ++
       ((List.finRange 10).flatMap (MixedFredCut425.block20FC false)) ++
       [MixedFredCut425.enter15EC e0, routed15E e0 0 1, MixedWindow.packW false 365 350, MixedWindow.packW false 365 355,
        archiveLoadP20 k9 false, routed15E e0 1 14, MixedFredCut425.leave15EC e0] ++
       (suffix15EPairs.flatMap fun p => MixedFredCut425.block15EFC false p.1 p.2)) ++
      ([MixedFredCut425.enter15EC e4, routed15E e4 0 1, MixedWindow.packW false 425 415,
        archiveLoadP15E ⟨3, by decide⟩ false, routed15E e4 1 14, leaveE4C_h31] ++
       (blockE5FC_h31 ++ MixedWindow450.exitF450C)) := by
    have hs4 : start15E e4 = 425 := rfl
    simp only [forwardL450C_h31, MixedWindow450.headFC, e4FC_h31, hs4]
  have hM : forwardLC450_h31 =
      ([MixedFredCut425.portalC 45, e15 MixedWindow.j0, r15 MixedWindow.j0, MixedWindow.packW false 45 45,
        Shadow7.routed MixedWindow.j0 1 14, MixedFredCut425.leave15C MixedWindow.j0] ++
       (MixedWindow.prefixPairs.flatMap fun p => block15FM false p.1 p.2) ++
       [e15 MixedWindow.j7, r15 MixedWindow.j7, MixedWindow.packW false 150 140,
        Shadow7.archiveLoadP MixedWindow.j6 false, Shadow7.routed MixedWindow.j7 1 14, MixedFredCut425.leave150C] ++
       ((List.finRange 10).flatMap (block20FM false)) ++
       [e15E e0, r15E e0, MixedWindow.packW false 365 350, MixedWindow.packW false 365 355,
        archiveLoadP20 k9 false, routed15E e0 1 14, MixedFredCut425.leave15EC e0] ++
       (suffix15EPairs.flatMap fun p => block15EFM false p.1 p.2)) ++
      ([e15E e4, r15E e4, MixedWindow.packW false 425 415,
        archiveLoadP15E ⟨3, by decide⟩ false, routed15E e4 1 14, leaveE4C_h31] ++
       ([eE5_h31, rE5_h31, MixedWindow.packW false 440 430, archiveLoadE5 false, routedE5 1 9,
         leaveE5C_h31] ++ exitFM450)) := by
    have hs3 : start15E e3 = 410 := rfl
    unfold forwardLC450_h31 forwardPreX forwardSuffix450_h31 suffix15EPairs block15EFM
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
  have he4 := LRel.pair _ _ _ _ (pairF15E e4) ((LRel.refl [MixedWindow.packW false 425 415,
      archiveLoadP15E ⟨3, by decide⟩ false, routed15E e4 1 14, leaveE4C_h31]).app
    (LRel.pair _ _ _ _ pairFE5_h31 ((LRel.refl [MixedWindow.packW false 440 430, archiveLoadE5 false,
      routedE5 1 9, leaveE5C_h31, ParkEndpoint450.parkP450]).app
      (LRel.pair _ _ _ _ portalF_rel450 (LRel.refl [Shadow7.exitLoadP 450 false])))))
  exact ((((((h0.app h1).app h7).app h2).app he0).app h3).app he4).cast (by
    simp [MixedWindow.prefixPairs, suffix15EPairs])

private theorem forwardPreX_eq : forwardPreX false =
    interiorPrefixF false ++ interiorEdges.flatMap (fun e => e.oldF ++ interiorBodyF false e.right) := by
  have h := interiorF_old450
  unfold forwardLC450 at h
  rw [← List.append_assoc] at h
  exact List.append_cancel_right h

theorem interiorF_rel450_h31 : LRel 182 interiorFC450_h31 forwardLC450_h31 := by
  unfold forwardLC450_h31 interiorFC450_h31
  rw [forwardPreX_eq, List.append_assoc]
  have mid := interior_list_rel interiorEdges
    (fun e => e.newF ++ interiorBodyF false e.right)
    (fun e => e.oldF ++ interiorBodyF false e.right) InteriorEdge.count
    (fun e he => (interior_localF e he).app (LRel.refl (interiorBodyF false e.right)))
  rw [interior_sum] at mid
  exact (LRel.refl (interiorPrefixF false)).app (mid.app (LRel.refl forwardSuffix450_h31))

theorem fwdRel450_h31 : Rel 253 forward450M_h31 forward450Cut_h31 :=
  (Rel.trans interiorF_rel450_h31 forward_rel450_h31).cast (by decide)

def reversePrefix450_h31 : List Program :=
  exitRM450 ++
  [unleaveE5C_h31, unroutedE5High 1 9, archiveRestoreE5 false,
   MixedWindow.unpackW false 440 430, uE5_h31, iE5_h31] ++
  [unleaveE4C_h31, TickCut15E.unrouted15EHigh e4 1 14, archiveRestoreP15E ⟨3, by decide⟩ false,
   MixedWindow.unpackW false 425 415, u15E e4, i15E e4, MixedFredCut425.unleave15EC e3]

def reverseLC450_h31 : List Program := reversePrefix450_h31 ++ reversePostX false

def interiorPrefixR450_h31 : List Program :=
  reversePrefix450_h31 ++
    [TickCut15E.unrouted15EHigh e3 1 14, archiveRestoreP15E ⟨2, by decide⟩ false, MixedWindow.unpackW false 410 400]

def interiorRC450_h31 : List Program :=
  interiorPrefixR450_h31 ++
    (interiorEdges.reverse.flatMap (fun e => InteriorEdge.newR e ++ interiorBodyR false e.left) ++ interiorSuffixR)

def reverse450M_h31 : Program := interiorRC450_h31.flatten

attribute [local irreducible] unroutedM enterInvM Shadow7.unrouted unrouted20 unrouted15E
  TickCut.Hosted.unroutedHigh TickCut.Wide.unroutedHigh TickCut15E.unrouted15EHigh unroutedE5High
  Shadow7.archiveRestoreP archiveRestore150To20 archiveRestoreP20 archiveRestoreP15E archiveRestoreE5
  MixedWindow.unpackW Shadow7.exitRestoreP recvWM450 portalCM450 ParkEndpoint450.parkInvP450
  leaveInvP15E in
theorem reverse_rel450_h31 : LRel 72 reverseLC450_h31 reverseL450C_h31 := by
  have hL : reverseL450C_h31 =
      (MixedWindow450.exitR450C ++ blockE5RC_h31 ++
       [unleaveE4C_h31, TickCut15E.unrouted15EHigh e4 1 14, archiveRestoreP15E ⟨3, by decide⟩ false,
        MixedWindow.unpackW false 425 415, unrouted15E e4 0 1, MixedFredCut425.enterInv15EC e4]) ++
      ((suffix15EPairs.reverse.flatMap fun p => MixedFredCut425.block15ERC false p.1 p.2) ++
       [MixedFredCut425.unleave15EC e0, TickCut15E.unrouted15EHigh e0 1 14, archiveRestoreP20 k9 false,
        MixedWindow.unpackW false 365 355, MixedWindow.unpackW false 365 350, unrouted15E e0 0 1,
        MixedFredCut425.enterInv15EC e0] ++
       ((List.finRange 10).reverse.flatMap (MixedFredCut425.block20RC false)) ++
       [MixedFredCut425.unleave150C, TickCut.Hosted.unroutedHigh MixedWindow.j7 1 14,
        Shadow7.archiveRestoreP MixedWindow.j6 false, MixedWindow.unpackW false 150 140,
        Shadow7.unrouted MixedWindow.j7 0 1, MixedFredCut425.enterInv15C MixedWindow.j7] ++
       (MixedWindow.prefixPairs.reverse.flatMap fun p => MixedFredCut425.block15RC false p.1 p.2) ++
       [MixedFredCut425.unleave15C MixedWindow.j0, TickCut.Hosted.unroutedHigh MixedWindow.j0 1 14,
        MixedWindow.unpackW false 45 45, Shadow7.unrouted MixedWindow.j0 0 1,
        MixedFredCut425.enterInv15C MixedWindow.j0, MixedFredCut425.portalInvC 45]) := by
    have hs4 : start15E e4 = 425 := rfl
    simp only [reverseL450C_h31, e4RC_h31, MixedWindow450.tailRC, hs4, List.append_assoc, List.cons_append, List.nil_append]
  have hM : reverseLC450_h31 =
      (exitRM450 ++
       [unleaveE5C_h31, unroutedE5High 1 9, archiveRestoreE5 false,
        MixedWindow.unpackW false 440 430, uE5_h31, iE5_h31] ++
       [unleaveE4C_h31, TickCut15E.unrouted15EHigh e4 1 14, archiveRestoreP15E ⟨3, by decide⟩ false,
        MixedWindow.unpackW false 425 415, u15E e4, i15E e4]) ++
      ((suffix15EPairs.reverse.flatMap fun p => block15ERM false p.1 p.2) ++
       [MixedFredCut425.unleave15EC e0, TickCut15E.unrouted15EHigh e0 1 14, archiveRestoreP20 k9 false,
        MixedWindow.unpackW false 365 355, MixedWindow.unpackW false 365 350, u15E e0, i15E e0] ++
       ((List.finRange 10).reverse.flatMap (block20RM false)) ++
       [MixedFredCut425.unleave150C, TickCut.Hosted.unroutedHigh MixedWindow.j7 1 14,
        Shadow7.archiveRestoreP MixedWindow.j6 false, MixedWindow.unpackW false 150 140,
        u15 MixedWindow.j7, i15 MixedWindow.j7] ++
       (MixedWindow.prefixPairs.reverse.flatMap fun p => block15RM false p.1 p.2) ++
       [MixedFredCut425.unleave15C MixedWindow.j0, TickCut.Hosted.unroutedHigh MixedWindow.j0 1 14,
        MixedWindow.unpackW false 45 45, u15 MixedWindow.j0, i15 MixedWindow.j0, MixedFredCut425.portalInvC 45]) := by
    have hs3 : start15E e3 = 410 := rfl
    unfold reverseLC450_h31 reversePrefix450_h31 reversePostX suffix15EPairs block15ERM
    simp only [hs3, List.reverse_cons, List.reverse_nil, List.flatMap_cons, List.flatMap_nil,
      List.nil_append, List.append_nil, List.append_assoc, List.cons_append]
  rw [hL, hM]
  have he4 := LRel.keep (Shadow7.exitRestoreP 450 false)
    (LRel.pair _ _ _ _ portalR_rel450
      ((LRel.refl [ParkEndpoint450.parkInvP450, unleaveE5C_h31, unroutedE5High 1 9,
          archiveRestoreE5 false, MixedWindow.unpackW false 440 430]).app
        (LRel.pair _ _ _ _ pairRE5_h31
          ((LRel.refl [unleaveE4C_h31, TickCut15E.unrouted15EHigh e4 1 14,
              archiveRestoreP15E ⟨3, by decide⟩ false, MixedWindow.unpackW false 425 415]).app
            ((LRel.pair _ _ _ _ (pairR15E e4) (LRel.refl [])).cast rfl)))))
  have h3 := LRel.flatMap suffix15EPairs.reverse (fun p => block15ERM false p.1 p.2)
    (fun p => MixedFredCut425.block15ERC false p.1 p.2) 2 (fun x _ => block15ER_rel false x.1 x.2)
  have he0 := LRel.keep (MixedFredCut425.unleave15EC e0) (LRel.keep (TickCut15E.unrouted15EHigh e0 1 14)
    (LRel.keep (archiveRestoreP20 k9 false) (LRel.keep (MixedWindow.unpackW false 365 355)
      (LRel.keep (MixedWindow.unpackW false 365 350) ((LRel.pair _ _ _ _ (pairR15E e0) (LRel.refl [])).cast rfl)))))
  have h2 := LRel.flatMap (List.finRange 10).reverse (block20RM false) (MixedFredCut425.block20RC false) 2
    (fun x _ => block20R_rel false x)
  have h7 := LRel.keep MixedFredCut425.unleave150C (LRel.keep (TickCut.Hosted.unroutedHigh MixedWindow.j7 1 14)
    (LRel.keep (Shadow7.archiveRestoreP MixedWindow.j6 false) (LRel.keep (MixedWindow.unpackW false 150 140)
      (LRel.pair _ _ _ _ (pairR15 MixedWindow.j7 (by decide)) (LRel.refl [])))))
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

private theorem reversePostX_eq : reversePostX false =
    [TickCut15E.unrouted15EHigh e3 1 14, archiveRestoreP15E ⟨2, by decide⟩ false, MixedWindow.unpackW false 410 400] ++
      (interiorEdges.reverse.flatMap (fun e => e.oldR ++ interiorBodyR false e.left) ++ interiorSuffixR) := by
  have h := interiorR_old450
  unfold reverseLC450 interiorPrefixR450 at h
  rw [List.append_assoc] at h
  exact List.append_cancel_left h

theorem interiorR_rel450_h31 : LRel 182 interiorRC450_h31 reverseLC450_h31 := by
  unfold reverseLC450_h31 interiorRC450_h31 interiorPrefixR450_h31
  rw [reversePostX_eq, ← List.append_assoc]
  have mid := interior_list_rel interiorEdges.reverse
    (fun e => InteriorEdge.newR e ++ interiorBodyR false e.left)
    (fun e => e.oldR ++ interiorBodyR false e.left) InteriorEdge.count
    (fun e he =>
      let hm := List.mem_reverse.mp he
      (reverseLowerRel e hm (revFacts_of e hm)).app (LRel.refl (interiorBodyR false e.left)))
  rw [interior_sum_reverse] at mid
  exact (LRel.refl (reversePrefix450_h31 ++
    [TickCut15E.unrouted15EHigh e3 1 14, archiveRestoreP15E ⟨2, by decide⟩ false,
     MixedWindow.unpackW false 410 400])).app (mid.app (LRel.refl interiorSuffixR))

theorem revRel450_h31 : Rel 254 reverse450M_h31 reverse450Cut_h31 :=
  (Rel.trans interiorR_rel450_h31 reverse_rel450_h31).cast (by decide)

/-! ### Layer 3+: `edge34` (8) + `edge45_h31` (5) + lower-8 exit merge (8) = `Rel 21` each way! -/

def mid5F_h31 : List Program := [MixedWindow.packW false 440 430, archiveLoadE5 false, routedE5 1 9]
def exitOld450F_h31 : List Program := leaveE5C_h31 :: exitFM450
def exitNew450F_h31 : List Program :=
  [leaveXE5_h31, ParkEndpoint450.parkP450, portalInvM450, tickWX450_h31, Shadow7.exitLoadP 450 false]

theorem exitF_relP_h31 : LRel 8 exitNew450F_h31 exitOld450F_h31 := by
  simpa only [exitNew450F_h31, exitOld450F_h31, exitFM450, LRel, List.flatten_cons, List.flatten_nil,
      List.append_nil, tickWX450_h31, tickWM450, List.append_assoc]
    using exit_relE5_h31 (EndTick450.physP.drop (3 * 61) ++ Shadow7.exitLoadP 450 false)

def forwardSuffix450P_h31 : List Program :=
  edge34P.newF ++ (mid4F ++ (edge45P_h31.newF ++ (mid5F_h31 ++ exitNew450F_h31)))

theorem suffixF_relP_h31 : LRel 21 forwardSuffix450P_h31 forwardSuffix450_h31 := by
  have hAll : LRel (8 + (0 + (5 + (0 + 8))))
      (edge34P.newF ++ (mid4F ++ (edge45P_h31.newF ++ (mid5F_h31 ++ exitNew450F_h31))))
      (edge34P.oldF ++ (mid4F ++ (edge45P_h31.oldF ++ (mid5F_h31 ++ exitOld450F_h31)))) :=
    edge34_localF.app ((LRel.refl mid4F).app (edge45_h31_localF.app ((LRel.refl mid5F_h31).app exitF_relP_h31)))
  have hold : forwardSuffix450_h31 = edge34P.oldF ++ (mid4F ++ (edge45P_h31.oldF ++ (mid5F_h31 ++ exitOld450F_h31))) := rfl
  rw [hold]
  exact hAll.cast (by decide)

def interiorFC450P_h31 : List Program :=
  interiorPrefixF false ++
    (interiorEdges.flatMap (fun e => e.newF ++ interiorBodyF false e.right) ++ forwardSuffix450P_h31)

def forward450MP_h31 : Program := interiorFC450P_h31.flatten

theorem fwdRelMP_h31 : Rel 21 forward450MP_h31 forward450M_h31 := by
  have h := (LRel.refl (interiorPrefixF false)).app
    ((LRel.refl (interiorEdges.flatMap (fun e => e.newF ++ interiorBodyF false e.right))).app suffixF_relP_h31)
  exact (h.cast (by decide) : LRel 21 interiorFC450P_h31 interiorFC450_h31)

theorem fwdRel450P_h31 : Rel 274 forward450MP_h31 forward450Cut_h31 :=
  (Rel.trans fwdRelMP_h31 fwdRel450_h31).cast (by decide)

def headOld450R_h31 : List Program :=
  [Shadow7.exitRestoreP 450 false, recvWM450, portalCM450, ParkEndpoint450.parkInvP450, unleaveE5C_h31]
def headNew450R_h31 : List Program :=
  [Shadow7.exitRestoreP 450 false, recvXE5_h31, portalCM450, ParkEndpoint450.parkInvP450, unleaveXE5_h31]
def mid5R_h31 : List Program :=
  [unroutedE5High 1 9, archiveRestoreE5 false, MixedWindow.unpackW false 440 430]

theorem head_relP_h31 : LRel 8 headNew450R_h31 headOld450R_h31 := by
  have h := rexit_relE5_h31 []
  simp only [List.append_nil] at h
  exact LRel.keep _ (by simpa only [LRel, headNew450R_h31, headOld450R_h31, List.flatten_cons, List.flatten_nil,
    List.append_nil] using h)

def reversePrefix450P_h31 : List Program :=
  headNew450R_h31 ++ (mid5R_h31 ++ (edge45P_h31.newR ++ (mid4R ++ edge34P.newR)))

theorem prefixR_relP_h31 : LRel 21 reversePrefix450P_h31 reversePrefix450_h31 := by
  have hAll : LRel (8 + (0 + (5 + (0 + 8))))
      (headNew450R_h31 ++ (mid5R_h31 ++ (edge45P_h31.newR ++ (mid4R ++ edge34P.newR))))
      (headOld450R_h31 ++ (mid5R_h31 ++ (edge45P_h31.oldR ++ (mid4R ++ edge34P.oldR)))) :=
    head_relP_h31.app ((LRel.refl mid5R_h31).app (edge45_h31_localR.app ((LRel.refl mid4R).app edge34_localR)))
  have hold : reversePrefix450_h31 = headOld450R_h31 ++ (mid5R_h31 ++ (edge45P_h31.oldR ++ (mid4R ++ edge34P.oldR))) := rfl
  rw [hold]
  exact hAll.cast (by decide)

def interiorRC450P_h31 : List Program :=
  (reversePrefix450P_h31 ++
    [TickCut15E.unrouted15EHigh e3 1 14, archiveRestoreP15E ⟨2, by decide⟩ false, MixedWindow.unpackW false 410 400]) ++
    (interiorEdges.reverse.flatMap (fun e => InteriorEdge.newR e ++ interiorBodyR false e.left) ++ interiorSuffixR)

def reverse450MP_h31 : Program := interiorRC450P_h31.flatten

theorem interiorRP_rel_h31 : LRel 21 interiorRC450P_h31 interiorRC450_h31 := by
  unfold interiorRC450P_h31 interiorRC450_h31 interiorPrefixR450_h31
  exact (prefixR_relP_h31.app (LRel.refl
      [TickCut15E.unrouted15EHigh e3 1 14, archiveRestoreP15E ⟨2, by decide⟩ false,
       MixedWindow.unpackW false 410 400])).app
    (LRel.refl (interiorEdges.reverse.flatMap (fun e => InteriorEdge.newR e ++ interiorBodyR false e.left) ++ interiorSuffixR))

theorem revRelMP_h31 : Rel 21 reverse450MP_h31 reverse450M_h31 := interiorRP_rel_h31

theorem revRel450P_h31 : Rel 275 reverse450MP_h31 reverse450Cut_h31 :=
  (Rel.trans revRelMP_h31 revRel450_h31).cast (by decide)

theorem run_eq450P_h31 : run forward450MP_h31 = run forward450_h31 :=
  (funext fun m => funext fun s => fwdRel450P_h31.run_eq m s).trans mixedCut450_h31_run_eq.1

theorem reverse_run_eq450P_h31 : run reverse450MP_h31 = run reverse450_h31 :=
  (funext fun m => funext fun s => revRel450P_h31.run_eq m s).trans mixedCut450_h31_run_eq.2

/-- Exact counts (`-48 T / -24 M` forward, `-48 T / -24 M` reverse vs old `129844 / 129712 T`, `67252 / 67121 M`). -/
theorem mixed450P_h31_counts :
    toffoliCount forward450MP_h31 = 129796 ∧
    toffoliCount reverse450MP_h31 = 129664 ∧
    measurementCount forward450MP_h31 = 67228 ∧
    measurementCount reverse450MP_h31 = 67097 := by
  have h0 := mixedCut450_h31_counts
  have ft := fwdRel450P_h31.tc_eq; have fm := fwdRel450P_h31.mc_eq
  have rt := revRel450P_h31.tc_eq; have rm := revRel450P_h31.mc_eq
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem physical450P_h31 : GatePhysical forward450MP_h31 := fwdRel450P_h31.phys mixedCut450_h31_phys.1
theorem covered450P_h31 : WindowCovered.CoveredW forward450MP_h31 :=
  fun q hq => mixedCut450_h31_cov.1 q (fwdRel450P_h31.wires_sub hq)
theorem slots_le450P_h31 : gateSlots forward450MP_h31 ≤ gateSlots forward450_h31 :=
  fwdRel450P_h31.slots_le.trans mixedCut450_h31_slots_le.1
theorem rphysical450P_h31 : GatePhysical reverse450MP_h31 := revRel450P_h31.phys mixedCut450_h31_phys.2
theorem rcovered450P_h31 : WindowCovered.CoveredW reverse450MP_h31 :=
  fun q hq => mixedCut450_h31_cov.2 q (revRel450P_h31.wires_sub hq)
theorem rslots_le450P_h31 : gateSlots reverse450MP_h31 ≤ gateSlots reverse450_h31 :=
  revRel450P_h31.slots_le.trans mixedCut450_h31_slots_le.2

end

end ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut_h31

/-! ### Walk wrapper (`WindowWalkCosts_h31`, `PartialSites_h31`, `WindowSlots_h31`) -/

namespace ECDSAAdd.Entrant.StairPacket.WindowWalkCosts_h31

open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed ECDSAAdd.Challenge
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.Stair44Resources
open ECDSAAdd.Entrant.StairPacket.Partial ECDSAAdd.Entrant.StairPacket.PartialCosts
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow450_h31
open ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut_h31

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def forward450P_h31 (tail : Nat) : Program :=
  renameProgram Stair44WalkMap.first (Rolling1588TickGap.forward false 1 15) ++
  renameProgram Stair44WalkMap.rest (Rolling1588TickGap.forward false 16 29 ++
    forward450MP_h31 ++ Rolling1588TickGap.forward false 451 tail)

def backward450P_h31 (tail : Nat) : Program :=
  renameProgram Stair44WalkMap.rest (Rolling1588.reverse false 451 tail ++
    reverse450MP_h31 ++ Rolling1588.reverse false 16 29) ++
  renameProgram Stair44WalkMap.first (Rolling1588.reverse false 1 15)

attribute [local irreducible] forward450MP_h31 reverse450MP_h31 forward450P_h31 backward450P_h31
  Rolling1588TickGap.forward Rolling1588.reverse Stair44WalkRun.forward Stair44WalkRun.backward in
private theorem walkFalse450P_h31_add (c : Cost) (tail : Nat) :
    c.measure (forward450P_h31 tail) + c.measure (Rolling1588TickGap.forward false 45 406) =
      c.measure (Stair44WalkRun.forward false (435 + tail)) + c.measure forward450MP_h31 ∧
    c.measure (backward450P_h31 tail) + c.measure (Rolling1588.reverse false 45 406) =
      c.measure (Stair44WalkRun.backward false (435 + tail)) + c.measure reverse450MP_h31 := by
  have a := StairRestSupport.forward_append false 29 16 (406 + tail)
  have b := StairRestSupport.forward_append false 406 45 tail
  have x := StairRestSupport.reverse_append false 29 16 (406 + tail)
  have y := StairRestSupport.reverse_append false 406 45 tail
  rw [show (16 : Nat) + 29 = 45 from rfl] at a x
  rw [show (45 : Nat) + 406 = 451 from rfl] at b y
  rw [b] at a; rw [y] at x
  have num : 435 + tail = 29 + (406 + tail) := by omega
  simp only [Stair44WalkRun.forward, Stair44WalkRun.backward, forward450P_h31, backward450P_h31,
    num, a, x, c.append, c.rename]
  constructor <;> omega

theorem exactWalksFalse450P_h31 (tail : Nat) :
    toffoliCount (forward450P_h31 tail) + 40888 = toffoliCount (Stair44WalkRun.forward false (435 + tail)) ∧
    toffoliCount (backward450P_h31 tail) + 41005 = toffoliCount (Stair44WalkRun.backward false (435 + tail)) ∧
    measurementCount (forward450P_h31 tail) + 18302 = measurementCount (Stair44WalkRun.forward false (435 + tail)) ∧
    measurementCount (backward450P_h31 tail) + 18072 = measurementCount (Stair44WalkRun.backward false (435 + tail)) := by
  have sf := StockWindowCosts420.stock450from45 false
  have mcw := mixed450P_h31_counts
  have t := walkFalse450P_h31_add tc tail
  have mv := walkFalse450P_h31_add mc tail
  have htc : tc.measure = toffoliCount := rfl
  have hmc : mc.measure = measurementCount := rfl
  rw [htc] at t; rw [hmc] at mv
  exact ⟨by omega, by omega, by omega, by omega⟩

theorem walkFalse450P_h31 (c : Cost) (tail f r n : Nat) (hn : 435 + tail = n)
    (hf : c.measure forward450MP_h31 ≤ f) (hr : c.measure reverse450MP_h31 ≤ r) :
    c.measure (forward450P_h31 tail) ≤ c.measure (Stair44WalkRun.forward false n) + f ∧
    c.measure (backward450P_h31 tail) ≤ c.measure (Stair44WalkRun.backward false n) + r := by
  subst hn
  have h := walkFalse450P_h31_add c tail
  exact ⟨by omega, by omega⟩

open private shared425_slots e4block_slots e5exit_slots packW_slots_le from ECDSAAdd.Submission.Entrant.MainM0

private theorem sum_map6 (a b c d e f : Program) :
    ([a, b, c, d, e, f].map gateSlots).sum =
      gateSlots a + (gateSlots b + (gateSlots c + (gateSlots d + (gateSlots e + (gateSlots f + 0))))) := rfl

theorem mixed450_h31_slots :
    gateSlots forward450_h31 ≤ 3100000 ∧ gateSlots reverse450_h31 ≤ 3100000 := by
  have h1 := shared425_slots
  have h2 := mixed450_h31_slots_split
  have h3 := e4block_slots
  have h3r := e4block_h31_slots_rel
  have h4 := e5exit_slots
  have he5F : ((blockE5F_h31 false).map gateSlots).sum ≤ 75000 := by
    obtain ⟨-, -, en35, -, -, -, -, -, -, -, -, -, -, -, -, -, lvS, -, -, -⟩ := Shadow10End_h31.e5_counts
    have r0 := Shadow10End_h31.routedE5_slots 0 1 (by decide)
    have r1 := Shadow10End_h31.routedE5_slots 1 9 (by decide)
    have ar := ArchiveE5_h31.archiveE5_slots false
    have wp := packW_slots_le false 440 430 (by decide)
    have hd : blockE5F_h31 false = [Shadow10End_h31.enterE5, Shadow10End_h31.routedE5 0 1,
        Shadow20.MixedWindow.packW false 440 430, ArchiveE5_h31.archiveLoadE5 false,
        Shadow10End_h31.routedE5 1 9, Shadow10End_h31.leaveE5] := rfl
    rw [hd, sum_map6]; omega
  have he5R : ((blockE5R_h31 false).map gateSlots).sum ≤ 75000 := by
    obtain ⟨-, -, -, -, -, ei36, -, -, -, -, -, -, -, -, -, -, -, -, -, liS⟩ := Shadow10End_h31.e5_counts
    have r0 := Shadow10End_h31.routedE5_slots 0 1 (by decide)
    have tl := Shadow10End_h31.TickCutE5.tailE5_slots
    have ar := ArchiveE5_h31.archiveE5_slots false
    have wp := packW_slots_le false 440 430 (by decide)
    have hd : blockE5R_h31 false = [Shadow10End_h31.leaveInvE5, Shadow10End_h31.unroutedE5High 1 9,
        ArchiveE5_h31.archiveRestoreE5 false, Shadow20.MixedWindow.unpackW false 440 430,
        Shadow10End_h31.unroutedE5 0 1, Shadow10End_h31.enterInvE5] := rfl
    rw [hd, sum_map6]; omega
  rw [h2.1, h2.2]
  exact ⟨by omega, by omega⟩

theorem forward450P_h31_slots_le : gateSlots forward450MP_h31 ≤ 3100000 :=
  slots_le450P_h31.trans mixed450_h31_slots.1

theorem reverse450P_h31_slots_le : gateSlots reverse450MP_h31 ≤ 3100000 :=
  rslots_le450P_h31.trans mixed450_h31_slots.2

attribute [local irreducible] wires PartialSites.domain in
theorem forward450P_h31_fits :
    ∀ q ∈ wires forward450MP_h31, Stair44PhaseSites.valid (Stair44WalkMap.rest q) = true := by
  intro q hq
  exact PartialSites.valid (by rw [PartialSites.domain_eq]; exact covered450P_h31 q hq)

attribute [local irreducible] wires PartialSites.domain in
theorem reverse450P_h31_fits :
    ∀ q ∈ wires reverse450MP_h31, Stair44PhaseSites.valid (Stair44WalkMap.rest q) = true := by
  intro q hq
  exact PartialSites.valid (by rw [PartialSites.domain_eq]; exact rcovered450P_h31 q hq)

end ECDSAAdd.Entrant.StairPacket.WindowWalkCosts_h31
end Merge_W2A_MergeCutB

-- ===== MERGED W2A_TailB2 =====
section Merge_W2A_TailB2
/-! ### TailB2_h31: Row 0 450 core with tightened e4 leave + e5 (h=31) -/

namespace ECDSAAdd.Entrant.StairPacket.TailB2_h31

open ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed ECDSAAdd.Challenge
open ECDSAAdd.Entrant.StairPacket.GateMirror
open ECDSAAdd.Entrant.StairPacket.Partial
open ECDSAAdd.Entrant.StairPacket.Shadow15End
open ECDSAAdd.Entrant.StairPacket.Shadow15End.EnterJ15E
open ECDSAAdd.Entrant.StairPacket.Shadow15End.E4_h31 hiding e4
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow425
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedFredCut425
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow450_h31
open ECDSAAdd.Entrant.StairPacket.Shadow10End_h31
open ECDSAAdd.Entrant.StairPacket.TailB2


set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def coreLE5F_h31 : List Program :=
  [enterE5, routedE5 0 1, ArchiveE5_h31.archiveLoadE5 true, routedE5 1 9, leaveE5,
   ParkEndpoint450.parkP450, Shadow7.portalInvP 450]

def coreLE5R_h31 : List Program :=
  [Shadow7.portalP 450, ParkEndpoint450.parkInvP450, leaveInvE5, unroutedE5High 1 9,
   ArchiveE5_h31.archiveRestoreE5 true, unroutedE5 0 1, enterInvE5]

def coreE5F_h31 : Program := coreLE5F_h31.flatten
def coreE5R_h31 : Program := coreLE5R_h31.flatten

def coreLE4F_h31 : List Program :=
  [Shadow7.portalP 425, enterP15E e4, routed15E e4 0 1, routed15E e4 1 14, leaveE4_h31]
def coreLE4R_h31 : List Program :=
  [leaveInvE4_h31, TickCut15E.unrouted15EHigh e4 1 14, unrouted15E e4 0 1, enterInvP15E e4, Shadow7.portalInvP 425]
def coreLE4FC_h31 : List Program :=
  [portalC 425, enter15EC e4, routed15E e4 0 1, routed15E e4 1 14, leaveE4_h31]
def coreLE4RC_h31 : List Program :=
  [leaveInvE4_h31, TickCut15E.unrouted15EHigh e4 1 14, unrouted15E e4 0 1, enterInv15EC e4, portalInvC 425]

def coreL450F_h31 : List Program := coreLE4F_h31 ++ coreLE5F_h31
def coreL450R_h31 : List Program := coreLE5R_h31 ++ coreLE4R_h31
def coreL450FC_h31 : List Program := coreLE4FC_h31 ++ coreLE5F_h31
def coreL450RC_h31 : List Program := coreLE5R_h31 ++ coreLE4RC_h31

def core450F_h31 : Program := coreL450F_h31.flatten
def core450R_h31 : Program := coreL450R_h31.flatten
def core450FC_h31 : Program := coreL450FC_h31.flatten
def core450RC_h31 : Program := coreL450RC_h31.flatten

def coreL450FX_h31 : List Program :=
  [portalC 425, enter15EC e4, routed15E e4 0 1, routed15E e4 1 14, leaveE4C_h31,
   enterE5C, routedE5 0 1, ArchiveE5_h31.archiveLoadE5 true, routedE5 1 9, leaveE5C_h31,
   ParkEndpoint450.parkP450, portalInvC 450]

def coreL450RX_h31 : List Program :=
  [portalC 450, ParkEndpoint450.parkInvP450, unleaveE5C_h31, unroutedE5High 1 9,
   ArchiveE5_h31.archiveRestoreE5 true, unroutedE5 0 1, enterInvE5C,
   unleaveE4C_h31, TickCut15E.unrouted15EHigh e4 1 14, unrouted15E e4 0 1, enterInv15EC e4, portalInvC 425]

def core450FX_h31 : Program := coreL450FX_h31.flatten
def core450RX_h31 : Program := coreL450RX_h31.flatten

theorem core450_h31_split :
    core450F_h31 = coreLE4F_h31.flatten ++ coreE5F_h31 ∧
    core450FC_h31 = coreLE4FC_h31.flatten ++ coreE5F_h31 ∧
    core450R_h31 = coreE5R_h31 ++ coreLE4R_h31.flatten ∧
    core450RC_h31 = coreE5R_h31 ++ coreLE4RC_h31.flatten := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [core450F_h31, core450FC_h31, core450R_h31, core450RC_h31,
      coreL450F_h31, coreL450FC_h31, coreL450R_h31, coreL450RC_h31,
      coreE5F_h31, coreE5R_h31, List.flatten_append]

private theorem bnd_portal425
    (hhead : (enterP15E e4).take 6 = (Shadow7.portalP 425).drop ((Shadow7.portalP 425).length - 6))
    (inv : ∀ u (a b : List Bool), run ((Shadow7.portalP 425).drop ((Shadow7.portalP 425).length - 6)) b
      (run ((Shadow7.portalP 425).drop ((Shadow7.portalP 425).length - 6)) a u) = u)
    (m0 : measurementCount ((Shadow7.portalP 425).drop ((Shadow7.portalP 425).length - 6)) = 0)
    (t0 : toffoliCount ((Shadow7.portalP 425).drop ((Shadow7.portalP 425).length - 6)) = 2)
    {n : Nat} {ps ps' : List Program} (h : Cut n ps ps') :
    Cut (n + 1) (Shadow7.portalP 425 :: enterP15E e4 :: ps) (portalC 425 :: enter15EC e4 :: ps') := by
  have h1 : Shadow7.portalP 425 = portalC 425 ++ ((Shadow7.portalP 425).drop ((Shadow7.portalP 425).length - 6) ++ []) := by
    simp only [portalC, List.append_nil, List.take_append_drop]
  have h2 : portalC 425 = portalC 425 ++ [] := by simp
  have h3 : enterP15E e4 = [] ++ ((Shadow7.portalP 425).drop ((Shadow7.portalP 425).length - 6) ++ enter15EC e4) := by
    rw [← hhead]; simp only [List.nil_append, enter15EC, List.take_append_drop]
  have h4 : enter15EC e4 = [] ++ enter15EC e4 := rfl
  rw [h1, h3]; conv_rhs => rw [h2, h4]
  exact Cut.pair _ _ [] [] _ _ (wires ((Shadow7.portalP 425).drop ((Shadow7.portalP 425).length - 6)))
    (Finset.Subset.refl _) (Finset.Subset.refl _) (by intro q _; simp [wires]) m0 m0 t0 t0 inv h

private theorem bnd_rev_end425
    (hhead : (Shadow7.portalInvP 425).take 6 = (enterInvP15E e4).drop ((enterInvP15E e4).length - 6))
    (inv : ∀ u (a b : List Bool), run ((enterInvP15E e4).drop ((enterInvP15E e4).length - 6)) b
      (run ((enterInvP15E e4).drop ((enterInvP15E e4).length - 6)) a u) = u)
    (m0 : measurementCount ((enterInvP15E e4).drop ((enterInvP15E e4).length - 6)) = 0)
    (t0 : toffoliCount ((enterInvP15E e4).drop ((enterInvP15E e4).length - 6)) = 2)
    {n : Nat} {ps ps' : List Program} (h : Cut n ps ps') :
    Cut (n + 1) (enterInvP15E e4 :: Shadow7.portalInvP 425 :: ps) (enterInv15EC e4 :: portalInvC 425 :: ps') := by
  have h1 : enterInvP15E e4 = enterInv15EC e4 ++ ((enterInvP15E e4).drop ((enterInvP15E e4).length - 6) ++ []) := by
    simp only [enterInv15EC, List.append_nil, List.take_append_drop]
  have h2 : enterInv15EC e4 = enterInv15EC e4 ++ [] := by simp
  have h3 : Shadow7.portalInvP 425 = [] ++ ((enterInvP15E e4).drop ((enterInvP15E e4).length - 6) ++ portalInvC 425) := by
    rw [← hhead]; simp only [List.nil_append, portalInvC, List.take_append_drop]
  have h4 : portalInvC 425 = [] ++ portalInvC 425 := rfl
  rw [h1, h3]; conv_rhs => rw [h2, h4]
  exact Cut.pair _ _ [] [] _ _ (wires ((enterInvP15E e4).drop ((enterInvP15E e4).length - 6)))
    (Finset.Subset.refl _) (Finset.Subset.refl _) (by intro q _; simp [wires]) m0 m0 t0 t0 inv h

private theorem cut_keeps : ∀ ps : List Program, Cut 0 ps ps
  | [] => Cut.nil
  | _ :: ps => Cut.keep _ (cut_keeps ps)

theorem coreF450_h31_cut : Cut 1 coreL450F_h31 coreL450FC_h31 := by
  simp only [coreL450F_h31, coreL450FC_h31, coreLE4F_h31, coreLE4FC_h31, List.cons_append]
  apply bnd_portal425 (by decide +kernel)
    (inv_of_eq _ 440 837 492 838 493 (by decide +kernel) (by decide +kernel))
    (S2_measure0 _ 440 837 492 838 493 (by decide +kernel)) (by decide +kernel)
  exact cut_keeps _

theorem coreR450_h31_cut : Cut 1 coreL450R_h31 coreL450RC_h31 := by
  simp only [coreL450R_h31, coreL450RC_h31, coreLE4R_h31, coreLE4RC_h31, coreLE5R_h31]
  simp only [List.cons_append, List.nil_append]
  repeat (apply Cut.keep)
  apply bnd_rev_end425 (by decide +kernel)
    (inv_of_eq _ 440 838 493 837 492 (by decide +kernel) (by decide +kernel))
    (S2_measure0 _ 440 838 493 837 492 (by decide +kernel)) (by decide +kernel)
  exact Cut.nil

theorem coreF450X_h31_cut : Cut 3 coreL450F_h31 coreL450FX_h31 := by
  simp only [coreL450F_h31, coreL450FX_h31, coreLE4F_h31, coreLE5F_h31, List.cons_append, List.nil_append]
  apply bnd_portal425 (by decide +kernel)
    (inv_of_eq _ 440 837 492 838 493 (by decide +kernel) (by decide +kernel))
    (S2_measure0 _ 440 837 492 838 493 (by decide +kernel)) (by decide +kernel)
  apply Cut.keep; apply Cut.keep
  apply bnd_fwdE5_h31 (by decide +kernel)
    (avoid_of_check _ _ (by decide +kernel))
    (inv_of_eq _ 455 827 497 828 498 rfl (by decide +kernel))
  apply Cut.keep; apply Cut.keep; apply Cut.keep
  apply bnd_exit450_h31 (avoid_of_check _ _ (by decide +kernel)) (sub_of_check _ _ (by decide +kernel))
    (inv_swap_of_eq _ _ 465 825 505 826 506 EblkE5_h31_S2 (by decide +kernel) (by decide +kernel))
    (S2_measure0 _ 465 826 506 825 505 (by decide +kernel)) (by decide +kernel)
  exact Cut.nil

theorem coreR450X_h31_cut : Cut 3 coreL450R_h31 coreL450RX_h31 := by
  simp only [coreL450R_h31, coreL450RX_h31, coreLE4R_h31, coreLE5R_h31, List.cons_append, List.nil_append]
  apply bnd_rev_exit450_h31 (by decide +kernel) (avoid_of_check _ _ (by decide +kernel))
    (sub_of_check _ _ (by decide +kernel))
    (inv_swap_of_eq _ _ _ _ _ _ _ EblkE5_h31_S2 DblkE5_h31_S2 (by decide +kernel))
  apply Cut.keep; apply Cut.keep; apply Cut.keep
  apply bnd_revE5_h31 (by decide +kernel)
    (avoid_of_check _ _ (by decide +kernel))
    (inv_of_eq _ 455 828 498 827 497 rfl (by decide +kernel))
  apply Cut.keep; apply Cut.keep
  apply bnd_rev_end425 (by decide +kernel)
    (inv_of_eq _ 440 838 493 837 492 (by decide +kernel) (by decide +kernel))
    (S2_measure0 _ 440 838 493 837 492 (by decide +kernel)) (by decide +kernel)
  exact Cut.nil

theorem core450X_h31_run_eq :
    run core450FX_h31 = run core450F_h31 ∧ run core450RX_h31 = run core450R_h31 :=
  ⟨funext fun m => funext fun s => coreF450X_h31_cut.run_eq m s,
   funext fun m => funext fun s => coreR450X_h31_cut.run_eq m s⟩

section
attribute [local irreducible] toffoliCount measurementCount gateSlots
  Shadow7.portalP Shadow7.portalInvP
  ParkEndpoint450.parkP450 ParkEndpoint450.parkInvP450
  enterP15E enterInvP15E
  routed15E unrouted15E TickCut15E.unrouted15EHigh
  leaveP15E leaveInvP15E leaveE4_h31 leaveInvE4_h31
  enterE5 enterInvE5 routedE5 unroutedE5 unroutedE5High leaveE5 leaveInvE5
  ArchiveE5_h31.archiveLoadE5 ArchiveE5_h31.archiveRestoreE5
  TailB2.coreE5F TailB2.coreE5R TailB2.core450FC TailB2.core450RC

theorem coreE5_h31_counts :
    toffoliCount coreE5F_h31 = 1219 ∧ measurementCount coreE5F_h31 = 674 ∧
    toffoliCount coreE5R_h31 = 1199 ∧ measurementCount coreE5R_h31 = 689 := by
  have e := e5_counts
  have a := ArchiveE5_h31.archiveE5_counts true
  have pk := ParkEndpoint450.park450_counts
  have p450 := Shadow7.portal_counts 450 (by decide)
  have hwp : Shadow7.wpP 450 = 24 := by decide +kernel
  rw [hwp] at p450
  simp only [↓reduceIte] at a
  have hF : coreE5F_h31 = enterE5 ++ (routedE5 0 1 ++ (ArchiveE5_h31.archiveLoadE5 true ++
      (routedE5 1 9 ++ (leaveE5 ++ (ParkEndpoint450.parkP450 ++ Shadow7.portalInvP 450))))) := by simp only [coreE5F_h31, coreLE5F_h31, List.flatten_cons, List.flatten_nil, List.append_nil]
  have hR : coreE5R_h31 = Shadow7.portalP 450 ++ (ParkEndpoint450.parkInvP450 ++ (leaveInvE5 ++
      (unroutedE5High 1 9 ++ (ArchiveE5_h31.archiveRestoreE5 true ++ (unroutedE5 0 1 ++ enterInvE5))))) := by simp only [coreE5R_h31, coreLE5R_h31, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [hF, hR]
  simp only [toffoliCount_append, measurementCount_append]
  omega

theorem coreE5_h31_slots_le : gateSlots coreE5F_h31 ≤ 72000 ∧ gateSlots coreE5R_h31 ≤ 72000 := by
  have e := e5_counts
  have r0 := routedE5_slots 0 1 (by decide)
  have r1 := routedE5_slots 1 9 (by decide)
  have t := TickCutE5.tailE5_slots
  have a := ArchiveE5_h31.archiveE5_slots true
  have pk := ParkEndpoint450.park450_counts
  have p450 := Shadow7.portal_counts 450 (by decide)
  have hwp : Shadow7.wpP 450 = 24 := by decide +kernel
  rw [hwp] at p450
  have hF : coreE5F_h31 = enterE5 ++ (routedE5 0 1 ++ (ArchiveE5_h31.archiveLoadE5 true ++
      (routedE5 1 9 ++ (leaveE5 ++ (ParkEndpoint450.parkP450 ++ Shadow7.portalInvP 450))))) := by simp only [coreE5F_h31, coreLE5F_h31, List.flatten_cons, List.flatten_nil, List.append_nil]
  have hR : coreE5R_h31 = Shadow7.portalP 450 ++ (ParkEndpoint450.parkInvP450 ++ (leaveInvE5 ++
      (unroutedE5High 1 9 ++ (ArchiveE5_h31.archiveRestoreE5 true ++ (unroutedE5 0 1 ++ enterInvE5))))) := by simp only [coreE5R_h31, coreLE5R_h31, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [hF, hR]
  simp only [Challenge.gateSlots_append]
  omega

theorem core450Cut_h31_counts :
    toffoliCount core450FC_h31 = 3183 ∧ measurementCount core450FC_h31 = 1777 ∧
    toffoliCount core450RC_h31 = 3192 ∧ measurementCount core450RC_h31 = 1749 := by
  have ho := TailB2.core450Cut_counts
  have he5o := TailB2.coreE5_counts
  have he5n := coreE5_h31_counts
  have hl4 := leaveE4_h31_counts_rel
  rw [show E4_h31.e4 = e4 from rfl] at hl4
  have hs_o := TailB2.core450_split
  have hs_n := core450_h31_split
  have hF_o : toffoliCount TailB2.core450FC = toffoliCount TailB2.coreLE4FC.flatten + toffoliCount TailB2.coreE5F ∧
      measurementCount TailB2.core450FC = measurementCount TailB2.coreLE4FC.flatten + measurementCount TailB2.coreE5F := by
    rw [hs_o.2.1]; exact ⟨toffoliCount_append .., measurementCount_append ..⟩
  have hR_o : toffoliCount TailB2.core450RC = toffoliCount TailB2.coreE5R + toffoliCount TailB2.coreLE4RC.flatten ∧
      measurementCount TailB2.core450RC = measurementCount TailB2.coreE5R + measurementCount TailB2.coreLE4RC.flatten := by
    rw [hs_o.2.2.2]; exact ⟨toffoliCount_append .., measurementCount_append ..⟩
  have hF_n : toffoliCount core450FC_h31 = toffoliCount coreLE4FC_h31.flatten + toffoliCount coreE5F_h31 ∧
      measurementCount core450FC_h31 = measurementCount coreLE4FC_h31.flatten + measurementCount coreE5F_h31 := by
    rw [hs_n.2.1]; exact ⟨toffoliCount_append .., measurementCount_append ..⟩
  have hR_n : toffoliCount core450RC_h31 = toffoliCount coreE5R_h31 + toffoliCount coreLE4RC_h31.flatten ∧
      measurementCount core450RC_h31 = measurementCount coreE5R_h31 + measurementCount coreLE4RC_h31.flatten := by
    rw [hs_n.2.2.2]; exact ⟨toffoliCount_append .., measurementCount_append ..⟩
  have hflat5L : ∀ (f : Program → Nat) (hf : ∀ A B, f (A ++ B) = f A + f B) (a b c d x y : Program) (n : Nat),
      f x + n = f y → f [a, b, c, d, x].flatten + n = f [a, b, c, d, y].flatten := by
    intro f hf a b c d x y n h
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, hf]; omega
  have hflat5F : ∀ (f : Program → Nat) (hf : ∀ A B, f (A ++ B) = f A + f B) (x y b c d g : Program) (n : Nat),
      f x + n = f y → f [x, b, c, d, g].flatten + n = f [y, b, c, d, g].flatten := by
    intro f hf x y b c d g n h
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, hf]; omega
  have hdF1 : coreLE4FC_h31 = [portalC 425, enter15EC e4, routed15E e4 0 1, routed15E e4 1 14, leaveE4_h31] := rfl
  have hdF2 : TailB2.coreLE4FC = [portalC 425, enter15EC e4, routed15E e4 0 1, routed15E e4 1 14, leaveP15E e4] := rfl
  have hdR1 : coreLE4RC_h31 = [leaveInvE4_h31, TickCut15E.unrouted15EHigh e4 1 14, unrouted15E e4 0 1, enterInv15EC e4, portalInvC 425] := rfl
  have hdR2 : TailB2.coreLE4RC = [leaveInvP15E e4, TickCut15E.unrouted15EHigh e4 1 14, unrouted15E e4 0 1, enterInv15EC e4, portalInvC 425] := rfl
  have hL4F : toffoliCount coreLE4FC_h31.flatten + 9 = toffoliCount TailB2.coreLE4FC.flatten ∧
      measurementCount coreLE4FC_h31.flatten + 3 = measurementCount TailB2.coreLE4FC.flatten :=
    ⟨by rw [hdF1, hdF2]; exact hflat5L toffoliCount toffoliCount_append _ _ _ _ _ _ 9 hl4.1,
     by rw [hdF1, hdF2]; exact hflat5L measurementCount measurementCount_append _ _ _ _ _ _ 3 hl4.2.2.1⟩
  have hL4R : toffoliCount coreLE4RC_h31.flatten + 6 = toffoliCount TailB2.coreLE4RC.flatten ∧
      measurementCount coreLE4RC_h31.flatten + 6 = measurementCount TailB2.coreLE4RC.flatten :=
    ⟨by rw [hdR1, hdR2]; exact hflat5F toffoliCount toffoliCount_append _ _ _ _ _ _ 6 hl4.2.1,
     by rw [hdR1, hdR2]; exact hflat5F measurementCount measurementCount_append _ _ _ _ _ _ 6 hl4.2.2.2.1⟩
  rw [ho.1, he5o.1] at hF_o; rw [ho.2.1, he5o.2.1] at hF_o
  rw [ho.2.2.1, he5o.2.2.1] at hR_o; rw [ho.2.2.2, he5o.2.2.2] at hR_o
  rw [he5n.1, he5n.2.1] at hF_n; rw [he5n.2.2.1, he5n.2.2.2] at hR_n
  exact ⟨by clear * - hF_o hF_n hL4F; omega, by clear * - hF_o hF_n hL4F; omega,
    by clear * - hR_o hR_n hL4R; omega, by clear * - hR_o hR_n hL4R; omega⟩

theorem core450X_h31_counts :
    toffoliCount core450FX_h31 = 3175 ∧ measurementCount core450FX_h31 = 1777 ∧
    toffoliCount core450RX_h31 = 3184 ∧ measurementCount core450RX_h31 = 1749 := by
  have hc := core450Cut_h31_counts
  have a1 := coreF450X_h31_cut.tc_eq
  have a2 := coreF450X_h31_cut.mc_eq
  have b1 := coreR450X_h31_cut.tc_eq
  have b2 := coreR450X_h31_cut.mc_eq
  have c1 := coreF450_h31_cut.tc_eq
  have c2 := coreF450_h31_cut.mc_eq
  have d1 := coreR450_h31_cut.tc_eq
  have d2 := coreR450_h31_cut.mc_eq
  have hFX : coreL450FX_h31.flatten = core450FX_h31 := rfl
  have hF : coreL450F_h31.flatten = core450F_h31 := rfl
  have hFC : coreL450FC_h31.flatten = core450FC_h31 := rfl
  have hRX : coreL450RX_h31.flatten = core450RX_h31 := rfl
  have hR : coreL450R_h31.flatten = core450R_h31 := rfl
  have hRC : coreL450RC_h31.flatten = core450RC_h31 := rfl
  rw [hFX, hF] at a1 a2; rw [hRX, hR] at b1 b2; rw [hFC, hF] at c1 c2; rw [hRC, hR] at d1 d2
  exact ⟨by omega, by omega, by omega, by omega⟩

end

theorem core450X_h31_slots_le :
    gateSlots core450FX_h31 ≤ gateSlots core450F_h31 ∧
    gateSlots core450RX_h31 ≤ gateSlots core450R_h31 := by
  have h1 := coreF450X_h31_cut.slots_le
  have h2 := coreR450X_h31_cut.slots_le
  have hFX : coreL450FX_h31.flatten = core450FX_h31 := rfl
  have hF : coreL450F_h31.flatten = core450F_h31 := rfl
  have hRX : coreL450RX_h31.flatten = core450RX_h31 := rfl
  have hR : coreL450R_h31.flatten = core450R_h31 := rfl
  rw [hFX, hF] at h1; rw [hRX, hR] at h2
  exact ⟨h1, h2⟩

/-! ### Scope, physicality, soundness (100% inside `TailB2.coreDomList'`) -/


attribute [local irreducible] wires in
theorem e4_scope_h31 :
    wires coreLE4F_h31.flatten ⊆ TailB1.coreDomList.toFinset ∧
    wires coreLE4R_h31.flatten ⊆ TailB1.coreDomList.toFinset := by
  have ho := TailB2.e4_scope
  have hl := leaveE4_h31_inBox
  have he5B : e5DomList.all e4DomB = true := by decide +kernel
  have hlvF : wires leaveE4_h31 ⊆ TailB1.coreDomList.toFinset := fun q hq =>
    List.mem_toFinset.mpr (e4DomB_mem q (List.all_eq_true.mp he5B q (List.mem_toFinset.mp (hl.1 hq))))
  have hlvR : wires leaveInvE4_h31 ⊆ TailB1.coreDomList.toFinset := fun q hq =>
    List.mem_toFinset.mpr (e4DomB_mem q (List.all_eq_true.mp he5B q (List.mem_toFinset.mp (hl.2 hq))))
  have hfO : TailB2.coreLE4F.flatten =
      Shadow7.portalP 425 ++ (enterP15E e4 ++ (routed15E e4 0 1 ++ (routed15E e4 1 14 ++ leaveP15E e4))) := by
    simp only [TailB2.coreLE4F, List.flatten_cons, List.flatten_nil, List.append_nil]
  have hrO : TailB2.coreLE4R.flatten =
      leaveInvP15E e4 ++ (TickCut15E.unrouted15EHigh e4 1 14 ++ (unrouted15E e4 0 1 ++ (enterInvP15E e4 ++ Shadow7.portalInvP 425))) := by
    simp only [TailB2.coreLE4R, List.flatten_cons, List.flatten_nil, List.append_nil]
  have hfN : coreLE4F_h31.flatten =
      Shadow7.portalP 425 ++ (enterP15E e4 ++ (routed15E e4 0 1 ++ (routed15E e4 1 14 ++ leaveE4_h31))) := by
    simp only [coreLE4F_h31, List.flatten_cons, List.flatten_nil, List.append_nil]
  have hrN : coreLE4R_h31.flatten =
      leaveInvE4_h31 ++ (TickCut15E.unrouted15EHigh e4 1 14 ++ (unrouted15E e4 0 1 ++ (enterInvP15E e4 ++ Shadow7.portalInvP 425))) := by
    simp only [coreLE4R_h31, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [hfO, hrO] at ho; rw [hfN, hrN]
  simp only [wires_append, Finset.union_subset_iff] at ho ⊢
  exact ⟨⟨ho.1.1, ho.1.2.1, ho.1.2.2.1, ho.1.2.2.2.1, hlvF⟩,
    ⟨hlvR, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2.1, ho.2.2.2.2.2⟩⟩

attribute [local irreducible] wires in
theorem coreE5_h31_scope :
    wires coreE5F_h31 ⊆ coreDomList'.toFinset ∧ wires coreE5R_h31 ⊆ coreDomList'.toFinset := by
  have hsc := e5_scope
  have hdomB : e5DomList.all e5DomB = true := by decide +kernel
  have hdom : ∀ q ∈ e5DomList, q ∈ coreDomList' := fun q hq => e5DomB_mem q (List.all_eq_true.mp hdomB q hq)
  have lift : ∀ {P : Program}, wires P ⊆ e5DomList.toFinset → wires P ⊆ coreDomList'.toFinset :=
    fun h q hq => List.mem_toFinset.mpr (hdom q (List.mem_toFinset.mp (h hq)))
  have hAllW : ∀ ops : List GateMirror.Gate,
      ops.all (fun g => g.wires.all e5DomB) = true →
      wires (GateMirror.forward ops) ⊆ coreDomList'.toFinset ∧
      wires (GateMirror.inverse ops) ⊆ coreDomList'.toFinset := by
    intro ops h
    have ha : AllW (fun q => q ∈ coreDomList') ops := fun g hg q hq =>
      e5DomB_mem q (List.all_eq_true.mp (List.all_eq_true.mp h g hg) q hq)
    obtain ⟨hf, hi⟩ := allW_programs ha
    exact ⟨fun q hq => List.mem_toFinset.mpr (hf q hq), fun q hq => List.mem_toFinset.mpr (hi q hq)⟩
  have hpk := hAllW ParkEndpoint450.parkOps450 (by decide +kernel)
  have hp450 := hAllW (Shadow7.portalOps 450) (by (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel))
  have hrawB : ArchiveE5_h31.rawPortsList.all e5DomB = true := by decide +kernel
  have hrawD : ∀ q ∈ ArchiveE5_h31.rawPortsList, q ∈ coreDomList' := fun q hq => e5DomB_mem q (List.all_eq_true.mp hrawB q hq)
  have hcodeB : ArchiveE5_h31.codePortsList.all e5DomB = true := by decide +kernel
  have hcodeD : ∀ q ∈ ArchiveE5_h31.codePortsList, q ∈ coreDomList' := fun q hq => e5DomB_mem q (List.all_eq_true.mp hcodeB q hq)
  have haL : wires (ArchiveE5_h31.archiveLoadE5 true) ⊆ coreDomList'.toFinset := fun q hq =>
    List.mem_toFinset.mpr (hrawD q (List.mem_toFinset.mp (ArchiveE5_h31.load_cover true hq)))
  have haR : wires (ArchiveE5_h31.archiveRestoreE5 true) ⊆ coreDomList'.toFinset := fun q hq =>
    List.mem_toFinset.mpr (hcodeD q (List.mem_toFinset.mp (ArchiveE5_h31.restore_cover true hq)))
  have hF : coreE5F_h31 = enterE5 ++ (routedE5 0 1 ++ (ArchiveE5_h31.archiveLoadE5 true ++
      (routedE5 1 9 ++ (leaveE5 ++ (ParkEndpoint450.parkP450 ++ Shadow7.portalInvP 450))))) := by
    simp only [coreE5F_h31, coreLE5F_h31, List.flatten_cons, List.flatten_nil, List.append_nil]
  have hR : coreE5R_h31 = Shadow7.portalP 450 ++ (ParkEndpoint450.parkInvP450 ++ (leaveInvE5 ++
      (unroutedE5High 1 9 ++ (ArchiveE5_h31.archiveRestoreE5 true ++ (unroutedE5 0 1 ++ enterInvE5))))) := by
    simp only [coreE5R_h31, coreLE5R_h31, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [hF, hR]; simp only [wires_append, Finset.union_subset_iff]
  exact ⟨⟨lift hsc.1, lift (hsc.2.2.1 0 1 (by decide)).1, haL, lift (hsc.2.2.1 1 9 (by decide)).1,
      lift hsc.2.2.2.2.1, hpk.1, hp450.2⟩,
    ⟨hp450.1, hpk.2, lift hsc.2.2.2.2.2, lift hsc.2.2.2.1, haR, lift (hsc.2.2.1 0 1 (by decide)).2,
      lift hsc.2.1⟩⟩

private theorem lift_dom {S : Finset Wire} (h : S ⊆ TailB1.coreDomList.toFinset) :
    S ⊆ coreDomList'.toFinset :=
  fun q hq => List.mem_toFinset.mpr (coreDom_sub q (List.mem_toFinset.mp (h hq)))

attribute [local irreducible] wires in
theorem core450_h31_scope :
    wires core450F_h31 ⊆ coreDomList'.toFinset ∧ wires core450R_h31 ⊆ coreDomList'.toFinset := by
  have hs5 := core450_h31_split
  have h0 := e4_scope_h31
  have h5 := coreE5_h31_scope
  rw [hs5.1, hs5.2.2.1, wires_append, wires_append]
  exact ⟨Finset.union_subset (lift_dom h0.1) h5.1, Finset.union_subset h5.2 (lift_dom h0.2)⟩

attribute [local irreducible] wires in
theorem core450X_h31_scope :
    wires core450FX_h31 ⊆ coreDomList'.toFinset ∧ wires core450RX_h31 ⊆ coreDomList'.toFinset := by
  have h1 := coreF450X_h31_cut.wires_sub
  have h2 := coreR450X_h31_cut.wires_sub
  have hFX : coreL450FX_h31.flatten = core450FX_h31 := rfl
  have hF : coreL450F_h31.flatten = core450F_h31 := rfl
  have hRX : coreL450RX_h31.flatten = core450RX_h31 := rfl
  have hR : coreL450R_h31.flatten = core450R_h31 := rfl
  rw [hFX, hF] at h1; rw [hRX, hR] at h2
  exact ⟨fun q h => core450_h31_scope.1 (h1 h), fun q h => core450_h31_scope.2 (h2 h)⟩

attribute [local irreducible] GatePhysical in
theorem coreE5_h31_phys : GatePhysical coreE5F_h31 ∧ GatePhysical coreE5R_h31 := by
  have he := enterE5_phys
  have hr0 := routedE5_phys 0 1 (by decide)
  have hr1 := routedE5_phys 1 9 (by decide)
  have ht := TickCutE5.tailE5_physical
  have hl := leaveE5_phys
  have ha := ArchiveE5_h31.archiveE5_phys true
  have hp := ParkEndpoint450.park450_phys
  have hpo := Shadow20.MixedWindow450.portal_phys450
  have hF : coreE5F_h31 = enterE5 ++ (routedE5 0 1 ++ (ArchiveE5_h31.archiveLoadE5 true ++
      (routedE5 1 9 ++ (leaveE5 ++ (ParkEndpoint450.parkP450 ++ Shadow7.portalInvP 450))))) := by
    simp only [coreE5F_h31, coreLE5F_h31, List.flatten_cons, List.flatten_nil, List.append_nil]
  have hR : coreE5R_h31 = Shadow7.portalP 450 ++ (ParkEndpoint450.parkInvP450 ++ (leaveInvE5 ++
      (unroutedE5High 1 9 ++ (ArchiveE5_h31.archiveRestoreE5 true ++ (unroutedE5 0 1 ++ enterInvE5))))) := by
    simp only [coreE5R_h31, coreLE5R_h31, List.flatten_cons, List.flatten_nil, List.append_nil]
  rw [hF, hR]
  exact ⟨WindowPhysicalW.appP he.1 (WindowPhysicalW.appP hr0.1 (WindowPhysicalW.appP ha.1
      (WindowPhysicalW.appP hr1.1 (WindowPhysicalW.appP hl.1 (WindowPhysicalW.appP hp.1 hpo.2))))),
    WindowPhysicalW.appP hpo.1 (WindowPhysicalW.appP hp.2 (WindowPhysicalW.appP hl.2
      (WindowPhysicalW.appP ht (WindowPhysicalW.appP ha.2 (WindowPhysicalW.appP hr0.2 he.2)))))⟩

attribute [local irreducible] GatePhysical in
theorem core450_h31_phys : GatePhysical core450F_h31 ∧ GatePhysical core450R_h31 := by
  have hs5 := core450_h31_split
  have h5 := coreE5_h31_phys
  have hp : GatePhysical (Shadow7.portalP 425) ∧ GatePhysical (Shadow7.portalInvP 425) := by
    have hok : (Shadow7.portalOps 425).all GateMirror.proper = true := by decide +kernel
    exact Partial.physical_of_proper (Shadow7.portalOps 425) (fun g hg => List.all_eq_true.mp hok g hg)
  have hF4 : GatePhysical coreLE4F_h31.flatten := by
    simp only [coreLE4F_h31, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact WindowPhysicalW.appP hp.1 (WindowPhysicalW.appP (enter15E_phys e4).1
      (WindowPhysicalW.appP (routed15E_phys e4 0 1 (by decide)).1
        (WindowPhysicalW.appP (routed15E_phys e4 1 14 (by decide)).1 leaveE4_h31_phys.1)))
  have hR4 : GatePhysical coreLE4R_h31.flatten := by
    simp only [coreLE4R_h31, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact WindowPhysicalW.appP leaveE4_h31_phys.2 (WindowPhysicalW.appP (TickCut15E.tail15E_physical e4)
      (WindowPhysicalW.appP (routed15E_phys e4 0 1 (by decide)).2
        (WindowPhysicalW.appP (enter15E_phys e4).2 hp.2)))
  rw [hs5.1, hs5.2.2.1]
  exact ⟨WindowPhysicalW.appP hF4 h5.1, WindowPhysicalW.appP h5.2 hR4⟩

theorem core450X_h31_phys : GatePhysical core450FX_h31 ∧ GatePhysical core450RX_h31 := by
  have h1 := coreF450X_h31_cut.mem
  have h2 := coreR450X_h31_cut.mem
  have hFX : coreL450FX_h31.flatten = core450FX_h31 := rfl
  have hF : coreL450F_h31.flatten = core450F_h31 := rfl
  have hRX : coreL450RX_h31.flatten = core450RX_h31 := rfl
  have hR : coreL450R_h31.flatten = core450R_h31 := rfl
  rw [hFX, hF] at h1; rw [hRX, hR] at h2
  exact ⟨fun i h => core450_h31_phys.1 i (h1 i h), fun i h => core450_h31_phys.2 i (h2 i h)⟩


end ECDSAAdd.Entrant.StairPacket.TailB2_h31
end Merge_W2A_TailB2

-- ===== MERGED W2A_TailB3 =====
section Merge_W2A_TailB3
namespace ECDSAAdd.Entrant.StairPacket.TailB3_h31

open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Arithmetic.MappedCompressed ECDSAAdd.Challenge
open ECDSAAdd.Entrant.StairPacket
open ECDSAAdd.Entrant.StairPacket.Shadow15End
open ECDSAAdd.Entrant.StairPacket.Shadow15End.E4_h31 hiding e4
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow425
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedFredCut425
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow450_h31
open ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut_h31
open ECDSAAdd.Entrant.StairPacket.Shadow10End_h31
open ECDSAAdd.Entrant.StairPacket.TailB2_h31
open ECDSAAdd.Entrant.StairPacket.TailB3

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def coreL450FY_h31 : List Program :=
  [dropCtl 440 (portalC 425), dropCtl 440 (enter15EC e4), routed15E e4 0 1, routed15E e4 1 14] ++
  newF45_h31 ++
  [ArchiveE5_h31.archiveLoadE5 true, routedE5 1 9, leaveE5C_h31, ParkEndpoint450.parkP450, portalInvC 450]

def coreL450RY_h31 : List Program :=
  [portalC 450, ParkEndpoint450.parkInvP450, unleaveE5C_h31, unroutedE5High 1 9,
   ArchiveE5_h31.archiveRestoreE5 true] ++
  newR45_h31 ++
  [TickCut15E.unrouted15EHigh e4 1 14, unrouted15E e4 0 1,
   dropCtl 440 (enterInv15EC e4), dropCtl 440 (portalInvC 425)]

def core450FY_h31 : Program := coreL450FY_h31.flatten
def core450RY_h31 : Program := coreL450RY_h31.flatten

def tailF_h31 : Program :=
  ArchiveE5_h31.archiveLoadE5 true ++ (routedE5 1 9 ++ (leaveE5C_h31 ++
    (ParkEndpoint450.parkP450 ++ portalInvC 450)))
def restFX_h31 : Program := TailB3.midF ++ ((leaveE4C_h31 ++ (enterE5C ++ routedE5 0 1)) ++ tailF_h31)
def restFY_h31 : Program := TailB3.midF ++ (newF45_h31.flatten ++ tailF_h31)

def headR_h31 : Program :=
  portalC 450 ++ (ParkEndpoint450.parkInvP450 ++ (unleaveE5C_h31 ++
    (unroutedE5High 1 9 ++ ArchiveE5_h31.archiveRestoreE5 true)))
def preRX_h31 : Program := headR_h31 ++ (((unroutedE5 0 1 ++ enterInvE5C) ++ unleaveE4C_h31) ++ midR)
def preRY_h31 : Program := headR_h31 ++ (newR45_h31.flatten ++ midR)

theorem FX_h31_split : core450FX_h31 = portalC 425 ++ (enter15EC e4 ++ restFX_h31) := by
  simp only [core450FX_h31, coreL450FX_h31, restFX_h31, TailB3.midF, tailF_h31,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

theorem FY_h31_split : core450FY_h31 = dropCtl 440 (portalC 425) ++ (dropCtl 440 (enter15EC e4) ++ restFY_h31) := by
  simp only [core450FY_h31, coreL450FY_h31, restFY_h31, TailB3.midF, tailF_h31,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

theorem RX_h31_split : core450RX_h31 = preRX_h31 ++ (enterInv15EC e4 ++ portalInvC 425) := by
  simp only [core450RX_h31, coreL450RX_h31, preRX_h31, headR_h31, midR,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

theorem RY_h31_split : core450RY_h31 = preRY_h31 ++ (dropCtl 440 (enterInv15EC e4) ++ dropCtl 440 (portalInvC 425)) := by
  simp only [core450RY_h31, coreL450RY_h31, preRY_h31, headR_h31, midR,
    List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

theorem seamF_h31_rel : Shadow20.MergeCut.Rel 7 newF45_h31.flatten (leaveE4C_h31 ++ (enterE5C ++ routedE5 0 1)) := by
  have h1 := edge45F_h31
  have h2 := (Shadow20.MergeCut.Rel.refl leaveE4C_h31).app pairFE5_h31
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h1
  exact (h1.trans h2).cast (by norm_num)

theorem seamR_h31_rel : Shadow20.MergeCut.Rel 7 newR45_h31.flatten ((unroutedE5 0 1 ++ enterInvE5C) ++ unleaveE4C_h31) := by
  have h1 := edge45R_h31
  have h2 := pairRE5_h31.app (Shadow20.MergeCut.Rel.refl unleaveE4C_h31)
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at h1
  rw [List.append_assoc uE5_h31] at h2
  exact (h1.trans h2).cast (by norm_num)

theorem restF_h31_rel : Shadow20.MergeCut.Rel 7 restFY_h31 restFX_h31 := by
  unfold restFY_h31 restFX_h31
  exact ((Shadow20.MergeCut.Rel.refl TailB3.midF).app (seamF_h31_rel.app (Shadow20.MergeCut.Rel.refl tailF_h31))).cast (by norm_num)

theorem preR_h31_rel : Shadow20.MergeCut.Rel 7 preRY_h31 preRX_h31 := by
  unfold preRY_h31 preRX_h31
  exact ((Shadow20.MergeCut.Rel.refl headR_h31).app (seamR_h31_rel.app (Shadow20.MergeCut.Rel.refl midR))).cast (by norm_num)

theorem core450Y_h31_counts_rel :
    toffoliCount core450FY_h31 + 46 = toffoliCount core450FX_h31 ∧
    measurementCount core450FY_h31 = measurementCount core450FX_h31 ∧
    toffoliCount core450RY_h31 + 45 = toffoliCount core450RX_h31 ∧
    measurementCount core450RY_h31 = measurementCount core450RX_h31 := by
  have t1 := restF_h31_rel.tc_eq
  have m1 := restF_h31_rel.mc_eq
  have t2 := preR_h31_rel.tc_eq
  have m2 := preR_h31_rel.mc_eq
  obtain ⟨d1, d2⟩ := dead_counts
  rw [FY_h31_split, FX_h31_split, RY_h31_split, RX_h31_split]
  simp only [toffoliCount_append, measurementCount_append, measurementCount_dropCtl]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem core450Y_h31_counts :
    toffoliCount core450FY_h31 = 3129 ∧ measurementCount core450FY_h31 = 1777 ∧
    toffoliCount core450RY_h31 = 3139 ∧ measurementCount core450RY_h31 = 1749 := by
  have h := core450Y_h31_counts_rel
  have e := core450X_h31_counts
  omega

attribute [local irreducible] wires in
theorem core450Y_h31_wires_sub :
    wires core450FY_h31 ⊆ wires core450FX_h31 ∧ wires core450RY_h31 ⊆ wires core450RX_h31 := by
  rw [FY_h31_split, FX_h31_split, RY_h31_split, RX_h31_split]
  simp only [wires_append]
  refine ⟨Finset.union_subset_union (wires_sublist (dropCtl_sublist _ _))
      (Finset.union_subset_union (wires_sublist (dropCtl_sublist _ _)) restF_h31_rel.wires_sub),
    Finset.union_subset_union preR_h31_rel.wires_sub
      (Finset.union_subset_union (wires_sublist (dropCtl_sublist _ _)) (wires_sublist (dropCtl_sublist _ _)))⟩

theorem core450Y_h31_scope :
    wires core450FY_h31 ⊆ TailB2.coreDomList'.toFinset ∧
    wires core450RY_h31 ⊆ TailB2.coreDomList'.toFinset :=
  ⟨fun q h => core450X_h31_scope.1 (core450Y_h31_wires_sub.1 h),
   fun q h => core450X_h31_scope.2 (core450Y_h31_wires_sub.2 h)⟩

theorem core450Y_h31_phys : GatePhysical core450FY_h31 ∧ GatePhysical core450RY_h31 := by
  have hF := core450X_h31_phys.1
  have hR := core450X_h31_phys.2
  rw [FX_h31_split] at hF
  rw [RX_h31_split] at hR
  rw [FY_h31_split, RY_h31_split]
  simp only [gatePhysical_append] at hF hR ⊢
  exact ⟨⟨gatePhysical_sublist (dropCtl_sublist _ _) hF.1, gatePhysical_sublist (dropCtl_sublist _ _) hF.2.1,
      restF_h31_rel.phys hF.2.2⟩,
    ⟨preR_h31_rel.phys hR.1, gatePhysical_sublist (dropCtl_sublist _ _) hR.2.1,
      gatePhysical_sublist (dropCtl_sublist _ _) hR.2.2⟩⟩

theorem core450Y_h31_slots_le :
    gateSlots core450FY_h31 ≤ gateSlots core450FX_h31 ∧
    gateSlots core450RY_h31 ≤ gateSlots core450RX_h31 := by
  have a1 := gateSlots_sublist (dropCtl_sublist 440 (portalC 425))
  have a2 := gateSlots_sublist (dropCtl_sublist 440 (enter15EC e4))
  have a3 := gateSlots_sublist (dropCtl_sublist 440 (enterInv15EC e4))
  have a4 := gateSlots_sublist (dropCtl_sublist 440 (portalInvC 425))
  have r1 := restF_h31_rel.slots_le
  have r2 := preR_h31_rel.slots_le
  rw [FY_h31_split, FX_h31_split, RY_h31_split, RX_h31_split]
  simp only [gateSlots_append]
  exact ⟨by omega, by omega⟩

theorem core450Y_h31_runF (m : List Bool) (s : State) (hz : s.basis 440 = false) :
    run core450FY_h31 m s = run core450FX_h31 m s := by
  have hwP := nw440 _ dead_no_write.1
  have hwE := nw440 _ dead_no_write.2.1
  rw [FY_h31_split, FX_h31_split]
  simp only [run_append, measurementCount_dropCtl]
  rw [run_dropCtl 440 (portalC 425) _ s hwP hz, run_dropCtl 440 (enter15EC e4) _ _ hwE
    (by rw [ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.run_basis_of_unwritten 440 _ _ s hwP]; exact hz)]
  exact restF_h31_rel.run_eq _ _

theorem core450Y_h31_runR (m : List Bool) (s : State) (hz : (run core450RX_h31 m s).basis 440 = false) :
    run core450RY_h31 m s = run core450RX_h31 m s := by
  have hwEI := nw440 _ dead_no_write.2.2.1
  have hwPI := nw440 _ dead_no_write.2.2.2
  rw [RX_h31_split] at hz
  rw [RY_h31_split, RX_h31_split]
  simp only [run_append, measurementCount_dropCtl] at hz ⊢
  rw [preR_h31_rel.run_eq, preR_h31_rel.mc_eq]
  rw [ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.run_basis_of_unwritten 440 _ _ _ hwPI, ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.run_basis_of_unwritten 440 _ _ _ hwEI] at hz
  rw [run_dropCtl 440 (enterInv15EC e4) _ _ hwEI hz, run_dropCtl 440 (portalInvC 425) _ _ hwPI
    (by rw [ECDSAAdd.Entrant.OddFullPass.CompareDecoderOdd.run_basis_of_unwritten 440 _ _ _ hwEI]; exact hz)]

theorem core450Y_h31_rename_runF (m : List Bool) (u : State) (hz : u.basis StairPhysicalLayout.zeroWire = false) :
    run (renameProgram TailB2.phiSeg87' core450FY_h31) m u =
      run (renameProgram TailB2.phiSeg87' core450FX_h31) m u :=
  run_rename_congr_pool_at TailB2.phiSeg87' TailB2.coreDomList'.toFinset phiInjS
    core450FY_h31 core450FX_h31 core450Y_h31_scope.1 core450X_h31_scope.1 m u
    (core450Y_h31_runF m (pullState TailB2.phiSeg87' u) (by
      show u.basis (TailB2.phiSeg87' 440) = false; rw [phiSeg87'_440]; exact hz))

theorem core450Y_h31_rename_runR (m : List Bool) (u : State)
    (hz : (run (renameProgram TailB2.phiSeg87' core450RX_h31) m u).basis StairPhysicalLayout.zeroWire = false) :
    run (renameProgram TailB2.phiSeg87' core450RY_h31) m u =
      run (renameProgram TailB2.phiSeg87' core450RX_h31) m u := by
  apply run_rename_congr_pool_at TailB2.phiSeg87' TailB2.coreDomList'.toFinset phiInjS
    core450RY_h31 core450RX_h31 core450Y_h31_scope.2 core450X_h31_scope.2 m u
  apply core450Y_h31_runR
  have r := run_rename_pool TailB2.phiSeg87' TailB2.coreDomList'.toFinset phiInjS core450RX_h31
    core450X_h31_scope.2 m (pullState TailB2.phiSeg87' u) u rfl (fun _ _ => rfl)
  rw [← r.2 440 mem440', phiSeg87'_440]; exact hz

theorem segCore450Y_h31_sound :
    StairPhysicalV3.Sound (renameProgram TailB2.phiSeg87' core450FY_h31) ∧
    StairPhysicalV3.Sound (renameProgram TailB2.phiSeg87' core450RY_h31) := by
  have mk : ∀ P : Program, GatePhysical P → wires P ⊆ TailB2.coreDomList'.toFinset →
      StairPhysicalV3.Sound (renameProgram TailB2.phiSeg87' P) := by
    intro P hp hsub
    refine ⟨gatePhysical_rename_support TailB2.phiSeg87' P (fun a ha b hb eq => phiInjS a (hsub ha) b (hsub hb) eq) hp, ?_⟩
    intro q hq
    rw [renameProgram_support] at hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    exact TailB2.phiSeg87'_indom x (List.mem_toFinset.mp (hsub hx))
  exact ⟨mk _ core450Y_h31_phys.1 core450Y_h31_scope.1, mk _ core450Y_h31_phys.2 core450Y_h31_scope.2⟩

end ECDSAAdd.Entrant.StairPacket.TailB3_h31
end Merge_W2A_TailB3

-- ===== MERGED W2A_WalkSpecA =====
section Merge_W2A_WalkSpecA
namespace ECDSAAdd.Entrant.StairPacket.Shadow20.MixedChain425_h31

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
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedChain425
open ECDSAAdd.Entrant.StairPacket.Shadow15End
open ECDSAAdd.Entrant.StairPacket.Shadow15End.NativeJ15E
open ECDSAAdd.Entrant.StairPacket.Shadow15End.LeaveCut15E
open ECDSAAdd.Entrant.StairPacket.Shadow15End.EnterJ15E (enterP15E enterInvP15E)
open ECDSAAdd.Entrant.StairPacket.Shadow15End.E4_h31 hiding e4
open ECDSAAdd.Entrant.StairPacket.Shadow10End_h31
open ECDSAAdd.Entrant.StairPacket.Shadow10End_h31.NativeJE5 hiding e4
open ECDSAAdd.Entrant.StairPacket.Shadow10End_h31.LeaveCutE5 (crossE5 endpointE5_exit450_at440)
open ECDSAAdd.Entrant.StairPacket.Shadow10Math (flagsE5)
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow450_h31
open ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut_h31
open SkywalkRails

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

attribute [local irreducible] run measurementCount SkywalkNat.step SkywalkTrace.trace
  Shadow7.portalP Shadow7.portalInvP Shadow7.parkP Shadow7.parkInvP
  ParkEndpoint450.parkP450 ParkEndpoint450.parkInvP450 EndTick450.physP EndTick450.physQ
  leaveE4_h31 leaveInvE4_h31 leaveP15E leaveInvP15E leaveE5 leaveInvE5

open private bank86_cells_mem from ECDSAAdd.Submission.Entrant.MainA
open private keep_leave15E keep_cells_15E flags15_eq from ECDSAAdd.Submission.Entrant.MainW3
-- fix_private: keep_savedKey425:public@MainW3 bank_tick_match425:public@MainW3 bank_cells_mem425:public@MainW3 trace_drop_k:public@MainW3 endRaw_phase_gen:public@MainW3 chunk1_checked:public@MainW3 chunk2_checked:public@MainW3 chunk3_checked:public@MainW3 chunk4_checked:public@MainW3 step15E_next_checked:public@MainW3 step15E_e3_to_e4_checked:public@MainW3

private theorem pullState_phase' (f : Wire → Wire) (s : State) : (pullState f s).phase = s.phase := rfl

/-! ### 10-tick admissibility for `Shadow.far 31 10` (`hE5 = 31`) -/

theorem interrupted_row10_h31 (z : SkywalkNat.State) (small : Shadow7.SmallIfFar 31 10 z) (odd : z.v % 2 = 1)
    (G S cross : Bool) (cells : List (Bool × Bool))
    (records : cells = SkywalkTrace.trace 10 (encode G S z.u z.v)) :
    let far := decide (Shadow.far 31 10 z)
    ∃ row < 63145, ∀ q < 23, (StairArchiveRaw.rawCol q).testBit row =
      StairArchiveRaw.rawBit (StairArchiveRaw.read cells) far (far && decide (z.v < z.u)) (far && cross) q := by
  have len : cells.length = 10 := by rw [records, SkywalkTrace.trace_length]
  by_cases f : Shadow.far 31 10 z
  · have h := (Shadow.represented 31 10 z (small f) f).1
    have ch : StairArchiveTrace.chain (decide (z.v < z.u)) (SkywalkTrace.trace 10 (encode G S z.u z.v)) :=
      StairArchiveTrace.signed h G S (by omega) odd
    rw [← records] at ch
    simp only [f, decide_true, Bool.true_and]
    exact StairArchiveRaw.list_member cells len true (decide (z.v < z.u)) cross (fun h => by cases h)
      (fun _ i hi => StairArchiveTrace.chain_bits _ _ ch i (by omega))
  · simp only [f, decide_false, Bool.false_and]
    exact StairArchiveRaw.list_member cells len false false false
      (fun _ => ⟨fun x hx => StairArchiveTrace.legal_signed 10 z G S (by omega) odd x (by rw [← records]; exact hx),
        rfl, rfl⟩)
      (fun h => by cases h)

theorem matched_slice450_h31 (d : Bool) (s mid : State) (m : List Bool)
    (invStep : Program) (step : Program) (hstep : mid = run step m s)
    (tr : NativePack450.Transition450 invStep s mid)
    (past : SkywalkNat.State) (g sign cross : Bool) (odd : past.v % 2 = 1)
    (small : Shadow7.SmallIfFar 31 10 past)
    (hrec : Shadow10End.physicalCellsE5 s = SkywalkTrace.trace 10 (encode g sign past.u past.v))
    (h20 : s.basis (ArchiveBoundary450.rawPorts 20) = decide (Shadow.far 31 10 past))
    (h21 : s.basis (ArchiveBoundary450.rawPorts 21) = (decide (Shadow.far 31 10 past) && decide (past.v < past.u)))
    (h22 : s.basis (ArchiveBoundary450.rawPorts 22) = (decide (Shadow.far 31 10 past) && cross)) :
    let out := run (step ++ Shadow7.exitLoadP 450 d) m s
    let key := StairArchiveRaw.rawBit
      (StairArchiveRaw.read (SkywalkTrace.trace 10 (encode g sign past.u past.v)))
      (decide (Shadow.far 31 10 past))
      (decide (Shadow.far 31 10 past) && decide (past.v < past.u))
      (decide (Shadow.far 31 10 past) && cross)
    out.phase = s.phase ∧ SavedKey key ArchiveBoundary450.codePorts d out ∧
    (∀ n, run (Shadow7.exitRestoreP 450 d ++ invStep) n out = s) ∧
    (∀ k : Fin 157, 16 ≤ k.val → out.basis (ArchiveBoundary450.codePorts k) = false) := by
  let m1 := m.drop (measurementCount step)
  let f := decide (Shadow.far 31 10 past)
  let u := f && decide (past.v < past.u)
  let c := f && cross
  let data := StairArchiveRaw.rawBit (StairArchiveRaw.read (Shadow10End.physicalCellsE5 s)) f u c
  have hraw : ∀ i : Fin 157, i.val < 23 → mid.basis (ArchiveBoundary450.rawPorts i) = data i := by
    intro i hi
    rw [tr.keptBank ⟨i, hi⟩]
    by_cases y : i.val < 20
    · rw [NativePack450.chron450 ⟨i, y⟩]
      exact (NativePack450.native_raw_readE5 s i y).trans (by simp [data, StairArchiveRaw.rawBit, y])
    · have hcases : i = 20 ∨ i = 21 ∨ i = 22 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact h20
      · exact h21
      · exact h22
  have hscr : ∀ i : Fin 157, 23 ≤ i.val → mid.basis (ArchiveBoundary450.rawPorts i) = false := fun i hi => tr.scratch i hi
  obtain ⟨row, lim, matchRow⟩ := interrupted_row10_h31 past small odd g sign cross _ hrec
  have frame0 : Frame ArchiveBoundary450.rawPorts ArchivePortAction.raw row mid :=
    ArchivePortAction.starting_frame ArchiveBoundary450.rawPorts _ row data matchRow hraw hscr
  have hEnc : Encodes (StairArchiveRaw.rawBit
      (StairArchiveRaw.read (SkywalkTrace.trace 10 (encode g sign past.u past.v))) f u c) row := by
    intro q
    have eq : (StairArchiveRaw.rawCol q).testBit row = mid.basis (ArchiveBoundary450.rawPorts ⟨q, by omega⟩) :=
      (congrArg (fun n : Nat => n.testBit row) (ArchivePortAction.io true true ⟨q, by omega⟩).1).trans (frame0 ⟨q, by omega⟩).symm
    rw [eq, hraw ⟨q, by omega⟩ q.isLt]; simp only [data, f, u, c, hrec]
  have spec := select_spec ⟨row, lim, hEnc⟩
  have rf := reframe lim hEnc ArchiveBoundary450.rawPorts _ frame0
  have lr := ArchiveBoundary450.load_run d _ spec.1 mid m1 rf
  dsimp only; simp only [run_append, run_take, ← hstep]
  refine ⟨lr.1.trans tr.phase, ⟨spec.1, spec.2, fun j => lr.2.1 ⟨j.val, by omega⟩⟩, ?_, ?_⟩
  · intro n
    change run invStep _ (run (Shadow7.exitRestoreP 450 d) n (run (Shadow7.exitLoadP 450 d) m1 mid)) = s
    rw [ArchiveBoundary450.roundtrip d _ spec.1 mid m1 n rf, tr.undo]
  · intro k hk
    have hfr := lr.2.1 k
    simp only [ArchivePortAction.endCols, ↓reduceIte] at hfr
    rw [hfr, ECDSAAdd.Entrant.StairPacket.archive_blank _ _ hk, Nat.zero_testBit]

/-! ### Bank 88 key (`key88_h31`, `row88_h31`) and `AtE5_h31` / `AtExit450_h31` -/

def key10_h31 (z : SkywalkNat.State) (cross : Bool) (trace : List (Bool × Bool)) (q : Nat) : Bool :=
  let f := decide (Shadow.far 31 10 z)
  StairArchiveRaw.rawBit (StairArchiveRaw.read trace) f (f && decide (z.v < z.u)) (f && cross) q

noncomputable def key88_h31 (x p : Nat) : Nat → Bool :=
  key10_h31 (unsigned 440 x p) (crossE5 (unsigned 440 x p)) (SkywalkTrace.trace 10 (WideReference.canonical 440 x p))

noncomputable def row88_h31 (x p : Nat) : Nat :=
  select (key88_h31 x p)

def BankKey88_h31 (x p : Nat) (s : State) : Prop :=
  SavedKey (key88_h31 x p) ArchiveBoundary450.codePorts false s

theorem key88_h31_chronology (x p : Nat) (r : Nat) (h : Encodes (key88_h31 x p) r) :
    ArchiveStockRows.Chronology 435 x p r := by
  intro q
  have hq := h ⟨q.val, by omega⟩
  simp only [key88_h31, key10_h31, StairArchiveRaw.rawBit, if_pos q.isLt] at hq
  rw [hq]
  have hd := trace_drop_k 5 10 (WideReference.canonical 435 x p)
  rw [show (5 : Nat) + 10 = 15 from rfl] at hd
  rw [hd]
  have hcan : SkywalkTrace.next^[5] (WideReference.canonical 435 x p) = WideReference.canonical 440 x p := by
    unfold WideReference.canonical
    rw [show (440 : Nat) = 5 + 435 from rfl, Function.iterate_add_apply]
  rw [hcan]

structure AtE5_h31 (x p : Nat) (raw s : State) (g sg pg ps : Bool) : Prop where
  domain : Domain 440 x p raw
  input : InputAt 440 (signedAt 440 x p g sg) raw
  cut : PackedCut EnterJE5.lowerPairs EnterJE5.upperPairs 455 1605 1603 1604
      (PortalValues.negative sg (unsigned 440 x p).u)
      (decide (2 * 2 ^ 41 ≤ (unsigned 440 x p).u + (unsigned 440 x p).v))
      (decide (2 * 2 ^ 41 ≤ (unsigned 440 x p).u + (unsigned 440 x p).v ∧ 2 ^ 31 ≤ (unsigned 440 x p).u))
      (pullState (OB5.sig 439) raw) (eraseSites EnterJE5.pending s)
  hrec : physicalCells15E MixedWindow425.e4 s = SkywalkTrace.trace 15 (signedAt 425 x p pg ps)
  f1606 : s.basis 1606 = decide (Shadow.far 36 15 (unsigned 425 x p))
  f1607 : s.basis 1607 = (decide (Shadow.far 36 15 (unsigned 425 x p)) &&
      StairArchiveTrace.afterFlags (decide ((unsigned 425 x p).v < (unsigned 425 x p).u))
        (List.take 5 (physicalCells15E MixedWindow425.e4 s)))
  f1608 : s.basis 1608 = (decide (Shadow.far 36 15 (unsigned 425 x p)) &&
      HighBankSum.crossBit (TrueMiddle15E.d MixedWindow425.e4 (unsigned 425 x p)))
  pastCanonical : signedAt 425 x p pg ps = WideReference.canonical 425 x p

def ReadyE5_h31 (x p : Nat) (s : State) : Prop :=
  ∃ raw g sg pg ps, AtE5_h31 x p raw s g sg pg ps

structure AtExit450_h31 (x p : Nat) (raw s : State) (g sg pg ps : Bool) : Prop where
  domain : Domain 450 x p raw
  input : InputAt 450 (signedAt 450 x p g sg) raw
  cut : PackedCut Portal450Flag.loPairs Portal450Flag.hiPairs 465 1603 1601 1602
      (PortalValues.negative sg (unsigned 450 x p).u)
      (decide (2 * 2 ^ 39 ≤ (unsigned 450 x p).u + (unsigned 450 x p).v))
      (decide (2 * 2 ^ 39 ≤ (unsigned 450 x p).u + (unsigned 450 x p).v ∧ 2 ^ 24 ≤ (unsigned 450 x p).u))
      (pullState (OB5.sig 449) raw) (eraseSites ParkEndpoint450.src s)
  hrec : physicalCellsE5 s = SkywalkTrace.trace 10 (signedAt 440 x p pg ps)
  f1604 : s.basis 1604 = decide (Shadow.far 31 10 (unsigned 440 x p))
  f1605 : s.basis 1605 = (decide (Shadow.far 31 10 (unsigned 440 x p)) &&
      decide ((unsigned 440 x p).v < (unsigned 440 x p).u))
  f1606 : s.basis 1606 = (decide (Shadow.far 31 10 (unsigned 440 x p)) && crossE5 (unsigned 440 x p))
  pastCanonical : signedAt 440 x p pg ps = WideReference.canonical 440 x p

def ReadyExit450_h31 (x p : Nat) (s : State) : Prop :=
  ∃ raw g sg pg ps, AtExit450_h31 x p raw s g sg pg ps

def mixedFinal450_h31 (x p : Nat) (s : State) : Prop :=
  (∀ b : MixedGeo425.Bank, BankKey425 false x p b s) ∧ BankKey86 x p s ∧ BankKey88_h31 x p s

/-! ### Exit 450 step for `hE5 = 31` -/

theorem exit450_step_spec_h31 (x : Nat) (good : Bounds x p)
    (raw s : State) (g sg pg ps : Bool) (m : List Bool)
    (pre : AtExit450_h31 x p raw s g sg pg ps) :
    let out := run (NativePack450.lastWindow450 false) m s
    out.phase = s.phase ∧
    BankKey88_h31 x p out ∧
    (∀ t, run (NativePack450.lastUnwind450 false) t out = s) ∧
    (∀ k : Fin 157, 16 ≤ k.val → out.basis (ArchiveBoundary450.codePorts k) = false) := by
  have hx : x < 2 ^ 256 := lt_trans good.small good.cap
  have hsm450 : Shadow7.SmallIfFar 24 15 (unsigned 450 x p) :=
    (inputs15E x p 450 hx good.cap (by decide)).1
  have hsm440 : Shadow7.SmallIfFar 31 10 (unsigned 440 x p) :=
    (Shadow10Math.inputs10 x p 440 31 hx good.cap (by decide)).1
  have hodd440 : (unsigned 440 x p).v % 2 = 1 :=
    (SkywalkNat.iter_valid 440 (SkywalkNat.init x p) good.positive good.odd).2.1
  have hinp450 := readInput 450 x p raw g sg pre.input
  obtain ⟨ref, hstage, hsame⟩ := WideReference.leaves_reference 450 x p (by decide) false raw pre.domain
  have hempty : ∀ q ∈ ParkEndpoint450.dst, s.basis q = false :=
    ParkEndpoint450.empty_from_cut450 raw s _ _ _ pre.cut (by
      have hcd := ParkEndpoint450.clear_dest false x p ref hstage
      have hbd : ∀ w ∈ ParkEndpoint450.dst, 450 + 16 < OB5.sig 449 w ∧ OB5.sig 449 w < 1044 := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      intro q hq
      have hdom_eq : (pullState (OB5.sig 449) raw).basis q = (pullState (OB5.sig 449) ref).basis q :=
        hsame.2 _ (WideReference.outside_between (hbd q hq).1 (hbd q hq).2)
      exact hdom_eq.trans (hcd q hq))
  let m1 := m.drop (measurementCount ParkEndpoint450.parkP450)
  let m2 := m1.drop (measurementCount (Shadow7.portalInvP 450))
  have hrel := ParkEndpoint450.parked_release (unsigned 450 x p) hsm450 raw s m m1 g sg hinp450 pre.cut hempty
  let st := ParkEndpoint450.stash s (pullState (OB5.sig 449) raw)
  have hst_ph : st.phase = s.phase := by
    have hp := pre.cut.phase
    have hpe : (eraseSites ParkEndpoint450.src s).phase = s.phase := by simp [eraseSites]
    exact hp.symm.trans hpe
  have htr : NativePack450.Transition450 EndTick450.physQ st (run EndTick450.physP m2 st) :=
    NativePack450.observe_tick450 false x good.nonzero good.small raw ref s
      (fun q hq => hsame.2 q (fun e => WideReference.away (by decide) e (List.mem_toFinset.mp hq)))
      hstage (WideReference.future_history (le_refl 450) (by decide) pre.domain)
      (WideReference.domain_carry (by decide) pre.domain _ (by decide) (by decide))
      (fun k hk => WideReference.incoming_free_B 450 x p (by decide) raw pre.domain (790 + k.val)
        (by omega) (by have := k.isLt; omega)
        (of_decide_eq_true (List.all_eq_true.mp relB_450_hosts k (List.mem_finRange k)) hk)) m2
  have hpc := ParkEndpoint450.past_cells450 raw s _ _ _ pre.cut
  have htag := ParkEndpoint450.tag_address s (pullState (OB5.sig 449) raw)
  have hr20 : ArchiveBoundary450.rawPorts 20 = 849 := by decide
  have hr21 : ArchiveBoundary450.rawPorts 21 = 850 := by decide
  have hr22 : ArchiveBoundary450.rawPorts 22 = 851 := by decide
  have hcells_eq : Shadow10End.physicalCellsE5 st = physicalCellsE5 st := rfl
  have hms := matched_slice450_h31 false st _ m2 EndTick450.physQ EndTick450.physP rfl
    htr (unsigned 440 x p) pg ps (crossE5 (unsigned 440 x p))
    hodd440 hsm440 (hpc.trans pre.hrec)
    (by rw [hr20]; exact htag.1.trans pre.f1604)
    (by rw [hr21]; exact htag.2.1.trans pre.f1605)
    (by rw [hr22]; exact htag.2.2.trans pre.f1606)
  have hrun : run (NativePack450.lastWindow450 false) m s = run (NativePack450.endSlice450 false) m2 st := by
    simp only [NativePack450.lastWindow450, run_append, run_take, m1, m2, hrel.1, st]
  dsimp only; rw [hrun]
  refine ⟨hms.1.trans hst_ph, ?_, ?_, hms.2.2.2⟩
  · unfold BankKey88_h31 key88_h31 key10_h31
    have hcan := pre.pastCanonical; unfold signedAt at hcan
    have hkey := hms.2.1; rw [hcan] at hkey
    exact hkey
  · intro t
    simp only [NativePack450.lastUnwind450, run_append, run_take]
    unfold NativePack450.endUndo450 NativePack450.endSlice450
    rw [hms.2.2.1 _]; dsimp only [st]; rw [← hrel.1]
    exact hrel.2 _ _

private theorem chunk8_450_h31_checked (x : Nat) (good : Bounds x p) :
    Checked
      ([ParkEndpoint450.parkP450, Shadow7.portalInvP 450, EndTick450.physP, Shadow7.exitLoadP 450 false]).flatten
      ([Shadow7.exitRestoreP 450 false, EndTick450.physQ, Shadow7.portalP 450, ParkEndpoint450.parkInvP450]).flatten
      (fun s => ReadyExit450_h31 x p s ∧ (∀ b : MixedGeo425.Bank, BankKey425 false x p b s) ∧ BankKey86 x p s)
      (mixedFinal450_h31 x p) := by
  rw [← NativePack450.lastWindow450_list, ← NativePack450.lastUnwind450_list]
  intro s m ⟨⟨raw, g, sg, pg, ps, pre⟩, hs, h86⟩
  have e := exit450_step_spec_h31 x good raw s g sg pg ps m pre
  refine ⟨e.1, ⟨fun b => ?_, ?_, e.2.1⟩, e.2.2.1⟩
  · exact keep_savedKey425 (hs b) (fun q hq =>
      keep_cells_exit450 (MixedGeo425.endTick b) (bank_tick_match425 b).2.2.2.2.1
        (by have := (bank_tick_match425 b).2.2.2.2.2; omega) q (bank_cells_mem425 b q hq) s m)
  · exact keep_savedKey425 h86 (fun q hq =>
      keep_cells_exit450 440 (by decide) (le_refl 440) q (bank86_cells_mem q hq) s m)

/-! ### e4 step (`leaveE4_h31`) and e5 step (`Shadow10End_h31`) -/

private theorem keep_leaveE4_h31 (t : Nat) (ht0 : 60 ≤ t) (ht1 : t ≤ 425) (q : Wire)
    (hq : q ∈ cellsRestoreP t) (s : State) (m : List Bool) :
    (run leaveE4_h31 m s).basis q = s.basis q := by
  have c := MixedChain425.cells_rangeG440 t (by omega) q hq
  have ha : a015E sE4 = 493 ∧ b015E sE4 = 823 ∧ bTopP sE4 = 873 := by decide
  rcases c with c | c | c
  · exact leaveE4_h31_keeps q (by unfold leaveBox15E; rw [ha.1, ha.2.1, ha.2.2]; simp only [sE4, Wire] at *; omega) m s
  · exact leaveE4_h31_keeps q (by unfold leaveBox15E; rw [ha.1, ha.2.1, ha.2.2]; simp only [sE4, Wire] at *; omega) m s
  · exact leaveE4_h31_keeps_mirror q (by simp only [sE4, Wire] at *; omega) m s

attribute [local irreducible] nextWindow15E nextUnwind15E in
private theorem step15E_e4_h31_checked (x : Nat) (good : Bounds x p) :
    Checked (nextWindow15E MixedWindow425.e4 false ++ leaveE4_h31)
      (leaveInvE4_h31 ++ nextUnwind15E MixedWindow425.e4 false)
      (fun s => Ready15E MixedWindow425.e4 false x p s ∧ SavedBefore425 false x p 21 s)
      (fun s => ReadyE5_h31 x p s ∧ ∀ b : MixedGeo425.Bank, BankKey425 false x p b s) := by
  intro s m ⟨⟨raw, g, sg, pg, ps, pre⟩, hs⟩
  have nums := actualNumbers15E MixedWindow425.e4 x p good
  have hist := pulled_history15E MixedWindow425.e4 pre.domain
  have inp := readInput 425 x p raw g sg pre.input
  let T := Shadow.reduced (sb15E 425) 15 (unsigned 425 x p)
  let Z := encode g sg T.u T.v
  have to' : T.v % 2 = 1 := shadow_odd_shadow7 (sb15E 425) (unsigned 425 x p) nums.farSmall nums.odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum g sg _ _ (by omega)
  have ready := EnterJ15E.ready_pending_at MixedWindow425.e4 raw s (unsigned 425 x p) g sg m nums.farSmall pre.cut inp hist
  have scr := scratch_raw_clean15E MixedWindow425.e4 false raw s m x p good pre.domain _ _ _ Z parity ready.2.1 pre.cut
  have prevOdd : (unsigned 410 x p).v % 2 = 1 := (actualNumbers15E MixedWindow425.e3 x p good).odd
  have prevSm : PrevSmall15E MixedWindow425.e4 (unsigned 410 x p) := (actualNumbers15E MixedWindow425.e3 x p good).farSmall
  have ep := endpointE4_h31 false x p good raw s m
    (m.drop (measurementCount (nextWindow15E MixedWindow425.e4 false)))
    pre.domain g sg pre.cut inp scr (unsigned 410 x p) pg ps (prevCross15E MixedWindow425.e4 x p) prevOdd prevSm pre.facts
  have carried := WideReference20.stepInput15 425 15 (sb15E 425) x p (by decide) (by decide)
    good raw (run (nextWindow15E MixedWindow425.e4 false) m s) g sg pre.domain pre.input nums.farSmall
  have canon := unique_input pre.input (fixed_input 425 x p (by decide) good raw pre.domain)
  have hph : (run (nextWindow15E MixedWindow425.e4 false ++ leaveE4_h31) m s).phase = s.phase := by
    rw [run_append, run_take]
    have cph := ep.1.phase; rw [eraseSites_phase, pullState_phase'] at cph
    have hcp := pre.cut.phase; rw [eraseSites_phase, pullState_phase'] at hcp
    have eph := endRaw_phase_gen 425 15 15 x p (by decide) good raw (run (nextWindow15E MixedWindow425.e4 false) m s) pre.domain
    exact cph.trans (eph.trans hcp.symm)
  refine ⟨hph, ⟨?_, ?_⟩, ?_⟩
  · rw [run_append, run_take]
    exact ⟨WideReference20.endRaw 425 15 15 raw (run (nextWindow15E MixedWindow425.e4 false) m s),
      (LeaveJ7.Admission.flags (unsigned 425 x p) g sg).1,
      (LeaveJ7.Admission.flags (unsigned 425 x p) g sg).2, g, sg,
      ⟨carried.1, by rw [flags15_eq]; exact carried.2, ep.1, ep.2.1, ep.2.2.1, ep.2.2.2.1, ep.2.2.2.2.1, canon⟩⟩
  · intro b; rw [run_append, run_take]
    by_cases h21 : b.val = 21
    · have hbeq : b = ⟨21, by decide⟩ := Fin.ext h21; subst hbeq
      have hrec := selected_receipt15E MixedWindow425.e4 false x p good raw s g sg pg ps m pre
      have hpeq : ∀ i : Fin 16, ArchiveBoundary425.codePorts ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ =
          prevCodePorts15E MixedWindow425.e4 ⟨i.val, Nat.lt_trans i.isLt (by decide)⟩ := by
        (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
      have hbk : BankKey425 false x p ⟨21, by decide⟩ (run (nextWindow15E MixedWindow425.e4 false) m s) := by
        have transport : ∀ {k : Nat → Bool} {ps ps' : Ports} {d : Bool} {t : State},
            (∀ i : Fin 16, ps' ⟨i.val, by omega⟩ = ps ⟨i.val, by omega⟩) → SavedKey k ps d t → SavedKey k ps' d t := by
          intro k ps ps' d t h hs; exact ⟨hs.1, hs.2.1, fun i => by rw [h i]; exact hs.2.2 i⟩
        exact transport (fun i => (show MixedGeo425.bankPorts ArchiveBoundary425.codePorts ⟨21, by decide⟩ ⟨i.val, by omega⟩ =
            ArchiveBoundary425.codePorts ⟨i.val, by omega⟩ from rfl).trans (hpeq i)) hrec
      exact keep_savedKey425 hbk (fun q hq => keep_leaveE4_h31 425 (by decide) (le_refl 425) q (bank_cells_mem425 ⟨21, by decide⟩ q hq) _ _)
    · have hlt : b.val < 21 := by have := b.isLt; omega
      have hend : MixedGeo425.endTick b + 15 ≤ 425 := by
        have h : ∀ k' : MixedGeo425.Bank, k'.val < 21 → MixedGeo425.endTick k' + 15 ≤ 425 := by decide +kernel
        exact h b hlt
      exact keep_savedKey425 (hs b hlt) (fun q hq => by
        have hst4 : start15E MixedWindow425.e4 = 425 := rfl
        have hk' := keep_cells_15E MixedWindow425.e4 false (MixedGeo425.endTick b) (bank_tick_match425 b).2.2.2.2.1 hend q (bank_cells_mem425 b q hq) s m
        rw [run_append, run_take, keep_leave15E MixedWindow425.e4 (MixedGeo425.endTick b)
          (bank_tick_match425 b).2.2.2.2.1 (by omega) q (bank_cells_mem425 b q hq)] at hk'
        exact (keep_leaveE4_h31 (MixedGeo425.endTick b) (bank_tick_match425 b).2.2.2.2.1 (by omega) q
          (bank_cells_mem425 b q hq) _ _).trans hk')
  · intro t
    rw [run_append, run_take, run_append, run_take]
    exact (congrArg (run (nextUnwind15E MixedWindow425.e4 false) _) (ep.2.2.2.2.2.1 t)).trans (ep.2.2.2.2.2.2 _)

private theorem chronE5_h31 :
    ∀ i : Fin 20, ArchiveE5_h31.rawPorts ⟨i, by omega⟩ = nativeRawPort15E MixedWindow425.e4 i := by
  decide +kernel

private theorem flag_ports_h31 :
    ArchiveE5_h31.rawPorts 20 = 1606 ∧ ArchiveE5_h31.rawPorts 21 = 1607 ∧ ArchiveE5_h31.rawPorts 22 = 1608 := by
  decide

private theorem bank86_cells_h31 :
    ∀ i : Fin 16, ArchiveE5_h31.codePorts ⟨i.val, by omega⟩ = ArchiveBoundary440.codePorts ⟨i.val, by omega⟩ := by
  decide +kernel

private theorem bankE5_codes_h31 :
    ∀ i : Fin 16, ArchiveE5_h31.codePorts ⟨i.val, by omega⟩ ∈ cellsRestoreP 440 := by
  (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)

private theorem bankE5_cells_mem_h31 (q : Wire)
    (hq : q ∈ ArchiveWindowPreserve.bank ArchiveE5_h31.codePorts) : q ∈ cellsRestoreP 440 := by
  simp only [ArchiveWindowPreserve.bank, List.mem_map, List.mem_finRange, true_and] at hq
  obtain ⟨i, rfl⟩ := hq
  exact bankE5_codes_h31 i

private theorem atE5_h31_past (x p : Nat) (raw s : State) (g sg pg ps : Bool) (pre : AtE5_h31 x p raw s g sg pg ps) :
    PastFacts15E MixedWindow425.e4 ArchiveE5_h31.rawPorts (unsigned 425 x p) pg ps
      (HighBankSum.crossBit (TrueMiddle15E.d MixedWindow425.e4 (unsigned 425 x p))) s := by
  have hf := flag_ports_h31
  have h36 : sb15E (start15E MixedWindow425.e4) = 36 := by decide
  exact ⟨pre.hrec, by rw [hf.1, h36]; exact pre.f1606, by rw [hf.2.1, h36]; exact pre.f1607, by rw [hf.2.2, h36]; exact pre.f1608⟩

private theorem bankKey86_of_e5_h31 (x p : Nat) (s : State)
    (h : SavedKey (key86 x p) ArchiveE5_h31.codePorts false s) : BankKey86 x p s := by
  refine ⟨h.1, h.2.1, fun i => ?_⟩
  have e := bank86_cells_h31 i
  have k := h.2.2 i
  rw [e] at k; exact k

private theorem far41_iff (z : SkywalkNat.State) : Shadow.far 31 10 z ↔ 2 * 2 ^ 41 ≤ z.u + z.v := by
  show 2 ≤ (z.u + z.v) / 2 ^ (31 + 10) ↔ 2 * 2 ^ 41 ≤ z.u + z.v
  exact Nat.le_div_iff_mul_le (Nat.two_pow_pos _)

private theorem entryCut_of_atE5_h31 {x p : Nat} {raw s : State} {g sg pg ps : Bool}
    (pre : AtE5_h31 x p raw s g sg pg ps) :
    PackedCut EnterJE5.lowerPairs EnterJE5.upperPairs EnterJE5.gate EnterJE5.flagN EnterJE5.flagF EnterJE5.flagU
      (PortalValues.negative sg (unsigned 440 x p).u)
      (decide (Shadow.far 31 10 (unsigned 440 x p)))
      (decide (Shadow.far 31 10 (unsigned 440 x p) ∧ 2 ^ 31 ≤ (unsigned 440 x p).u))
      (pullState EnterJE5.pull raw) (eraseSites EnterJE5.pending s) := by
  have h1 : decide (Shadow.far 31 10 (unsigned 440 x p)) =
      decide (2 * 2 ^ 41 ≤ (unsigned 440 x p).u + (unsigned 440 x p).v) :=
    decide_eq_decide.mpr (far41_iff _)
  have h2 : decide (Shadow.far 31 10 (unsigned 440 x p) ∧ 2 ^ 31 ≤ (unsigned 440 x p).u) =
      decide (2 * 2 ^ 41 ≤ (unsigned 440 x p).u + (unsigned 440 x p).v ∧ 2 ^ 31 ≤ (unsigned 440 x p).u) :=
    decide_eq_decide.mpr (and_congr (far41_iff _) Iff.rfl)
  rw [h1, h2]; exact pre.cut

attribute [local irreducible] nextWindowE5 windowE5 withArchiveE5 bodyE5 in
theorem selected_receiptE5_h31 (d : Bool) (x p : Nat) (good : Bounds x p)
    (raw s : State) (g sg pg ps : Bool) (m : List Bool)
    (pre : AtE5_h31 x p raw s g sg pg ps) :
    SavedKey (key86 x p) ArchiveE5_h31.codePorts d (run (nextWindowE5 d) m s) := by
  have hx : x < 2 ^ 256 := lt_trans good.small good.cap
  have small440 : Shadow7.SmallIfFar 31 10 (unsigned 440 x p) :=
    (Shadow10Math.inputs10 x p 440 31 hx good.cap (by decide)).1
  have odd440 : (unsigned 440 x p).v % 2 = 1 :=
    (SkywalkNat.iter_valid 440 (SkywalkNat.init x p) good.positive good.odd).2.1
  have hist := pulled_historyE5 pre.domain
  have inp := readInput 440 x p raw g sg pre.input
  let preS := run enterE5 m s
  let tape := m.drop (measurementCount enterE5)
  let T := Shadow.reduced 31 10 (unsigned 440 x p)
  let Z := encode g sg T.u T.v
  have to' : T.v % 2 = 1 := Shadow10Math.shadow_odd10 31 (unsigned 440 x p) small440 odd440
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum g sg _ _ (by omega)
  have cutE := entryCut_of_atE5_h31 pre
  have ready := EnterJE5.ready_pending_at raw s (unsigned 440 x p) g sg m small440 cutE inp hist
  have scr := scratch_raw_cleanE5 d raw s m x p good pre.domain _ _ _ Z parity ready.2.1 cutE
  have hold := bank_keptE5 d s m tape (tape.drop (measurementCount (routedE5 0 1))) Z parity ready.2.1
  have prevOdd : (unsigned 425 x p).v % 2 = 1 := (actualNumbers15E MixedWindow425.e4 x p good).odd
  have prevSm : PrevSmallE5 (unsigned 425 x p) := (actualNumbers15E MixedWindow425.e4 x p good).farSmall
  have prior := atE5_h31_past x p raw s g sg pg ps pre
  obtain ⟨_, row, limit, frame⟩ := admitsE5 d s m tape (tape.drop (measurementCount (routedE5 0 1)))
    Z parity ready.2.1 scr (unsigned 425 x p) pg ps _ prevOdd prevSm prior
  have hEnc : Encodes (key86 x p) row := by
    have all := frame_key15E MixedWindow425.e4 ArchiveE5_h31.rawPorts chronE5_h31 row
      (unsigned 425 x p) pg ps _ s _ prior hold frame
    have hcanon := pre.pastCanonical; simp only [signedAt] at hcanon
    dsimp only at all; rw [hcanon] at all
    exact all
  have spec := select_spec ⟨row, limit, hEnc⟩
  have rf := reframe limit hEnc ArchiveE5_h31.rawPorts _ frame
  have final := (ArchiveE5_h31.archive_run d _ spec.1 _
    ((tape.drop (measurementCount (routedE5 0 1))).drop (measurementCount (packProgE5 d))) rf).2.1
  have runEq : run (nextWindowE5 d) m s = run (bodyE5 (withArchiveE5 d)) tape preS := by
    simp only [nextWindowE5, windowE5, run_append, run_take, preS, tape]
  rw [runEq]
  refine ⟨spec.1, spec.2, ?_⟩
  have hkeep := bodyE5_keeps (withArchiveE5 d) ArchiveE5_h31.codePorts d (select (key86 x p)) preS tape
    (fun i => old_clearE5 (by decide) (codesOldE5.1 i))
  have hcf : Frame ArchiveE5_h31.codePorts (code d) (select (key86 x p))
      (run (withArchiveE5 d) (tape.drop (measurementCount (routedE5 0 1))) (run (routedE5 0 1) tape preS)) := by
    rw [withArchiveE5]
    exact from_append (prop := Frame ArchiveE5_h31.codePorts (code d) (select (key86 x p))) final
  exact hkeep hcf

attribute [local irreducible] nextWindowE5 nextUnwindE5 in
private theorem stepE5_h31_checked (x : Nat) (good : Bounds x p) :
    Checked (nextWindowE5 false ++ leaveE5) (leaveInvE5 ++ nextUnwindE5 false)
      (fun s => ReadyE5_h31 x p s ∧ ∀ b : MixedGeo425.Bank, BankKey425 false x p b s)
      (fun s => ReadyExit450_h31 x p s ∧ (∀ b : MixedGeo425.Bank, BankKey425 false x p b s) ∧ BankKey86 x p s) := by
  intro s m ⟨⟨raw, g, sg, pg, ps, pre⟩, hs⟩
  have hx : x < 2 ^ 256 := lt_trans good.small good.cap
  have small440 : Shadow7.SmallIfFar 31 10 (unsigned 440 x p) :=
    (Shadow10Math.inputs10 x p 440 31 hx good.cap (by decide)).1
  have odd440 : (unsigned 440 x p).v % 2 = 1 :=
    (SkywalkNat.iter_valid 440 (SkywalkNat.init x p) good.positive good.odd).2.1
  have hist := pulled_historyE5 pre.domain
  have inp := readInput 440 x p raw g sg pre.input
  let T := Shadow.reduced 31 10 (unsigned 440 x p)
  let Z := encode g sg T.u T.v
  have to' : T.v % 2 = 1 := Shadow10Math.shadow_odd10 31 (unsigned 440 x p) small440 odd440
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum g sg _ _ (by omega)
  have cutE := entryCut_of_atE5_h31 pre
  have ready := EnterJE5.ready_pending_at raw s (unsigned 440 x p) g sg m small440 cutE inp hist
  have scr := scratch_raw_cleanE5 false raw s m x p good pre.domain _ _ _ Z parity ready.2.1 cutE
  have prevOdd : (unsigned 425 x p).v % 2 = 1 := (actualNumbers15E MixedWindow425.e4 x p good).odd
  have prevSm : PrevSmallE5 (unsigned 425 x p) := (actualNumbers15E MixedWindow425.e4 x p good).farSmall
  have prior := atE5_h31_past x p raw s g sg pg ps pre
  have ep := endpointE5_exit450_at440 false x p good raw s m (m.drop (measurementCount (nextWindowE5 false)))
    pre.domain g sg pre.cut inp scr (unsigned 425 x p) pg ps _ prevOdd prevSm prior
  have carried := WideReference20.stepInput10 440 15 x p (by decide) (by decide)
    good raw (run (nextWindowE5 false) m s) g sg pre.domain pre.input
  have canon := unique_input pre.input (fixed_input 440 x p (by decide) good raw pre.domain)
  have hph : (run (nextWindowE5 false ++ leaveE5) m s).phase = s.phase := by
    rw [run_append, run_take]
    have cph := ep.1.phase; rw [eraseSites_phase, pullState_phase'] at cph
    have hcp := pre.cut.phase; rw [eraseSites_phase, pullState_phase'] at hcp
    have eph := endRaw_phase_gen 440 15 10 x p (by decide) good raw (run (nextWindowE5 false) m s) pre.domain
    exact cph.trans (eph.trans hcp.symm)
  have rec86 := selected_receiptE5_h31 false x p good raw s g sg pg ps m pre
  refine ⟨hph, ⟨?_, fun b => ?_, ?_⟩, ?_⟩
  · rw [run_append, run_take]
    exact ⟨WideReference20.endRaw 440 15 10 raw (run (nextWindowE5 false) m s),
      (flagsE5 (unsigned 440 x p) g sg).1, (flagsE5 (unsigned 440 x p) g sg).2, g, sg,
      ⟨carried.1, carried.2, ep.1, ep.2.1, ep.2.2.1, ep.2.2.2.1, ep.2.2.2.2.1, canon⟩⟩
  · have hend : MixedGeo425.endTick b + 15 ≤ 440 := by
      have h := (bank_tick_match425 b).2.2.2.2.2; omega
    exact keep_savedKey425 (hs b) (fun q hq =>
      keep_cells_E5 false (MixedGeo425.endTick b) (bank_tick_match425 b).2.2.2.2.1 hend q
        (bank_cells_mem425 b q hq) s m)
  · rw [run_append, run_take]
    have k86 : SavedKey (key86 x p) ArchiveE5_h31.codePorts false
        (run leaveE5 (m.drop (measurementCount (nextWindowE5 false))) (run (nextWindowE5 false) m s)) := by
      refine ⟨rec86.1, rec86.2.1, ArchiveWindowPreserve.keep rec86.2.2 (fun q hq => ?_)⟩
      exact keep_leaveE5 440 (by decide) (le_refl 440) q (bankE5_cells_mem_h31 q hq) _ _
    exact bankKey86_of_e5_h31 x p _ k86
  · intro t
    rw [run_append, run_take, run_append, run_take]
    exact (congrArg (run (nextUnwindE5 false) _) (ep.2.2.2.2.2.1 t)).trans (ep.2.2.2.2.2.2 _)

/-! ### Full strong chain (`strong450_h31` & `strong450MP_h31`) -/

attribute [local irreducible] enterP15E enterInvP15E routed15E unrouted15E TickCut15E.unrouted15EHigh
  enterE5 enterInvE5 routedE5 unroutedE5 unroutedE5High
  ArchiveE5_h31.archiveLoadE5 ArchiveE5_h31.archiveRestoreE5
  MixedWindow.packW MixedWindow.unpackW
  MixedWindow.block15F MixedWindow425.block20FRed MixedWindow425.block20RRed
  leave150To20Red leaveInv150To20Red CRTBarrel.leave CRTBarrel.unleave
  Shadow7.enterP Shadow7.enterInvP Shadow7.routed Shadow7.unrouted
  Shadow7.archiveLoadP Shadow7.archiveRestoreP Shadow7.exitLoadP Shadow7.exitRestoreP
  TickCut.Hosted.unroutedHigh archiveLoadP20 archiveRestoreP20 archiveLoadP15E archiveRestoreP15E in
theorem strong450_h31 (x : Nat) (good : Bounds x p) (raw : State) (m : List Bool)
    (stage : Rolling1588.Integer.Stage base false x p 45 raw.basis) :
    let start0 := pullState (OB5.sig 44) raw
    let out := run forward450_h31 m start0
    out.phase = raw.phase ∧
    mixedFinal450_h31 x p out ∧
    ∀ n, run reverse450_h31 n out = start0 := by
  have c56 := composition (step15E_next_checked false x good ⟨0, by decide⟩ MixedWindow425.e1 rfl)
    (composition (step15E_next_checked false x good ⟨1, by decide⟩ MixedWindow425.e2 rfl)
    (composition (step15E_next_checked false x good ⟨2, by decide⟩ MixedWindow425.e3 rfl)
    (composition (step15E_e3_to_e4_checked x good)
    (composition (step15E_e4_h31_checked x good)
      (stepE5_h31_checked x good)))))
  have all := composition (chunk1_checked false x good)
    (composition (chunk2_checked false x good)
    (composition (chunk3_checked false x good)
    (composition (chunk4_checked false x good)
    (composition c56 (chunk8_450_h31_checked x good)))))
  have hf : forward450_h31 =
      ([Shadow7.portalP 45, Shadow7.enterP MixedWindow.j0, Shadow7.routed MixedWindow.j0 0 1,
        MixedWindow.packW false 45 45, Shadow7.routed MixedWindow.j0 1 14, CRTBarrel.leave MixedWindow.j0]).flatten ++
      ((MixedWindow.prefixPairs.flatMap fun p => MixedWindow.block15F false p.1 p.2).flatten ++
      (([Shadow7.enterP MixedWindow.j7, Shadow7.routed MixedWindow.j7 0 1, MixedWindow.packW false 150 140,
        Shadow7.archiveLoadP MixedWindow.j6 false, Shadow7.routed MixedWindow.j7 1 14, leave150To20Red]).flatten ++
      (((List.finRange 10).flatMap (MixedWindow425.block20FRed false)).flatten ++
      ((((nextWindow15E MixedWindow425.e0 false ++ leaveP15E MixedWindow425.e0) ++
         ((nextWindow15E MixedWindow425.e1 false ++ leaveP15E MixedWindow425.e1) ++
          ((nextWindow15E MixedWindow425.e2 false ++ leaveP15E MixedWindow425.e2) ++
           ((nextWindow15E MixedWindow425.e3 false ++ leaveP15E MixedWindow425.e3) ++
            ((nextWindow15E MixedWindow425.e4 false ++ leaveE4_h31) ++
             (nextWindowE5 false ++ leaveE5))))))) ++
       ([ParkEndpoint450.parkP450, Shadow7.portalInvP 450, EndTick450.physP, Shadow7.exitLoadP 450 false]).flatten)))) := by
    simp only [forward450_h31, forwardL450_h31, headF_h31, MixedWindow450.sharedF, blockE4F_h31, blockE5F_h31,
      MixedWindow450.exitF450, MixedWindow425.suffix15EPairs,
      MixedWindow425.block15EF, nextWindow15E, window15E, body15E, withArchive15E, packProg15E, archLoad15E,
      nextWindowE5, windowE5, bodyE5, withArchiveE5, packProgE5, archLoadE5,
      prev15E, MixedWindow425.e0, MixedWindow425.e1, MixedWindow425.e2, MixedWindow425.e3, MixedWindow425.e4,
      show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 0 by decide,
      ↓reduceIte, ↓reduceDIte,
      List.flatMap_cons, List.flatMap_nil, List.flatten_cons, List.flatten_nil, List.flatten_append,
      List.append_nil, List.append_assoc]
  have hr : reverse450_h31 =
      ((((([Shadow7.exitRestoreP 450 false, EndTick450.physQ, Shadow7.portalP 450,
          ParkEndpoint450.parkInvP450]).flatten ++
       (((((leaveInvE5 ++ nextUnwindE5 false) ++
          (leaveInvE4_h31 ++ nextUnwind15E MixedWindow425.e4 false)) ++
          (leaveInvP15E MixedWindow425.e3 ++ nextUnwind15E MixedWindow425.e3 false)) ++
         (leaveInvP15E MixedWindow425.e2 ++ nextUnwind15E MixedWindow425.e2 false)) ++
        (leaveInvP15E MixedWindow425.e1 ++ nextUnwind15E MixedWindow425.e1 false) ++
        (leaveInvP15E MixedWindow425.e0 ++ nextUnwind15E MixedWindow425.e0 false))) ++
       ((List.finRange 10).reverse.flatMap (MixedWindow425.block20RRed false)).flatten) ++
      ([leaveInv150To20Red, TickCut.Hosted.unroutedHigh MixedWindow.j7 1 14, Shadow7.archiveRestoreP MixedWindow.j6 false,
        MixedWindow.unpackW false 150 140, Shadow7.unrouted MixedWindow.j7 0 1, Shadow7.enterInvP MixedWindow.j7]).flatten) ++
      (MixedWindow.prefixPairs.reverse.flatMap fun p => MixedWindow.block15R425 false p.1 p.2).flatten) ++
      ([CRTBarrel.unleave MixedWindow.j0, TickCut.Hosted.unroutedHigh MixedWindow.j0 1 14,
        MixedWindow.unpackW false 45 45, Shadow7.unrouted MixedWindow.j0 0 1,
        Shadow7.enterInvP MixedWindow.j0, Shadow7.portalInvP 45]).flatten := by
    simp only [reverse450_h31, reverseL450_h31, tailR_h31, MixedWindow450.sharedR, blockE4R_h31, blockE5R_h31,
      MixedWindow450.exitR450, MixedWindow425.suffix15EPairs,
      MixedWindow425.block15ER, nextUnwind15E, unwind15E, unbody15E, fromArchive15E, packRev15E, archRestore15E,
      nextUnwindE5, unwindE5, unbodyE5, fromArchiveE5, packRevE5, archRestoreE5,
      prev15E, MixedWindow425.e0, MixedWindow425.e1, MixedWindow425.e2, MixedWindow425.e3, MixedWindow425.e4,
      show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 0 by decide,
      ↓reduceIte, ↓reduceDIte,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.flatMap_cons, List.flatMap_nil, List.flatten_cons, List.flatten_nil, List.flatten_append,
      List.append_nil, List.append_assoc]
  rw [hf, hr]
  exact all (pullState (OB5.sig 44) raw) m ⟨raw, stage, rfl⟩

theorem strong450MP_h31 (x : Nat) (good : Bounds x p) (raw : State) (m : List Bool)
    (stage : Rolling1588.Integer.Stage base false x p 45 raw.basis) :
    let start0 := pullState (OB5.sig 44) raw
    let out := run forward450MP_h31 m start0
    out.phase = raw.phase ∧
    mixedFinal450_h31 x p out ∧
    ∀ n, run reverse450MP_h31 n out = start0 := by
  have h := strong450_h31 x good raw m stage
  rw [← run_eq450P_h31, ← reverse_run_eq450P_h31] at h
  exact h


theorem key88_h31_saved (x : Nat) (good : Bounds x p) :
    row88_h31 x p < 63145 ∧ Encodes (key88_h31 x p) (row88_h31 x p) := by
  obtain ⟨s1, hs1⟩ := StairField2V3LastStage.stage1_exists x good.nonzero good.small
  have hst1 : Rolling1588.Integer.Stage base false x p 1 s1.basis :=
    ⟨s1, hs1, by simp [Rolling1588.Integer.encodePrefix, Rolling1588.Integer.packAfter, History5.packDue, run]⟩
  have h45 := Rolling1588.Integer.regularForward_spec base false base_pool_nodup
    (by intro j _; simp [base]) x p 1 44 good.positive good.nonzero good.odd good.cap
    good.gap good.small good.coprime (by decide) s1 [] hst1
  have hstr := strong450_h31 x good _ [] h45.2
  exact ⟨hstr.2.1.2.2.1, hstr.2.1.2.2.2.1⟩

end ECDSAAdd.Entrant.StairPacket.Shadow20.MixedChain425_h31
end Merge_W2A_WalkSpecA

-- ===== MERGED W2A_WalkSpecB =====
section Merge_W2A_WalkSpecB
namespace ECDSAAdd.Entrant.StairPacket.Shadow20.MixedOrd425_h31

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
open ECDSAAdd.Entrant.StairPacket.Shadow15End
open ECDSAAdd.Entrant.StairPacket.Shadow15End.NativeJ15E
open ECDSAAdd.Entrant.StairPacket.Shadow15End.LeaveCut15E
open ECDSAAdd.Entrant.StairPacket.Shadow15End.EnterJ15E (enterP15E enterInvP15E)
open ECDSAAdd.Entrant.StairPacket.Shadow15End.E4_h31 hiding e4
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedChain425
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedChain425_h31
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedOrd425
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedWindow450_h31
open ECDSAAdd.Entrant.StairPacket.Shadow20.MergeCut_h31
open ECDSAAdd.Entrant.StairPacket.Shadow10End_h31
open SkywalkRails

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

attribute [local irreducible] run measurementCount SkywalkNat.step SkywalkTrace.trace
  ParkEndpoint450.parkP450 ParkEndpoint450.parkInvP450
  EndTick450.physP EndTick450.physQ EndTick450.canonical
  leaveE4_h31 leaveInvE4_h31 leaveP15E leaveInvP15E leaveE5 leaveInvE5

open private Ord15E gSeq440_14 gSeq440_15 gSeq440_bound_e4 gSeq440_bound_425 gSeq440_15_eq gSeq425 bankMask425_cells bankMask425_succ bankHoles425_cells bankHoles425_succ bankHoles425_22_eq groupProg425_cells groupProg425_def_425 groupProg425_singleton extend_step425 carryGen_holes packW_eq_local hist20_inj_local past_span_eq census_mixed425 census_cells440 census_cells430_450 ord_prefix425 ord_150To20_425 ord_chain20_425 ord_15E_next425 ord_15E_e3_to_e4 gSeq425_bounds15E gSeq425_bound_last15E ordinary15E_step holes15E_step flags15_eq_440 archives450_sig_eq pullState_basis425 from ECDSAAdd.Submission.Entrant.MainA
open ECDSAAdd.Entrant.StairPacket.Shadow20.MixedOrd425 (cellMap_local)

/-! ### Ordinary predicates for tightened e4/e5 -/

def OrdE5_h31 (gs : List Nat) (x : Nat) (initial s : State) : Prop :=
  ∃ raw g sg pg ps,
    AtE5_h31 x p raw s g sg pg ps ∧
    Except (bankMask425 22) raw (run (groupProg425 false gs) [] (run (span 45 395) [] initial)) ∧
    ∀ q ∈ bankHoles425 22, raw.basis q = false

def OrdExit450_h31 (gs : List Nat) (x : Nat) (initial s : State) : Prop :=
  ∃ raw g sg pg ps,
    AtExit450_h31 x p raw s g sg pg ps ∧
    Except (bankMask425 22 ++ MixedGeo425.cells10 430) raw
      (run (groupProg425 false gs) [] (run (span 45 405) [] initial)) ∧
    ∀ q ∈ bankHoles425 22 ++ [base (1028 + 432), base (1028 + 434), base (1028 + 437), base (1028 + 439)],
      raw.basis q = false

/-! ### Ordinary e4_h31 step -/

attribute [local irreducible] nextWindow15E in
private theorem ord_15E_e4_h31 (gs : List Nat) (x : Nat) (good : Bounds x p)
    (hgs : ∀ i ∈ gs, 40 + 5 * i + 5 ≤ 410)
    (initial s : State) (m : List Bool) (h : Ord15E MixedWindow425.e4 21 gs false x initial s) :
    OrdE5_h31 (gs ++ groups15E MixedWindow425.e4) x initial
      (run (nextWindow15E MixedWindow425.e4 false ++ leaveE4_h31) m s) := by
  rw [run_append, run_take]
  obtain ⟨raw, g, sg, pg, ps, pre, old, zeros⟩ := h
  have nums := actualNumbers15E MixedWindow425.e4 x p good
  have hist := pulled_history15E MixedWindow425.e4 pre.domain
  have inp := readInput 425 x p raw g sg pre.input
  let T := Shadow.reduced (sb15E 425) 15 (unsigned 425 x p); let Z := encode g sg T.u T.v
  have to' : T.v % 2 = 1 := shadow_odd_shadow7 (sb15E 425) (unsigned 425 x p) nums.farSmall nums.odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum g sg _ _ (by omega)
  have ready := EnterJ15E.ready_pending_at MixedWindow425.e4 raw s (unsigned 425 x p) g sg m nums.farSmall pre.cut inp hist
  have scr := scratch_raw_clean15E MixedWindow425.e4 false raw s m x p good pre.domain _ _ _ Z parity ready.2.1 pre.cut
  have prevOdd : (unsigned 410 x p).v % 2 = 1 := (actualNumbers15E MixedWindow425.e3 x p good).odd
  have prevSm : PrevSmall15E MixedWindow425.e4 (unsigned 410 x p) := (actualNumbers15E MixedWindow425.e3 x p good).farSmall
  have ep := endpointE4_h31 false x p good raw s m (m.drop (measurementCount (nextWindow15E MixedWindow425.e4 false)))
    pre.domain g sg pre.cut inp scr (unsigned 410 x p) pg ps (prevCross15E MixedWindow425.e4 x p) prevOdd prevSm pre.facts
  have carried := WideReference20.stepInput15 425 15 (sb15E 425) x p (by decide) (by decide)
    good raw (run (nextWindow15E MixedWindow425.e4 false) m s) g sg pre.domain pre.input nums.farSmall
  have canon := unique_input pre.input (fixed_input 425 x p (by decide) good raw pre.domain)
  have hend_prev : ∀ b : MixedGeo425.Bank, b.val < 21 → MixedGeo425.endTick b ≤ 410 := by decide +kernel
  refine ⟨WideReference20.endRaw 425 15 15 raw (run (nextWindow15E MixedWindow425.e4 false) m s),
    (LeaveJ7.Admission.flags (unsigned 425 x p) g sg).1, (LeaveJ7.Admission.flags (unsigned 425 x p) g sg).2, g, sg,
    ⟨carried.1, by rw [flags15_eq_440]; exact carried.2, ep.1, ep.2.1, ep.2.2.1, ep.2.2.2.1, ep.2.2.2.2.1, canon⟩, ?_, ?_⟩
  · rw [bankMask425_succ ⟨21, by decide⟩, show MixedGeo425.endTick ⟨21, by decide⟩ = 425 by decide,
      show (395 : Nat) = 425 + 15 - 45 from rfl]
    refine extend_step425 false 425 15 (by decide) (by decide) (bankMask425 21) (MixedGeo425.cells10 415)
      gs (groups15E MixedWindow425.e4) raw initial _ old (ordinary15E_step MixedWindow425.e4 false x good raw s g sg pg ps m pre) ?_ ?_ ?_
    · intro q hq; obtain ⟨r, hr, e⟩ := bankMask425_cells 21 410 hend_prev q hq; exact ⟨r, by omega, e⟩
    · intro q hq; obtain ⟨r, hr, e⟩ := groupProg425_cells false gs 410 hgs q hq; exact ⟨r, by omega, e⟩
    · intro q hq used; obtain ⟨r, hr, e⟩ := bankMask425_cells 21 410 hend_prev q hq
      rw [show groups15E MixedWindow425.e4 = [74] by decide, groupProg425_singleton] at used
      obtain ⟨r', r1, r2, e'⟩ := OrdinaryChainW.encode_cells false 410 q used
      rcases e with rfl | rfl <;> rcases e' with e' | e' <;> simp only [base, Wire] at e' <;> omega
  · rw [bankHoles425_succ ⟨21, by decide⟩, show MixedGeo425.endTick ⟨21, by decide⟩ = 425 by decide]
    intro q hq; rcases List.mem_append.mp hq with hq | hq
    · exact carryGen_holes 425 15 15 (by decide) (by decide) (by decide) (by decide) (bankHoles425 21)
        (fun w hw => by obtain ⟨r, _, hr, rfl⟩ := bankHoles425_cells 21 410 hend_prev w hw; exact ⟨r, by omega, rfl⟩)
        raw _ zeros q hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact holes15E_step MixedWindow425.e4 false x good raw s g sg pg ps m pre _ (Or.inl rfl)
      · exact holes15E_step MixedWindow425.e4 false x good raw s g sg pg ps m pre _ (Or.inr (Or.inl rfl))
      · exact holes15E_step MixedWindow425.e4 false x good raw s g sg pg ps m pre _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact holes15E_step MixedWindow425.e4 false x good raw s g sg pg ps m pre _ (Or.inr (Or.inr (Or.inr rfl)))

/-! ### Ordinary e5_h31 step -/

private theorem histE5_h31_geom : ∀ i : Fin 10,
    OB5.sig 439 (NativeJE5.histE5 i) = History5.historyMap base 425 i ∧
    OB5.sig 449 (NativeJE5.histE5 i) = History5.historyMap base 425 i ∧
    oldRange (sE5 + 1) (windowNetE5 (NativeJE5.histE5 i)) ∧
    NativeJE5.histE5 i ∉ EnterJE5.pending ∧
    NativeJE5.histE5 i ≠ EnterJE5.flagN ∧ NativeJE5.histE5 i ≠ EnterJE5.flagF ∧
    NativeJE5.histE5 i ≠ EnterJE5.flagU ∧
    NativeJE5.histE5 i ∉ RailPair.sites EnterJE5.upperPairs ∧
    NativeJE5.histE5 i ∉ ArchiveE5_h31.rawPortsList ∧
    NativeJE5.histE5 i ∉ EnterJE5.ports ∧
    NativeJE5.FirstFreeE5 (windowNetE5 (NativeJE5.histE5 i)) := by
  decide +kernel

private theorem entryCutE5_of_atE5_h31 {x : Nat} {raw s : State} {g sg pg ps : Bool}
    (pre : AtE5_h31 x p raw s g sg pg ps) :
    NativeJE5.EntryCut raw s (PortalValues.negative sg (unsigned 440 x p).u)
      (decide (Shadow.far 31 10 (unsigned 440 x p)))
      (decide (Shadow.far 31 10 (unsigned 440 x p) ∧ 2 ^ 31 ≤ (unsigned 440 x p).u)) := by
  have hfar : Shadow.far 31 10 (unsigned 440 x p) ↔ 2 * 2 ^ 41 ≤ (unsigned 440 x p).u + (unsigned 440 x p).v := by
    unfold Shadow.far Shadow.high Shadow.limb; exact Nat.le_div_iff_mul_le (by positivity)
  have hd1 : decide (Shadow.far 31 10 (unsigned 440 x p)) =
      decide (2 * 2 ^ 41 ≤ (unsigned 440 x p).u + (unsigned 440 x p).v) := decide_eq_decide.mpr hfar
  have hd2 : decide (Shadow.far 31 10 (unsigned 440 x p) ∧ 2 ^ 31 ≤ (unsigned 440 x p).u) =
      decide (2 * 2 ^ 41 ≤ (unsigned 440 x p).u + (unsigned 440 x p).v ∧ 2 ^ 31 ≤ (unsigned 440 x p).u) :=
    decide_eq_decide.mpr (and_congr hfar Iff.rfl)
  rw [hd1, hd2]; exact pre.cut

private theorem prevPastE5_of_atE5_h31 (x : Nat) (raw s : State) (g sg pg ps : Bool)
    (pre : AtE5_h31 x p raw s g sg pg ps) :
    NativeJE5.PrevPastE5 (unsigned 425 x p) pg ps
      (HighBankSum.crossBit (TrueMiddle15E.d MixedWindow425.e4 (unsigned 425 x p))) s := by
  have h20 : ArchiveE5_h31.rawPorts 20 = 1606 := by decide
  have h21 : ArchiveE5_h31.rawPorts 21 = 1607 := by decide
  have h22 : ArchiveE5_h31.rawPorts 22 = 1608 := by decide
  have h36 : sb15E (start15E MixedWindow425.e4) = 36 := by decide
  have he4 : NativeJE5.e4 = MixedWindow425.e4 := rfl
  exact ⟨pre.hrec, by rw [he4, h20, h36]; exact pre.f1606, by rw [he4, h21, h36]; exact pre.f1607, by rw [he4, h22, h36]; exact pre.f1608⟩

attribute [local irreducible] Shadow.far NativeJE5.nextWindowE5 NativeJE5.windowE5
  NativeJE5.withArchiveE5 NativeJE5.bodyE5 in
private theorem ordinaryE5_h31_step (x : Nat) (good : Bounds x p)
    (raw s : State) (g sg pg ps : Bool) (m : List Bool) (pre : AtE5_h31 x p raw s g sg pg ps) :
    Except (MixedGeo425.cells10 430)
      (WideReference20.endRaw 440 15 10 raw (run (NativeJE5.nextWindowE5 false) m s))
      (run (groupProg425 false [77]) [] (run (span 440 10) [] raw)) := by
  have hs_le : 440 + 10 - 1 ≤ 511 := by decide
  have nums := LeaveCutE5.actualNumbersE5 x p good
  have hist := NativeJE5.pulled_historyE5 pre.domain
  have inp := readInput 440 x p raw g sg pre.input
  have cut := entryCutE5_of_atE5_h31 pre
  let T := Shadow.reduced hE5 10 (unsigned 440 x p); let Z := encode g sg T.u T.v
  have to' : T.v % 2 = 1 := Shadow10Math.shadow_odd10 hE5 (unsigned 440 x p) nums.farSmall nums.odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum g sg _ _ (by omega)
  have ready := EnterJE5.ready_pending_at raw s (unsigned 440 x p) g sg m nums.farSmall cut inp hist
  have runEq : run (NativeJE5.nextWindowE5 false) m s =
      run (NativeJE5.bodyE5 (NativeJE5.withArchiveE5 false)) (m.drop (measurementCount enterE5)) (run enterE5 m s) := by
    simp only [NativeJE5.nextWindowE5, NativeJE5.windowE5, run_append, run_take]
  have hIn (i : Fin 10) : (run (routedE5 0 1) (m.drop (measurementCount enterE5)) (run enterE5 m s)).basis
      (NativeJE5.histE5 i) = raw.basis (History5.historyMap base 425 i) := by
    have g' := histE5_h31_geom i
    rw [NativeJE5.first_preservesE5 Z parity (run enterE5 m s) (m.drop (measurementCount enterE5)) ready.2.1 _
        (NativeJE5.firstFreeE5 g'.2.2.2.2.2.2.2.2.2.2),
      run_preserves_outside enterE5 m s _ (EnterJE5.notWire g'.2.2.2.2.2.2.2.2.2.1)]
    have h3 := cut.unchanged _ g'.2.2.2.2.1 g'.2.2.2.2.2.1 g'.2.2.2.2.2.2.1 g'.2.2.2.2.2.2.2.1
    have e : s.basis (NativeJE5.histE5 i) = (eraseSites EnterJE5.pending s).basis (NativeJE5.histE5 i) := by
      simp [eraseSites, g'.2.2.2.1]
    rw [e, h3]; change raw.basis (OB5.sig 439 _) = _; rw [g'.1]
  intro q hnot
  by_cases hold : q ∈ WideReference20.oldSites 440 15
  · rw [WideReference20.endRaw_inside hs_le _ _ q hold, show (440 + 10 - 1 : Nat) = 449 from rfl]
    obtain ⟨r, r1, r2, er⟩ := WideReference20.old_cell hold
    have hr_lt : r < 430 := by
      by_contra hge; apply hnot
      simp only [MixedGeo425.cells10, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨r, ⟨by omega, by omega⟩, by
        rcases er with e | e; exact Or.inl e; exact Or.inr (by simp only [base, Wire] at e ⊢; omega)⟩
    have hr_base : q = base r ∨ q = base (1028 + r) := by
      rcases er with e | e; exact Or.inl e; exact Or.inr (by simp only [base, Wire] at e ⊢; omega)
    obtain ⟨i, hi⟩ := cellMap_local 425 q ⟨r, by omega, by omega, hr_base⟩
    have g' := histE5_h31_geom i
    have hsig : OB5.sig 449 q = NativeJE5.histE5 i := by
      rw [hi, ← g'.2.1, OB5.sig_invol 449 (by decide)]
    have hdue : History5.packDue 430 = true := by decide
    have hp1 : NativeJE5.packProgE5 false = Rolling1588.codeEncodeAt false NativeJE5.histE5 := by
      exact packW_eq_local 440 430 (by decide) (by decide) hdue false
    have hinj : Function.Injective NativeJE5.histE5 := hist20_inj_local 440 425 (by decide) (by decide)
    have hg1 : groupProg425 false [77] = Rolling1588.encodeAt base false 425 := groupProg425_singleton false 77
    rw [hsig, runEq, NativeJE5.bodyE5, run_append, run_take, run_append, run_take,
      NativeJE5.routeE5_outside 1 9 (by decide) _ (NativeJE5.old_clearE5 (by decide) g'.2.2.1),
      NativeJE5.withArchiveE5, run_append, run_take,
      run_preserves_outside (NativeJE5.archLoadE5 false) _ _ _
        (fun h => g'.2.2.2.2.2.2.2.2.1 (List.mem_toFinset.mp (NativeJE5.prevArch_load_coverE5 false h))),
      hp1, hg1, hi, Rolling1588.encodeAt]
    have hrel := ArchiveOrdinaryFive.stock_relocated false NativeJE5.histE5 (History5.historyMap base 425) hinj
      (History5.historyMap_injective base base_pool_nodup 425 (by decide))
      (run (routedE5 0 1) (m.drop (measurementCount enterE5)) (run enterE5 m s)) (run (span 440 10) [] raw)
      ((m.drop (measurementCount enterE5)).drop (measurementCount (routedE5 0 1))) []
      (fun k => (hIn k).trans (past_span_eq 440 10 425 (by decide) (by decide) raw k)) i
    exact hrel
  · rw [WideReference20.endRaw_outside hs_le _ _ q hold]; symm; apply run_preserves_outside; intro used; apply hold
    rw [groupProg425_singleton] at used
    obtain ⟨r, r1, r2, e⟩ := OrdinaryChainW.encode_cells false _ q used
    simp only [WideReference20.oldSites, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨r, ⟨by omega, by omega⟩, e⟩

attribute [local irreducible] Shadow.far NativeJE5.nextWindowE5 NativeJE5.windowE5
  NativeJE5.withArchiveE5 NativeJE5.bodyE5 in
private theorem holesE5_h31_step (x : Nat) (good : Bounds x p)
    (raw s : State) (g sg pg ps : Bool) (m : List Bool) (pre : AtE5_h31 x p raw s g sg pg ps)
    (r : Nat) (hr : r = 432 ∨ r = 434 ∨ r = 437 ∨ r = 439) :
    (WideReference20.endRaw 440 15 10 raw (run (NativeJE5.nextWindowE5 false) m s)).basis (base (1028 + r)) = false := by
  have hs_le : 440 + 10 - 1 ≤ 511 := by decide
  have nums := LeaveCutE5.actualNumbersE5 x p good
  have hist := NativeJE5.pulled_historyE5 pre.domain
  have inp := readInput 440 x p raw g sg pre.input
  have cut := entryCutE5_of_atE5_h31 pre
  let T := Shadow.reduced hE5 10 (unsigned 440 x p); let Z := encode g sg T.u T.v
  have to' : T.v % 2 = 1 := Shadow10Math.shadow_odd10 hE5 (unsigned 440 x p) nums.farSmall nums.odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum g sg _ _ (by omega)
  have ready := EnterJE5.ready_pending_at raw s (unsigned 440 x p) g sg m nums.farSmall cut inp hist
  have scr := NativeJE5.scratch_raw_cleanE5 false raw s m x p good pre.domain _ _ _ Z parity ready.2.1 cut
  have prevOdd : (unsigned 425 x p).v % 2 = 1 := (actualNumbers15E MixedWindow425.e4 x p good).odd
  have prevSm : NativeJE5.PrevSmallE5 (unsigned 425 x p) := (actualNumbers15E MixedWindow425.e4 x p good).farSmall
  have cl := (NativeJE5.cleared_holesE5 false raw s m (unsigned 440 x p) g sg nums.odd nums.farSmall cut inp hist scr
    (unsigned 425 x p) pg ps _ prevOdd prevSm (prevPastE5_of_atE5_h31 x raw s g sg pg ps pre)).2
  have hmem : base (1028 + r) ∈ WideReference20.oldSites 440 15 := by
    simp only [WideReference20.oldSites, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨r, ⟨by rcases hr with rfl | rfl | rfl | rfl <;> decide, by rcases hr with rfl | rfl | rfl | rfl <;> decide⟩,
      Or.inr rfl⟩
  rw [WideReference20.endRaw_inside hs_le _ _ _ hmem, show (440 + 10 - 1 : Nat) = 449 from rfl]
  have h4 : OB5.sig 449 (base (1028 + 432)) = NativeJE5.fourHolesE5.getD 0 0 ∧
      OB5.sig 449 (base (1028 + 434)) = NativeJE5.fourHolesE5.getD 1 0 ∧
      OB5.sig 449 (base (1028 + 437)) = NativeJE5.fourHolesE5.getD 2 0 ∧
      OB5.sig 449 (base (1028 + 439)) = NativeJE5.fourHolesE5.getD 3 0 := by decide
  rcases hr with rfl | rfl | rfl | rfl
  · rw [h4.1]; exact cl 0
  · rw [h4.2.1]; exact cl 1
  · rw [h4.2.2.1]; exact cl 2
  · rw [h4.2.2.2]; exact cl 3

attribute [local irreducible] NativeJE5.nextWindowE5 in
private theorem ord_e5_h31_last450 (gs : List Nat) (x : Nat) (good : Bounds x p)
    (hgs : ∀ i ∈ gs, 40 + 5 * i + 5 ≤ 425)
    (initial s : State) (m : List Bool) (h : OrdE5_h31 gs x initial s) :
    OrdExit450_h31 (gs ++ [77]) x initial
      (run (NativeJE5.nextWindowE5 false ++ leaveE5) m s) := by
  rw [run_append, run_take]
  obtain ⟨raw, g, sg, pg, ps, pre, old, zeros⟩ := h
  have nums := LeaveCutE5.actualNumbersE5 x p good
  have hist := NativeJE5.pulled_historyE5 pre.domain
  have inp := readInput 440 x p raw g sg pre.input
  have cut := entryCutE5_of_atE5_h31 pre
  let T := Shadow.reduced hE5 10 (unsigned 440 x p); let Z := encode g sg T.u T.v
  have to' : T.v % 2 = 1 := Shadow10Math.shadow_odd10 hE5 (unsigned 440 x p) nums.farSmall nums.odd
  have parity : (Z.a + Z.b) % 2 = 1 := encode_odd_sum g sg _ _ (by omega)
  have ready := EnterJE5.ready_pending_at raw s (unsigned 440 x p) g sg m nums.farSmall cut inp hist
  have scr := NativeJE5.scratch_raw_cleanE5 false raw s m x p good pre.domain _ _ _ Z parity ready.2.1 cut
  have prevOdd : (unsigned 425 x p).v % 2 = 1 := (actualNumbers15E MixedWindow425.e4 x p good).odd
  have prevSm : NativeJE5.PrevSmallE5 (unsigned 425 x p) := (actualNumbers15E MixedWindow425.e4 x p good).farSmall
  have ep := LeaveCutE5.endpointE5_exit450_at440 false x p good raw s m
    (m.drop (measurementCount (NativeJE5.nextWindowE5 false))) pre.domain g sg pre.cut inp scr
    (unsigned 425 x p) pg ps _ prevOdd prevSm (prevPastE5_of_atE5_h31 x raw s g sg pg ps pre)
  rw [show NativeJE5.prevLenE5 = 15 from rfl] at ep
  have carried := WideReference20.stepInput10 440 15 x p (by decide) (by decide)
    good raw (run (NativeJE5.nextWindowE5 false) m s) g sg pre.domain pre.input
  have canon := unique_input pre.input (fixed_input 440 x p (by decide) good raw pre.domain)
  have hend_prev : ∀ b : MixedGeo425.Bank, b.val < 22 → MixedGeo425.endTick b ≤ 425 := by decide +kernel
  refine ⟨WideReference20.endRaw 440 15 10 raw (run (NativeJE5.nextWindowE5 false) m s),
    (Shadow10Math.flagsE5 (unsigned 440 x p) g sg).1, (Shadow10Math.flagsE5 (unsigned 440 x p) g sg).2, g, sg,
    ⟨carried.1, carried.2, ep.1, ep.2.1, ep.2.2.1, ep.2.2.2.1, ep.2.2.2.2.1, canon⟩, ?_, ?_⟩
  · refine extend_step425 false 440 10 (by decide) (by decide) (bankMask425 22) (MixedGeo425.cells10 430)
      gs [77] raw initial _ old (ordinaryE5_h31_step x good raw s g sg pg ps m pre) ?_ ?_ ?_
    · intro q hq; obtain ⟨r, hr, e⟩ := bankMask425_cells 22 425 hend_prev q hq; exact ⟨r, by omega, e⟩
    · intro q hq; obtain ⟨r, hr, e⟩ := groupProg425_cells false gs 425 hgs q hq; exact ⟨r, by omega, e⟩
    · intro q hq used; obtain ⟨r, hr, e⟩ := bankMask425_cells 22 425 hend_prev q hq
      rw [groupProg425_singleton] at used
      obtain ⟨r', r1, r2, e'⟩ := OrdinaryChainW.encode_cells false 425 q used
      rcases e with rfl | rfl <;> rcases e' with e' | e' <;> simp only [base, Wire] at e' <;> omega
  · intro q hq; rcases List.mem_append.mp hq with hq | hq
    · exact carryGen_holes 440 15 10 (by decide) (by decide) (by decide) (by decide) (bankHoles425 22)
        (fun w hw => by obtain ⟨r, _, hr, rfl⟩ := bankHoles425_cells 22 425 hend_prev w hw; exact ⟨r, by omega, rfl⟩)
        raw _ zeros q hq
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact holesE5_h31_step x good raw s g sg pg ps m pre _ (Or.inl rfl)
      · exact holesE5_h31_step x good raw s g sg pg ps m pre _ (Or.inr (Or.inl rfl))
      · exact holesE5_h31_step x good raw s g sg pg ps m pre _ (Or.inr (Or.inr (Or.inl rfl)))
      · exact holesE5_h31_step x good raw s g sg pg ps m pre _ (Or.inr (Or.inr (Or.inr rfl)))

/-! ### Exit 450 direct & `normalized450_h31` / `normalized450MP_h31` -/

private theorem span450_1_eq' (raw : State) :
    run (span 450 1) [] raw = run EndTick450.canonical [] raw := by
  simp [span, EndTick450.canonical, run]

private theorem exit450_h31_direct (x : Nat) (good : Bounds x p) (rawF s : State) (g sg pg ps : Bool) (m : List Bool)
    (pre : AtExit450_h31 x p rawF s g sg pg ps) :
    let out := run (NativePack450.lastWindow450 false) m s
    let baseSt := pullState (OB5.sig 450) (run (span 450 1) [] rawF)
    (∀ q, OB5.sig 450 q ∉ MixedGeo425.cells10 440 → out.basis q = baseSt.basis q) ∧
    (∀ r, r = 442 ∨ r = 444 ∨ r = 447 ∨ r = 449 → out.basis (OB5.sig 450 (base (1028 + r))) = false) := by
  have hx : x < 2 ^ 256 := lt_trans good.small good.cap
  have hsm450 : Shadow7.SmallIfFar 24 15 (unsigned 450 x p) := (inputs15E x p 450 hx good.cap (by decide)).1
  have hinp450 := readInput 450 x p rawF g sg pre.input
  have hspec := exit450_step_spec_h31 x good rawF s g sg pg ps m pre
  obtain ⟨ref, hstage, hsame⟩ := WideReference.leaves_reference 450 x p (by decide) false rawF pre.domain
  have hdst_zero : ∀ q ∈ ParkEndpoint450.dst, (pullState (OB5.sig 449) rawF).basis q = false := by
    have hcd := ParkEndpoint450.clear_dest false x p ref hstage
    have hbd : ∀ w ∈ ParkEndpoint450.dst, 450 + 16 < OB5.sig 449 w ∧ OB5.sig 449 w < 1044 := by
      (open ECDSAAdd.Entrant.WSlimV3 in decide +kernel)
    intro q hq
    have hde : (pullState (OB5.sig 449) rawF).basis q = (pullState (OB5.sig 449) ref).basis q :=
      hsame.2 _ (WideReference.outside_between (hbd q hq).1 (hbd q hq).2)
    exact hde.trans (hcd q hq)
  have hempty : ∀ q ∈ ParkEndpoint450.dst, s.basis q = false :=
    ParkEndpoint450.empty_from_cut450 rawF s _ _ _ pre.cut hdst_zero
  let m1 := m.drop (measurementCount ParkEndpoint450.parkP450)
  let m2 := m1.drop (measurementCount (Shadow7.portalInvP 450))
  let m3 := m2.drop (measurementCount EndTick450.physP)
  have hrel := ParkEndpoint450.parked_release (unsigned 450 x p) hsm450 rawF s m m1 g sg hinp450 pre.cut hempty
  let st := ParkEndpoint450.stash s (pullState (OB5.sig 449) rawF)
  have hpre450 : pullState (OB5.sig 449) rawF = pullState (OB5.sig 450) rawF :=
    OB5.pull_step 450 (by decide) rawF (WideReference.future_history (le_refl 450) (by decide) pre.domain)
      (fun _ => WideReference.domain_carry (by decide) pre.domain _ (by decide) (by decide))
  have hholes : ∀ r, r = 442 ∨ r = 444 ∨ r = 447 ∨ r = 449 →
      (run (NativePack450.lastWindow450 false) m s).basis (OB5.sig 450 (base (1028 + r))) = false := by
    have h4 : OB5.sig 450 (base (1028 + 442)) = ArchiveBoundary450.codePorts ⟨150, by decide⟩ ∧
        OB5.sig 450 (base (1028 + 444)) = ArchiveBoundary450.codePorts ⟨151, by decide⟩ ∧
        OB5.sig 450 (base (1028 + 447)) = ArchiveBoundary450.codePorts ⟨152, by decide⟩ ∧
        OB5.sig 450 (base (1028 + 449)) = ArchiveBoundary450.codePorts ⟨153, by decide⟩ := by decide +kernel
    intro r hr; rcases hr with rfl | rfl | rfl | rfl
    · rw [h4.1]; exact hspec.2.2.2 ⟨150, by decide⟩ (by decide)
    · rw [h4.2.1]; exact hspec.2.2.2 ⟨151, by decide⟩ (by decide)
    · rw [h4.2.2.1]; exact hspec.2.2.2 ⟨152, by decide⟩ (by decide)
    · rw [h4.2.2.2]; exact hspec.2.2.2 ⟨153, by decide⟩ (by decide)
  refine ⟨?_, hholes⟩
  have hraw_ge20 : ∀ q, OB5.sig 450 q ∉ MixedGeo425.cells10 440 → q ∈ ArchiveBoundary450.rawPortsList →
      ∃ k : Fin 157, 16 ≤ k.val ∧ ArchiveBoundary450.codePorts k = q ∧
        (q ∈ ParkEndpoint450.dst ∨ ∃ i : Fin 157, 23 ≤ i.val ∧ ArchiveBoundary450.rawPorts i = q) := by
    have hchk : (List.finRange 157).all (fun i =>
        if 20 ≤ i.val then
          let k : Fin 157 := if h23 : i.val < 23 then ⟨134 + i.val, Nat.add_lt_add_left h23 134⟩ else ⟨i.val - 7, Nat.lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩
          let q := ArchiveBoundary450.rawPorts i
          decide (16 ≤ k.val ∧ ArchiveBoundary450.codePorts k = q ∧ (q ∈ ParkEndpoint450.dst ∨ 23 ≤ i.val))
        else true) = true := by decide +kernel
    have hlt20 : ∀ i : Fin 157, i.val < 20 → OB5.sig 450 (ArchiveBoundary450.rawPorts i) ∈ MixedGeo425.cells10 440 := by
      decide +kernel
    intro q hnot hmem
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hlen : ArchiveBoundary450.rawPortsList.length = 157 := by decide
    have hq_eq : ArchiveBoundary450.rawPorts ⟨idx, hlen ▸ hidx⟩ = ArchiveBoundary450.rawPortsList[idx] := by
      simp [ArchiveBoundary450.rawPorts, List.getD_eq_getElem?_getD, hidx]
    rw [← hq_eq] at hnot ⊢
    have hge : 20 ≤ idx := by by_contra! hlt; exact hnot (hlt20 ⟨idx, hlen ▸ hidx⟩ hlt)
    have hc := List.all_eq_true.mp hchk ⟨idx, hlen ▸ hidx⟩ (List.mem_finRange _)
    simp only [if_pos hge, decide_eq_true_eq] at hc
    obtain ⟨hk16, hkeq, hdst⟩ := hc
    refine ⟨_, hk16, hkeq, ?_⟩
    rcases hdst with hd | h23
    · exact Or.inl hd
    · exact Or.inr ⟨⟨idx, hlen ▸ hidx⟩, h23, rfl⟩
  have hrun : run (NativePack450.lastWindow450 false) m s =
      run (Shadow7.exitLoadP 450 false) m3 (run EndTick450.physP m2 st) := by
    simp only [NativePack450.lastWindow450, NativePack450.endSlice450, run_append, run_take, m1, m2, m3, hrel.1, st]
  have hph := (EndTick450.physical false x good.nonzero good.small rawF ref s
    (fun w hw => hsame.2 w (fun e => WideReference.away (by decide) e (List.mem_toFinset.mp hw)))
    hstage (WideReference.future_history (le_refl 450) (by decide) pre.domain)
    (WideReference.domain_carry (by decide) pre.domain _ (by decide) (by decide)) m2).1
  intro q hnot
  by_cases hraw : q ∈ ArchiveBoundary450.rawPortsList
  · obtain ⟨k, hk16, hkeq, hdst_or_scr⟩ := hraw_ge20 q hnot hraw
    have hlhs : (run (NativePack450.lastWindow450 false) m s).basis q = false := by
      rw [← hkeq]; exact hspec.2.2.2 k hk16
    rw [hlhs]; symm
    simp only [pullState]
    rw [span450_1_eq']
    rcases hdst_or_scr with hdst | ⟨i, hi23, rfl⟩
    · have hne : OB5.sig 450 q ∉ EndTick450.L.wires := EndTick450.spared q hdst
      unfold EndTick450.canonical
      rw [run_preserves_outside _ _ _ _ (fun hit => hne (List.mem_toFinset.mp (W.compactSkywalkTick_support base 450 (by decide) base_pool_nodup hit)))]
      change (pullState (OB5.sig 450) rawF).basis q = false; rw [← hpre450]; exact hdst_zero q hdst
    · have hex := (EndTick450.exposed false x good.nonzero good.small rawF ref s
        (fun w hw => hsame.2 w (fun e => WideReference.away (by decide) e (List.mem_toFinset.mp hw)))
        hstage (WideReference.future_history (le_refl 450) (by decide) pre.domain)
        (WideReference.domain_carry (by decide) pre.domain _ (by decide) (by decide))
        (fun k' hk' => WideReference.incoming_free_B 450 x p (by decide) rawF pre.domain (790 + k'.val)
          (by omega) (by have := k'.isLt; omega)
          (of_decide_eq_true (List.all_eq_true.mp relB_450_hosts k' (List.mem_finRange k')) hk')) m2).2.2 i hi23
      rw [hph] at hex; simp only [ParkEndpoint450.stash, if_neg (EndTick450.scratch_table i hi23).1] at hex
      exact hex
  · have hndst : q ∉ ParkEndpoint450.dst := fun hd => hraw (by
      have : ∀ w ∈ ParkEndpoint450.dst, w ∈ ArchiveBoundary450.rawPortsList := by decide +kernel
      exact this q hd)
    rw [hrun, run_preserves_outside (Shadow7.exitLoadP 450 false) _ _ q
      (fun hit => hraw (List.mem_toFinset.mp (ArchiveBoundary450.load_cover false hit)))]
    rw [span450_1_eq', hph]
    simp only [ParkEndpoint450.stash, if_neg hndst, pullState]

def preExit440_h31 : Program :=
  (([Shadow7.portalP 45, Shadow7.enterP MixedWindow.j0, Shadow7.routed MixedWindow.j0 0 1,
      MixedWindow.packW false 45 45, Shadow7.routed MixedWindow.j0 1 14, CRTBarrel.leave MixedWindow.j0]).flatten ++
    (MixedWindow.prefixPairs.flatMap fun p => MixedWindow.block15F false p.1 p.2).flatten) ++
  (([Shadow7.enterP MixedWindow.j7, Shadow7.routed MixedWindow.j7 0 1, MixedWindow.packW false 150 140,
      Shadow7.archiveLoadP MixedWindow.j6 false, Shadow7.routed MixedWindow.j7 1 14, leave150To20Red]).flatten ++
   (((List.finRange 10).flatMap (MixedWindow425.block20FRed false)).flatten ++
    (([enterP15E MixedWindow425.e0, routed15E MixedWindow425.e0 0 1, MixedWindow.packW false 365 350,
       MixedWindow.packW false 365 355, archiveLoadP20 MixedWindow425.k9 false, routed15E MixedWindow425.e0 1 14,
       leaveP15E MixedWindow425.e0]).flatten ++
     ((MixedWindow425.suffix15EPairs.flatMap fun p => MixedWindow425.block15EF false p.1 p.2).flatten ++
      (blockE4F_h31 false).flatten))))

def preExit450_h31 : Program :=
  preExit440_h31 ++ (NativeJE5.nextWindowE5 false ++ leaveE5)

attribute [local irreducible] enterP15E routed15E enterE5 routedE5 ArchiveE5_h31.archiveLoadE5
  MixedWindow.packW MixedWindow.block15F MixedWindow425.block20FRed
  leave150To20Red CRTBarrel.leave Shadow7.portalP Shadow7.portalInvP Shadow7.enterP Shadow7.routed
  Shadow7.archiveLoadP Shadow7.exitLoadP archiveLoadP20 archiveLoadP15E in
private theorem forward450_h31_eq_preExit :
    forward450_h31 = preExit450_h31 ++ NativePack450.lastWindow450 false := by
  have h2 : (blockE5F_h31 false).flatten = NativeJE5.nextWindowE5 false ++ leaveE5 := by
    simp only [blockE5F_h31, NativeJE5.nextWindowE5, NativeJE5.windowE5,
      NativeJE5.bodyE5, NativeJE5.withArchiveE5, NativeJE5.packProgE5, NativeJE5.archLoadE5,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  have h3 : MixedWindow450.exitF450.flatten = NativePack450.lastWindow450 false := by
    simp only [MixedWindow450.exitF450, NativePack450.lastWindow450, NativePack450.endSlice450,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  simp only [forward450_h31, forwardL450_h31, headF_h31, MixedWindow450.sharedF,
    preExit450_h31, preExit440_h31, List.flatten_append, h2, h3, List.append_assoc]

attribute [local irreducible] enterP15E routed15E MixedWindow.packW archiveLoadP20 archiveLoadP15E in
private theorem ord_preExit440_h31 (x : Nat) (good : Bounds x p) (raw : State) (m : List Bool)
    (stage : Rolling1588.Integer.Stage base false x p 45 raw.basis) :
    OrdE5_h31 gSeq440_15 x raw (run preExit440_h31 m (pullState (OB5.sig 44) raw)) := by
  unfold preExit440_h31
  rw [run_append, run_take]; generalize m.drop _ = m1; have o0 := ord_prefix425 false x good raw m stage; dsimp only at o0; generalize run _ m (pullState (OB5.sig 44) raw) = s0 at o0 ⊢
  rw [run_append, run_take]; generalize m1.drop _ = m2; have o1 := ord_150To20_425 false x good raw s0 m1 o0; dsimp only at o1; generalize run _ m1 s0 = s1 at o1 ⊢
  rw [run_append, run_take]; generalize m2.drop _ = m3; have o2 := ord_chain20_425 false x good raw s1 m2 o1; generalize run _ m2 s1 = s2 at o2 ⊢
  have he0 : [enterP15E MixedWindow425.e0, routed15E MixedWindow425.e0 0 1, MixedWindow.packW false 365 350,
      MixedWindow.packW false 365 355, archiveLoadP20 MixedWindow425.k9 false, routed15E MixedWindow425.e0 1 14,
      leaveP15E MixedWindow425.e0].flatten = nextWindow15E MixedWindow425.e0 false ++ leaveP15E MixedWindow425.e0 := by
    simp only [nextWindow15E, window15E, body15E, withArchive15E, packProg15E, archLoad15E, MixedWindow425.e0,
      ↓reduceIte, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  have hsuf : (MixedWindow425.suffix15EPairs.flatMap fun p => MixedWindow425.block15EF false p.1 p.2).flatten =
      (nextWindow15E MixedWindow425.e1 false ++ leaveP15E MixedWindow425.e1) ++
      ((nextWindow15E MixedWindow425.e2 false ++ leaveP15E MixedWindow425.e2) ++
       (nextWindow15E MixedWindow425.e3 false ++ leaveP15E MixedWindow425.e3)) := by
    simp only [MixedWindow425.suffix15EPairs, MixedWindow425.block15EF,
      nextWindow15E, window15E, body15E, withArchive15E, packProg15E, archLoad15E, prev15E,
      MixedWindow425.e1, MixedWindow425.e2, MixedWindow425.e3,
      show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 0 by decide,
      ↓reduceIte, ↓reduceDIte,
      List.flatMap_cons, List.flatMap_nil, List.flatten_cons, List.flatten_nil, List.flatten_append,
      List.append_nil, List.append_assoc]
  have he4 : (blockE4F_h31 false).flatten = nextWindow15E MixedWindow425.e4 false ++ leaveE4_h31 := by
    simp only [blockE4F_h31, nextWindow15E, window15E, body15E, withArchive15E, packProg15E, archLoad15E, prev15E,
      MixedWindow425.e4, show (4 : Nat) ≠ 0 by decide, ↓reduceIte, ↓reduceDIte,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]
  have hchain : [enterP15E MixedWindow425.e0, routed15E MixedWindow425.e0 0 1, MixedWindow.packW false 365 350,
      MixedWindow.packW false 365 355, archiveLoadP20 MixedWindow425.k9 false, routed15E MixedWindow425.e0 1 14,
      leaveP15E MixedWindow425.e0].flatten ++
      ((MixedWindow425.suffix15EPairs.flatMap fun p => MixedWindow425.block15EF false p.1 p.2).flatten ++
       (blockE4F_h31 false).flatten) =
      (nextWindow15E MixedWindow425.e0 false ++ leaveP15E MixedWindow425.e0) ++
      ((nextWindow15E MixedWindow425.e1 false ++ leaveP15E MixedWindow425.e1) ++
       ((nextWindow15E MixedWindow425.e2 false ++ leaveP15E MixedWindow425.e2) ++
        ((nextWindow15E MixedWindow425.e3 false ++ leaveP15E MixedWindow425.e3) ++
         (nextWindow15E MixedWindow425.e4 false ++ leaveE4_h31)))) := by
    rw [he0, hsuf, he4]
    exact congrArg ((nextWindow15E MixedWindow425.e0 false ++ leaveP15E MixedWindow425.e0) ++ ·)
      (by
        rw [List.append_assoc (nextWindow15E MixedWindow425.e1 false ++ leaveP15E MixedWindow425.e1),
            List.append_assoc (nextWindow15E MixedWindow425.e2 false ++ leaveP15E MixedWindow425.e2)])
  rw [hchain]
  rw [run_append, run_take]; generalize m3.drop _ = m4
  have h1 : Ord15E MixedWindow425.e1 18 (gSeq425 11) false x raw
      (run (nextWindow15E MixedWindow425.e0 false ++ leaveP15E MixedWindow425.e0) m3 s2) :=
    ord_15E_next425 ⟨0, by decide⟩ MixedWindow425.e1 rfl (gSeq425 10) false x good (gSeq425_bounds15E ⟨0, by decide⟩) raw s2 m3 o2
  generalize run (nextWindow15E MixedWindow425.e0 false ++ leaveP15E MixedWindow425.e0) m3 s2 = t1 at h1 ⊢
  rw [run_append, run_take]; generalize m4.drop _ = m5
  have h2 : Ord15E MixedWindow425.e2 19 (gSeq425 12) false x raw
      (run (nextWindow15E MixedWindow425.e1 false ++ leaveP15E MixedWindow425.e1) m4 t1) :=
    ord_15E_next425 ⟨1, by decide⟩ MixedWindow425.e2 rfl (gSeq425 11) false x good (gSeq425_bounds15E ⟨1, by decide⟩) raw t1 m4 h1
  generalize run (nextWindow15E MixedWindow425.e1 false ++ leaveP15E MixedWindow425.e1) m4 t1 = t2 at h2 ⊢
  rw [run_append, run_take]; generalize m5.drop _ = m6
  have h3 : Ord15E MixedWindow425.e3 20 (gSeq425 13) false x raw
      (run (nextWindow15E MixedWindow425.e2 false ++ leaveP15E MixedWindow425.e2) m5 t2) :=
    ord_15E_next425 ⟨2, by decide⟩ MixedWindow425.e3 rfl (gSeq425 12) false x good (gSeq425_bounds15E ⟨2, by decide⟩) raw t2 m5 h2
  generalize run (nextWindow15E MixedWindow425.e2 false ++ leaveP15E MixedWindow425.e2) m5 t2 = t3 at h3 ⊢
  rw [run_append, run_take]; generalize m6.drop _ = m7
  have h4 : Ord15E MixedWindow425.e4 21 gSeq440_14 false x raw
      (run (nextWindow15E MixedWindow425.e3 false ++ leaveP15E MixedWindow425.e3) m6 t3) :=
    ord_15E_e3_to_e4 (gSeq425 13) x good gSeq425_bound_last15E raw t3 m6 h3
  generalize run (nextWindow15E MixedWindow425.e3 false ++ leaveP15E MixedWindow425.e3) m6 t3 = t4 at h4 ⊢
  have hg15 : gSeq440_15 = gSeq440_14 ++ groups15E MixedWindow425.e4 := rfl
  rw [hg15]
  exact ord_15E_e4_h31 gSeq440_14 x good gSeq440_bound_e4 raw t4 m7 h4

private theorem ord_preExit450_h31 (x : Nat) (good : Bounds x p) (raw : State) (m : List Bool)
    (stage : Rolling1588.Integer.Stage base false x p 45 raw.basis) :
    OrdExit450_h31 (gSeq440_15 ++ [77]) x raw (run preExit450_h31 m (pullState (OB5.sig 44) raw)) := by
  unfold preExit450_h31
  rw [run_append, run_take]
  exact ord_e5_h31_last450 gSeq440_15 x good gSeq440_bound_425 raw _ _ (ord_preExit440_h31 x good raw m stage)

attribute [local irreducible] span groupProg425 Rolling1588.encodeAt plain440 plain450 bankMask425 gSeq440_15 in
theorem wiresMixed450_h31 (x : Nat) (good : Bounds x p) (raw : State) (m : List Bool)
    (stage : Rolling1588.Integer.Stage base false x p 45 raw.basis) :
    ∀ q ∉ archives450,
      (run forward450_h31 m (pullState (OB5.sig 44) raw)).basis q =
      (common450 raw).basis q := by
  have o17 := ord_preExit450_h31 x good raw m stage
  rw [forward450_h31_eq_preExit, run_append, run_take]
  generalize run preExit450_h31 m (pullState (OB5.sig 44) raw) = s17 at o17 ⊢
  generalize m.drop (measurementCount preExit450_h31) = m17
  obtain ⟨rawF, gF, sgF, pgF, psF, preF, oldF, zerosF⟩ := o17
  obtain ⟨hdir, hlastH⟩ := exit450_h31_direct x good rawF s17 gF sgF pgF psF m17 preF
  have hend22 : ∀ b' : MixedGeo425.Bank, b'.val < 22 → MixedGeo425.endTick b' ≤ 425 := by decide +kernel
  have hrawNext_ex : Except (bankMask425 22 ++ MixedGeo425.cells10 430) (run (span 450 1) [] rawF)
      (run ordinary450 [] (run (span 45 406) [] raw)) := by
    have oldF' : Except (bankMask425 22 ++ MixedGeo425.cells10 430) rawF
        (run (groupProg425 false (gSeq440_15 ++ [77])) [] (run (span 45 (450 - 45)) [] raw)) := oldF
    have hstep0 : Except [] (run (span 450 1) [] rawF)
        (run (groupProg425 false []) [] (run (span 450 1) [] rawF)) := by
      have hnil : ∀ st : State, run [] [] st = st := fun st => by unfold run; rfl
      intro q _; rw [groupProg425_def_425, show StockGroupsW.batch 45 false [] = [] from rfl, hnil]
    have he := extend_step425 false 450 1 (by decide) (by decide) (bankMask425 22 ++ MixedGeo425.cells10 430) []
      (gSeq440_15 ++ [77]) [] rawF raw (run (span 450 1) [] rawF) oldF' hstep0
      (fun q hq => by
        rcases List.mem_append.mp hq with h | h
        · obtain ⟨r, hr, e⟩ := bankMask425_cells 22 425 hend22 q h; exact ⟨r, by omega, e⟩
        · simp only [MixedGeo425.cells10, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil,
            or_false] at h
          obtain ⟨r, ⟨r1, r2⟩, e⟩ := h; exact ⟨r, by omega, e⟩)
      (fun q hq => by
        obtain ⟨r, hr, e⟩ := groupProg425_cells false (gSeq440_15 ++ [77]) 430
          (fun i hi => by
            rcases List.mem_append.mp hi with h | h
            · have := gSeq440_bound_425 i h; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; subst h; decide) q hq
        exact ⟨r, by omega, e⟩)
      (fun q _ hw => by simp [groupProg425, StockGroupsW.batch, wires] at hw)
    rw [List.append_nil, List.append_nil, show (450 : Nat) + 1 - 45 = 406 from rfl, gSeq440_15_eq] at he
    have hord : ordinary450 = groupProg425 false plain440 := by
      rw [groupProg425_def_425]; simp only [ordinary450, plain450]
    rw [hord]; exact he
  have hzero_old : ∀ w ∈ bankHoles425 22 ++
      [base (1028 + 432), base (1028 + 434), base (1028 + 437), base (1028 + 439)],
      (run (span 450 1) [] rawF).basis w = false := by
    intro w hw
    have hpast : ∃ r, r < 440 ∧ w = base (1028 + r) := by
      rcases List.mem_append.mp hw with h | h
      · obtain ⟨r, _, hr, rfl⟩ := bankHoles425_cells 22 425 hend22 w h; exact ⟨r, by omega, rfl⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl
        · exact ⟨432, by decide, rfl⟩
        · exact ⟨434, by decide, rfl⟩
        · exact ⟨437, by decide, rfl⟩
        · exact ⟨439, by decide, rfl⟩
    obtain ⟨r, hr, rfl⟩ := hpast
    rw [run_preserves_outside (span 450 1) [] rawF _ (pastOffSpan 450 1 _ (by decide) ⟨r, by omega, Or.inr rfl⟩)]
    exact zerosF _ hw
  intro q away
  have away22 : q ∉ MixedGeo425.archives := fun h =>
    away (Finset.mem_union_left _ (Finset.mem_union_left _ (List.mem_toFinset.mpr h)))
  have away86 : q ∉ bank86Cells := fun h => away (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have away88 : q ∉ bank88Cells := fun h => away (Finset.mem_union_right _ h)
  have inv : OB5.sig 450 (OB5.sig 450 q) = q := OB5.sig_invol 450 (by decide) q
  generalize ey : OB5.sig 450 q = y at inv
  have hgoal : (common450 raw).basis q =
      (eraseSites holes450 (run ordinary450 [] (run (span 45 406) [] raw))).basis y := by
    rw [← ey, common450, pullState_basis425]
  rw [hgoal]
  by_cases hole : y ∈ holes450
  · simp only [eraseSites, if_pos hole]
    rcases List.mem_append.mp hole with h440 | h44x
    · rcases List.mem_append.mp h440 with h22 | h43x
      · rw [← bankHoles425_22_eq] at h22
        have hnot440 : OB5.sig 450 q ∉ MixedGeo425.cells10 440 := by
          rw [ey]; obtain ⟨r, _, hr, rfl⟩ := bankHoles425_cells 22 425 hend22 y h22
          simp only [MixedGeo425.cells10, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
          rintro ⟨r', ⟨r1, r2⟩, e | e⟩ <;> simp only [base, Wire] at e <;> omega
        rw [hdir q hnot440, pullState_basis425, ey]
        exact hzero_old y (List.mem_append_left _ h22)
      · have hnot440 : OB5.sig 450 q ∉ MixedGeo425.cells10 440 := by
          rw [ey]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at h43x
          simp only [MixedGeo425.cells10, List.mem_flatMap, List.mem_range'_1, List.mem_cons, List.not_mem_nil, or_false]
          rintro ⟨r', ⟨r1, r2⟩, e | e⟩ <;> rcases h43x with rfl | rfl | rfl | rfl <;>
            simp only [base, Wire] at e <;> omega
        rw [hdir q hnot440, pullState_basis425, ey]
        exact hzero_old y (List.mem_append_right _ h43x)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h44x
      rw [← inv]
      rcases h44x with rfl | rfl | rfl | rfl
      · exact hlastH 442 (Or.inl rfl)
      · exact hlastH 444 (Or.inr (Or.inl rfl))
      · exact hlastH 447 (Or.inr (Or.inr (Or.inl rfl)))
      · exact hlastH 449 (Or.inr (Or.inr (Or.inr rfl)))
  · simp only [eraseSites, if_neg hole]
    have hnot440 : y ∉ MixedGeo425.cells10 440 := fun hit => by
      rcases census_cells440 y hit with h | h
      · exact hole (List.mem_append_right _ h)
      · rw [inv] at h; exact away88 h
    have hnot430 : y ∉ MixedGeo425.cells10 430 := fun hit => by
      rcases census_cells430_450 y hit with h | h
      · exact hole (List.mem_append_left _ (List.mem_append_right _ h))
      · rw [inv] at h; exact away86 h
    have hfree22 : y ∉ bankMask425 22 := fun hit => by
      rcases census_mixed425 y hit with h | h
      · exact hole (List.mem_append_left _ (List.mem_append_left _ h))
      · have hsig : OB5.sig 450 (OB5.sig 425 y) = y := by
          rw [archives450_sig_eq _ h]; exact OB5.sig_invol 425 (by decide) y
        have heq : q = OB5.sig 425 y :=
          inv.symm.trans ((congrArg (OB5.sig 450) hsig.symm).trans (OB5.sig_invol 450 (by decide) _))
        exact away22 (heq ▸ h)
    rw [hdir q (by rwa [ey]), pullState_basis425, ey]
    exact hrawNext_ex y (fun hm => by
      rcases List.mem_append.mp hm with h | h
      · exact hfree22 h
      · exact hnot430 h)

theorem normalized450_h31 (x : Nat) (good : Bounds x p) (raw : State) (m : List Bool)
    (stage : Rolling1588.Integer.Stage base false x p 45 raw.basis) :
    Same450
      (run forward450_h31 m (pullState (OB5.sig 44) raw))
      (common450 raw) :=
  ⟨(strong450_h31 x good raw m stage).1.trans (common450_phase x good raw stage).symm,
    wiresMixed450_h31 x good raw m stage⟩

theorem normalized450MP_h31 (x : Nat) (good : Bounds x p) (raw : State) (m : List Bool)
    (stage : Rolling1588.Integer.Stage base false x p 45 raw.basis) :
    Same450
      (run forward450MP_h31 m (pullState (OB5.sig 44) raw))
      (common450 raw) := by
  rw [run_eq450P_h31]
  exact normalized450_h31 x good raw m stage

end ECDSAAdd.Entrant.StairPacket.Shadow20.MixedOrd425_h31
end Merge_W2A_WalkSpecB
