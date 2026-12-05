import ECDSAAdd.Challenge.Contract
import ECDSAAdd.Framework.WireRename
import ECDSAAdd.Framework.MeasuredLocality
import ECDSAAdd.Baselines.Normalize

namespace ECDSAAdd.Entrant.PairCarry
open ECDSAAdd Challenge Baselines

def phaseShift (d : Bool) (s : State) : State := ⟨s.phase ^^ d, s.basis⟩
def reset (t : Wire) (s : State) : State := ⟨s.phase, writeBit s.basis t false⟩

private theorem xor_reorder (a b c : Bool) : ((a ^^ b) ^^ c) = ((a ^^ c) ^^ b) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem correct_phaseShift (cs : List Correction) (d : Bool) (s : State) :
    correct cs (phaseShift d s) = phaseShift d (correct cs s) := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | Z q =>
      simp only [correct, phaseShift]
      rw [xor_reorder]
      exact ih ⟨s.phase ^^ s.basis q, s.basis⟩
    | CZ a b =>
      simp only [correct, phaseShift]
      rw [xor_reorder]
      exact ih ⟨s.phase ^^ (s.basis a && s.basis b), s.basis⟩

theorem measure_phaseShift (q : Wire) (c0 c1 : List Correction) (d m : Bool) (s : State) :
    measureAndCorrect q c0 c1 m (phaseShift d s) =
      phaseShift d (measureAndCorrect q c0 c1 m s) := by
  unfold measureAndCorrect
  change correct _ ⟨(s.phase ^^ d) ^^ (m && s.basis q), writeBit s.basis q false⟩ = _
  rw [xor_reorder]
  exact correct_phaseShift (if m then c1 else c0) d
    ⟨s.phase ^^ (m && s.basis q), writeBit s.basis q false⟩

theorem run_phaseShift (p : Program) (m : List Bool) (d : Bool) (s : State) :
    run p m (phaseShift d s) = phaseShift d (run p m s) := by
  induction p generalizing m s with
  | nil => rfl
  | cons i p ih =>
    cases i with
    | X q => simpa only [run, phaseShift] using ih m ⟨s.phase, writeBit s.basis q (!s.basis q)⟩
    | CX a q => simpa only [run, phaseShift] using ih m ⟨s.phase, writeBit s.basis q (s.basis q ^^ s.basis a)⟩
    | CCX a b q => simpa only [run, phaseShift] using ih m ⟨s.phase, writeBit s.basis q (s.basis q ^^ (s.basis a && s.basis b))⟩
    | measureX q c0 c1 =>
      simp only [run]
      rw [measure_phaseShift]
      exact ih m.tail (measureAndCorrect q c0 c1 (m.headD false) s)

theorem run_pad (p : Program) (m : List Bool) (k : Nat) (s : State) :
    run p (m ++ List.replicate k false) s = run p m s := by
  induction p generalizing m k s with
  | nil => rfl
  | cons i p ih =>
    cases i with
    | X _ => exact ih m k _
    | CX _ _ => exact ih m k _
    | CCX _ _ _ => exact ih m k _
    | measureX _ _ _ =>
      cases m with
      | nil =>
        cases k with
        | zero => rfl
        | succ k =>
          simp only [run, List.nil_append, List.replicate_succ, List.headD_cons, List.tail_cons,
            List.headD_nil, List.tail_nil]
          exact ih [] k _
      | cons _ m =>
        simp only [run, List.cons_append, List.headD_cons, List.tail_cons]
        exact ih m k _

theorem run_reset_outside (p : Program) (port : Wire) (hp : port ∉ wires p)
    (m : List Bool) (s : State) :
    run p m (reset port s) = reset port (run p m s) := by
  have h := run_measured_locality p (wires p) (Finset.Subset.refl _)
    (reset port s) s m rfl (by
      intro q hq
      change writeBit s.basis port false q = s.basis q
      exact Function.update_of_ne (show q ≠ port from fun he => hp (he ▸ hq)) _ _)
  apply State.extensionality
  · exact h.1
  · funext q
    by_cases hq : q ∈ wires p
    · change _ = writeBit (run p m s).basis port false q
      rw [show writeBit (run p m s).basis port false q = (run p m s).basis q from
        Function.update_of_ne (show q ≠ port from fun he => hp (he ▸ hq)) _ _]
      exact h.2 q hq
    · rw [run_preserves_outside p m _ q hq]
      change writeBit s.basis port false q = writeBit (run p m s).basis port false q
      by_cases he : q = port
      · subst q; simp [writeBit]
      · simp only [writeBit, Function.update_of_ne he, run_preserves_outside p m s q hq]

def tgtOf : Instr → Wire
  | .X t => t
  | .CX _ t => t
  | .CCX _ _ t => t
  | .measureX t _ _ => t

def writes (p : Program) : List Wire := p.map tgtOf

theorem tgt_mem_wires (i : Instr) : tgtOf i ∈ i.wires := by
  cases i <;> simp [tgtOf, Instr.wires]

theorem writes_sub_wires (p : Program) : ∀ q ∈ writes p, q ∈ wires p := by
  induction p with
  | nil => intro q hq; simp [writes] at hq
  | cons i p ih =>
    intro q hq
    simp only [writes, List.map_cons, List.mem_cons] at hq
    simp only [wires, Finset.mem_union]
    rcases hq with rfl | hq
    · exact Or.inl (tgt_mem_wires i)
    · exact Or.inr (ih q hq)

theorem run_keep (p : Program) (q : Wire) (hq : q ∉ writes p) (m : List Bool) (s : State) :
    (run p m s).basis q = s.basis q := by
  induction p generalizing m s with
  | nil => rfl
  | cons i p ih =>
    simp only [writes, List.map_cons, List.mem_cons, not_or] at hq
    have ih' := ih (by simpa [writes] using hq.2)
    cases i with
    | X t => simp only [run]; rw [ih']; exact Function.update_of_ne (by simpa [tgtOf] using hq.1) _ _
    | CX c t => simp only [run]; rw [ih']; exact Function.update_of_ne (by simpa [tgtOf] using hq.1) _ _
    | CCX a b t => simp only [run]; rw [ih']; exact Function.update_of_ne (by simpa [tgtOf] using hq.1) _ _
    | measureX t c₀ c₁ =>
      simp only [run]; rw [ih', measureAndCorrect, correct_basis]
      exact Function.update_of_ne (by simpa [tgtOf] using hq.1) _ _

def corrWiresList : List Correction → List Wire
  | [] => []
  | .Z t :: cs => t :: corrWiresList cs
  | .CZ a b :: cs => a :: b :: corrWiresList cs

def instrWiresList : Instr → List Wire
  | .X t => [t]
  | .CX c t => [c, t]
  | .CCX a b t => [a, b, t]
  | .measureX t c₀ c₁ => t :: (corrWiresList c₀ ++ corrWiresList c₁)

private theorem corrWiresList_mem (cs : List Correction) (w : Wire) (h : w ∈ correctionWires cs) :
    w ∈ corrWiresList cs := by
  induction cs with
  | nil => simp [correctionWires] at h
  | cons c cs ih =>
    cases c with
    | Z t =>
      simp only [correctionWires, Finset.mem_union, Finset.mem_singleton] at h
      simp only [corrWiresList, List.mem_cons]
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr (ih h)
    | CZ a b =>
      simp only [correctionWires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h
      simp only [corrWiresList, List.mem_cons]
      rcases h with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (ih h))

private theorem instrWiresList_mem (i : Instr) (w : Wire) (h : w ∈ i.wires) : w ∈ instrWiresList i := by
  cases i with
  | X t => simpa [Instr.wires, instrWiresList] using h
  | CX c t => simpa [Instr.wires, instrWiresList] using h
  | CCX a b t => simpa [Instr.wires, instrWiresList] using h
  | measureX t c₀ c₁ =>
    simp only [Instr.wires, Finset.mem_union, Finset.mem_singleton] at h
    simp only [instrWiresList, List.mem_cons, List.mem_append]
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (corrWiresList_mem _ _ h))
    · exact Or.inr (Or.inr (corrWiresList_mem _ _ h))

/-- Decidable linear check that `u` does not appear in `M` and neither `j` nor `b` is written. -/
def midOK (u j b : Wire) (M : Program) : Bool :=
  M.all (fun i => !((instrWiresList i).contains u) && tgtOf i != j && tgtOf i != b)

theorem midOK_sound (u j b : Wire) (M : Program) (h : midOK u j b M = true) :
    u ∉ wires M ∧ j ∉ writes M ∧ b ∉ writes M := by
  simp only [midOK, List.all_eq_true, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
    List.contains_eq_mem, decide_eq_false_iff_not] at h
  refine ⟨?_, ?_, ?_⟩
  · intro hu
    induction M with
    | nil => simp [wires] at hu
    | cons i M ih =>
      simp only [wires, Finset.mem_union] at hu
      rcases hu with hu | hu
      · exact (h i (List.mem_cons_self ..)).1.1 (instrWiresList_mem i u hu)
      · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) hu
  · intro hj
    simp only [writes, List.mem_map] at hj
    obtain ⟨i, hi, e⟩ := hj
    exact (h i hi).1.2 e
  · intro hb
    simp only [writes, List.mem_map] at hb
    obtain ⟨i, hi, e⟩ := hb
    exact (h i hi).2 e


def read (u j b : Wire) : Instr := .measureX u [] [.CZ j b]

theorem commute (u j b : Wire) (uj : u ≠ j) (ub : u ≠ b) (p : Program)
    (safe : u ∉ wires p ∧ j ∉ writes p ∧ b ∉ writes p)
    (s : State) (m : List Bool) (z : Bool) :
    run p m (run [read u j b] [z] s) = run [read u j b] [z] (run p m s) := by
  let kick := fun (st : State) => z && (st.basis u ^^ (st.basis j && st.basis b))
  have eqn (a : State) : run [read u j b] [z] a = phaseShift (kick a) (reset u a) := by
    cases z <;> simp [read, kick, phaseShift, reset, run, measureAndCorrect, correct, writeBit,
      Ne.symm uj, Ne.symm ub]
  have hu : u ∉ writes p := fun hw => safe.1 (writes_sub_wires p _ hw)
  rw [eqn, eqn, run_phaseShift, run_reset_outside p u safe.1]
  simp [kick, run_keep p u hu m s, run_keep p j safe.2.1 m s, run_keep p b safe.2.2 m s]

abbrev Ports := Fin 11 → Wire

def headGates (w : Ports) : Program := [
  .CCX (w 0) (w 1) (w 2), .CCX (w 3) (w 2) (w 4), .CX (w 5) (w 6),
  read (w 5) (w 7) (w 4), .CX (w 4) (w 7), read (w 4) (w 3) (w 2),
  .CX (w 2) (w 3), read (w 2) (w 0) (w 1)]

def late0 (w : Ports) := read (w 3) (w 8) (w 9)
def late1 (w : Ports) := read (w 7) (w 8) (w 10)
def early (w : Ports) : Program := [.measureX (w 3) [] [.CZ (w 0) (w 1), .CZ (w 8) (w 9)]]

def Clean (w : Ports) (s : State) :=
  s.basis (w 2) = false ∧ s.basis (w 4) = false ∧ s.basis (w 5) = false ∧ s.basis (w 7) = false

/-- Only the lower output consumes a measurement bit in the replacement. The
    upper output and the three scratch wires all start and finish clear. -/
theorem local_run (w : Ports) (inj : Function.Injective w) (s : State) (hz : Clean w s) (z : Bool) :
    run (early w) [z] s =
    run (headGates w ++ [late0 w, late1 w]) [false,false,false,z,false] s := by
  obtain ⟨ha,hb,hc,hd⟩ := hz
  cases z <;> apply State.extensionality
  all_goals simp [headGates, early, late0, late1, read, run, measureAndCorrect, correct, writeBit,
    Function.update, inj.eq_iff, ha,hb,hc,hd, Bool.xor_left_comm, Bool.xor_comm]
  all_goals funext q
  all_goals simp only [Function.update_apply]
  all_goals split_ifs <;> simp_all

theorem price (w : Ports) :
    toffoliCount (early w) + 2 = toffoliCount (headGates w ++ [late0 w, late1 w]) ∧
    measurementCount (early w) + 4 = measurementCount (headGates w ++ [late0 w, late1 w]) ∧
    gateSlots (early w) + 12 = gateSlots (headGates w ++ [late0 w, late1 w]) := ⟨rfl,rfl,rfl⟩

theorem run_separate (p q : Program) (a b : List Bool) (s : State) (ha : a.length = measurementCount p) :
    run (p ++ q) (a ++ b) s = run q b (run p a s) := by
  rw [run_append, List.take_left' ha, List.drop_left' ha]


def Middle (w : Ports) (p : Program) :=
  midOK (w 3) (w 8) (w 9) p = true ∧ midOK (w 7) (w 8) (w 10) p = true

theorem moved_run (w : Ports) (inj : Function.Injective w) (p : Program) (safe : Middle w p)
    (s : State) (clean : Clean w s) (z : Bool) (m : List Bool) (hm : m.length = measurementCount p) :
    run (early w ++ p) ([z] ++ m) s =
    run (headGates w ++ (p ++ [late0 w, late1 w])) ([false,false,false] ++ (m ++ [z,false])) s := by
  rw [run_separate _ _ _ _ _ rfl, run_separate _ _ _ _ _ rfl, run_separate _ _ _ _ _ hm,
    local_run w inj s clean z]
  change run p m (run (headGates w ++ [late0 w,late1 w]) ([false,false,false] ++ [z,false]) s) = _
  rw [run_separate _ _ _ _ _ rfl]
  let a := run (headGates w) [false,false,false] s
  change run p m (run [late1 w] [false] (run [late0 w] [z] a)) =
    run [late1 w] [false] (run [late0 w] [z] (run p m a))
  have h0 := commute (w 3) (w 8) (w 9) (inj.ne (by decide)) (inj.ne (by decide)) p
    (midOK_sound _ _ _ _ safe.1) a m z
  have h1 := commute (w 7) (w 8) (w 10) (inj.ne (by decide)) (inj.ne (by decide)) p
    (midOK_sound _ _ _ _ safe.2) (run [late0 w] [z] a) m false
  exact h1.trans (congrArg (run [late1 w] [false]) h0)
theorem transport (w : Ports) (inj : Function.Injective w) (p : Program) (safe : Middle w p)
    (s : State) (hz : Clean w s) (m : List Bool) :
    ∃ tape, run (early w ++ p) m s = run (headGates w ++ (p ++ [late0 w, late1 w])) tape s := by
  let n := measurementCount (early w ++ p)
  let full := m.take n ++ List.replicate (n - m.length) false
  have len : full.length = 1 + measurementCount p := by
    have hn : n = 1 + measurementCount p := measurementCount_append _ _
    simp only [full, List.length_append, List.length_take, List.length_replicate]
    omega
  have same : run (early w ++ p) full s = run (early w ++ p) m s :=
    (run_pad _ _ _ _).trans (run_take ..)
  rw [← same]
  generalize hf : full = tape at len ⊢
  cases tape with
  | nil => simp at len; omega
  | cons z r =>
    have hr : r.length = measurementCount p := by simp only [List.length_cons] at len; omega
    exact ⟨_, moved_run w inj p safe s hz z r hr⟩

theorem transport_prefix (w : Ports) (inj : Function.Injective w) (p pre : Program)
    (safe : Middle w p)
    (zero : ∀ m s, Clean w (run pre m s)) (s : State) (m : List Bool) :
    ∃ tape, run (pre ++ (early w ++ p)) m s =
      run (pre ++ (headGates w ++ (p ++ [late0 w, late1 w]))) tape s := by
  let n := measurementCount pre
  let t := m.take n ++ List.replicate (n - m.length) false
  have len : t.length = measurementCount pre := by
    simp only [t, List.length_append, List.length_take, List.length_replicate]; dsimp [n]; omega
  obtain ⟨r, hr⟩ := transport w inj p safe _ (zero (m.take n) s) (m.drop n)
  refine ⟨t ++ r, ?_⟩
  rw [run_separate _ _ _ _ _ len, run_append]
  change _ = run _ r (run pre (m.take n ++ List.replicate (n - m.length) false) s)
  rwa [run_pad]

structure Reduction (new old : Program) (k : Nat) (measureDrop : Nat := 2 * k)
    (slotDrop : Nat := 6 * k) : Prop where
  sim : ∀ (s : State) (m : List Bool), ∃ m', run new m s = run old m' s
  cov : ∀ i ∈ new, i ∈ old ∨ instructionValid i
  wsub : wires new ⊆ wires old
  tof : toffoliCount new + k = toffoliCount old
  mcount : measurementCount new + measureDrop = measurementCount old
  slots : gateSlots new + slotDrop = gateSlots old

theorem Reduction.refl (p : Program) : Reduction p p 0 where
  sim := fun _ m => ⟨m, rfl⟩
  cov := fun _ hi => Or.inl hi
  wsub := Finset.Subset.refl _
  tof := by omega
  mcount := by omega
  slots := by omega

theorem Reduction.app {a1 a2 b1 b2 : Program} {k1 k2 m1 m2 s1 s2 : Nat}
    (h1 : Reduction a1 a2 k1 m1 s1) (h2 : Reduction b1 b2 k2 m2 s2) :
    Reduction (a1 ++ b1) (a2 ++ b2) (k1 + k2) (m1 + m2) (s1 + s2) where
  sim := fun s m => by
    obtain ⟨mA, eA⟩ := h1.sim s (m.take (measurementCount a1))
    obtain ⟨mB, eB⟩ := h2.sim (run a1 (m.take (measurementCount a1)) s) (m.drop (measurementCount a1))
    let X : List Bool := mA.take (measurementCount a2) ++ List.replicate (measurementCount a2 - mA.length) false
    have hlen : X.length = measurementCount a2 := by
      simp only [X, List.length_append, List.length_take, List.length_replicate]; omega
    refine ⟨X ++ mB, ?_⟩
    rw [run_append, run_append, List.take_left' hlen, List.drop_left' hlen]
    have hX : run a2 X s = run a1 (m.take (measurementCount a1)) s := by
      simp only [X]
      rw [run_pad, run_take, ← eA]
    rw [hX, eB]
  cov := fun i hi => by
    simp only [List.mem_append] at hi ⊢
    rcases hi with ha | hb
    · rcases h1.cov i ha with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rcases h2.cov i hb with h | h
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
  wsub := by
    simp only [wires_append]
    exact Finset.union_subset_union h1.wsub h2.wsub
  tof := by simp only [toffoliCount_append]; have := h1.tof; have := h2.tof; omega
  mcount := by simp only [measurementCount_append]; have := h1.mcount; have := h2.mcount; omega
  slots := by simp only [gateSlots_append]; have := h1.slots; have := h2.slots; omega

theorem Reduction.frame {new old : Program} {k m s : Nat}
    (h : Reduction new old k m s) (before after : Program) :
    Reduction (before ++ (new ++ after)) (before ++ (old ++ after)) k m s := by
  have h1 := (Reduction.refl before).app (h.app (Reduction.refl after))
  change Reduction _ _ (0 + k) (0 + m) (0 + s) at h1
  rwa [Nat.zero_add, Nat.zero_add, Nat.zero_add] at h1



theorem window (pre mid : Program) (w : Ports) (inj : Function.Injective w)
    (safe : Middle w mid) (hz : ∀ m s, Clean w (run pre m s)) :
    Reduction (pre ++ (early w ++ mid)) (pre ++ (headGates w ++ (mid ++ [late0 w,late1 w]))) 2 where
  sim := transport_prefix w inj mid pre safe hz
  tof := by simp only [toffoliCount_append]; have h := (price w).1; rw [toffoliCount_append] at h; omega
  mcount := by simp only [measurementCount_append]; have h := (price w).2.1; rw [measurementCount_append] at h; omega
  slots := by simp only [gateSlots_append]; have h := (price w).2.2; rw [gateSlots_append] at h; omega
  cov := by
    intro i hi
    simp only [List.mem_append] at hi ⊢
    rcases hi with h | h | h
    · exact Or.inl (Or.inl h)
    · obtain rfl := List.mem_singleton.mp h
      right
      simp [instructionValid, correctionValid, inj.eq_iff]
    · tauto
  wsub := by
    have cover : wires (early w) ⊆ wires (headGates w) ∪ wires [late0 w,late1 w] := by
      intro q hq
      simp only [early, headGates, late0, late1, read, wires, Instr.wires, correctionWires,
        Finset.union_empty, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at *
      tauto
    simp only [wires_append]
    intro q hq
    simp only [Finset.mem_union] at hq ⊢
    rcases hq with h | h | h
    · tauto
    · have e := Finset.mem_union.mp (cover h); tauto
    · tauto

end ECDSAAdd.Entrant.PairCarry

namespace ECDSAAdd.Entrant.DeadColumn
open ECDSAAdd Challenge PairCarry

/-- The carry is copied into a column which is observed only by its final
    readout. The second scratch controls a CNOT before its own readout. -/
def head (w : Fin 6 → Wire) : Program := [
  .CCX (w 0) (w 1) (w 2),
  .CX (w 3) (w 4),
  .measureX (w 3) [] [.CZ (w 5) (w 2)],
  .CX (w 2) (w 5),
  .measureX (w 2) [] [.CZ (w 0) (w 1)]]

def clean (w : Fin 6 → Wire) (s : State) :=
  s.basis (w 2) = false ∧ s.basis (w 3) = false ∧ s.basis (w 5) = false

/-- On the zero outcomes, restoring the copied column restores the entire
    local state, including any incoming phase. -/
theorem head_reset (w : Fin 6 → Wire) (hinj : Function.Injective w) (s : State) (hc : clean w s) :
    reset (w 5) (run (head w) [false,false] s) = s := by
  obtain ⟨ht,hv,hu⟩ := hc
  apply State.extensionality
  · simp [head, reset, run, measureAndCorrect, correct]
  · funext q
    simp only [head, reset, run, measureAndCorrect, List.headD_cons, List.tail_cons,
      Bool.false_and, Bool.xor_false, Bool.false_eq_true, ↓reduceIte, correct, writeBit,
      Function.update_apply, hinj.eq_iff]
    split_ifs <;> simp_all

/-- A false outcome on the old readout resets the column, independently of
    its one-branch corrections. The middle may change those controls. -/
theorem omit_local (w : Fin 6 → Wire) (inj : Function.Injective w) (mid : Program)
    (away : w 5 ∉ wires mid) (cs : List Correction) (s : State) (hc : clean w s)
    (t : List Bool) (len : t.length = measurementCount mid) :
    run mid t s = run (head w ++ (mid ++ [.measureX (w 5) [] cs]))
      ([false,false] ++ (t ++ [false])) s := by
  rw [run_separate _ _ _ _ _ rfl, run_separate _ _ _ _ _ len]
  have zeroRead (u : State) : run [.measureX (w 5) [] cs] [false] u = reset (w 5) u := by
    simp [run, measureAndCorrect, correct, reset]
  rw [zeroRead]
  rw [← run_reset_outside mid (w 5) away, head_reset w inj s hc]

def filled (m : List Bool) (n : Nat) := m.take n ++ List.replicate (n-m.length) false

theorem filled_len (m : List Bool) (n : Nat) : (filled m n).length = n := by
  simp only [filled, List.length_append, List.length_take, List.length_replicate]
  omega

theorem filled_run (P : Program) (m : List Bool) (s : State) :
    run P (filled m (measurementCount P)) s = run P m s := by
  rw [filled, run_pad, run_take]

theorem window (pre mid : Program) (w : Fin 6 → Wire) (inj : Function.Injective w)
    (away : w 5 ∉ wires mid) (hz : ∀ m s, clean w (run pre m s)) (a b : Wire) :
    Reduction (pre ++ mid)
      (pre ++ (head w ++ (mid ++ [.measureX (w 5) [] [.CZ a b]]))) 1 3 9 where
  sim := by
    intro s m
    let t := filled (m.drop (measurementCount pre)) (measurementCount mid)
    let p := filled m (measurementCount pre)
    refine ⟨p ++ ([false,false] ++ (t ++ [false])), ?_⟩
    rw [run_separate _ _ _ _ _ (filled_len m _), run_append]
    rw [show run pre p s = run pre (m.take (measurementCount pre)) s by rw [filled_run,run_take]]
    rw [← omit_local w inj mid away _ _ (hz _ _) t (filled_len _ _)]
    exact (filled_run mid _ _).symm
  cov := by
    intro i hi
    simp only [List.mem_append] at hi ⊢
    tauto
  wsub := by
    simp only [wires_append]
    intro q h
    simp only [Finset.mem_union] at h ⊢
    tauto
  tof := by simp only [toffoliCount_append]; simp [head,toffoliCount]; omega
  mcount := by simp only [measurementCount_append]; simp [head,measurementCount]; omega
  slots := by simp only [gateSlots_append]; simp [head,gateSlots,instructionSlots]; omega

end ECDSAAdd.Entrant.DeadColumn
