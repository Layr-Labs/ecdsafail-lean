import ECDSAAdd.Challenge.Contract
import ECDSAAdd.Framework.WireRename
import ECDSAAdd.Framework.MeasuredLocality
import ECDSAAdd.Baselines.Normalize

namespace ECDSAAdd.Entrant.CarryReadout
open ECDSAAdd Challenge Baselines

/-- Eight logical or physical ports of a clean carry-readout window:
`0, 1` carry inputs; `2` carry scratch; `3` adjacent carry scratch; `4` adjacent data output;
`5` copied carry column; `6, 7` original correction controls of the late readout. -/
abbrev Ports := Fin 8 → Wire

def late (w : Ports) : Instr := .measureX (w 5) [] [.CZ (w 6) (w 7)]

def oldHead (w : Ports) : Program := [
  .CCX (w 0) (w 1) (w 2),
  .CX (w 3) (w 4),
  .measureX (w 3) [] [.CZ (w 5) (w 2)],
  .CX (w 2) (w 5),
  .measureX (w 2) [] [.CZ (w 0) (w 1)]]

/-- Single measured column replacing the carry Toffoli, both scratch cleanups, and late readout. -/
def readout (w : Ports) : Program :=
  [.measureX (w 5) [] [.CZ (w 6) (w 7), .CZ (w 0) (w 1)]]

def Clean (w : Ports) (s : State) : Prop :=
  s.basis (w 2) = false ∧ s.basis (w 3) = false ∧ s.basis (w 5) = false

theorem local_run (w : Ports) (inj : Function.Injective w) (s : State)
    (clean : Clean w s) (x y z : Bool) :
    run (readout w) [z] s = run (oldHead w ++ [late w]) [x, y, z] s := by
  obtain ⟨hu, hv, hd⟩ := clean
  cases x <;> cases y <;> cases z <;> apply State.extensionality
  all_goals simp [readout, oldHead, late, run, measureAndCorrect, correct, writeBit,
    Function.update, inj.eq_iff, hu, hv, hd, Bool.xor_left_comm, Bool.xor_comm]
  all_goals funext q
  all_goals simp only [Function.update_apply]
  all_goals split_ifs <;> simp_all

theorem price (w : Ports) :
    toffoliCount (readout w) + 1 = toffoliCount (oldHead w ++ [late w]) ∧
    measurementCount (readout w) + 2 = measurementCount (oldHead w ++ [late w]) ∧
    gateSlots (readout w) + 6 = gateSlots (oldHead w ++ [late w]) := ⟨rfl, rfl, rfl⟩

theorem readout_valid (w : Ports) (inj : Function.Injective w) :
    ∀ j ∈ readout w, instructionValid j := by
  intro j hj
  rcases List.mem_singleton.mp hj with rfl
  simp [instructionValid, correctionValid, inj.eq_iff]

theorem readout_wires_sub (w : Ports) :
    wires (readout w) ⊆ wires (oldHead w) ∪ wires [late w] := by
  intro q hq
  simp only [readout, oldHead, late, wires, Instr.wires, correctionWires,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hq ⊢
  tauto

/-! ### Signed-basis equivariance, padding, locality, and write tracking -/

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

/-! ### Commutation and tape transport for the moved readout -/

def kick (w : Ports) (z : Bool) (s : State) : Bool :=
  z && (s.basis (w 5) ^^ (s.basis (w 6) && s.basis (w 7)))

private theorem late_eq (w : Ports) (inj : Function.Injective w) (s : State) (z : Bool) :
    run [late w] [z] s = phaseShift (kick w z s) (reset (w 5) s) := by
  cases z <;> simp [late, kick, phaseShift, reset, run, measureAndCorrect, correct,
    writeBit, inj.eq_iff]

structure Middle (w : Ports) (p : Program) : Prop where
  no_col : w 5 ∉ wires p
  keep_j : w 6 ∉ writes p
  keep_b : w 7 ∉ writes p

theorem commute (w : Ports) (inj : Function.Injective w) (p : Program) (safe : Middle w p)
    (s : State) (m : List Bool) (z : Bool) :
    run p m (run [late w] [z] s) = run [late w] [z] (run p m s) := by
  have h5 : w 5 ∉ writes p := fun hw => safe.no_col (writes_sub_wires p _ hw)
  rw [late_eq w inj, late_eq w inj, run_phaseShift, run_reset_outside p (w 5) safe.no_col]
  simp [kick, run_keep p (w 5) h5 m s, run_keep p (w 6) safe.keep_j m s,
    run_keep p (w 7) safe.keep_b m s]

theorem run_separate (p q : Program) (a b : List Bool) (s : State) (ha : a.length = measurementCount p) :
    run (p ++ q) (a ++ b) s = run q b (run p a s) := by
  rw [run_append, List.take_left' ha, List.drop_left' ha]

theorem moved_run (w : Ports) (inj : Function.Injective w) (p : Program) (safe : Middle w p)
    (s : State) (clean : Clean w s) (x y z : Bool)
    (m : List Bool) (hm : m.length = measurementCount p) :
    run (readout w ++ p) ([z] ++ m) s =
    run (oldHead w ++ (p ++ [late w])) ([x, y] ++ (m ++ [z])) s := by
  rw [run_separate _ _ _ _ _ rfl, run_separate _ _ _ _ _ rfl, run_separate _ _ _ _ _ hm,
    local_run w inj s clean x y z]
  change run p m (run (oldHead w ++ [late w]) ([x, y] ++ [z]) s) = _
  rw [run_separate _ _ _ _ _ rfl]
  exact commute w inj p safe _ m z

theorem transport (w : Ports) (inj : Function.Injective w) (p : Program) (safe : Middle w p)
    (s : State) (hz : Clean w s) (m : List Bool) :
    ∃ tape, run (readout w ++ p) m s = run (oldHead w ++ (p ++ [late w])) tape s := by
  let n := measurementCount (readout w ++ p)
  let full := m.take n ++ List.replicate (n - m.length) false
  have len : full.length = 1 + measurementCount p := by
    have hn : n = 1 + measurementCount p := measurementCount_append _ _
    simp only [full, List.length_append, List.length_take, List.length_replicate]
    omega
  have same : run (readout w ++ p) full s = run (readout w ++ p) m s :=
    (run_pad _ _ _ _).trans (run_take ..)
  rw [← same]
  generalize hf : full = tape at len ⊢
  cases tape with
  | nil => simp at len; omega
  | cons z r =>
    have hr : r.length = measurementCount p := by simp only [List.length_cons] at len; omega
    exact ⟨_, moved_run w inj p safe s hz false false z r hr⟩

theorem transport_prefix (w : Ports) (inj : Function.Injective w) (p pre : Program)
    (safe : Middle w p)
    (zero : ∀ m s, Clean w (run pre m s)) (s : State) (m : List Bool) :
    ∃ tape, run (pre ++ (readout w ++ p)) m s =
      run (pre ++ (oldHead w ++ (p ++ [late w]))) tape s := by
  let n := measurementCount pre
  let t := m.take n ++ List.replicate (n - m.length) false
  have len : t.length = measurementCount pre := by
    simp only [t, List.length_append, List.length_take, List.length_replicate]; dsimp [n]; omega
  obtain ⟨r, hr⟩ := transport w inj p safe _ (zero (m.take n) s) (m.drop n)
  refine ⟨t ++ r, ?_⟩
  rw [run_separate _ _ _ _ _ len, run_append]
  change _ = run _ r (run pre (m.take n ++ List.replicate (n - m.length) false) s)
  rwa [run_pad]

/-! ### Exact window replacement and symbolic placement transport -/

def replaceWindow (L : Program) (a b : Nat) (rep : Program) : Program :=
  L.take a ++ (rep ++ ((L.drop (a + 5)).take (b - (a + 5)) ++ L.drop (b + 1)))

theorem list_split_window {α : Type*} (L : List α) (a b : Nat) (H : List α) (x : α)
    (hH : (L.drop a).take H.length = H) (hab : a + H.length ≤ b) (hx : L[b]? = some x) :
    L = L.take a ++ (H ++ (((L.drop (a + H.length)).take (b - (a + H.length))) ++ ([x] ++ L.drop (b + 1)))) := by
  have hb : b < L.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hx
    simp at hx
  have h1 : L = L.take a ++ L.drop a := (List.take_append_drop a L).symm
  have h2 : L.drop a = H ++ L.drop (a + H.length) := by
    have := (List.take_append_drop H.length (L.drop a)).symm
    rwa [hH, List.drop_drop] at this
  have h3 : L.drop (a + H.length) =
      (L.drop (a + H.length)).take (b - (a + H.length)) ++ L.drop b := by
    have := (List.take_append_drop (b - (a + H.length)) (L.drop (a + H.length))).symm
    rw [List.drop_drop] at this
    rwa [show a + H.length + (b - (a + H.length)) = b by omega] at this
  have h4 : L.drop b = [x] ++ L.drop (b + 1) := by
    rw [List.drop_eq_getElem_cons hb]
    have hget : L[b] = x := by
      rw [List.getElem?_eq_getElem hb, Option.some.injEq] at hx
      exact hx
    rw [hget]; rfl
  exact h1.trans (congrArg (L.take a ++ ·) (h2.trans (congrArg (H ++ ·)
    (h3.trans (congrArg (((L.drop (a + H.length)).take (b - (a + H.length))) ++ ·) h4)))))

theorem cutAt_frame (A B C g : Program) (i : Nat) (hi : i < B.length) :
    (A ++ (B ++ C)).take (A.length + i) ++ g ++ (A ++ (B ++ C)).drop (A.length + i + 1) =
    A ++ ((B.take i ++ g ++ B.drop (i + 1)) ++ C) := by
  have ht : (A ++ (B ++ C)).take (A.length + i) = A ++ B.take i := by
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.take_append_of_le_length (by omega)]
  have hd : (A ++ (B ++ C)).drop (A.length + i + 1) = B.drop (i + 1) ++ C := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show A.length + i + 1 - A.length = i + 1 by omega,
      List.drop_append_of_le_length (by omega)]
  rw [ht, hd]
  simp only [List.append_assoc]

theorem replaceWindow_frame (A B C rep : Program) (a b : Nat) (hab : a + 5 ≤ b) (hb : b < B.length) :
    replaceWindow (A ++ (B ++ C)) (A.length + a) (A.length + b) rep =
    A ++ (replaceWindow B a b rep ++ C) := by
  unfold replaceWindow
  have ht : (A ++ (B ++ C)).take (A.length + a) = A ++ B.take a := by
    rw [List.take_append, List.take_of_length_le (by omega), Nat.add_sub_cancel_left,
      List.take_append_of_le_length (by omega)]
  have hmid : ((A ++ (B ++ C)).drop (A.length + a + 5)).take (A.length + b - (A.length + a + 5)) =
      (B.drop (a + 5)).take (b - (a + 5)) := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show A.length + a + 5 - A.length = a + 5 by omega,
      show A.length + b - (A.length + a + 5) = b - (a + 5) by omega,
      List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  have hd : (A ++ (B ++ C)).drop (A.length + b + 1) = B.drop (b + 1) ++ C := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
      show A.length + b + 1 - A.length = b + 1 by omega,
      List.drop_append_of_le_length (by omega)]
  rw [ht, hmid, hd]
  simp only [List.append_assoc]

theorem norm_rename_oldHead (f : Wire → Wire) (w : Ports) (inj : Function.Injective (f ∘ w)) :
    normalizeProgram (renameProgram f (oldHead w)) = oldHead (f ∘ w) := by
  have h01 : f (w 0) ≠ f (w 1) := fun h => by have := inj h; omega
  have h52 : f (w 5) ≠ f (w 2) := fun h => by have := inj h; omega
  simp only [oldHead, renameProgram, normalizeProgram, List.map, renameInstr, normalizeInstr,
    renameCorrection, normalizeCorrection, h01, h52, ↓reduceIte, Function.comp_apply]

theorem norm_rename_readout (f : Wire → Wire) (w : Ports) (inj : Function.Injective (f ∘ w)) :
    normalizeProgram (renameProgram f (readout w)) = readout (f ∘ w) := by
  have h01 : f (w 0) ≠ f (w 1) := fun h => by have := inj h; omega
  have h67 : f (w 6) ≠ f (w 7) := fun h => by have := inj h; omega
  simp only [readout, renameProgram, normalizeProgram, List.map, renameInstr, normalizeInstr,
    renameCorrection, normalizeCorrection, h01, h67, ↓reduceIte, Function.comp_apply]

theorem norm_rename_late (f : Wire → Wire) (w : Ports) (inj : Function.Injective (f ∘ w)) :
    normalizeProgram (renameProgram f [late w]) = [late (f ∘ w)] := by
  have h67 : f (w 6) ≠ f (w 7) := fun h => by have := inj h; omega
  simp only [late, renameProgram, normalizeProgram, List.map, renameInstr, normalizeInstr,
    renameCorrection, normalizeCorrection, h67, ↓reduceIte, Function.comp_apply]

theorem norm_rename_replaceWindow (f : Wire → Wire) (L rep : Program) (a b : Nat) :
    normalizeProgram (renameProgram f (replaceWindow L a b rep)) =
    replaceWindow (normalizeProgram (renameProgram f L)) a b (normalizeProgram (renameProgram f rep)) := by
  simp only [replaceWindow, renameProgram, normalizeProgram, List.map_append, List.map_take, List.map_drop]

private theorem tgt_norm (i : Instr) : tgtOf (normalizeInstr i) = tgtOf i := by
  cases i with
  | X _ => rfl
  | CX _ _ => rfl
  | CCX a b _ => by_cases h : a = b <;> simp [normalizeInstr, h, tgtOf]
  | measureX _ _ _ => rfl

private theorem tgt_ren (f : Wire → Wire) (i : Instr) : tgtOf (renameInstr f i) = f (tgtOf i) := by
  cases i <;> rfl

theorem writes_norm_rename (f : Wire → Wire) (p : Program) :
    writes (normalizeProgram (renameProgram f p)) = (writes p).map f := by
  simp only [writes, normalizeProgram, renameProgram, List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, tgt_norm, tgt_ren]

private theorem corrWires_rename (f : Wire → Wire) (cs : List Correction) :
    correctionWires (cs.map (renameCorrection f)) = (correctionWires cs).image f := by
  induction cs with
  | nil => simp [correctionWires]
  | cons c cs ih =>
    cases c with
    | Z t => simp [correctionWires, renameCorrection, ih]
    | CZ a b => simp [correctionWires, renameCorrection, ih, Finset.image_insert]

private theorem instrWires_rename (f : Wire → Wire) (i : Instr) :
    (renameInstr f i).wires = i.wires.image f := by
  cases i with
  | X t => simp [renameInstr, Instr.wires]
  | CX c t => simp [renameInstr, Instr.wires, Finset.image_insert]
  | CCX a b t => simp [renameInstr, Instr.wires, Finset.image_insert]
  | measureX t c₀ c₁ =>
    simp [renameInstr, Instr.wires, corrWires_rename, Finset.image_union, Finset.image_insert]

theorem wires_rename_image (f : Wire → Wire) (p : Program) :
    wires (renameProgram f p) = (wires p).image f := by
  induction p with
  | nil => simp [renameProgram, wires]
  | cons i p ih =>
    change (renameInstr f i).wires ∪ wires (renameProgram f p) = _
    rw [instrWires_rename, ih, wires, Finset.image_union]

theorem wires_norm_rename (f : Wire → Wire) (p : Program) :
    wires (normalizeProgram (renameProgram f p)) = (wires p).image f := by
  rw [normalize_wires, wires_rename_image]

/-- Transport a raw `midOK` certificate through `normalizeProgram ∘ renameProgram f` using injectivity on `D`. -/
theorem middle_of_raw {D : Set Wire} {f : Wire → Wire} (hf : Set.InjOn f D)
    {M : Program} (hM : ∀ q ∈ wires M, q ∈ D) {w : Ports}
    (hw5 : w 5 ∈ D) (hw6 : w 6 ∈ D) (hw7 : w 7 ∈ D)
    (hok : midOK (w 5) (w 6) (w 7) M = true) :
    Middle (f ∘ w) (normalizeProgram (renameProgram f M)) := by
  obtain ⟨h5, h6, h7⟩ := midOK_sound (w 5) (w 6) (w 7) M hok
  refine ⟨?_, ?_, ?_⟩
  · rw [wires_norm_rename]
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨q, hq, heq⟩
    exact h5 ((hf (hM q hq) hw5 heq) ▸ hq)
  · rw [writes_norm_rename]
    intro hmem
    rcases List.mem_map.mp hmem with ⟨q, hq, heq⟩
    exact h6 ((hf (hM q (writes_sub_wires M q hq)) hw6 heq) ▸ hq)
  · rw [writes_norm_rename]
    intro hmem
    rcases List.mem_map.mp hmem with ⟨q, hq, heq⟩
    exact h7 ((hf (hM q (writes_sub_wires M q hq)) hw7 heq) ▸ hq)

/-! ### Composable exact reduction certificate (`k` clean carry-readout windows) -/

structure Reduction (new old : Program) (k : Nat) : Prop where
  sim : ∀ (s : State) (m : List Bool), ∃ m', run new m s = run old m' s
  cov : ∀ i ∈ new, i ∈ old ∨ instructionValid i
  wsub : wires new ⊆ wires old
  tof : toffoliCount new + k = toffoliCount old
  mcount : measurementCount new + 2 * k = measurementCount old
  slots : gateSlots new + 6 * k = gateSlots old

theorem Reduction.refl (p : Program) : Reduction p p 0 where
  sim := fun _ m => ⟨m, rfl⟩
  cov := fun _ hi => Or.inl hi
  wsub := Finset.Subset.refl _
  tof := by omega
  mcount := by omega
  slots := by omega

theorem Reduction.trans {a b c : Program} {k1 k2 : Nat}
    (h1 : Reduction a b k1) (h2 : Reduction b c k2) : Reduction a c (k1 + k2) where
  sim := fun s m => by
    obtain ⟨m1, e1⟩ := h1.sim s m
    obtain ⟨m2, e2⟩ := h2.sim s m1
    exact ⟨m2, e1.trans e2⟩
  cov := fun i hi => by
    rcases h1.cov i hi with hb | hv
    · exact h2.cov i hb
    · exact Or.inr hv
  wsub := Finset.Subset.trans h1.wsub h2.wsub
  tof := by have := h1.tof; have := h2.tof; omega
  mcount := by have := h1.mcount; have := h2.mcount; omega
  slots := by have := h1.slots; have := h2.slots; omega

theorem Reduction.app {a1 a2 b1 b2 : Program} {k1 k2 : Nat}
    (h1 : Reduction a1 a2 k1) (h2 : Reduction b1 b2 k2) :
    Reduction (a1 ++ b1) (a2 ++ b2) (k1 + k2) where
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

theorem Reduction.frame {new old : Program} {k : Nat}
    (h : Reduction new old k) (before after : Program) :
    Reduction (before ++ (new ++ after)) (before ++ (old ++ after)) k := by
  have h1 := (Reduction.refl before).app (h.app (Reduction.refl after))
  simpa only [Nat.zero_add, Nat.add_zero] using h1

theorem readout_window_reduction (pre B : Program) (a b : Nat) (w : Ports)
    (inj : Function.Injective w)
    (hshape : B = B.take a ++ (oldHead w ++ (((B.drop (a + 5)).take (b - (a + 5))) ++ ([late w] ++ B.drop (b + 1)))))
    (hm : Middle w ((B.drop (a + 5)).take (b - (a + 5))))
    (hclean : ∀ m s, Clean w (run (pre ++ B.take a) m s)) :
    Reduction (pre ++ replaceWindow B a b (readout w)) (pre ++ B) 1 := by
  let mid := (B.drop (a + 5)).take (b - (a + 5))
  let tail := B.drop (b + 1)
  have hlocal : Reduction ((pre ++ B.take a) ++ (readout w ++ mid))
      ((pre ++ B.take a) ++ (oldHead w ++ (mid ++ [late w]))) 1 := {
    sim := transport_prefix w inj mid (pre ++ B.take a) hm hclean
    cov := by
      intro j hj
      rcases List.mem_append.mp hj with h | h
      · exact Or.inl (List.mem_append_left _ h)
      · rcases List.mem_append.mp h with h | h
        · exact Or.inr (readout_valid w inj j h)
        · exact Or.inl (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ h)))
    wsub := by
      have hw := readout_wires_sub w
      simp only [wires_append]
      intro q hq
      simp only [Finset.mem_union] at hq ⊢
      rcases hq with hp | hr | hm'
      · exact Or.inl hp
      · rcases Finset.mem_union.mp (hw hr) with x | x <;> tauto
      · tauto
    tof := by simp only [toffoliCount_append]; have h := (price w).1; rw [toffoliCount_append] at h; omega
    mcount := by simp only [measurementCount_append]; have h := (price w).2.1; rw [measurementCount_append] at h; omega
    slots := by simp only [gateSlots_append]; have h := (price w).2.2; rw [gateSlots_append] at h; omega
  }
  have hframed := hlocal.frame [] tail
  simp only [List.nil_append] at hframed
  have heq1 : pre ++ replaceWindow B a b (readout w) =
      ((pre ++ B.take a) ++ (readout w ++ mid)) ++ tail := by
    simp only [replaceWindow, mid, tail, List.append_assoc]
  have heq2 : pre ++ B =
      ((pre ++ B.take a) ++ (oldHead w ++ (mid ++ [late w]))) ++ tail := by
    conv_lhs => rw [hshape]
    simp only [mid, tail, List.append_assoc]
  rw [heq1, heq2]
  exact hframed

end ECDSAAdd.Entrant.CarryReadout
