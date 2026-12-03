import ECDSAAdd.Challenge.Contract
import ECDSAAdd.Framework.WireRename
import ECDSAAdd.Framework.MeasuredLocality

namespace ECDSAAdd.Entrant.CarryReadout
open Challenge

/-- In order: two carry inputs, carry output, adjacent carry, high data,
copied carry, and the two controls of its original readout correction. -/
abbrev Ports := Fin 8 → Wire

def late (w : Ports) : Instr := .measureX (w 5) [] [.CZ (w 6) (w 7)]

def oldHead (w : Ports) : Program := [
  .CCX (w 0) (w 1) (w 2), .CX (w 3) (w 4),
  .measureX (w 3) [] [.CZ (w 5) (w 2)], .CX (w 2) (w 5),
  .measureX (w 2) [] [.CZ (w 0) (w 1)]]

/-- One measured column replaces the compute, copy, and both scratch cleanups. -/
def readout (w : Ports) : Program :=
  [.measureX (w 5) [] [.CZ (w 6) (w 7), .CZ (w 0) (w 1)]]

def Clean (w : Ports) (s : State) : Prop :=
  s.basis (w 2) = false ∧ s.basis (w 3) = false ∧ s.basis (w 5) = false

/-- Both discarded scratch outcomes are arbitrary. The carry scratch initially
holds zero, so its old measurement phase is cancelled by its CZ correction. -/
theorem local_run (w : Ports) (inj : Function.Injective w) (s : State)
    (clean : Clean w s) (x y z : Bool) :
    run (readout w) [z] s = run (oldHead w ++ [late w]) [x,y,z] s := by
  obtain ⟨hu,hv,hd⟩ := clean
  cases x <;> cases y <;> cases z <;> apply State.extensionality
  all_goals simp [readout, oldHead, late, run, measureAndCorrect, correct, writeBit,
    Function.update, inj.eq_iff, hu, hv, hd, Bool.xor_left_comm, Bool.xor_comm]
  all_goals funext q
  all_goals simp only [Function.update_apply]
  all_goals split_ifs <;> simp_all

theorem price (w : Ports) :
    toffoliCount (readout w) + 1 = toffoliCount (oldHead w ++ [late w]) ∧
    measurementCount (readout w) + 2 = measurementCount (oldHead w ++ [late w]) ∧
    gateSlots (readout w) + 6 = gateSlots (oldHead w ++ [late w]) := ⟨rfl,rfl,rfl⟩

def shift (d : Bool) (s : State) : State := ⟨s.phase ^^ d, s.basis⟩
def reset (t : Wire) (s : State) : State := ⟨s.phase, writeBit s.basis t false⟩

def kick (w : Ports) (z : Bool) (s : State) :=
  z && (s.basis (w 5) ^^ (s.basis (w 6) && s.basis (w 7)))

private theorem late_eq (w : Ports) (inj : Function.Injective w) (s : State) (z : Bool) :
    run [late w] [z] s = shift (kick w z s) (reset (w 5) s) := by
  cases z <;> simp [late, kick, shift, reset, run, measureAndCorrect, correct, writeBit,
    inj.eq_iff]

structure Middle (w : Ports) (p : Program) : Prop where
  shift_eq : ∀ m d s, run p m (shift d s) = shift d (run p m s)
  reset_eq : ∀ m s, run p m (reset (w 5) s) = reset (w 5) (run p m s)
  keep : ∀ m s (i : Fin 8), 5 ≤ i.val → (run p m s).basis (w i) = s.basis (w i)

theorem commute (w : Ports) (inj : Function.Injective w) (p : Program) (safe : Middle w p)
    (s : State) (m : List Bool) (z : Bool) :
    run p m (run [late w] [z] s) = run [late w] [z] (run p m s) := by
  rw [late_eq w inj, late_eq w inj, safe.shift_eq, safe.reset_eq]
  simp [kick, safe.keep m s 5 (by decide), safe.keep m s 6 (by decide), safe.keep m s 7 (by decide)]

theorem run_separate (p q : Program) (a b : List Bool) (s : State) (ha : a.length = measurementCount p) :
    run (p ++ q) (a ++ b) s = run q b (run p a s) := by
  rw [run_append, List.take_left' ha, List.drop_left' ha]

/-- Reinsert the two independent scratch outcomes and return the data
outcome to its old position. The middle sees the same record on both sides. -/
theorem moved_run (w : Ports) (inj : Function.Injective w) (p : Program) (safe : Middle w p)
    (s : State) (clean : Clean w s) (x y z : Bool)
    (m : List Bool) (hm : m.length = measurementCount p) :
    run (readout w ++ p) ([z] ++ m) s =
    run (oldHead w ++ (p ++ [late w])) ([x,y] ++ (m ++ [z])) s := by
  rw [run_separate _ _ _ _ _ rfl, run_separate _ _ _ _ _ rfl, run_separate _ _ _ _ _ hm,
    local_run w inj s clean x y z]
  change run p m (run (oldHead w ++ [late w]) ([x,y] ++ [z]) s) = _
  rw [run_separate _ _ _ _ _ rfl]
  exact commute w inj p safe _ m z

theorem transport (w : Ports) (inj : Function.Injective w) (p : Program) (safe : Middle w p)
    (pad : ∀ (a : Program) (m : List Bool) (k : Nat) (s : State),
      run a (m ++ List.replicate k false) s = run a m s)
    (s : State) (hz : Clean w s) (m : List Bool) :
    ∃ tape, run (readout w ++ p) m s = run (oldHead w ++ (p ++ [late w])) tape s := by
  let n := measurementCount (readout w ++ p)
  let full := m.take n ++ List.replicate (n - m.length) false
  have len : full.length = 1 + measurementCount p := by
    have hn : n = 1 + measurementCount p := measurementCount_append _ _
    simp only [full, List.length_append, List.length_take, List.length_replicate]
    omega
  have same : run (readout w ++ p) full s = run (readout w ++ p) m s :=
    (pad _ _ _ _).trans (run_take ..)
  rw [← same]
  generalize hf : full = tape at len ⊢
  cases tape with
  | nil => simp at len; omega
  | cons z r =>
    have hr : r.length = measurementCount p := by simp only [List.length_cons] at len; omega
    exact ⟨_, moved_run w inj p safe s hz false false z r hr⟩

theorem transport_prefix (w : Ports) (inj : Function.Injective w) (p pre : Program)
    (safe : Middle w p)
    (pad : ∀ (a : Program) (m : List Bool) (k : Nat) (s : State),
      run a (m ++ List.replicate k false) s = run a m s)
    (zero : ∀ m s, Clean w (run pre m s)) (s : State) (m : List Bool) :
    ∃ tape, run (pre ++ (readout w ++ p)) m s =
      run (pre ++ (oldHead w ++ (p ++ [late w]))) tape s := by
  let n := measurementCount pre
  let t := m.take n ++ List.replicate (n - m.length) false
  have len : t.length = measurementCount pre := by
    simp only [t, List.length_append, List.length_take, List.length_replicate]; dsimp [n]; omega
  obtain ⟨r, hr⟩ := transport w inj p safe pad _ (zero (m.take n) s) (m.drop n)
  refine ⟨t ++ r, ?_⟩
  rw [run_separate _ _ _ _ _ len, run_append]
  change _ = run _ r (run pre (m.take n ++ List.replicate (n - m.length) false) s)
  rwa [pad]

end ECDSAAdd.Entrant.CarryReadout
