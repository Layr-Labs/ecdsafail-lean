import ECDSAAdd.Arithmetic.DisjointPrograms
import ECDSAAdd.Arithmetic.PhysicalGateCheck
import ECDSAAdd.Baselines.Normalize
import ECDSAAdd.Framework.RecordPadding

namespace ECDSAAdd.Entrant.PortalTopReadout
open Arithmetic Challenge

/-- Relocate two independent readouts. Any short tape can be padded by false. -/
def fit (p : Program) (m : List Bool) :=
  m.take (measurementCount p) ++ List.replicate (measurementCount p - m.length) false

theorem fit_length (p : Program) (m : List Bool) : (fit p m).length = measurementCount p := by
  simp only [fit, List.length_append, List.length_take, List.length_replicate]
  omega

theorem fit_run (p : Program) (m : List Bool) (s : State) : run p (fit p m) s = run p m s := by
  rw [fit, run_pad_false, run_take]

theorem join_run (p q : Program) (a b : List Bool) (s : State) :
    run (p ++ q) (fit p a ++ b) s = run q b (run p a s) := by
  rw [run_append, List.take_left' (fit_length p a), List.drop_left' (fit_length p a), fit_run]

structure Trace (k : Nat) (p q : Program) : Prop where
  replay : ∀ m s, ∃ n, run p m s = run q n s
  mc_eq : measurementCount p = measurementCount q
  tc_eq : toffoliCount p + k = toffoliCount q
  wires_sub : wires p ⊆ wires q
  slots_le : gateSlots p ≤ gateSlots q
  phys : GatePhysical q → GatePhysical p

theorem Trace.refl (p : Program) : Trace 0 p p :=
  ⟨fun m _ => ⟨m,rfl⟩, rfl, rfl, Finset.Subset.refl _, le_rfl, id⟩

theorem Trace.cast {k l : Nat} {p q : Program} (h : Trace k p q) (e : k = l) : Trace l p q := e ▸ h

theorem Trace.app {a b : Nat} {p q r s : Program} (h : Trace a p q) (g : Trace b r s) :
    Trace (a+b) (p++r) (q++s) where
  replay m st := by
    obtain ⟨n,hn⟩ := h.replay (m.take (measurementCount p)) st
    obtain ⟨v,hv⟩ := g.replay (m.drop (measurementCount p)) (run q n st)
    exact ⟨fit q n ++ v, by rw [run_append, hn, hv, join_run]⟩
  mc_eq := by simp only [measurementCount_append, h.mc_eq, g.mc_eq]
  tc_eq := by rw [toffoliCount_append, toffoliCount_append, ← h.tc_eq, ← g.tc_eq]; omega
  wires_sub := by simpa only [wires_append] using Finset.union_subset_union h.wires_sub g.wires_sub
  slots_le := by simpa only [gateSlots_append] using Nat.add_le_add h.slots_le g.slots_le
  phys := by simp only [gatePhysical_append]; exact fun z => ⟨h.phys z.1,g.phys z.2⟩

/-- Add the two independent savings across an unchanged middle stage. Each
    component receives its own slice of the reconstructed measurement record. -/
theorem Trace.separated (pre mid post : Program) {a b : Nat} {d d' r r' : Program}
    (forward : Trace a d d') (reverse : Trace b r r') :
    Trace (a + b) ((((pre ++ d) ++ mid) ++ r) ++ post)
      ((((pre ++ d') ++ mid) ++ r') ++ post) := by
  exact (Trace.app (Trace.app (Trace.app (Trace.app (Trace.refl pre) forward)
    (Trace.refl mid)) reverse) (Trace.refl post)).cast (by omega)

theorem Trace.trans {a b : Nat} {p q r : Program} (h : Trace a p q) (g : Trace b q r) :
    Trace (a+b) p r where
  replay m st := by
    obtain ⟨n,hn⟩ := h.replay m st
    obtain ⟨v,hv⟩ := g.replay n st
    exact ⟨v,hn.trans hv⟩
  mc_eq := h.mc_eq.trans g.mc_eq
  tc_eq := by rw [← Nat.add_assoc, h.tc_eq, g.tc_eq]
  wires_sub := h.wires_sub.trans g.wires_sub
  slots_le := h.slots_le.trans g.slots_le
  phys := h.phys ∘ g.phys

def oldHead : Program := [.CCX 902 1604 1605, .CX 1605 903, .measureX 1605 [] [.CZ 902 1604]]
def late : Program := [.measureX 903 [] [.CZ 1629 528]]
def newHead : Program := [.CX 1605 903, .measureX 1605 [] [],
  .measureX 903 [] [.CZ 902 1604, .CZ 1629 528]]

/-- The original carry value can be dirty. Its separate readout records that
    value on either circuit. The high-bit readout corrects the omitted product. -/
theorem head_run (s : State) (x z : Bool) :
    run newHead [x,z] s = run late [z] (run oldHead [x] s) := by
  cases x <;> cases z <;> apply State.extensionality
  all_goals first
    | solve | simp [newHead, oldHead, late, run, measureAndCorrect, correct, writeBit,
        Function.update, Bool.xor_comm, Bool.xor_left_comm]
    | funext q; by_cases h : q = 903 <;> by_cases h' : q = 1605 <;>
        simp_all [newHead, oldHead, late, run, measureAndCorrect, correct, writeBit, Function.update]

def target : Instr → Wire
  | .X t | .CX _ t | .CCX _ _ t | .measureX t _ _ => t

theorem keep (p : Program) (q : Wire) (h : p.all (fun i => target i != q) = true) (m : List Bool) (s : State) :
    (run p m s).basis q = s.basis q := by
  induction p generalizing m s with
  | nil => rfl
  | cons i p ih =>
    obtain ⟨hi,hp⟩ := Bool.and_eq_true_iff.mp h
    have away : q ≠ target i := (bne_iff_ne.mp hi).symm
    cases i <;> simp only [target] at away <;> simp only [run] <;> rw [ih hp] <;>
      simp only [measureAndCorrect, correct_basis, writeBit, Function.update_apply, if_neg away]

def bare : Program := [.measureX 903 [] []]
def adjust (z : Bool) (s : State) : Bool := z && (s.basis 1629 && s.basis 528)

theorem late_eq (z : Bool) (s : State) : run late [z] s = phaseShift (adjust z s) (run bare [z] s) := by
  cases z <;> simp [late, bare, adjust, phaseShift, run, measureAndCorrect, correct, writeBit, Function.update]

theorem segment (mid : Program) (hd : Disjoint (wires mid) (wires bare))
    (keepA : mid.all (fun i => target i != 1629) = true)
    (keepB : mid.all (fun i => target i != 528) = true) :
    ∀ m s, ∃ n, run (newHead ++ mid) m s = run (oldHead ++ (mid ++ late)) n s := by
  intro m s
  let x := m.headD false
  let z := m.tail.headD false
  let r := m.drop 2
  have cut : run newHead (m.take 2) s = run newHead [x,z] s := by
    cases m with
    | nil => rfl
    | cons a rest => cases rest <;> rfl
  have cm (u : State) : run mid r (run late [z] u) = run late [z] (run mid r u) := by
    rw [late_eq, late_eq, run_phaseShift, run_disjoint_commute mid bare hd]
    simp only [adjust, keep mid 1629 keepA r u, keep mid 528 keepB r u]
  refine ⟨fit oldHead [x] ++ (fit mid r ++ [z]), ?_⟩
  rw [join_run, join_run, run_append]
  change run mid r (run newHead (m.take 2) s) = _
  rw [cut, head_run, cm]

end ECDSAAdd.Entrant.PortalTopReadout
