import ECDSAAdd.Challenge.Contract
import ECDSAAdd.Framework.Semantics
import ECDSAAdd.Framework.WireRename
import ECDSAAdd.Submission.Entrant.FullLogic
import ECDSAAdd.Submission.Entrant.StairSideA
import ECDSAAdd.Submission.Entrant.Stair44Stock
import ECDSAAdd.Submission.Entrant.OddField
import ECDSAAdd.Submission.Entrant.MainP1
import ECDSAAdd.Submission.Entrant.Mixed20D
import ECDSAAdd.Submission.Entrant.MainM0
import ECDSAAdd.Submission.Entrant.MainA
import ECDSAAdd.Submission.Entrant.Wave3Initial
import ECDSAAdd.Framework.WireRenamePool
import ECDSAAdd.Submission.Entrant.DeadCarry
import ECDSAAdd.Framework.Cost
import ECDSAAdd.Submission.Entrant.MainW3
import ECDSAAdd.Submission.Entrant.MainT4
/-! `MuCut` (lemmas) and `MuCutW` (kernel certificates) share this module: one replay task instead of two. -/

/-!
# `MuCut`: window-local Toffoli-to-CNOT cuts lifted through a wire rename

A Toffoli `CCX a b t` whose control `b` is provably `1` after a window `W` acts as `CX a t`. The window fact is
an affine backward pull (`constOK`, a copy of `ReadoutCut.constOK` from `Main`) checked on the *un-renamed*
window; the result is transported through an outer rename `G` that only has to be injective on the window's own
wires (`run_rename_eq_of_eq`), which is checked on an explicit wire list `L` (bitmask cover + `Nodup (L.map G)`).
The conclusion is an exact-run `Refinement` saving one Toffoli per site.

Claude Opus 5.5 (Claude Code), Dec 2026.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace ECDSAAdd.Entrant.MuCut
open ECDSAAdd Challenge Baselines
open ECDSAAdd.Arithmetic (GatePhysical gatePhysical_append)
open ECDSAAdd.Entrant.KnownBitWindowSplice (Refinement)

/-! ### Affine backward pullback (copy of `ReadoutCut`'s, which lives in `Main`) -/

abbrev Aff := Bool × List Wire

def parity (qs : List Wire) (b : BasisState) : Bool := qs.foldr (fun q x => b q ^^ x) false

def Aff.eval (e : Aff) (b : BasisState) : Bool := e.1 ^^ parity e.2 b

def odd (t : Wire) (qs : List Wire) : Bool := qs.count t % 2 == 1

def pullI : Instr → Aff → Option Aff
  | .X t, e => some (e.1 ^^ odd t e.2, e.2)
  | .CX c t, e => some (if odd t e.2 then (e.1, c :: e.2) else e)
  | .CCX _ _ t, e => if odd t e.2 then none else some e
  | .measureX t _ _, e => some (e.1, e.2.filter (· != t))

def pullP : Program → Aff → Option Aff
  | [], e => some e
  | i :: p, e => (pullP p e).bind (pullI i)

theorem odd_cons_self (t : Wire) (qs : List Wire) : odd t (t :: qs) = !odd t qs := by
  unfold odd
  rw [List.count_cons_self]
  rcases Nat.mod_two_eq_zero_or_one (qs.count t) with h | h <;> simp [Nat.add_mod, h]

theorem odd_cons_ne (t q : Wire) (qs : List Wire) (h : q ≠ t) : odd t (q :: qs) = odd t qs := by
  unfold odd
  rw [List.count_cons_of_ne h]

theorem parity_update (t : Wire) (v : Bool) (b : BasisState) :
    ∀ qs : List Wire, parity qs (Function.update b t v) = (parity qs b ^^ (odd t qs && (v ^^ b t)))
  | [] => by simp [parity, odd]
  | q :: qs => by
    have ih := parity_update t v b qs
    simp only [parity, List.foldr_cons] at ih ⊢
    by_cases hq : q = t
    · subst hq
      rw [ih, odd_cons_self, Function.update_self]
      cases v <;> cases (b q) <;> cases (List.foldr (fun q x => b q ^^ x) false qs) <;> cases (odd q qs) <;> rfl
    · rw [ih, odd_cons_ne t q qs hq, Function.update_of_ne hq]
      cases (b q) <;> cases (List.foldr (fun q x => b q ^^ x) false qs) <;> cases (odd t qs && (v ^^ b t)) <;> rfl

theorem parity_filter_ne (t : Wire) (b : BasisState) :
    ∀ qs : List Wire, parity (qs.filter (· != t)) b = (parity qs b ^^ (odd t qs && b t))
  | [] => by simp [parity, odd]
  | q :: qs => by
    have ih := parity_filter_ne t b qs
    by_cases hq : q = t
    · subst hq
      rw [List.filter_cons_of_neg (by simp), ih, odd_cons_self]
      simp only [parity, List.foldr_cons]
      cases (b q) <;> cases (List.foldr (fun q x => b q ^^ x) false qs) <;> cases (odd q qs) <;> rfl
    · rw [List.filter_cons_of_pos (by simpa using hq), odd_cons_ne t q qs hq]
      simp only [parity, List.foldr_cons] at ih ⊢
      rw [ih]
      cases (b q) <;> cases (List.foldr (fun q x => b q ^^ x) false qs) <;> cases (odd t qs && b t) <;> rfl

theorem pullI_sound (i : Instr) (e e' : Aff) (h : pullI i e = some e') (m : List Bool) (s : State) :
    e.eval (run [i] m s).basis = e'.eval s.basis := by
  obtain ⟨c, qs⟩ := e
  cases i with
  | X t =>
    simp only [pullI, Option.some.injEq] at h; subst h
    simp only [run, Aff.eval, writeBit]
    rw [parity_update]
    cases (s.basis t) <;> cases (parity qs s.basis) <;> cases (odd t qs) <;> cases c <;> rfl
  | CX a t =>
    simp only [pullI, Option.some.injEq] at h; subst h
    simp only [run, Aff.eval, writeBit]
    rw [parity_update]
    by_cases ho : odd t qs = true
    · rw [if_pos ho]; simp only [parity, List.foldr_cons, ho]
      cases (s.basis t) <;> cases (s.basis a) <;> cases (List.foldr (fun q x => s.basis q ^^ x) false qs) <;> cases c <;> rfl
    · have ho' : odd t qs = false := by simpa using ho
      rw [if_neg ho, ho']; simp
  | CCX a b t =>
    simp only [pullI] at h
    by_cases ho : odd t qs = true
    · rw [if_pos ho] at h; exact absurd h (by simp)
    · have ho' : odd t qs = false := by simpa using ho
      rw [if_neg ho, Option.some.injEq] at h; subst h
      simp only [run, Aff.eval, writeBit]
      rw [parity_update, ho']; simp
  | measureX t c₀ c₁ =>
    simp only [pullI, Option.some.injEq] at h; subst h
    simp only [run, Aff.eval, measureAndCorrect, correct_basis, writeBit]
    rw [parity_update, parity_filter_ne]
    cases (s.basis t) <;> cases (parity qs s.basis) <;> cases (odd t qs) <;> cases c <;> rfl

theorem pullP_sound : ∀ (P : Program) (e e' : Aff), pullP P e = some e' →
    ∀ m s, e.eval (run P m s).basis = e'.eval s.basis
  | [], e, e', h, m, s => by simp only [pullP, Option.some.injEq] at h; subst h; rfl
  | i :: P, e, e', h, m, s => by
    simp only [pullP] at h
    cases hp : pullP P e with
    | none => rw [hp] at h; exact absurd h (by simp)
    | some e1 =>
      rw [hp, Option.bind_some] at h
      have h1 := pullP_sound P e e1 hp
      have e2 : run (i :: P) m s = run P (m.drop (measurementCount [i])) (run [i] (m.take (measurementCount [i])) s) := by
        have := run_append [i] P m s; simpa using this
      rw [e2, h1, pullI_sound i e1 e' h]

theorem count_filter_ne (q r : Wire) (qs : List Wire) (h : r ≠ q) :
    (qs.filter (· != q)).count r = qs.count r := by
  rw [List.count_filter]; simp [h]

theorem parity_even : ∀ (n : Nat) (qs : List Wire), qs.length ≤ n → (∀ q ∈ qs, odd q qs = false) →
    ∀ b, parity qs b = false
  | 0, qs, hl, _, b => by
    have : qs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl); subst this; rfl
  | n + 1, [], _, _, b => rfl
  | n + 1, q :: rest, hl, he, b => by
    have hpf := parity_filter_ne q b (q :: rest)
    rw [he q List.mem_cons_self, Bool.false_and, Bool.xor_false] at hpf
    rw [← hpf]
    apply parity_even n
    · have h1 : ((q :: rest).filter (· != q)).length ≤ rest.length := by
        rw [List.filter_cons_of_neg (by simp)]; exact List.length_filter_le _ _
      simp only [List.length_cons] at hl; omega
    · intro r hr
      have hrq : r ≠ q := by
        have := (List.mem_filter.mp hr).2; simpa using this
      have hr' : r ∈ q :: rest := (List.mem_filter.mp hr).1
      unfold odd at he ⊢
      rw [count_filter_ne q r _ hrq]
      exact he r hr'

/-- Decide each gate's effect before returning the next form. -/
def stepS (i : Instr) (b : Bool) (qs : List Wire) : Option Aff :=
  match i with
  | .X t =>
    if odd t qs then
      if b then some (false, qs) else some (true, qs)
    else some (b, qs)
  | .CX c t => if odd t qs then some (b, c :: qs) else some (b, qs)
  | .CCX _ _ t => if odd t qs then none else some (b, qs)
  | .measureX t _ _ =>
    if t ∈ qs then
      match qs.filterTR (· != t) with
      | [] => some (b, [])
      | q :: rest => some (b, q :: rest)
    else some (b, qs)

/-- Process gates in reverse execution order. -/
def pullS : Program → Bool → List Wire → Option Aff
  | [], b, qs => some (b, qs)
  | i :: r, b, qs =>
    match stepS i b qs with
    | none => none
    | some (b', qs') => pullS r b' qs'

theorem stepS_eq (i : Instr) (b : Bool) (qs : List Wire) :
    stepS i b qs = pullI i (b, qs) := by
  cases i with
  | X t => cases h : odd t qs <;> cases b <;> simp [stepS, pullI, h]
  | CX c t => cases h : odd t qs <;> simp [stepS, pullI, h]
  | CCX a c t => rfl
  | measureX t l r =>
    by_cases ht : t ∈ qs
    · simp only [stepS, if_pos ht, pullI, ← List.filter_eq_filterTR]
      cases qs.filter (· != t) <;> rfl
    · have he : qs.filter (· != t) = qs := List.filter_eq_self.mpr
        (fun q hq => by simpa using (show q ≠ t from fun eq => ht (eq ▸ hq)))
      simp [stepS, pullI, ht, he]

theorem pullP_append (P Q : Program) (e : Aff) :
    pullP (P ++ Q) e = (pullP Q e).bind (pullP P) := by
  induction P with
  | nil => simp only [List.nil_append]; cases pullP Q e <;> rfl
  | cons i P ih => simp only [List.cons_append, pullP, ih, Option.bind_assoc]

private theorem pullS_eq (r : Program) (e : Aff) :
    pullS r e.1 e.2 = pullP r.reverse e := by
  induction r generalizing e with
  | nil => rfl
  | cons i r ih =>
    obtain ⟨b, qs⟩ := e
    simp only [List.reverse_cons, pullP_append, pullP, Option.bind_some, pullS, stepS_eq]
    cases h : pullI i (b, qs) with
    | none => rfl
    | some e' => obtain ⟨b', qs'⟩ := e'; exact ih (b', qs')

theorem pullS_rev (P : Program) (b : Bool) (qs : List Wire) :
    pullS P.reverse b qs = pullP P (b, qs) := by
  simpa only [List.reverse_reverse] using pullS_eq P.reverse (b, qs)

/-- `w` holds the constant `c` after `P`, from every start state (decidable certificate). -/
def constOK (P : Program) (w : Wire) (c : Bool) : Bool :=
  match pullS P.reverse false [w] with
  | some (c', qs) => (c' == c) && qs.all (fun q => !odd q qs)
  | none => false

theorem constOK_sound (P : Program) (w : Wire) (c : Bool) (h : constOK P w c = true) (m : List Bool) (s : State) :
    (run P m s).basis w = c := by
  simp only [constOK, pullS_rev] at h
  cases hp : pullP P (false, [w]) with
  | none => rw [hp] at h; exact absurd h (by simp)
  | some e =>
    obtain ⟨c', qs⟩ := e
    rw [hp] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at h
    have := pullP_sound P (false, [w]) (c', qs) hp m s
    simp only [Aff.eval, parity, List.foldr_cons, List.foldr_nil, Bool.xor_false, Bool.false_xor] at this
    rw [this, h.1]
    have hz := parity_even qs.length qs (le_refl _) h.2 s.basis
    simp only [parity] at hz
    rw [hz, Bool.xor_false]


/-! ### Multi-site cut on an un-renamed window -/

/-- Sites `(a, b, t)`: `CCX a b t` becomes `CX a t`. -/
abbrev Site := Wire × Wire × Wire

def oldS (S : List Site) : Program := S.map (fun x => .CCX x.1 x.2.1 x.2.2)
def newS (S : List Site) : Program := S.map (fun x => .CX x.1 x.2.2)

/-- Every site's control is `1` after the window extended by the already-cut earlier sites. -/
def SitesSem : Program → List Site → Prop
  | _, [] => True
  | W, (a, b, t) :: r => (∀ m s, (run W m s).basis b = true) ∧ SitesSem (W ++ [.CX a t]) r

/-- `E` evaluates to the constant `c` after `P`, from every start (backward pull certificate). -/
def constFrom (P : Program) (c0 : Bool) (qs : List Wire) (c : Bool) : Bool :=
  match pullS P.reverse c0 qs with
  | some (c', qs') => (c' == c) && qs'.all (fun q => !odd q qs')
  | none => false

theorem constFrom_sound (P : Program) (c0 : Bool) (qs : List Wire) (c : Bool) (h : constFrom P c0 qs c = true)
    (m : List Bool) (s : State) : Aff.eval (c0, qs) (run P m s).basis = c := by
  simp only [constFrom, pullS_rev] at h
  cases hp : pullP P (c0, qs) with
  | none => rw [hp] at h; exact absurd h (by simp)
  | some e =>
    obtain ⟨c', qs'⟩ := e
    rw [hp] at h
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at h
    rw [pullP_sound P (c0, qs) (c', qs') hp m s]
    simp only [Aff.eval]
    rw [h.1, parity_even qs'.length qs' (le_refl _) h.2 s.basis, Bool.xor_false]

/-- Pull the site wire through the light tail `B`, then the heavy part `A` turns the pulled form constant. -/
theorem pull_split (A B : Program) (b : Wire) (c1 : Bool) (q1 : List Wire)
    (hB : pullS B.reverse false [b] = some (c1, q1)) (hA : constFrom A c1 q1 true = true)
    (m : List Bool) (s : State) : (run (A ++ B) m s).basis b = true := by
  rw [pullS_rev] at hB
  rw [run_append]
  have e1 := pullP_sound B (false, [b]) (c1, q1) hB (m.drop (measurementCount A))
    (run A (m.take (measurementCount A)) s)
  have e2 := constFrom_sound A c1 q1 true hA (m.take (measurementCount A)) s
  simp only [Aff.eval, parity, List.foldr_cons, List.foldr_nil, Bool.xor_false, Bool.false_xor] at e1
  rw [e1]; exact e2

theorem run_sites : ∀ (S : List Site) (W R : Program), SitesSem W S → ∀ m s,
    run (W ++ (newS S ++ R)) m s = run (W ++ (oldS S ++ R)) m s
  | [], W, R, _, m, s => rfl
  | (a, b, t) :: r, W, R, h, m, s => by
    have ih := run_sites r (W ++ [.CX a t]) R h.2 m s
    simp only [newS, oldS, List.map_cons, List.cons_append] at ih ⊢
    have e1 : W ++ (Instr.CX a t :: (newS r ++ R)) = (W ++ [.CX a t]) ++ (newS r ++ R) := by simp
    have e2 : W ++ (Instr.CCX a b t :: (oldS r ++ R)) = (W ++ [.CCX a b t]) ++ (oldS r ++ R) := by simp
    simp only [newS, oldS] at e1 e2
    have hm : measurementCount (W ++ [Instr.CX a t]) = measurementCount (W ++ [Instr.CCX a b t]) := by
      simp [measurementCount_append, measurementCount]
    have one : run (W ++ [Instr.CX a t]) (m.take (measurementCount (W ++ [Instr.CX a t]))) s =
        run (W ++ [Instr.CCX a b t]) (m.take (measurementCount (W ++ [Instr.CX a t]))) s := by
      rw [run_append, run_append]
      have hb := h.1 ((m.take (measurementCount (W ++ [Instr.CX a t]))).take (measurementCount W)) s
      generalize run W _ s = u at hb ⊢
      simp only [run, hb, Bool.and_true]
    rw [e1, ih, e2, run_append (W ++ [Instr.CX a t]), run_append (W ++ [Instr.CCX a b t]), hm, ← hm, one]

/-! ### Wire cover by a bitmask over an explicit list -/

def mask (L : List Wire) : Nat := L.foldr (fun w m => m ||| (1 <<< w)) 0

theorem mem_of_testBit : ∀ (L : List Wire) (w : Wire), (mask L).testBit w = true → w ∈ L
  | [], w, h => by simp [mask] at h
  | x :: L, w, h => by
    simp only [mask, List.foldr_cons] at h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow] at h
    rcases h with h | h
    · exact List.mem_cons_of_mem _ (mem_of_testBit L w h)
    · simp only [decide_eq_true_eq] at h; subst h; exact List.mem_cons_self

def corrOK (M : Nat) : List Correction → Bool
  | [] => true
  | .Z t :: cs => M.testBit t && corrOK M cs
  | .CZ a b :: cs => M.testBit a && M.testBit b && corrOK M cs

def instrOK (M : Nat) : Instr → Bool
  | .X t => M.testBit t
  | .CX c t => M.testBit c && M.testBit t
  | .CCX a b t => M.testBit a && M.testBit b && M.testBit t
  | .measureX t c0 c1 => M.testBit t && corrOK M c0 && corrOK M c1

def coverOK (M : Nat) (P : Program) : Bool := P.all (instrOK M)

theorem corr_sub (L : List Wire) : ∀ cs : List Correction, corrOK (mask L) cs = true →
    correctionWires cs ⊆ L.toFinset
  | [], _ => by simp [correctionWires]
  | .Z t :: cs, h => by
    simp only [corrOK, Bool.and_eq_true] at h
    intro x hx
    simp only [correctionWires, Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with rfl | hx
    · exact List.mem_toFinset.mpr (mem_of_testBit L _ h.1)
    · exact corr_sub L cs h.2 hx
  | .CZ a b :: cs, h => by
    simp only [corrOK, Bool.and_eq_true] at h
    intro x hx
    simp only [correctionWires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with (rfl | rfl) | hx
    · exact List.mem_toFinset.mpr (mem_of_testBit L _ h.1.1)
    · exact List.mem_toFinset.mpr (mem_of_testBit L _ h.1.2)
    · exact corr_sub L cs h.2 hx

theorem instr_sub (L : List Wire) (i : Instr) (h : instrOK (mask L) i = true) : i.wires ⊆ L.toFinset := by
  intro x hx
  cases i with
  | X t =>
    simp only [Instr.wires, Finset.mem_singleton] at hx; subst hx
    exact List.mem_toFinset.mpr (mem_of_testBit L _ h)
  | CX c t =>
    simp only [instrOK, Bool.and_eq_true] at h
    simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact List.mem_toFinset.mpr (mem_of_testBit L _ h.1)
    · exact List.mem_toFinset.mpr (mem_of_testBit L _ h.2)
  | CCX a b t =>
    simp only [instrOK, Bool.and_eq_true] at h
    simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact List.mem_toFinset.mpr (mem_of_testBit L _ h.1.1)
    · exact List.mem_toFinset.mpr (mem_of_testBit L _ h.1.2)
    · exact List.mem_toFinset.mpr (mem_of_testBit L _ h.2)
  | measureX t c0 c1 =>
    simp only [instrOK, Bool.and_eq_true] at h
    simp only [Instr.wires, Finset.mem_union, Finset.mem_singleton] at hx
    rcases hx with (rfl | hx) | hx
    · exact List.mem_toFinset.mpr (mem_of_testBit L _ h.1.1)
    · exact corr_sub L c0 h.1.2 hx
    · exact corr_sub L c1 h.2 hx

theorem cover_sub (L : List Wire) : ∀ P : Program, coverOK (mask L) P = true → wires P ⊆ L.toFinset
  | [], _ => by simp [wires]
  | i :: P, h => by
    simp only [coverOK, List.all_cons, Bool.and_eq_true] at h
    simp only [wires]
    exact Finset.union_subset (instr_sub L i h.1) (cover_sub L P h.2)

/-! ### The window certificate and its refinement -/

theorem coverOK_append (M : Nat) (A B : Program) : coverOK M (A ++ B) = (coverOK M A && coverOK M B) := by
  simp [coverOK, List.all_append]

/-- Linear injectivity certificate: no image wire repeats (bitmask of images seen so far). -/
def nodupMask : List Nat → Nat → Bool
  | [], _ => true
  | x :: xs, m => !m.testBit x && nodupMask xs (m ||| (1 <<< x))

theorem nodup_of_mask : ∀ (l : List Nat) (m : Nat), nodupMask l m = true →
    l.Nodup ∧ ∀ x ∈ l, m.testBit x = false
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | x :: xs, m, h => by
    simp only [nodupMask, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨ih1, ih2⟩ := nodup_of_mask xs _ h.2
    have hx : ∀ y ∈ xs, y ≠ x := fun y hy e => by
      have := ih2 y hy
      rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, e] at this
      simp at this
    refine ⟨List.nodup_cons.mpr ⟨fun hm => hx x hm rfl, ih1⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    · have := ih2 y hy
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
      exact this.1

def injOK (G : Wire → Wire) (L : List Wire) : Bool := nodupMask (L.map G) 0

theorem wires_newS_sub (S : List Site) : wires (newS S) ⊆ wires (oldS S) := by
  induction S with
  | nil => simp [newS, oldS, wires]
  | cons x r ih =>
    obtain ⟨a, b, t⟩ := x
    simp only [newS, oldS, List.map_cons, wires] at ih ⊢
    apply Finset.union_subset_union _ ih
    intro y hy
    simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hy ⊢
    tauto

theorem counts_S (S : List Site) :
    toffoliCount (newS S) + S.length = toffoliCount (oldS S) ∧
    measurementCount (newS S) = measurementCount (oldS S) ∧
    gateSlots (newS S) = gateSlots (oldS S) := by
  induction S with
  | nil => simp [newS, oldS, toffoliCount, measurementCount, gateSlots]
  | cons x r ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [newS, oldS, List.map_cons] at h1 h2 h3 ⊢
    refine ⟨?_, ?_, ?_⟩
    · simp only [toffoliCount, List.length_cons] at h1 ⊢; omega
    · simp only [measurementCount] at h2 ⊢; omega
    · simp only [gateSlots, List.map_cons, List.sum_cons, instructionSlots] at h3 ⊢; omega

theorem phys_S (G : Wire → Wire) (S : List Site)
    (h : GatePhysical (renameProgram G (oldS S))) : GatePhysical (renameProgram G (newS S)) := by
  intro i hi
  simp only [renameProgram, newS, List.map_map, List.mem_map, Function.comp] at hi
  obtain ⟨⟨a, b, t⟩, hx, rfl⟩ := hi
  have := h (renameInstr G (.CCX a b t))
    (by simp only [renameProgram, oldS, List.map_map, List.mem_map, Function.comp]; exact ⟨_, hx, rfl⟩)
  simp only [renameInstr, ECDSAAdd.RecordedQuantum.PhysicalInstr, ProperGate] at this ⊢
  exact this.1

theorem refine_win (G : Wire → Wire) (W Sold Snew : Program) (S : List Site) (L : List Wire)
    (hg : injOK G L = true) (hSo : Sold = oldS S) (hSn : Snew = newS S) (hS : SitesSem W S)
    (hc : coverOK (mask L) (W ++ oldS S) = true) :
    Refinement (renameProgram G (W ++ Sold)) (renameProgram G (W ++ Snew)) S.length := by
  have hnd := (nodup_of_mask _ _ hg).1
  subst hSo hSn
  have hQ : wires (W ++ oldS S) ⊆ L.toFinset := cover_sub L _ hc
  have hP : wires (W ++ newS S) ⊆ L.toFinset := by
    rw [wires_append] at hQ ⊢
    exact Finset.union_subset (Finset.union_subset_left hQ)
      ((wires_newS_sub S).trans (Finset.union_subset_right hQ))
  have hinj : ∀ a ∈ L.toFinset, ∀ b ∈ L.toFinset, G a = G b → a = b := fun a ha b hb e =>
    List.inj_on_of_nodup_map hnd (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) e
  obtain ⟨cT, cM, cS⟩ := counts_S S
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m s
    have e := run_sites S W [] hS m (pullState G s)
    simp only [List.append_nil] at e
    exact run_rename_eq_of_eq G L.toFinset hinj _ _ hP hQ m m (pullState G s) s rfl (fun _ _ => rfl) e
  · rw [(renameProgram_counts _ _).2, (renameProgram_counts _ _).2, measurementCount_append,
      measurementCount_append, cM]
  · rw [(renameProgram_counts _ _).1, (renameProgram_counts _ _).1, toffoliCount_append,
      toffoliCount_append, ← cT]; omega
  · rw [rename_gateSlots, rename_gateSlots, gateSlots_append, gateSlots_append, cS]
  · rw [renameProgram_support, renameProgram_support, wires_append, wires_append]
    exact Finset.image_subset_image (Finset.union_subset_union (Finset.Subset.refl _) (wires_newS_sub S))
  · intro hq
    simp only [renameProgram, List.map_append] at hq ⊢
    rw [gatePhysical_append] at hq ⊢
    exact ⟨hq.1, phys_S G S hq.2⟩

end ECDSAAdd.Entrant.MuCut

/-!
# `MuCutW`: kernel certificates for the multiply-exit window cuts

The expensive (`decide +kernel`) halves of the `MuCut` window certificates, kept out of `Main` so that they are
elaborated and replayed in parallel with it. Everything here is stated on pieces defined before `Main`:

* `wiresExit`: the 1,517 wires touched by the windows, and the injectivity of the exit placement
  `wireFn2 layout ∘ swap work host ∘ hostSwap ∘ borrow` on them (checked through `StairPlaceFast.wireFn2_eqN`);
* `heavy450`: the part of the archive-row-450 window before `orientR450_cut32`, i.e. the tail of the last
  `rawSubLoan24` of packet 85 through `restoreP`. Its wires lie in `wiresExit` and it makes both pulled site forms
  constant (`true`).

Claude Opus 5.5 (Claude Code), Dec 2026.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000

namespace ECDSAAdd.Entrant.MuCutW
open ECDSAAdd ECDSAAdd.Entrant Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog StairPhysicalLayout StairSiteAvoidance Stair44PointMap
open Stair44Outer StairConcreteAssembly StairPacket W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs
open W4_Q1518_ShadowBridge W4_Q1518_Assembly W4_Q1518_Late450
open ECDSAAdd.Entrant.MuCut

/-- The exit-field placement composed over the borrowed head suffix. -/
def exitG : Wire → Wire :=
  wireFn2 layout ∘ ⇑(Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host) ∘
    HostOB5.hostSwap ∘ ⇑Prefix1590.borrow

def wiresExit : List Wire :=
  [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 
   44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 
   71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 
   98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 
   120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 
   142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 
   164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 
   186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 
   208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 
   230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 
   252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267, 268, 269, 270, 271, 272, 273, 
   274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 
   296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 
   318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 
   340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 
   362, 363, 364, 365, 366, 367, 368, 369, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 
   384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 
   406, 407, 408, 409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427, 
   428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446, 447, 448, 449, 
   450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465, 466, 467, 468, 469, 470, 471, 
   472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484, 485, 486, 487, 488, 489, 490, 491, 492, 493, 
   494, 495, 496, 497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 
   516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 528, 529, 530, 733, 784, 786, 787, 788, 789, 790, 791, 
   792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 
   814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 835, 
   836, 837, 838, 839, 840, 841, 842, 843, 844, 845, 846, 847, 848, 849, 850, 851, 852, 853, 854, 855, 856, 857, 
   858, 859, 860, 861, 862, 863, 864, 865, 866, 867, 868, 869, 870, 871, 872, 873, 874, 875, 876, 877, 878, 879, 
   880, 881, 882, 883, 884, 885, 886, 887, 888, 889, 890, 891, 892, 893, 894, 895, 896, 897, 898, 899, 900, 901, 
   902, 903, 904, 905, 906, 907, 908, 909, 910, 911, 912, 913, 914, 915, 916, 917, 918, 919, 920, 921, 922, 923, 
   924, 925, 926, 927, 928, 929, 930, 931, 932, 933, 934, 935, 936, 937, 938, 939, 940, 941, 942, 943, 944, 945, 
   946, 947, 948, 949, 950, 951, 952, 953, 954, 955, 956, 957, 958, 959, 960, 961, 962, 963, 964, 965, 966, 967, 
   968, 969, 970, 971, 972, 973, 974, 975, 976, 977, 978, 979, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989, 
   990, 991, 992, 993, 994, 995, 996, 997, 998, 999, 1000, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 
   1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1024, 1025, 1026, 1027, 
   1028, 1029, 1030, 1031, 1032, 1033, 1034, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1043, 1044, 1045, 1046, 
   1047, 1048, 1049, 1050, 1051, 1052, 1053, 1054, 1055, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1063, 1064, 
   1065, 1066, 1067, 1068, 1069, 1070, 1071, 1072, 1073, 1074, 1075, 1076, 1077, 1078, 1079, 1080, 1081, 1082, 
   1083, 1084, 1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 1093, 1094, 1095, 1096, 1097, 1098, 1099, 1100, 
   1101, 1102, 1103, 1104, 1105, 1106, 1107, 1108, 1109, 1110, 1111, 1112, 1113, 1114, 1115, 1116, 1117, 1118, 
   1119, 1120, 1122, 1124, 1125, 1127, 1129, 1130, 1132, 1134, 1135, 1137, 1139, 1140, 1142, 1144, 1145, 1147, 
   1149, 1150, 1152, 1154, 1155, 1157, 1159, 1160, 1162, 1164, 1165, 1167, 1169, 1170, 1172, 1174, 1175, 1177, 
   1179, 1180, 1181, 1182, 1183, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1194, 1195, 1196, 
   1197, 1198, 1199, 1200, 1201, 1202, 1203, 1204, 1205, 1206, 1207, 1208, 1209, 1210, 1211, 1212, 1213, 1214, 
   1215, 1216, 1217, 1218, 1219, 1220, 1221, 1222, 1223, 1224, 1225, 1226, 1227, 1228, 1229, 1230, 1231, 1232, 
   1233, 1234, 1235, 1236, 1237, 1238, 1239, 1240, 1241, 1242, 1243, 1244, 1245, 1246, 1247, 1248, 1249, 1250, 
   1251, 1252, 1253, 1254, 1255, 1256, 1257, 1258, 1259, 1260, 1261, 1262, 1263, 1264, 1265, 1266, 1267, 1268, 
   1269, 1270, 1271, 1272, 1273, 1274, 1275, 1276, 1277, 1278, 1279, 1280, 1281, 1282, 1283, 1284, 1285, 1286, 
   1287, 1288, 1289, 1290, 1291, 1292, 1293, 1294, 1295, 1296, 1297, 1298, 1299, 1300, 1556, 1560, 1561, 1562, 
   1563, 1564, 1565, 1566, 1567, 1568, 1569, 1570, 1571, 1572, 1573, 1574, 1575, 1576, 1577, 1578, 1579, 1580, 
   1581, 1582, 1583, 1584, 1585, 1586, 1587, 1588, 1589, 1590, 1591, 1592, 1593, 1594, 1595, 1596, 1597, 1598, 
   1599, 1600, 1601, 1602, 1603, 1604, 1605, 1606, 1607, 1608, 1609, 1610, 1611, 1612, 1613, 1614, 1615, 1616, 
   1617, 1618, 1619, 1620, 1621, 1622, 1623, 1624, 1625, 1626, 1627, 1628, 1629, 1630, 1631, 1632, 1633, 1634, 
   1635, 1636, 1637, 1638, 1639, 1640, 1641, 1642, 1643, 1644, 1645, 1646, 1647, 1648, 1649, 1650, 1651, 1652, 
   1653, 1654, 1655, 1656, 1657, 1658, 1659, 1660, 1661, 1662, 1663, 1664, 1665, 1666, 1667, 1668, 1669, 1670, 
   1671, 1672, 1673, 1674, 1675, 1676, 1677, 1678, 1679, 1680, 1681, 1682, 1683, 1684, 1685, 1686, 1687, 1688, 
   1689, 1690, 1691, 1692, 1693, 1694, 1695, 1696, 1697, 1698, 1699, 1700, 1701, 1702, 1703, 1704, 1705, 1706, 
   1707, 1708, 1709, 1710, 1711, 1712, 1713, 1714, 1715, 1716, 1717, 1718, 1719, 1720, 1721, 1722, 1723, 1724, 
   1725, 1726, 1727, 1728, 1729, 1730, 1731, 1732, 1733, 1734, 1735, 1736, 1737, 1738, 1739, 1740, 1741, 1742, 
   1743, 1744, 1745, 1746, 1747, 1748, 1749, 1750, 1751, 1752, 1753, 1754, 1755, 1756, 1757, 1758, 1759, 1760, 
   1761, 1762, 1763, 1764, 1765, 1766, 1767, 1768, 1769, 1770, 1771, 1772, 1773, 1774, 1775, 1776, 1777, 1778, 
   1779, 1780, 1781, 1782, 1783, 1784, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1792, 1793, 1794, 1795, 1796, 
   1797, 1798, 1799, 1800, 1801, 1802, 1803, 1804, 1805, 1806, 1807, 1808, 1809, 1810, 1811, 1812, 1813, 2072, 
   2073, 2074, 2075, 2076, 2077, 2078, 2079, 2080, 2081, 2082, 2083, 2084, 2085, 2086, 2087, 2088, 2089, 2090, 
   2091, 2092, 2093, 2094, 2095, 2096, 2097, 2098, 2099, 2100, 2101, 2102, 2103, 2104, 2105, 2106, 2107, 2108, 
   2109, 2110, 2111, 2112, 2113, 2114, 2115, 2116, 2117, 2118, 2119, 2120, 2121, 2122, 2123, 2124, 2125, 2126, 
   2127, 2128, 2129, 2130, 2131, 2132, 2133, 2134, 2135, 2136, 2137, 2138, 2139, 2140, 2141, 2142, 2143, 2144, 
   2145, 2146, 2147, 2148, 2149, 2150, 2151, 2152, 2153, 2154, 2155, 2156, 2157, 2158, 2159, 2160, 2161, 2162, 
   2163, 2164, 2165, 2166, 2167, 2168, 2169, 2170, 2171, 2172, 2173, 2174, 2175, 2176, 2177, 2178, 2179, 2180, 
   2181, 2182, 2183, 2184, 2185, 2186, 2187, 2188, 2189, 2190, 2191, 2192, 2193, 2194, 2195, 2196, 2197, 2198, 
   2199, 2200, 2201, 2202, 2203, 2204, 2205, 2206, 2207, 2208, 2209, 2210, 2211, 2212, 2213, 2214, 2215, 2216, 
   2217, 2218, 2219, 2220, 2221, 2222, 2223, 2224, 2225, 2226, 2227, 2228, 2229, 2230, 2231, 2232, 2233, 2234, 
   2235, 2236, 2237, 2238, 2239, 2240, 2241, 2242, 2243, 2244, 2245, 2246, 2247, 2248, 2249, 2250, 2251, 2252, 
   2253, 2254, 2255, 2256, 2257, 2258, 2259, 2260, 2261, 2262, 2263, 2264, 2265, 2266, 2267, 2268, 2269, 2270, 
   2271, 2272, 2273, 2274, 2275, 2276, 2277, 2278, 2279, 2280, 2281, 2282, 2283, 2284, 2285, 2286, 2287, 2288, 
   2289, 2290, 2291, 2292, 2293, 2294, 2295, 2296, 2297, 2298, 2299, 2300, 2301, 2302, 2303, 2304, 2305, 2306, 
   2307, 2308, 2309, 2310, 2311, 2312, 2313, 2314, 2315, 2316, 2317, 2318, 2319, 2320, 2321, 2322, 2323, 2324, 
   2325, 2326, 2327, 2425]

theorem injExit : injOK exitG wiresExit = true := by
  have e : exitG = fun q => StairPlaceFast.pwN (StairPlaceFast.sw 785 1813
      ((⇑(Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host) ∘ HostOB5.hostSwap ∘
        ⇑Prefix1590.borrow) q) - 16) := funext fun q => StairPlaceFast.wireFn2_eqN _
  rw [e]
  decide +kernel

def heavy450 : List Program := [
    StairLoan.rebindMany (List.drop 37 exclusiveRoles68) (hosts1518 62 false) (renameProgram (OB5.sig 511) (renameProgram (⇑(shifted (piExt24 85))) (renameProgram (⇑(Equiv.swap (packetCarryExt24 85) (Rolling1588.g 85 3))) (renameProgram (⇑(Equiv.swap (base 719) (Rolling1588.s 85 2))) (rawSubLoan24 37 (Q6EndpointCell.ports base (base 2409))))))),
    StairLoan.rebindMany (List.drop 37 exclusiveRoles68) (hosts1518 62 false) (renameProgram (OB5.sig 511) (renameProgram (⇑(shifted (piExt24 85))) (renameProgram (⇑(Equiv.swap (packetCarryExt24 85) (Rolling1588.g 85 3))) (renameProgram ⇑(Equiv.swap (base 719) (Rolling1588.s 85 2)) [Instr.X (base 2409)])))),
    StairLoan.rebindMany (List.drop 37 exclusiveRoles68) (hosts1518 62 false) (renameProgram (OB5.sig 511) (renameProgram ⇑(shifted (piExt24 85)) [Instr.CX (base 2409) (Rolling1588.g 85 3), Instr.measureX (base 2409) [] [Correction.Z (Rolling1588.g 85 3)]])),
    StairLoan.rebindMany (List.drop 37 exclusiveRoles68) (hosts1518 62 false) (renameProgram (OB5.sig 511) (renameProgram (⇑(shifted (piExt24 85))) (Rolling1588.onPacket 85 ParityCodec5New.twist))),
    signBracketPay pay85OpenExt24,
    renameProgram (⇑(rowSwapPerm24 62)) (checkpointPrimitives.unpack 62),
    move12_62_87,
    renameProgram (⇑(rowSwapPerm24 87)) TailB2.ArchiveSeg88.restoreP]

theorem heavy450_ok :
    (coverOK (mask wiresExit) heavy450.flatten &&
      constFrom heavy450.flatten true [528, 1752, 1288, 1757] true &&
      constFrom heavy450.flatten true [528, 1752, 1288, 1752] true) = true := by
  decide +kernel

end ECDSAAdd.Entrant.MuCutW
