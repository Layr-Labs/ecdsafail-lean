import ECDSAAdd.Challenge.Contract
import ECDSAAdd.Framework.Semantics
import ECDSAAdd.Framework.WireRename
import ECDSAAdd.Framework.WireRenamePool
import ECDSAAdd.Submission.Entrant.MainT4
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
