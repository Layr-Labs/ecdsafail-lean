import ECDSAAdd.Challenge.Contract
import ECDSAAdd.Framework.Semantics
import ECDSAAdd.Framework.WireRename
import ECDSAAdd.Framework.WireRenamePool
import ECDSAAdd.Framework.Cost
import ECDSAAdd.Submission.Entrant.MainP1
import ECDSAAdd.Submission.Entrant.MainM0
import ECDSAAdd.Submission.Entrant.MainA
import ECDSAAdd.Submission.Entrant.MainW3
import ECDSAAdd.Submission.Entrant.MainT4

set_option linter.constructorNameAsVariable false

/-! Split fallback (prepared while PR #1172 validates): the `MeasCut` and
`OptSquare` sections moved verbatim out of `Entrant/Main.lean` into this
module so the per-segment `decide +kernel` certificates are checked in a
separate compilation unit from the rest of Main, bounding peak memory if
the single-module build OOMs on the runner. No declaration changed. -/

section
-- ===== MeasCut: measured clears of four chain ends in `foldRev` (-4 T) =====
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.MeasCut
open ECDSAAdd

/-! ## Quadratic polynomials over wires and their backward pullback -/

abbrev Mono := Wire × Wire
abbrev Poly := List Mono

def mval (m : Mono) (b : BasisState) : Bool := b m.1 && b m.2

def peval : Poly → BasisState → Bool
  | [], _ => false
  | m :: p, b => mval m b ^^ peval p b

/-- xor a monomial into a polynomial, cancelling an equal one. -/
def togRaw (m : Mono) : Poly → Poly
  | [] => [m]
  | n :: p => if n = m then p else n :: togRaw m p

theorem peval_togRaw (m : Mono) (p : Poly) (b : BasisState) :
    peval (togRaw m p) b = (mval m b ^^ peval p b) := by
  induction p with
  | nil => simp [togRaw, peval]
  | cons n p ih =>
    simp only [togRaw]
    split
    · next h => subst h; simp [peval]
    · simp only [peval, ih]
      cases mval m b <;> cases mval n b <;> cases peval p b <;> rfl

/-- orient a monomial -/
def nm (m : Mono) : Mono := if m.1 ≤ m.2 then m else (m.2, m.1)

theorem mval_nm (m : Mono) (b : BasisState) : mval (nm m) b = mval m b := by
  unfold nm; split
  · rfl
  · simp [mval, Bool.and_comm]

def tog (m : Mono) (p : Poly) : Poly := togRaw (nm m) p

theorem peval_tog (m : Mono) (p : Poly) (b : BasisState) :
    peval (tog m p) b = (mval m b ^^ peval p b) := by
  rw [tog, peval_togRaw, mval_nm]

def togs (q : Poly) (p : Poly) : Poly := q.foldr tog p

theorem peval_togs (q p : Poly) (b : BasisState) :
    peval (togs q p) b = (peval q b ^^ peval p b) := by
  induction q with
  | nil => simp [togs, peval]
  | cons m q ih =>
    have : togs (m :: q) p = tog m (togs q p) := rfl
    rw [this, peval_tog, ih]
    simp only [peval]
    cases mval m b <;> cases peval q b <;> cases peval p b <;> rfl

/-- Image of one monomial (over the state after `i`) as constant + polynomial over the state before `i`. -/
def subst (i : Instr) (m : Mono) : Option (Bool × Poly) :=
  match i with
  | .X a =>
    if m.1 = a then
      if m.2 = a then some (true, [m]) else some (false, [m, (m.2, m.2)])
    else if m.2 = a then some (false, [m, (m.1, m.1)]) else some (false, [m])
  | .CX c a =>
    if m.1 = a then
      if m.2 = a then some (false, [m, (c, c)]) else some (false, [m, (c, m.2)])
    else if m.2 = a then some (false, [m, (m.1, c)]) else some (false, [m])
  | .CCX c d a =>
    if m.1 = a then
      if m.2 = a then some (false, [m, (c, d)]) else none
    else if m.2 = a then none else some (false, [m])
  | .measureX a _ _ =>
    if m.1 = a then some (false, []) else if m.2 = a then some (false, []) else some (false, [m])

theorem correct_basis' (cs : List Correction) (s : State) : (correct cs s).basis = s.basis :=
  correct_basis cs s

theorem run_one_basis (i : Instr) (mt : List Bool) (s : State) (q : Wire) :
    (run [i] mt s).basis q =
      match i with
      | .X a => if q = a then !s.basis a else s.basis q
      | .CX c a => if q = a then (s.basis a ^^ s.basis c) else s.basis q
      | .CCX c d a => if q = a then (s.basis a ^^ (s.basis c && s.basis d)) else s.basis q
      | .measureX a _ _ => if q = a then false else s.basis q := by
  cases i with
  | X a => by_cases h : q = a <;> simp [run, writeBit, Function.update_apply, h]
  | CX c a => by_cases h : q = a <;> simp [run, writeBit, Function.update_apply, h]
  | CCX c d a => by_cases h : q = a <;> simp [run, writeBit, Function.update_apply, h]
  | measureX a c0 c1 =>
    by_cases h : q = a <;>
      simp [run, measureAndCorrect, correct_basis, writeBit, Function.update_apply, h]

theorem subst_sound (i : Instr) (m : Mono) (c : Bool) (q : Poly) (h : subst i m = some (c, q))
    (mt : List Bool) (s : State) :
    mval m (run [i] mt s).basis = (c ^^ peval q s.basis) := by
  obtain ⟨x, y⟩ := m
  cases i with
  | X a =>
    simp only [subst] at h
    simp only [mval, run_one_basis]
    by_cases hx : x = a <;> by_cases hy : y = a <;> simp [hx, hy] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp [peval, mval, hx, hy] <;>
      (try subst hx) <;> (try subst hy) <;>
      (cases s.basis x <;> cases s.basis y <;> simp_all)
  | CX cc a =>
    simp only [subst] at h
    simp only [mval, run_one_basis]
    by_cases hx : x = a <;> by_cases hy : y = a <;> simp [hx, hy] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp [peval, mval, hx, hy] <;>
      (try subst hx) <;> (try subst hy) <;>
      (cases s.basis x <;> cases s.basis y <;> cases s.basis cc <;> simp_all)
  | CCX cc d a =>
    simp only [subst] at h
    simp only [mval, run_one_basis]
    by_cases hx : x = a <;> by_cases hy : y = a <;> simp [hx, hy] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp [peval, mval, hx, hy] <;>
      (try subst hx) <;> (try subst hy) <;>
      (cases s.basis x <;> cases s.basis cc <;> cases s.basis d <;> simp_all)
  | measureX a c0 c1 =>
    simp only [subst] at h
    simp only [mval, run_one_basis]
    by_cases hx : x = a <;> by_cases hy : y = a <;> simp [hx, hy] at h <;> obtain ⟨rfl, rfl⟩ := h <;>
      simp [peval, mval, hx, hy]

/-- Pull a polynomial back through one instruction. -/
def pullI (i : Instr) : Poly → Option (Bool × Poly)
  | [] => some (false, [])
  | m :: p =>
    match subst i m, pullI i p with
    | some (c, q), some (c', p') => some (c ^^ c', togs q p')
    | _, _ => none

theorem pullI_sound (i : Instr) (p : Poly) (c : Bool) (p' : Poly) (h : pullI i p = some (c, p'))
    (mt : List Bool) (s : State) :
    peval p (run [i] mt s).basis = (c ^^ peval p' s.basis) := by
  induction p generalizing c p' with
  | nil => simp [pullI] at h; obtain ⟨rfl, rfl⟩ := h; simp [peval]
  | cons m p ih =>
    simp only [pullI] at h
    cases hs : subst i m with
    | none => simp [hs] at h
    | some cq =>
      obtain ⟨c1, q⟩ := cq
      cases hp : pullI i p with
      | none => simp [hs, hp] at h
      | some cp =>
        obtain ⟨c2, p2⟩ := cp
        simp [hs, hp] at h
        obtain ⟨rfl, rfl⟩ := h
        simp only [peval, subst_sound i m c1 q hs mt s, ih c2 p2 hp, peval_togs]
        cases c1 <;> cases c2 <;> cases peval q s.basis <;> cases peval p2 s.basis <;> rfl

/-- Pull back through a window given in REVERSE execution order, accumulating the constant. -/
def pullRC : Program → Bool → Poly → Option (Bool × Poly)
  | [], c, p => some (c, p)
  | i :: r, c, p =>
    match pullI i p with
    | some (c', p') => pullRC r (c ^^ c') p'
    | none => none

theorem pullRC_sound : ∀ (r : Program) (c : Bool) (p : Poly) (c' : Bool) (p' : Poly),
    pullRC r c p = some (c', p') →
    ∀ (mt : List Bool) (s : State), (c ^^ peval p (run r.reverse mt s).basis) = (c' ^^ peval p' s.basis) := by
  intro r
  induction r with
  | nil => intro c p c' p' h mt s; simp [pullRC] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | cons i r ih =>
    intro c p c' p' h mt s
    simp only [pullRC] at h
    cases hp : pullI i p with
    | none => simp [hp] at h
    | some cp =>
      obtain ⟨c1, p1⟩ := cp
      simp [hp] at h
      rw [List.reverse_cons, run_append]
      rw [pullI_sound i p c1 p1 hp, ← Bool.xor_assoc]
      exact ih (c ^^ c1) p1 c' p' h _ s

def pullR (r : Program) (p : Poly) : Option Poly :=
  match pullRC r false p with
  | some (false, p') => some p'
  | _ => none

theorem pullR_sound (r : Program) (p p' : Poly) (h : pullR r p = some p')
    (mt : List Bool) (s : State) : peval p (run r.reverse mt s).basis = peval p' s.basis := by
  unfold pullR at h
  split at h
  · next q hq =>
    simp at h; subst h
    have := pullRC_sound r false p false q hq mt s
    simpa using this
  · simp at h

/-! ## Phase bookkeeping -/

def corrVal : List Correction → BasisState → Bool
  | [], _ => false
  | .Z a :: cs, b => b a ^^ corrVal cs b
  | .CZ a c :: cs, b => (b a && b c) ^^ corrVal cs b

theorem correct_eq (cs : List Correction) (s : State) :
    correct cs s = ⟨s.phase ^^ corrVal cs s.basis, s.basis⟩ := by
  induction cs generalizing s with
  | nil => simp [correct, corrVal]
  | cons c cs ih =>
    cases c with
    | Z a => simp only [correct, ih, corrVal]; congr 1; cases s.phase <;> cases s.basis a <;> cases corrVal cs s.basis <;> rfl
    | CZ a d =>
      simp only [correct, ih, corrVal]; congr 1
      cases s.phase <;> cases (s.basis a && s.basis d) <;> cases corrVal cs s.basis <;> rfl

/-- Polynomial of a correction list, read on a state where `t` has been reset. -/
def corrPoly (t : Wire) : List Correction → Poly
  | [] => []
  | .Z a :: cs => if a = t then corrPoly t cs else tog (a, a) (corrPoly t cs)
  | .CZ a c :: cs => if a = t ∨ c = t then corrPoly t cs else tog (a, c) (corrPoly t cs)

theorem corrPoly_eval (t : Wire) (cs : List Correction) (b : BasisState) :
    peval (corrPoly t cs) b = corrVal cs (writeBit b t false) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | Z a =>
      simp only [corrPoly, corrVal]
      by_cases h : a = t
      · subst h; simp [ih, writeBit]
      · simp [h, peval_tog, ih, mval, writeBit, Function.update_of_ne h]
    | CZ a d =>
      simp only [corrPoly, corrVal]
      by_cases h : a = t ∨ d = t
      · rcases h with h | h
        · subst h; simp [ih, writeBit]
        · subst h; simp [ih, writeBit]
      · have ha : a ≠ t := fun e => h (Or.inl e)
        have hd : d ≠ t := fun e => h (Or.inr e)
        simp [h, peval_tog, ih, mval, writeBit, Function.update_of_ne ha, Function.update_of_ne hd]

theorem run_phase (p : Program) (m : List Bool) (d : Bool) (s : State) :
    run p m ⟨s.phase ^^ d, s.basis⟩ = ⟨(run p m s).phase ^^ d, (run p m s).basis⟩ := by
  induction p generalizing m s with
  | nil => rfl
  | cons i p ih =>
    cases i with
    | X a => simpa [run] using ih m ⟨s.phase, _⟩
    | CX c a => simpa [run] using ih m ⟨s.phase, _⟩
    | CCX c e a => simpa [run] using ih m ⟨s.phase, _⟩
    | measureX a c0 c1 =>
      simp only [run, measureAndCorrect, correct_eq]
      have := ih m.tail ⟨(s.phase ^^ (m.headD false && s.basis a)) ^^
        corrVal (if m.headD false = true then c1 else c0) (writeBit s.basis a false), writeBit s.basis a false⟩
      simp only at this
      rw [← this]; congr 2
      cases s.phase <;> cases d <;> cases (m.headD false && s.basis a) <;>
        cases corrVal (if m.headD false = true then c1 else c0) (writeBit s.basis a false) <;> rfl

theorem run_pad (p : Program) (m : List Bool) (k : Nat) (s : State) :
    run p (m ++ List.replicate k false) s = run p m s := by
  induction p generalizing m s k with
  | nil => rfl
  | cons i p ih =>
    cases i with
    | X a => simpa [run] using ih m k _
    | CX c a => simpa [run] using ih m k _
    | CCX c e a => simpa [run] using ih m k _
    | measureX a c0 c1 =>
      cases m with
      | nil =>
        cases k with
        | zero => rfl
        | succ k =>
          simp only [List.nil_append, List.replicate_succ, run, List.headD_cons, List.tail_cons, List.headD_nil, List.tail_nil]
          have := ih [] k (measureAndCorrect a c0 c1 false s)
          simpa using this
      | cons x m => simpa [run] using ih m k _

/-- exact-length version of a tape prefix -/
def padTo (m : List Bool) (n : Nat) : List Bool := m.take n ++ List.replicate (n - m.length) false

theorem padTo_length (m : List Bool) (n : Nat) : (padTo m n).length = n := by
  simp only [padTo, List.length_append, List.length_take, List.length_replicate]; omega

theorem run_padTo (p : Program) (m : List Bool) (s : State) :
    run p (padTo m (measurementCount p)) s = run p m s := by
  rw [padTo, run_pad, run_take]

theorem run_app_exact (p q : Program) (mp mq : List Bool) (s : State)
    (h : mp.length = measurementCount p) :
    run (p ++ q) (mp ++ mq) s = run q mq (run p mp s) := by
  rw [run_append, ← h, List.take_left, List.drop_left]

/-- In a program whose phase is restored for every tape, a measured wire equals its correction polynomial. -/
theorem meas_fact (A C : Program) (t : Wire) (c0 c1 : List Correction) (s : State)
    (hC : ∀ m, (run (A ++ .measureX t c0 c1 :: C) m s).phase = s.phase)
    (mA : List Bool) (hlen : mA.length = measurementCount A) :
    (run A mA s).basis t =
      (corrVal c1 (writeBit (run A mA s).basis t false) ^^ corrVal c0 (writeBit (run A mA s).basis t false)) := by
  have h1 := hC (mA ++ [true])
  have h0 := hC (mA ++ [false])
  rw [run_app_exact _ _ _ _ _ hlen] at h1 h0
  simp only [run, measureAndCorrect, correct_eq, List.headD_cons, List.tail_cons, Bool.true_and, Bool.false_and,
    Bool.xor_false, if_true, Bool.false_eq_true, if_false] at h1 h0
  set σ := run A mA s
  set b1 := writeBit σ.basis t false
  have e1 : (run C [] ⟨σ.phase ^^ (σ.basis t ^^ corrVal c1 b1), b1⟩).phase =
      ((run C [] ⟨σ.phase, b1⟩).phase ^^ (σ.basis t ^^ corrVal c1 b1)) :=
    congrArg State.phase (run_phase C [] (σ.basis t ^^ corrVal c1 b1) ⟨σ.phase, b1⟩)
  have e0 : (run C [] ⟨σ.phase ^^ corrVal c0 b1, b1⟩).phase =
      ((run C [] ⟨σ.phase, b1⟩).phase ^^ corrVal c0 b1) :=
    congrArg State.phase (run_phase C [] (corrVal c0 b1) ⟨σ.phase, b1⟩)
  rw [Bool.xor_assoc, e1] at h1
  rw [e0] at h0
  have : ((run C [] ⟨σ.phase, b1⟩).phase ^^ (σ.basis t ^^ corrVal c1 b1)) =
      ((run C [] ⟨σ.phase, b1⟩).phase ^^ corrVal c0 b1) := by rw [h1, h0]
  revert this
  cases (run C [] ⟨σ.phase, b1⟩).phase <;> cases σ.basis t <;> cases corrVal c1 b1 <;> cases corrVal c0 b1 <;> simp

/-! ## One site -/

def anchor (t : Wire) (c0 c1 : List Correction) : Poly :=
  tog (t, t) (togs (corrPoly t c0) (corrPoly t c1))

theorem site_fact (A W C : Program) (x y t : Wire) (c0 c1 : List Correction) (s : State)
    (hpull : pullR W.reverse (anchor t c0 c1) = some [(t, t)])
    (hC : ∀ m, (run (A ++ .CCX x y t :: (W ++ .measureX t c0 c1 :: C)) m s).phase = s.phase)
    (mA : List Bool) (hlen : mA.length = measurementCount A) :
    (run A mA s).basis t = ((run A mA s).basis x && (run A mA s).basis y) := by
  set σ := run A mA s with hσ
  set σ1 : State := ⟨σ.phase, writeBit σ.basis t (σ.basis t ^^ (σ.basis x && σ.basis y))⟩ with hσ1
  let mW := List.replicate (measurementCount W) false
  have hlenW : (mA ++ mW).length = measurementCount (A ++ .CCX x y t :: W) := by
    simp [mW, hlen, measurementCount, measurementCount_append]
  have hC' : ∀ m, (run ((A ++ .CCX x y t :: W) ++ .measureX t c0 c1 :: C) m s).phase = s.phase := by
    intro m; simpa [List.append_assoc] using hC m
  have hf := meas_fact (A ++ .CCX x y t :: W) C t c0 c1 s hC' (mA ++ mW) hlenW
  have hrun : run (A ++ .CCX x y t :: W) (mA ++ mW) s = run W mW σ1 := by
    rw [run_app_exact _ _ _ _ _ hlen]; rfl
  rw [hrun] at hf
  have hp := pullR_sound W.reverse _ _ hpull mW σ1
  rw [List.reverse_reverse] at hp
  have hz : peval (anchor t c0 c1) (run W mW σ1).basis = false := by
    rw [anchor, peval_tog, peval_togs, corrPoly_eval, corrPoly_eval, mval, hf]
    cases corrVal c1 (writeBit (run W mW σ1).basis t false) <;>
      cases corrVal c0 (writeBit (run W mW σ1).basis t false) <;> rfl
  rw [hz] at hp
  have ht1 : σ1.basis t = false := by
    have : peval [(t, t)] σ1.basis = σ1.basis t := by simp [peval, mval]
    rw [← this, ← hp]
  have : σ1.basis t = (σ.basis t ^^ (σ.basis x && σ.basis y)) := by simp [hσ1, writeBit]
  rw [this] at ht1
  revert ht1
  cases σ.basis t <;> cases (σ.basis x && σ.basis y) <;> simp

theorem site_refine (A W C : Program) (x y t : Wire) (c0 c1 : List Correction) (s : State)
    (hxt : x ≠ t) (hyt : y ≠ t)
    (hpull : pullR W.reverse (anchor t c0 c1) = some [(t, t)])
    (hC : ∀ m, (run (A ++ .CCX x y t :: (W ++ .measureX t c0 c1 :: C)) m s).phase = s.phase)
    (m' : List Bool) :
    ∃ m, run (A ++ .measureX t [] [.CZ x y] :: (W ++ .measureX t c0 c1 :: C)) m' s =
      run (A ++ .CCX x y t :: (W ++ .measureX t c0 c1 :: C)) m s := by
  let nA := measurementCount A
  let mA := padTo m' nA
  have hlen : mA.length = nA := padTo_length _ _
  refine ⟨mA ++ (m'.drop nA).tail, ?_⟩
  rw [run_app_exact _ _ _ _ _ hlen, run_append]
  have hA : run A (m'.take nA) s = run A mA s := by
    rw [show mA = padTo m' (measurementCount A) from rfl, run_padTo, run_take]
  rw [hA]
  have hf := site_fact A W C x y t c0 c1 s hpull hC mA hlen
  set σ := run A mA s
  simp only [run, measureAndCorrect, correct_eq, corrVal]
  congr 1
  simp only [State.mk.injEq]
  constructor
  · cases (List.drop nA m').headD false <;>
      simp [corrVal, writeBit, Function.update_of_ne hxt, Function.update_of_ne hyt, hf] <;>
      cases σ.phase <;> cases σ.basis x <;> cases σ.basis y <;> rfl
  · simp only [hf, Bool.xor_self]

/-! ## Scanning a stage -/

structure Site where
  k : Nat
  len : Nat
  x : Wire
  y : Wire
  t : Wire

def winOK (S : Program) (st : Site) : Bool :=
  match S.drop st.len with
  | .measureX t' c0 c1 :: _ =>
    decide (t' = st.t) && decide (st.x ≠ st.t) && decide (st.y ≠ st.t) &&
      decide (pullR (S.take st.len).reverse (anchor st.t c0 c1) = some [(st.t, st.t)])
  | _ => false

theorem winOK_spec (S : Program) (st : Site) (h : winOK S st = true) :
    ∃ W c0 c1 C, S = W ++ .measureX st.t c0 c1 :: C ∧ st.x ≠ st.t ∧ st.y ≠ st.t ∧
      pullR W.reverse (anchor st.t c0 c1) = some [(st.t, st.t)] := by
  unfold winOK at h
  split at h
  · next t' c0 c1 C hd =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨rfl, hx⟩, hy⟩, hp⟩ := h
    exact ⟨S.take st.len, c0, c1, C, by rw [← hd, List.take_append_drop], hx, hy, hp⟩
  · simp at h

def cutScan : Program → Nat → List Site → Option Program
  | S, _, [] => some S
  | [], _, _ :: _ => none
  | i :: S, pos, st :: sites =>
    if pos = st.k then
      match i with
      | .CCX x y t =>
        if x = st.x ∧ y = st.y ∧ t = st.t ∧ winOK S st = true then
          (cutScan S (pos + 1) sites).map (fun r => .measureX t [] [.CZ x y] :: r)
        else none
      | _ => none
    else (cutScan S (pos + 1) (st :: sites)).map (fun r => i :: r)

/-- Shape of a successful scan. -/
inductive Cut : Program → Program → Nat → Prop
  | done (S : Program) : Cut S S 0
  | keep (i : Instr) {S S' : Program} {n : Nat} : Cut S S' n → Cut (i :: S) (i :: S') n
  | site (x y t : Wire) (W : Program) (c0 c1 : List Correction) (C : Program) {S' : Program} {n : Nat}
      (hxt : x ≠ t) (hyt : y ≠ t)
      (hpull : pullR W.reverse (anchor t c0 c1) = some [(t, t)]) :
      Cut (W ++ .measureX t c0 c1 :: C) S' n →
      Cut (.CCX x y t :: (W ++ .measureX t c0 c1 :: C)) (.measureX t [] [.CZ x y] :: S') (n + 1)

theorem cutScan_cut : ∀ (S : Program) (pos : Nat) (sites : List Site) (S' : Program),
    cutScan S pos sites = some S' → Cut S S' sites.length := by
  intro S
  induction S with
  | nil =>
    intro pos sites S' h
    cases sites with
    | nil => simp [cutScan] at h; subst h; exact Cut.done _
    | cons st sites => simp [cutScan] at h
  | cons i S ih =>
    intro pos sites S' h
    cases sites with
    | nil => simp [cutScan] at h; subst h; exact Cut.done _
    | cons st sites =>
      simp only [cutScan] at h
      split at h
      · next hpos =>
        cases i with
        | CCX x y t =>
          simp only at h
          split at h
          · next hc =>
            obtain ⟨rfl, rfl, rfl, hw⟩ := hc
            cases hr : cutScan S (pos + 1) sites with
            | none => simp [hr] at h
            | some r =>
              simp [hr] at h; subst h
              obtain ⟨W, c0, c1, C, rfl, hx, hy, hp⟩ := winOK_spec S st hw
              exact Cut.site _ _ _ W c0 c1 C hx hy hp (ih _ _ _ hr)
          · simp at h
        | X a => simp at h
        | CX c a => simp at h
        | measureX a c0 c1 => simp at h
      · cases hr : cutScan S (pos + 1) (st :: sites) with
        | none => simp [hr] at h
        | some r => simp [hr] at h; subst h; exact Cut.keep i (ih _ _ _ hr)

theorem Cut.refine (B : Program) (s : State) {S S' : Program} {n : Nat} (h : Cut S S' n) :
    ∀ (A : Program), (∀ m, (run (A ++ (S ++ B)) m s).phase = s.phase) →
      ∀ m', ∃ m, run (A ++ (S' ++ B)) m' s = run (A ++ (S ++ B)) m s := by
  induction h with
  | done S => intro A _ m'; exact ⟨m', rfl⟩
  | keep i _ ih =>
    intro A hC m'
    have e : ∀ (T : Program), A ++ (i :: T ++ B) = (A ++ [i]) ++ (T ++ B) := by intro T; simp
    rw [e, e]
    exact ih (A ++ [i]) (by intro m; rw [← e]; exact hC m) m'
  | site x y t W c0 c1 C hxt hyt hpull _ ih =>
    intro A hC m'
    have e : ∀ (g : Instr) (T : Program), A ++ (g :: T ++ B) = (A ++ [g]) ++ (T ++ B) := by intro g T; simp
    have e2 : ∀ (g : Instr), A ++ (g :: (W ++ .measureX t c0 c1 :: C) ++ B) =
        A ++ g :: (W ++ .measureX t c0 c1 :: (C ++ B)) := by intro g; simp
    have hC0 : ∀ m, (run (A ++ .CCX x y t :: (W ++ .measureX t c0 c1 :: (C ++ B))) m s).phase = s.phase := by
      intro m; rw [← e2]; exact hC m
    have hC1 : ∀ m, (run ((A ++ [.measureX t [] [.CZ x y]]) ++ ((W ++ .measureX t c0 c1 :: C) ++ B)) m s).phase
        = s.phase := by
      intro m
      rw [← e, e2]
      obtain ⟨m0, h0⟩ := site_refine A W (C ++ B) x y t c0 c1 s hxt hyt hpull hC0 m
      rw [h0]; exact hC0 m0
    obtain ⟨m1, h1⟩ := ih (A ++ [.measureX t [] [.CZ x y]]) hC1 m'
    obtain ⟨m0, h0⟩ := site_refine A W (C ++ B) x y t c0 c1 s hxt hyt hpull hC0 m1
    refine ⟨m0, ?_⟩
    rw [e, h1, ← e, e2, h0, ← e2]

theorem Cut.toffoli {S S' : Program} {n : Nat} (h : Cut S S' n) : toffoliCount S' + n = toffoliCount S := by
  induction h with
  | done S => rfl
  | keep i _ ih => cases i <;> simp only [toffoliCount] <;> omega
  | site x y t W c0 c1 C _ _ _ _ ih => simp only [toffoliCount]; omega

theorem Cut.measurements {S S' : Program} {n : Nat} (h : Cut S S' n) :
    measurementCount S' = measurementCount S + n := by
  induction h with
  | done S => rfl
  | keep i _ ih => cases i <;> simp only [measurementCount] <;> omega
  | site x y t W c0 c1 C _ _ _ _ ih => simp only [measurementCount]; omega

theorem gateSlots_cons (i : Instr) (p : Program) :
    Challenge.gateSlots (i :: p) = Challenge.instructionSlots i + Challenge.gateSlots p := by
  simp [Challenge.gateSlots]

theorem Cut.slots {S S' : Program} {n : Nat} (h : Cut S S' n) :
    Challenge.gateSlots S' = Challenge.gateSlots S + n := by
  induction h with
  | done S => rfl
  | keep i _ ih => rw [gateSlots_cons, gateSlots_cons, ih]; omega
  | site x y t W c0 c1 C _ _ _ _ ih =>
    rw [gateSlots_cons, gateSlots_cons, ih]
    show 1 + 0 + 1 + (Challenge.gateSlots (W ++ Instr.measureX t c0 c1 :: C) + _) = 1 + Challenge.gateSlots (W ++ Instr.measureX t c0 c1 :: C) + (_ + 1)
    omega

theorem Cut.wires_sub {S S' : Program} {n : Nat} (h : Cut S S' n) : ECDSAAdd.wires S' ⊆ ECDSAAdd.wires S := by
  induction h with
  | done S => exact Finset.Subset.refl _
  | keep i _ ih => simp only [ECDSAAdd.wires]; exact Finset.union_subset_union (Finset.Subset.refl _) ih
  | site x y t W c0 c1 C _ _ _ _ ih =>
    simp only [ECDSAAdd.wires]
    refine Finset.union_subset_union ?_ ih
    intro q hq
    simp only [Instr.wires, correctionWires, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert,
      Finset.notMem_empty, or_false, false_or] at hq ⊢
    rcases hq with rfl | rfl | rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

theorem Cut.physical {S S' : Program} {n : Nat} (h : Cut S S' n) (hp : ECDSAAdd.Arithmetic.GatePhysical S) : ECDSAAdd.Arithmetic.GatePhysical S' := by
  induction h with
  | done S => exact hp
  | keep i _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hp _ List.mem_cons_self
    · exact ih (fun j hj => hp j (List.mem_cons_of_mem _ hj)) j hj
  | site x y t W c0 c1 C _ _ _ _ ih =>
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact trivial
    · exact ih (fun j hj => hp j (List.mem_cons_of_mem _ hj)) j hj

/-! ## Refinement bundle -/

structure Ref (P P' : Program) (n : Nat) : Prop where
  sim : ∀ s : State, (∀ m, (run P m s).phase = s.phase) → ∀ m', ∃ m, run P' m' s = run P m s
  tof : toffoliCount P' + n = toffoliCount P
  mc : measurementCount P' = measurementCount P + n
  sl : Challenge.gateSlots P' = Challenge.gateSlots P + n
  ws : ECDSAAdd.wires P' ⊆ ECDSAAdd.wires P
  ph : ECDSAAdd.Arithmetic.GatePhysical P → ECDSAAdd.Arithmetic.GatePhysical P'

theorem Ref.of_cut (A B : Program) {S S' : Program} {n : Nat} (h : Cut S S' n) :
    Ref (A ++ (S ++ B)) (A ++ (S' ++ B)) n where
  sim s hC m' := h.refine B s A hC m'
  tof := by simp only [toffoliCount_append]; have := h.toffoli; omega
  mc := by simp only [measurementCount_append]; have := h.measurements; omega
  sl := by simp only [Challenge.gateSlots_append]; have := h.slots; omega
  ws := by
    simp only [wires_append]
    exact Finset.union_subset_union (Finset.Subset.refl _)
      (Finset.union_subset_union h.wires_sub (Finset.Subset.refl _))
  ph hp := by
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · exact hp i (List.mem_append_left _ hi)
    · rcases List.mem_append.mp hi with hi | hi
      · exact h.physical (fun j hj => hp j (List.mem_append_right _ (List.mem_append_left _ hj))) i hi
      · exact hp i (List.mem_append_right _ (List.mem_append_right _ hi))

theorem Ref.trans {P Q R : Program} {a b : Nat} (h1 : Ref P Q a) (h2 : Ref Q R b) : Ref P R (a + b) where
  sim s hC m' := by
    have hQ : ∀ m, (run Q m s).phase = s.phase := by
      intro m; obtain ⟨m0, e⟩ := h1.sim s hC m; rw [e]; exact hC m0
    obtain ⟨m1, e1⟩ := h2.sim s hQ m'
    obtain ⟨m0, e0⟩ := h1.sim s hC m1
    exact ⟨m0, e1.trans e0⟩
  tof := by have := h1.tof; have := h2.tof; omega
  mc := by have := h1.mc; have := h2.mc; omega
  sl := by have := h1.sl; have := h2.sl; omega
  ws := h2.ws.trans h1.ws
  ph hp := h2.ph (h1.ph hp)

theorem Ref.cast {P Q P' Q' : Program} {n : Nat} (h : Ref P Q n) (eP : P = P') (eQ : Q = Q') : Ref P' Q' n := by
  subst eP; subst eQ; exact h

/-- Tail-recursive acceptance test for `cutScan`. -/
def scanOK : Program → Nat → List Site → Bool
  | _, _, [] => true
  | [], _, _ :: _ => false
  | i :: S, pos, st :: sites =>
    if pos = st.k then
      match i with
      | .CCX x y t =>
        (decide (x = st.x ∧ y = st.y ∧ t = st.t) && winOK S st) && scanOK S (pos + 1) sites
      | _ => false
    else scanOK S (pos + 1) (st :: sites)

theorem scanOK_some : ∀ (S : Program) (pos : Nat) (sites : List Site),
    scanOK S pos sites = true → ∃ S', cutScan S pos sites = some S' := by
  intro S
  induction S with
  | nil =>
    intro pos sites h
    cases sites with
    | nil => exact ⟨_, rfl⟩
    | cons st sites => simp [scanOK] at h
  | cons i S ih =>
    intro pos sites h
    cases sites with
    | nil => exact ⟨_, rfl⟩
    | cons st sites =>
      simp only [scanOK] at h
      simp only [cutScan]
      split at h
      · next hpos =>
        rw [if_pos hpos]
        cases i with
        | CCX x y t =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨⟨hx, hy, ht⟩, hw⟩, hr⟩ := h
          obtain ⟨r, hr'⟩ := ih _ _ hr
          refine ⟨.measureX t [] [.CZ x y] :: r, ?_⟩
          simp only [hx, hy, ht, hw, hr', and_self, if_true, Option.map_some]
        | X a => simp at h
        | CX c a => simp at h
        | measureX a c0 c1 => simp at h
      · next hpos =>
        rw [if_neg hpos]
        obtain ⟨r, hr'⟩ := ih _ _ h
        exact ⟨i :: r, by simp [hr']⟩

theorem cut_of_scanOK (S : Program) (sites : List Site) (h : scanOK S 0 sites = true) :
    Cut S ((cutScan S 0 sites).getD S) sites.length := by
  obtain ⟨r, hr⟩ := scanOK_some S 0 sites h
  rw [hr]
  exact cutScan_cut S 0 sites r hr

/-! ## Long windows

`cutScan` wraps its output in `Option.map` at every position, so reading a cut stage inside `decide +kernel`
first unwinds that whole recursion, which overflows the stack for stages cut thousands of instructions in.
`cutApply` builds the same program lazily, and `getD_cutScan_eq` rewrites one into the other.

A single `winOK` window of more than about 1,500 instructions also overflows. `pullRC` leaves the accumulated
constant and polynomial as unevaluated terms that the final comparison forces all at once. `chainOK` checks
the window in chunks, each against a stated literal state, which keeps the forcing depth at the chunk length.
`cut_at` turns one such certified site into a `Cut`. -/

/-- The program `cutScan` produces, built lazily (no `Option` wrapper), so the kernel can read it element by element. -/
def cutApply : Program → Nat → List Site → Program
  | S, _, [] => S
  | [], _, _ :: _ => []
  | i :: S, pos, st :: sites =>
    if pos = st.k then
      match i with
      | .CCX x y t => .measureX t [] [.CZ x y] :: cutApply S (pos + 1) sites
      | _ => i :: cutApply S (pos + 1) sites
    else i :: cutApply S (pos + 1) (st :: sites)

theorem cutScan_eq_cutApply : ∀ (S : Program) (pos : Nat) (sites : List Site) (S' : Program),
    cutScan S pos sites = some S' → S' = cutApply S pos sites := by
  intro S
  induction S with
  | nil =>
    intro pos sites S' h
    cases sites with
    | nil => simp only [cutScan, Option.some.injEq] at h; subst h; rfl
    | cons st sites => simp [cutScan] at h
  | cons i S ih =>
    intro pos sites S' h
    cases sites with
    | nil => simp only [cutScan, Option.some.injEq] at h; subst h; rfl
    | cons st sites =>
      simp only [cutScan] at h
      simp only [cutApply]
      split at h
      · next hpos =>
        rw [if_pos hpos]
        cases i with
        | CCX x y t =>
          simp only at h ⊢
          split at h
          · cases hr : cutScan S (pos + 1) sites with
            | none => simp [hr] at h
            | some r => simp [hr] at h; subst h; rw [ih _ _ _ hr]
          · simp at h
        | X a => simp at h
        | CX c a => simp at h
        | measureX a c0 c1 => simp at h
      · next hpos =>
        rw [if_neg hpos]
        cases hr : cutScan S (pos + 1) (st :: sites) with
        | none => simp [hr] at h
        | some r => simp [hr] at h; subst h; rw [ih _ _ _ hr]

theorem getD_cutScan_eq (S : Program) (sites : List Site) (h : scanOK S 0 sites = true) :
    (cutScan S 0 sites).getD S = cutApply S 0 sites := by
  obtain ⟨r, hr⟩ := scanOK_some S 0 sites h
  rw [hr, Option.getD_some]
  exact cutScan_eq_cutApply S 0 sites r hr

theorem pullRC_append (a b : Program) (c : Bool) (p : Poly) :
    pullRC (a ++ b) c p = (pullRC a c p).bind (fun q => pullRC b q.1 q.2) := by
  induction a generalizing c p with
  | nil => rfl
  | cons i a ih =>
    simp only [List.cons_append, pullRC]
    cases h : pullI i p with
    | none => rfl
    | some q => exact ih _ _

theorem pullRC_split (W : Program) (n : Nat) (c : Bool) (p : Poly) :
    pullRC W.reverse c p = (pullRC (W.drop n).reverse c p).bind (fun q => pullRC (W.take n).reverse q.1 q.2) := by
  conv_lhs => rw [← List.take_append_drop n W, List.reverse_append]
  exact pullRC_append _ _ c p

/-- Chunked pullback certificate. Each entry `(n, c', p')` claims that pulling `(c, p)` back through the suffix
`W.drop n` gives exactly `(c', p')`; the check then continues on the prefix `W.take n` from that literal state. -/
def chainOK : Program → Bool → Poly → List (Nat × Bool × Poly) → Bool → Poly → Bool
  | W, c, p, [], cf, pf => decide (pullRC W.reverse c p = some (cf, pf))
  | W, c, p, (n, c', p') :: rest, cf, pf =>
    decide (pullRC (W.drop n).reverse c p = some (c', p')) && chainOK (W.take n) c' p' rest cf pf

theorem chainOK_sound : ∀ (cs : List (Nat × Bool × Poly)) (W : Program) (c : Bool) (p : Poly) (cf : Bool) (pf : Poly),
    chainOK W c p cs cf pf = true → pullRC W.reverse c p = some (cf, pf)
  | [], W, c, p, cf, pf, h => by simpa [chainOK] using h
  | (n, c', p') :: rest, W, c, p, cf, pf, h => by
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [pullRC_split W n, h.1]
    exact chainOK_sound rest (W.take n) c' p' cf pf h.2

theorem pullR_of_chainOK (W : Program) (P q : Poly) (cs : List (Nat × Bool × Poly))
    (h : chainOK W false P cs false q = true) : pullR W.reverse P = some q := by
  unfold pullR; rw [chainOK_sound cs W false P false q h]

theorem Cut.prefix : ∀ (A : Program) {S S' : Program} {n : Nat}, Cut S S' n → Cut (A ++ S) (A ++ S') n
  | [], _, _, _, h => h
  | i :: A, _, _, _, h => Cut.keep i (Cut.prefix A h)

/-- A single measured clear at offset `k` of `P`, certified by the measurement `len` instructions later. -/
theorem cut_at (P : Program) (k len : Nat) (x y t : Wire) (c0 c1 : List Correction)
    (hk : P[k]? = some (.CCX x y t)) (hm : P[k + 1 + len]? = some (.measureX t c0 c1))
    (hxt : x ≠ t) (hyt : y ≠ t)
    (hpull : pullR ((P.drop (k + 1)).take len).reverse (anchor t c0 c1) = some [(t, t)]) :
    Cut P (P.take k ++ .measureX t [] [.CZ x y] :: P.drop (k + 1)) 1 := by
  have hk' : P.drop k = .CCX x y t :: P.drop (k + 1) := by
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hk
    rw [List.drop_eq_getElem_cons hlt, he]
  have hdd : (P.drop (k + 1)).drop len = P.drop (k + 1 + len) := by
    rw [List.drop_drop]
  have hm' : (P.drop (k + 1)).drop len = .measureX t c0 c1 :: P.drop (k + 1 + len + 1) := by
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hm
    rw [hdd, List.drop_eq_getElem_cons hlt, he]
  have hW : P.drop (k + 1) = (P.drop (k + 1)).take len ++ .measureX t c0 c1 :: P.drop (k + 1 + len + 1) := by
    rw [← hm', List.take_append_drop]
  have hc : Cut (.CCX x y t :: ((P.drop (k + 1)).take len ++ .measureX t c0 c1 :: P.drop (k + 1 + len + 1)))
      (.measureX t [] [.CZ x y] :: ((P.drop (k + 1)).take len ++ .measureX t c0 c1 :: P.drop (k + 1 + len + 1))) 1 :=
    Cut.site x y t _ c0 c1 _ hxt hyt hpull (Cut.done _)
  rw [← hW] at hc
  have h2 := Cut.prefix (P.take k) hc
  rw [← hk', List.take_append_drop] at h2
  exact h2

end ECDSAAdd.Entrant.MeasCut

/-! ## Measured clears of four chain ends in `foldRev` -/

namespace ECDSAAdd.Entrant.OptSquare
open ECDSAAdd ECDSAAdd.Entrant ECDSAAdd.Entrant.MeasCut ECDSAAdd.Entrant.W4_Toom4_Square

def sitesF : List Site := [⟨116, 141, 5653, 4305, 5572⟩, ⟨216, 427, 5638, 4277, 5535⟩, ⟨612, 540, 5570, 4574, 5521⟩, ⟨680, 107, 4471, 4603, 5530⟩, ⟨752, 110, 5570, 4373, 5655⟩, ⟨826, 113, 5530, 4335, 5573⟩, ⟨902, 116, 5655, 4965, 5027⟩, ⟨980, 105, 5573, 5123, 4893⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okF : scanOK OptSquareMidCutV2.pFR_orig 0 sitesF = true := by decide +kernel

def foldRevCut : Program := (cutScan OptSquareMidCutV2.pFR_orig 0 sitesF).getD OptSquareMidCutV2.pFR_orig

theorem cutF : Cut OptSquareMidCutV2.pFR_orig foldRevCut 8 := by
  unfold foldRevCut; exact cut_of_scanOK _ sitesF okF

/-- Everything of `coreO24_Opt` before the reverse fold `pFR_orig`. -/
def preFR : Program :=
  leavesMakeOpt ++ (OptSquareMidCutV2.pIF_opt ++ OptSquareMidCutV2.pCF_opt ++ OptSquareMidCutV2.pFF_opt ++
    OptSquareMidCutV2.pQP_orig)

/-- Everything of `coreO24_Opt` after the reverse fold `pFR_orig`. -/
def postFR : Program := OptSquareMidCutV2.pCR_opt ++ OptSquareMidCutV2.pIR_opt ++ leavesClearOpt

/-- `coreO24_Opt38` with eight uncompute Toffolis of `foldRev` replaced by `measureX _ [] [CZ _ _]`. -/
def coreO24_Cut0 : Program := preFR ++ (foldRevCut ++ postFR)

attribute [local irreducible] leavesMakeOpt leavesClearOpt OptSquareMidCutV2.pIF_opt OptSquareMidCutV2.pCF_opt
  OptSquareMidCutV2.pFF_opt OptSquareMidCutV2.pQP_orig OptSquareMidCutV2.pFR_orig OptSquareMidCutV2.pCR_opt
  OptSquareMidCutV2.pIR_opt in
theorem coreO24_Opt_split : OptSquareMidCutV2.coreO24_Opt38 = preFR ++ (OptSquareMidCutV2.pFR_orig ++ postFR) := by
  simp only [OptSquareMidCutV2.coreO24_Opt38, OptSquareMidCutV2.toom4MidOpt38, preFR, postFR, List.append_assoc]

attribute [local irreducible] preFR postFR OptSquareMidCutV2.pFR_orig foldRevCut in
theorem coreO24_Cut0_ref : Ref OptSquareMidCutV2.coreO24_Opt38 coreO24_Cut0 8 :=
  (Ref.of_cut preFR postFR cutF).cast coreO24_Opt_split.symm rfl

/-! One more measured clear, in the `qprogTq` stage `pQP_orig` (found by running `winOK` on every `CCX` of every core stage). -/

def sitesQ : List Site := [⟨3846, 1209, 5101, 33, 5099⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ : scanOK OptSquareMidCutV2.pQP_orig 0 sitesQ = true := by decide +kernel

def qpCut : Program := (cutScan OptSquareMidCutV2.pQP_orig 0 sitesQ).getD OptSquareMidCutV2.pQP_orig

theorem cutQ : Cut OptSquareMidCutV2.pQP_orig qpCut 1 := by
  unfold qpCut; exact cut_of_scanOK _ sitesQ okQ

theorem qpCut_eq : qpCut = cutApply OptSquareMidCutV2.pQP_orig 0 sitesQ := by
  unfold qpCut; exact getD_cutScan_eq _ _ okQ

theorem foldRevCut_eq : foldRevCut = cutApply OptSquareMidCutV2.pFR_orig 0 sitesF := by
  unfold foldRevCut; exact getD_cutScan_eq _ _ okF

/-- Everything of `coreO24_Opt38` before `pQP_orig`. -/
def preQP : Program :=
  leavesMakeOpt ++ (OptSquareMidCutV2.pIF_opt ++ OptSquareMidCutV2.pCF_opt ++ OptSquareMidCutV2.pFF_opt)

attribute [local irreducible] leavesMakeOpt OptSquareMidCutV2.pIF_opt OptSquareMidCutV2.pCF_opt
  OptSquareMidCutV2.pFF_opt OptSquareMidCutV2.pQP_orig foldRevCut postFR in
theorem coreO24_Cut0_split :
    coreO24_Cut0 = preQP ++ (OptSquareMidCutV2.pQP_orig ++ (foldRevCut ++ postFR)) := by
  simp only [coreO24_Cut0, preFR, preQP, List.append_assoc]

/-- `coreO24_Opt38` with nine uncompute Toffolis replaced by measured clears (`42,402 T`). -/
def coreO24_Cut9 : Program := preQP ++ (qpCut ++ (foldRevCut ++ postFR))

attribute [local irreducible] preQP qpCut foldRevCut postFR OptSquareMidCutV2.pQP_orig coreO24_Cut0 in
theorem coreO24_Cut9_ref : Ref OptSquareMidCutV2.coreO24_Opt38 coreO24_Cut9 9 :=
  coreO24_Cut0_ref.trans ((Ref.of_cut preQP (foldRevCut ++ postFR) cutQ).cast coreO24_Cut0_split.symm rfl)

/-! One more measured clear whose window crosses from the `qprogTq` stage into `foldRev`: the uncompute `CCX`
at offset 5026 of `qpCut` is certified by the measurement of its target 1133 instructions later, inside
`foldRevCut` (found by running `winOK` on every `CCX` of the merged stages `qpCut ++ foldRevCut`; a per-stage scan
cannot see it because its window spans the stage boundary). -/

def sitesQF : List Site := [⟨5026, 1133, 4113, 4471, 5529⟩]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQF : scanOK (qpCut ++ foldRevCut) 0 sitesQF = true := by
  rw [qpCut_eq, foldRevCut_eq]; decide +kernel

def qfCut : Program := (cutScan (qpCut ++ foldRevCut) 0 sitesQF).getD (qpCut ++ foldRevCut)

theorem cutQF : Cut (qpCut ++ foldRevCut) qfCut 1 := by
  unfold qfCut; exact cut_of_scanOK _ sitesQF okQF

attribute [local irreducible] preQP qpCut foldRevCut postFR in
theorem coreO24_Cut9_split : coreO24_Cut9 = preQP ++ ((qpCut ++ foldRevCut) ++ postFR) := by
  simp only [coreO24_Cut9, List.append_assoc]

/-- `coreO24_Opt38` with ten uncompute Toffolis replaced by measured clears (`42,401 T`). -/
def coreO24_Cut10 : Program := preQP ++ (qfCut ++ postFR)

attribute [local irreducible] preQP qpCut foldRevCut qfCut postFR coreO24_Cut9 in
theorem coreO24_Cut10_ref : Ref OptSquareMidCutV2.coreO24_Opt38 coreO24_Cut10 10 :=
  coreO24_Cut9_ref.trans ((Ref.of_cut preQP postFR cutQF).cast coreO24_Cut9_split.symm rfl)

/-! One more measured clear with a long window: the uncompute `CCX` at offset 7130 of `qfCut` (offset 1141 of
`foldRevCut`) is certified by the measurement of its target 2,795 instructions later. The pullback is checked in
five chunks of 559 instructions with `chainOK`; a single `winOK` over 2,795 instructions overflows the kernel stack. -/

theorem qfCut_eq : qfCut = cutApply (qpCut ++ foldRevCut) 0 sitesQF := by
  unfold qfCut; exact getD_cutScan_eq _ _ okQF

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okR_k : qfCut[7130]? = some (.CCX 5573 4574 5029) := by
  rw [qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okR_m : qfCut[7130 + 1 + 2795]? = some (.measureX 5029 [] [.CZ 5546 4192]) := by
  rw [qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okR_chain : chainOK ((qfCut.drop (7130 + 1)).take 2795) false (anchor 5029 [] [.CZ 5546 4192])
    [(2236, false, [(5029, 5029)]), (1677, false, [(5029, 5029)]), (1118, false, [(5029, 5029)]),
      (559, false, [(5029, 5029)])] false [(5029, 5029)] = true := by
  rw [qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

def qfCut2 : Program := qfCut.take 7130 ++ .measureX 5029 [] [.CZ 5573 4574] :: qfCut.drop (7130 + 1)

theorem cutR : Cut qfCut qfCut2 1 :=
  cut_at qfCut 7130 2795 5573 4574 5029 [] [.CZ 5546 4192] okR_k okR_m (by decide) (by decide)
    (pullR_of_chainOK _ _ _ _ okR_chain)

/-- One more measured clear in `qfCut2` (offset 3902 of `qpCut`): certified by the measurement
of its target 1,829 instructions later. Found by a higher-cap `winOK` scan (pullback polynomial
reaches 466 monomials); checked per segment in 75-instruction declarations (coarser/single-declaration chunks OOM-killed the kernel). -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_k : qfCut2[3902]? = some (.CCX 5527 12 5100) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_m : qfCut2[3902 + 1 + 1829]? = some (.measureX 5100 [] [.CZ 5652 2]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

/-- Per-segment pullback certificates for the `okQ2` window (75-instruction
segments, each its own declaration so kernel checking/memory is bounded per
segment; a single-declaration `chainOK` over this window OOM-killed the
kernel). Segment `[lo, hi)` claims pulling the state at `hi` back through
that slice alone gives exactly the state at `lo`. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_0 : pullRC ((((((((((((((((((((((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).take 1500).take 1425).take 1350).take 1275).take 1200).take 1125).take 1050).take 975).take 900).take 825).take 750).take 675).take 600).take 525).take 450).take 375).take 300).take 225).take 150).take 75).reverse false
    [(5100, 5100)] =
    some (false, [(5100, 5100)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_75 : pullRC ((((((((((((((((((((((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).take 1500).take 1425).take 1350).take 1275).take 1200).take 1125).take 1050).take 975).take 900).take 825).take 750).take 675).take 600).take 525).take 450).take 375).take 300).take 225).take 150).drop 75).reverse false
    [(5100, 5100)] =
    some (false, [(5100, 5100)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_150 : pullRC (((((((((((((((((((((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).take 1500).take 1425).take 1350).take 1275).take 1200).take 1125).take 1050).take 975).take 900).take 825).take 750).take 675).take 600).take 525).take 450).take 375).take 300).take 225).drop 150).reverse false
    [(5100, 5100)] =
    some (false, [(5100, 5100)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_225 : pullRC ((((((((((((((((((((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).take 1500).take 1425).take 1350).take 1275).take 1200).take 1125).take 1050).take 975).take 900).take 825).take 750).take 675).take 600).take 525).take 450).take 375).take 300).drop 225).reverse false
    [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (4267, 4267), (12, 4266), (4266, 4266), (10, 4265), (4265, 4265), (8, 4263),
    (4263, 4263), (6, 4180), (4180, 4180), (4, 5102), (5102, 5102), (2, 5652)] =
    some (false, [(5100, 5100)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_300 : pullRC (((((((((((((((((((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).take 1500).take 1425).take 1350).take 1275).take 1200).take 1125).take 1050).take 975).take 900).take 825).take 750).take 675).take 600).take 525).take 450).take 375).drop 300).reverse false
    [(2, 5652), (5102, 5102), (4, 5102), (4180, 4180), (6, 4180), (4263, 4263), (8, 4263), (4265, 4265), (10,
    4265), (4266, 4266), (12, 4266), (4267, 4267), (14, 4267), (4268, 4268), (16, 4268), (4269, 4269), (18, 4269),
    (4270, 4270), (20, 4270), (4271, 4271), (22, 4271), (4272, 4272), (24, 4272), (4273, 4273), (26, 4273), (4274,
    4274), (28, 4274), (4275, 4275), (30, 4275), (4276, 4276), (32, 4276), (4277, 4277), (34, 4277), (4278, 4278),
    (36, 4278), (4279, 4279), (4311, 4311), (37, 4246), (4246, 4246), (35, 4475), (4475, 4475), (33, 4474), (4474,
    4474), (31, 4476), (4476, 4476), (29, 4473), (4473, 4473), (27, 4477), (4477, 4477), (25, 4472), (4472, 4472),
    (23, 4250), (4250, 4250), (21, 4249), (4249, 4249), (19, 4248), (4248, 4248), (17, 4247), (4247, 4247), (15,
    4181), (4181, 4181), (13, 4182), (4182, 4182), (11, 4183), (4183, 4183), (9, 4264), (4264, 4264), (7, 4115),
    (4115, 4115), (5, 5542), (5542, 5542), (3, 5100), (5100, 5100)] =
    some (false, [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (4267, 4267), (12, 4266), (4266, 4266), (10, 4265), (4265, 4265), (8, 4263),
    (4263, 4263), (6, 4180), (4180, 4180), (4, 5102), (5102, 5102), (2, 5652)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_375 : pullRC ((((((((((((((((((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).take 1500).take 1425).take 1350).take 1275).take 1200).take 1125).take 1050).take 975).take 900).take 825).take 750).take 675).take 600).take 525).take 450).drop 375).reverse false
    [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (13, 4182), (4181, 4181), (15, 4181), (4247, 4247), (17, 4247), (4248, 4248),
    (19, 4248), (4249, 4249), (21, 4249), (4250, 4250), (23, 4250), (4472, 4472), (25, 4472), (4477, 4477), (27,
    4477), (4473, 4473), (29, 4473), (4476, 4476), (31, 4476), (4474, 4474), (33, 4474), (4475, 4475), (35, 4475),
    (4246, 4246), (37, 4246), (4311, 4311), (39, 4311), (4310, 4310), (41, 4310), (4309, 4309), (43, 4309), (4308,
    4308), (45, 4308), (4307, 4307), (47, 4307), (4306, 4306), (49, 4306), (4305, 4305), (51, 4305), (4304, 4304),
    (53, 4304), (4303, 4303), (55, 4303), (4302, 4302), (57, 4302), (4301, 4301), (59, 4301), (4300, 4300), (61,
    4300), (4299, 4299), (4292, 4292), (62, 4291), (4291, 4291), (60, 4290), (4290, 4290), (58, 4289), (4289,
    4289), (56, 4288), (4288, 4288), (54, 4287), (4287, 4287), (52, 4286), (4286, 4286), (50, 4285), (4285, 4285),
    (48, 4284), (4284, 4284), (46, 4283), (4283, 4283), (44, 4282), (4282, 4282), (42, 4281), (4281, 4281), (40,
    4280), (4280, 4280), (38, 4279), (4279, 4279), (36, 4278), (4278, 4278), (34, 4277), (4277, 4277), (32, 4276),
    (4276, 4276), (30, 4275), (4275, 4275), (28, 4274), (4274, 4274), (26, 4273), (4273, 4273), (24, 4272), (4272,
    4272), (22, 4271), (4271, 4271), (20, 4270), (4270, 4270), (18, 4269), (4269, 4269), (16, 4268), (4268, 4268),
    (14, 4267), (4267, 4267), (12, 4266), (4266, 4266), (10, 4265), (4265, 4265), (8, 4263), (4263, 4263), (6,
    4180), (4180, 4180), (4, 5102), (5102, 5102), (2, 5652)] =
    some (false, [(2, 5652), (5102, 5102), (4, 5102), (4180, 4180), (6, 4180), (4263, 4263), (8, 4263), (4265, 4265), (10,
    4265), (4266, 4266), (12, 4266), (4267, 4267), (14, 4267), (4268, 4268), (16, 4268), (4269, 4269), (18, 4269),
    (4270, 4270), (20, 4270), (4271, 4271), (22, 4271), (4272, 4272), (24, 4272), (4273, 4273), (26, 4273), (4274,
    4274), (28, 4274), (4275, 4275), (30, 4275), (4276, 4276), (32, 4276), (4277, 4277), (34, 4277), (4278, 4278),
    (36, 4278), (4279, 4279), (4311, 4311), (37, 4246), (4246, 4246), (35, 4475), (4475, 4475), (33, 4474), (4474,
    4474), (31, 4476), (4476, 4476), (29, 4473), (4473, 4473), (27, 4477), (4477, 4477), (25, 4472), (4472, 4472),
    (23, 4250), (4250, 4250), (21, 4249), (4249, 4249), (19, 4248), (4248, 4248), (17, 4247), (4247, 4247), (15,
    4181), (4181, 4181), (13, 4182), (4182, 4182), (11, 4183), (4183, 4183), (9, 4264), (4264, 4264), (7, 4115),
    (4115, 4115), (5, 5542), (5542, 5542), (3, 5100), (5100, 5100)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_450 : pullRC (((((((((((((((((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).take 1500).take 1425).take 1350).take 1275).take 1200).take 1125).take 1050).take 975).take 900).take 825).take 750).take 675).take 600).take 525).drop 450).reverse false
    [(2, 5652), (5102, 5102), (4, 5102), (4180, 4180), (6, 4180), (4263, 4263), (8, 4263), (4265, 4265), (10,
    4265), (4266, 4266), (12, 4266), (4267, 4267), (14, 4267), (4268, 4268), (16, 4268), (4269, 4269), (18, 4269),
    (4270, 4270), (20, 4270), (4271, 4271), (22, 4271), (4272, 4272), (24, 4272), (4273, 4273), (26, 4273), (4274,
    4274), (28, 4274), (4275, 4275), (30, 4275), (4276, 4276), (32, 4276), (4277, 4277), (34, 4277), (4278, 4278),
    (36, 4278), (4279, 4279), (38, 4279), (4280, 4280), (40, 4280), (4281, 4281), (42, 4281), (4282, 4282), (44,
    4282), (4283, 4283), (46, 4283), (4284, 4284), (48, 4284), (4285, 4285), (50, 4285), (4286, 4286), (52, 4286),
    (4287, 4287), (54, 4287), (4288, 4288), (56, 4288), (4289, 4289), (58, 4289), (4290, 4290), (60, 4290), (4291,
    4291), (62, 4291), (4292, 4292), (64, 4292), (4293, 4293), (66, 4293), (5026, 5026), (68, 5026), (5025, 5025),
    (70, 5025), (5024, 5024), (72, 5024), (5023, 5023), (74, 5023), (5022, 5022), (76, 5022), (5020, 5020), (78,
    5020), (5018, 5018), (80, 5018), (5017, 5017), (82, 5017), (5015, 5015), (84, 5015), (5013, 5013), (86, 5013),
    (5012, 5012), (5116, 5116), (87, 5117), (5117, 5117), (85, 5118), (5118, 5118), (83, 5119), (5119, 5119), (81,
    5120), (5120, 5120), (79, 5121), (5121, 5121), (77, 5122), (5122, 5122), (75, 5123), (5123, 5123), (73, 5124),
    (5124, 5124), (71, 5125), (5125, 5125), (69, 5126), (5126, 5126), (67, 4297), (4297, 4297), (65, 4298), (4298,
    4298), (63, 4299), (4299, 4299), (61, 4300), (4300, 4300), (59, 4301), (4301, 4301), (57, 4302), (4302, 4302),
    (55, 4303), (4303, 4303), (53, 4304), (4304, 4304), (51, 4305), (4305, 4305), (49, 4306), (4306, 4306), (47,
    4307), (4307, 4307), (45, 4308), (4308, 4308), (43, 4309), (4309, 4309), (41, 4310), (4310, 4310), (39, 4311),
    (4311, 4311), (37, 4246), (4246, 4246), (35, 4475), (4475, 4475), (33, 4474), (4474, 4474), (31, 4476), (4476,
    4476), (29, 4473), (4473, 4473), (27, 4477), (4477, 4477), (25, 4472), (4472, 4472), (23, 4250), (4250, 4250),
    (21, 4249), (4249, 4249), (19, 4248), (4248, 4248), (17, 4247), (4247, 4247), (15, 4181), (4181, 4181), (13,
    4182), (4182, 4182), (11, 4183), (4183, 4183), (9, 4264), (4264, 4264), (7, 4115), (4115, 4115), (5, 5542),
    (5542, 5542), (3, 5100), (5100, 5100)] =
    some (false, [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (13, 4182), (4181, 4181), (15, 4181), (4247, 4247), (17, 4247), (4248, 4248),
    (19, 4248), (4249, 4249), (21, 4249), (4250, 4250), (23, 4250), (4472, 4472), (25, 4472), (4477, 4477), (27,
    4477), (4473, 4473), (29, 4473), (4476, 4476), (31, 4476), (4474, 4474), (33, 4474), (4475, 4475), (35, 4475),
    (4246, 4246), (37, 4246), (4311, 4311), (39, 4311), (4310, 4310), (41, 4310), (4309, 4309), (43, 4309), (4308,
    4308), (45, 4308), (4307, 4307), (47, 4307), (4306, 4306), (49, 4306), (4305, 4305), (51, 4305), (4304, 4304),
    (53, 4304), (4303, 4303), (55, 4303), (4302, 4302), (57, 4302), (4301, 4301), (59, 4301), (4300, 4300), (61,
    4300), (4299, 4299), (4292, 4292), (62, 4291), (4291, 4291), (60, 4290), (4290, 4290), (58, 4289), (4289,
    4289), (56, 4288), (4288, 4288), (54, 4287), (4287, 4287), (52, 4286), (4286, 4286), (50, 4285), (4285, 4285),
    (48, 4284), (4284, 4284), (46, 4283), (4283, 4283), (44, 4282), (4282, 4282), (42, 4281), (4281, 4281), (40,
    4280), (4280, 4280), (38, 4279), (4279, 4279), (36, 4278), (4278, 4278), (34, 4277), (4277, 4277), (32, 4276),
    (4276, 4276), (30, 4275), (4275, 4275), (28, 4274), (4274, 4274), (26, 4273), (4273, 4273), (24, 4272), (4272,
    4272), (22, 4271), (4271, 4271), (20, 4270), (4270, 4270), (18, 4269), (4269, 4269), (16, 4268), (4268, 4268),
    (14, 4267), (4267, 4267), (12, 4266), (4266, 4266), (10, 4265), (4265, 4265), (8, 4263), (4263, 4263), (6,
    4180), (4180, 4180), (4, 5102), (5102, 5102), (2, 5652)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_525 : pullRC ((((((((((((((((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).take 1500).take 1425).take 1350).take 1275).take 1200).take 1125).take 1050).take 975).take 900).take 825).take 750).take 675).take 600).drop 525).reverse false
    [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (13, 4182), (4181, 4181), (15, 4181), (4247, 4247), (17, 4247), (4248, 4248),
    (19, 4248), (4249, 4249), (21, 4249), (4250, 4250), (23, 4250), (4472, 4472), (25, 4472), (4477, 4477), (27,
    4477), (4473, 4473), (29, 4473), (4476, 4476), (31, 4476), (4474, 4474), (33, 4474), (4475, 4475), (35, 4475),
    (4246, 4246), (37, 4246), (4311, 4311), (39, 4311), (4310, 4310), (41, 4310), (4309, 4309), (43, 4309), (4308,
    4308), (45, 4308), (4307, 4307), (47, 4307), (4306, 4306), (49, 4306), (4305, 4305), (51, 4305), (4304, 4304),
    (53, 4304), (4303, 4303), (55, 4303), (4302, 4302), (57, 4302), (4301, 4301), (59, 4301), (4300, 4300), (61,
    4300), (4299, 4299), (63, 4299), (4298, 4298), (65, 4298), (4297, 4297), (67, 4297), (5126, 5126), (69, 5126),
    (5125, 5125), (71, 5125), (5124, 5124), (73, 5124), (5123, 5123), (75, 5123), (5122, 5122), (77, 5122), (5121,
    5121), (79, 5121), (5120, 5120), (81, 5120), (5119, 5119), (83, 5119), (5118, 5118), (85, 5118), (5117, 5117),
    (87, 5117), (5116, 5116), (89, 5116), (5115, 5115), (91, 5115), (5114, 5114), (93, 5114), (5113, 5113), (95,
    5113), (5112, 5112), (97, 5112), (5111, 5111), (99, 5111), (5110, 5110), (101, 5110), (4958, 4958), (103,
    4958), (4959, 4959), (105, 4959), (4960, 4960), (107, 4960), (4961, 4961), (109, 4961), (4962, 4962), (111,
    4962), (4963, 4963), (4990, 4990), (112, 4992), (4992, 4992), (110, 4993), (4993, 4993), (108, 4995), (4995,
    4995), (106, 4997), (4997, 4997), (104, 4998), (4998, 4998), (102, 5000), (5000, 5000), (100, 5002), (5002,
    5002), (98, 5003), (5003, 5003), (96, 5005), (5005, 5005), (94, 5007), (5007, 5007), (92, 5008), (5008, 5008),
    (90, 5010), (5010, 5010), (88, 5012), (5012, 5012), (86, 5013), (5013, 5013), (84, 5015), (5015, 5015), (82,
    5017), (5017, 5017), (80, 5018), (5018, 5018), (78, 5020), (5020, 5020), (76, 5022), (5022, 5022), (74, 5023),
    (5023, 5023), (72, 5024), (5024, 5024), (70, 5025), (5025, 5025), (68, 5026), (5026, 5026), (66, 4293), (4293,
    4293), (64, 4292), (4292, 4292), (62, 4291), (4291, 4291), (60, 4290), (4290, 4290), (58, 4289), (4289, 4289),
    (56, 4288), (4288, 4288), (54, 4287), (4287, 4287), (52, 4286), (4286, 4286), (50, 4285), (4285, 4285), (48,
    4284), (4284, 4284), (46, 4283), (4283, 4283), (44, 4282), (4282, 4282), (42, 4281), (4281, 4281), (40, 4280),
    (4280, 4280), (38, 4279), (4279, 4279), (36, 4278), (4278, 4278), (34, 4277), (4277, 4277), (32, 4276), (4276,
    4276), (30, 4275), (4275, 4275), (28, 4274), (4274, 4274), (26, 4273), (4273, 4273), (24, 4272), (4272, 4272),
    (22, 4271), (4271, 4271), (20, 4270), (4270, 4270), (18, 4269), (4269, 4269), (16, 4268), (4268, 4268), (14,
    4267), (4267, 4267), (12, 4266), (4266, 4266), (10, 4265), (4265, 4265), (8, 4263), (4263, 4263), (6, 4180),
    (4180, 4180), (4, 5102), (5102, 5102), (2, 5652)] =
    some (false, [(2, 5652), (5102, 5102), (4, 5102), (4180, 4180), (6, 4180), (4263, 4263), (8, 4263), (4265, 4265), (10,
    4265), (4266, 4266), (12, 4266), (4267, 4267), (14, 4267), (4268, 4268), (16, 4268), (4269, 4269), (18, 4269),
    (4270, 4270), (20, 4270), (4271, 4271), (22, 4271), (4272, 4272), (24, 4272), (4273, 4273), (26, 4273), (4274,
    4274), (28, 4274), (4275, 4275), (30, 4275), (4276, 4276), (32, 4276), (4277, 4277), (34, 4277), (4278, 4278),
    (36, 4278), (4279, 4279), (38, 4279), (4280, 4280), (40, 4280), (4281, 4281), (42, 4281), (4282, 4282), (44,
    4282), (4283, 4283), (46, 4283), (4284, 4284), (48, 4284), (4285, 4285), (50, 4285), (4286, 4286), (52, 4286),
    (4287, 4287), (54, 4287), (4288, 4288), (56, 4288), (4289, 4289), (58, 4289), (4290, 4290), (60, 4290), (4291,
    4291), (62, 4291), (4292, 4292), (64, 4292), (4293, 4293), (66, 4293), (5026, 5026), (68, 5026), (5025, 5025),
    (70, 5025), (5024, 5024), (72, 5024), (5023, 5023), (74, 5023), (5022, 5022), (76, 5022), (5020, 5020), (78,
    5020), (5018, 5018), (80, 5018), (5017, 5017), (82, 5017), (5015, 5015), (84, 5015), (5013, 5013), (86, 5013),
    (5012, 5012), (5116, 5116), (87, 5117), (5117, 5117), (85, 5118), (5118, 5118), (83, 5119), (5119, 5119), (81,
    5120), (5120, 5120), (79, 5121), (5121, 5121), (77, 5122), (5122, 5122), (75, 5123), (5123, 5123), (73, 5124),
    (5124, 5124), (71, 5125), (5125, 5125), (69, 5126), (5126, 5126), (67, 4297), (4297, 4297), (65, 4298), (4298,
    4298), (63, 4299), (4299, 4299), (61, 4300), (4300, 4300), (59, 4301), (4301, 4301), (57, 4302), (4302, 4302),
    (55, 4303), (4303, 4303), (53, 4304), (4304, 4304), (51, 4305), (4305, 4305), (49, 4306), (4306, 4306), (47,
    4307), (4307, 4307), (45, 4308), (4308, 4308), (43, 4309), (4309, 4309), (41, 4310), (4310, 4310), (39, 4311),
    (4311, 4311), (37, 4246), (4246, 4246), (35, 4475), (4475, 4475), (33, 4474), (4474, 4474), (31, 4476), (4476,
    4476), (29, 4473), (4473, 4473), (27, 4477), (4477, 4477), (25, 4472), (4472, 4472), (23, 4250), (4250, 4250),
    (21, 4249), (4249, 4249), (19, 4248), (4248, 4248), (17, 4247), (4247, 4247), (15, 4181), (4181, 4181), (13,
    4182), (4182, 4182), (11, 4183), (4183, 4183), (9, 4264), (4264, 4264), (7, 4115), (4115, 4115), (5, 5542),
    (5542, 5542), (3, 5100), (5100, 5100)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_600 : pullRC (((((((((((((((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).take 1500).take 1425).take 1350).take 1275).take 1200).take 1125).take 1050).take 975).take 900).take 825).take 750).take 675).drop 600).reverse false
    [(2, 5652), (5102, 5102), (4, 5102), (4180, 4180), (6, 4180), (4263, 4263), (8, 4263), (4265, 4265), (10,
    4265), (4266, 4266), (12, 4266), (4267, 4267), (14, 4267), (4268, 4268), (16, 4268), (4269, 4269), (18, 4269),
    (4270, 4270), (20, 4270), (4271, 4271), (22, 4271), (4272, 4272), (24, 4272), (4273, 4273), (26, 4273), (4274,
    4274), (28, 4274), (4275, 4275), (30, 4275), (4276, 4276), (32, 4276), (4277, 4277), (34, 4277), (4278, 4278),
    (36, 4278), (4279, 4279), (38, 4279), (4280, 4280), (40, 4280), (4281, 4281), (42, 4281), (4282, 4282), (44,
    4282), (4283, 4283), (46, 4283), (4284, 4284), (48, 4284), (4285, 4285), (50, 4285), (4286, 4286), (52, 4286),
    (4287, 4287), (54, 4287), (4288, 4288), (56, 4288), (4289, 4289), (58, 4289), (4290, 4290), (60, 4290), (4291,
    4291), (62, 4291), (4292, 4292), (64, 4292), (4293, 4293), (66, 4293), (5026, 5026), (68, 5026), (5025, 5025),
    (70, 5025), (5024, 5024), (72, 5024), (5023, 5023), (74, 5023), (5022, 5022), (76, 5022), (5020, 5020), (78,
    5020), (5018, 5018), (80, 5018), (5017, 5017), (82, 5017), (5015, 5015), (84, 5015), (5013, 5013), (86, 5013),
    (5012, 5012), (88, 5012), (5010, 5010), (90, 5010), (5008, 5008), (92, 5008), (5007, 5007), (94, 5007), (5005,
    5005), (96, 5005), (5003, 5003), (98, 5003), (5002, 5002), (100, 5002), (5000, 5000), (102, 5000), (4998,
    4998), (104, 4998), (4997, 4997), (106, 4997), (4995, 4995), (108, 4995), (4993, 4993), (110, 4993), (4992,
    4992), (112, 4992), (4990, 4990), (114, 4990), (4988, 4988), (116, 4988), (4987, 4987), (118, 4987), (4985,
    4985), (120, 4985), (4983, 4983), (122, 4983), (4982, 4982), (124, 4982), (4980, 4980), (126, 4980), (4978,
    4978), (128, 4978), (5453, 5453), (130, 5453), (4313, 4313), (132, 4313), (4315, 4315), (134, 4315), (4317,
    4317), (136, 4317), (4319, 4319), (4320, 4320), (137, 4318), (4318, 4318), (135, 4316), (4316, 4316), (133,
    4314), (4314, 4314), (131, 4312), (4312, 4312), (129, 4977), (4977, 4977), (127, 4975), (4975, 4975), (125,
    4973), (4973, 4973), (123, 4972), (4972, 4972), (121, 4970), (4970, 4970), (119, 4968), (4968, 4968), (117,
    4967), (4967, 4967), (115, 4965), (4965, 4965), (113, 4963), (4963, 4963), (111, 4962), (4962, 4962), (109,
    4961), (4961, 4961), (107, 4960), (4960, 4960), (105, 4959), (4959, 4959), (103, 4958), (4958, 4958), (101,
    5110), (5110, 5110), (99, 5111), (5111, 5111), (97, 5112), (5112, 5112), (95, 5113), (5113, 5113), (93, 5114),
    (5114, 5114), (91, 5115), (5115, 5115), (89, 5116), (5116, 5116), (87, 5117), (5117, 5117), (85, 5118), (5118,
    5118), (83, 5119), (5119, 5119), (81, 5120), (5120, 5120), (79, 5121), (5121, 5121), (77, 5122), (5122, 5122),
    (75, 5123), (5123, 5123), (73, 5124), (5124, 5124), (71, 5125), (5125, 5125), (69, 5126), (5126, 5126), (67,
    4297), (4297, 4297), (65, 4298), (4298, 4298), (63, 4299), (4299, 4299), (61, 4300), (4300, 4300), (59, 4301),
    (4301, 4301), (57, 4302), (4302, 4302), (55, 4303), (4303, 4303), (53, 4304), (4304, 4304), (51, 4305), (4305,
    4305), (49, 4306), (4306, 4306), (47, 4307), (4307, 4307), (45, 4308), (4308, 4308), (43, 4309), (4309, 4309),
    (41, 4310), (4310, 4310), (39, 4311), (4311, 4311), (37, 4246), (4246, 4246), (35, 4475), (4475, 4475), (33,
    4474), (4474, 4474), (31, 4476), (4476, 4476), (29, 4473), (4473, 4473), (27, 4477), (4477, 4477), (25, 4472),
    (4472, 4472), (23, 4250), (4250, 4250), (21, 4249), (4249, 4249), (19, 4248), (4248, 4248), (17, 4247), (4247,
    4247), (15, 4181), (4181, 4181), (13, 4182), (4182, 4182), (11, 4183), (4183, 4183), (9, 4264), (4264, 4264),
    (7, 4115), (4115, 4115), (5, 5542), (5542, 5542), (3, 5100), (5100, 5100)] =
    some (false, [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (13, 4182), (4181, 4181), (15, 4181), (4247, 4247), (17, 4247), (4248, 4248),
    (19, 4248), (4249, 4249), (21, 4249), (4250, 4250), (23, 4250), (4472, 4472), (25, 4472), (4477, 4477), (27,
    4477), (4473, 4473), (29, 4473), (4476, 4476), (31, 4476), (4474, 4474), (33, 4474), (4475, 4475), (35, 4475),
    (4246, 4246), (37, 4246), (4311, 4311), (39, 4311), (4310, 4310), (41, 4310), (4309, 4309), (43, 4309), (4308,
    4308), (45, 4308), (4307, 4307), (47, 4307), (4306, 4306), (49, 4306), (4305, 4305), (51, 4305), (4304, 4304),
    (53, 4304), (4303, 4303), (55, 4303), (4302, 4302), (57, 4302), (4301, 4301), (59, 4301), (4300, 4300), (61,
    4300), (4299, 4299), (63, 4299), (4298, 4298), (65, 4298), (4297, 4297), (67, 4297), (5126, 5126), (69, 5126),
    (5125, 5125), (71, 5125), (5124, 5124), (73, 5124), (5123, 5123), (75, 5123), (5122, 5122), (77, 5122), (5121,
    5121), (79, 5121), (5120, 5120), (81, 5120), (5119, 5119), (83, 5119), (5118, 5118), (85, 5118), (5117, 5117),
    (87, 5117), (5116, 5116), (89, 5116), (5115, 5115), (91, 5115), (5114, 5114), (93, 5114), (5113, 5113), (95,
    5113), (5112, 5112), (97, 5112), (5111, 5111), (99, 5111), (5110, 5110), (101, 5110), (4958, 4958), (103,
    4958), (4959, 4959), (105, 4959), (4960, 4960), (107, 4960), (4961, 4961), (109, 4961), (4962, 4962), (111,
    4962), (4963, 4963), (4990, 4990), (112, 4992), (4992, 4992), (110, 4993), (4993, 4993), (108, 4995), (4995,
    4995), (106, 4997), (4997, 4997), (104, 4998), (4998, 4998), (102, 5000), (5000, 5000), (100, 5002), (5002,
    5002), (98, 5003), (5003, 5003), (96, 5005), (5005, 5005), (94, 5007), (5007, 5007), (92, 5008), (5008, 5008),
    (90, 5010), (5010, 5010), (88, 5012), (5012, 5012), (86, 5013), (5013, 5013), (84, 5015), (5015, 5015), (82,
    5017), (5017, 5017), (80, 5018), (5018, 5018), (78, 5020), (5020, 5020), (76, 5022), (5022, 5022), (74, 5023),
    (5023, 5023), (72, 5024), (5024, 5024), (70, 5025), (5025, 5025), (68, 5026), (5026, 5026), (66, 4293), (4293,
    4293), (64, 4292), (4292, 4292), (62, 4291), (4291, 4291), (60, 4290), (4290, 4290), (58, 4289), (4289, 4289),
    (56, 4288), (4288, 4288), (54, 4287), (4287, 4287), (52, 4286), (4286, 4286), (50, 4285), (4285, 4285), (48,
    4284), (4284, 4284), (46, 4283), (4283, 4283), (44, 4282), (4282, 4282), (42, 4281), (4281, 4281), (40, 4280),
    (4280, 4280), (38, 4279), (4279, 4279), (36, 4278), (4278, 4278), (34, 4277), (4277, 4277), (32, 4276), (4276,
    4276), (30, 4275), (4275, 4275), (28, 4274), (4274, 4274), (26, 4273), (4273, 4273), (24, 4272), (4272, 4272),
    (22, 4271), (4271, 4271), (20, 4270), (4270, 4270), (18, 4269), (4269, 4269), (16, 4268), (4268, 4268), (14,
    4267), (4267, 4267), (12, 4266), (4266, 4266), (10, 4265), (4265, 4265), (8, 4263), (4263, 4263), (6, 4180),
    (4180, 4180), (4, 5102), (5102, 5102), (2, 5652)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_675 : pullRC ((((((((((((((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).take 1500).take 1425).take 1350).take 1275).take 1200).take 1125).take 1050).take 975).take 900).take 825).take 750).drop 675).reverse false
    [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (13, 4182), (4181, 4181), (15, 4181), (4247, 4247), (17, 4247), (4248, 4248),
    (19, 4248), (4249, 4249), (21, 4249), (4250, 4250), (23, 4250), (4472, 4472), (25, 4472), (4477, 4477), (27,
    4477), (4473, 4473), (29, 4473), (4476, 4476), (31, 4476), (4474, 4474), (33, 4474), (4475, 4475), (35, 4475),
    (4246, 4246), (37, 4246), (4311, 4311), (39, 4311), (4310, 4310), (41, 4310), (4309, 4309), (43, 4309), (4308,
    4308), (45, 4308), (4307, 4307), (47, 4307), (4306, 4306), (49, 4306), (4305, 4305), (51, 4305), (4304, 4304),
    (53, 4304), (4303, 4303), (55, 4303), (4302, 4302), (57, 4302), (4301, 4301), (59, 4301), (4300, 4300), (61,
    4300), (4299, 4299), (63, 4299), (4298, 4298), (65, 4298), (4297, 4297), (67, 4297), (5126, 5126), (69, 5126),
    (5125, 5125), (71, 5125), (5124, 5124), (73, 5124), (5123, 5123), (75, 5123), (5122, 5122), (77, 5122), (5121,
    5121), (79, 5121), (5120, 5120), (81, 5120), (5119, 5119), (83, 5119), (5118, 5118), (85, 5118), (5117, 5117),
    (87, 5117), (5116, 5116), (89, 5116), (5115, 5115), (91, 5115), (5114, 5114), (93, 5114), (5113, 5113), (95,
    5113), (5112, 5112), (97, 5112), (5111, 5111), (99, 5111), (5110, 5110), (101, 5110), (4958, 4958), (103,
    4958), (4959, 4959), (105, 4959), (4960, 4960), (107, 4960), (4961, 4961), (109, 4961), (4962, 4962), (111,
    4962), (4963, 4963), (113, 4963), (4965, 4965), (115, 4965), (4967, 4967), (117, 4967), (4968, 4968), (119,
    4968), (4970, 4970), (121, 4970), (4972, 4972), (123, 4972), (4973, 4973), (125, 4973), (4975, 4975), (127,
    4975), (4977, 4977), (129, 4977), (4312, 4312), (131, 4312), (4314, 4314), (133, 4314), (4316, 4316), (135,
    4316), (4318, 4318), (137, 4318), (4320, 4320), (139, 4320), (4322, 4322), (141, 4322), (4324, 4324), (143,
    4324), (4326, 4326), (145, 4326), (4328, 4328), (147, 4328), (4330, 4330), (149, 4330), (4332, 4332), (151,
    4332), (4334, 4334), (153, 4334), (4336, 4336), (155, 4336), (4338, 4338), (157, 4338), (4340, 4340), (159,
    4340), (4342, 4342), (161, 4342), (4344, 4344), (4345, 4345), (162, 4343), (4343, 4343), (160, 4341), (4341,
    4341), (158, 4339), (4339, 4339), (156, 4337), (4337, 4337), (154, 4335), (4335, 4335), (152, 4333), (4333,
    4333), (150, 4331), (4331, 4331), (148, 4329), (4329, 4329), (146, 4327), (4327, 4327), (144, 4325), (4325,
    4325), (142, 4323), (4323, 4323), (140, 4321), (4321, 4321), (138, 4319), (4319, 4319), (136, 4317), (4317,
    4317), (134, 4315), (4315, 4315), (132, 4313), (4313, 4313), (130, 5453), (5453, 5453), (128, 4978), (4978,
    4978), (126, 4980), (4980, 4980), (124, 4982), (4982, 4982), (122, 4983), (4983, 4983), (120, 4985), (4985,
    4985), (118, 4987), (4987, 4987), (116, 4988), (4988, 4988), (114, 4990), (4990, 4990), (112, 4992), (4992,
    4992), (110, 4993), (4993, 4993), (108, 4995), (4995, 4995), (106, 4997), (4997, 4997), (104, 4998), (4998,
    4998), (102, 5000), (5000, 5000), (100, 5002), (5002, 5002), (98, 5003), (5003, 5003), (96, 5005), (5005,
    5005), (94, 5007), (5007, 5007), (92, 5008), (5008, 5008), (90, 5010), (5010, 5010), (88, 5012), (5012, 5012),
    (86, 5013), (5013, 5013), (84, 5015), (5015, 5015), (82, 5017), (5017, 5017), (80, 5018), (5018, 5018), (78,
    5020), (5020, 5020), (76, 5022), (5022, 5022), (74, 5023), (5023, 5023), (72, 5024), (5024, 5024), (70, 5025),
    (5025, 5025), (68, 5026), (5026, 5026), (66, 4293), (4293, 4293), (64, 4292), (4292, 4292), (62, 4291), (4291,
    4291), (60, 4290), (4290, 4290), (58, 4289), (4289, 4289), (56, 4288), (4288, 4288), (54, 4287), (4287, 4287),
    (52, 4286), (4286, 4286), (50, 4285), (4285, 4285), (48, 4284), (4284, 4284), (46, 4283), (4283, 4283), (44,
    4282), (4282, 4282), (42, 4281), (4281, 4281), (40, 4280), (4280, 4280), (38, 4279), (4279, 4279), (36, 4278),
    (4278, 4278), (34, 4277), (4277, 4277), (32, 4276), (4276, 4276), (30, 4275), (4275, 4275), (28, 4274), (4274,
    4274), (26, 4273), (4273, 4273), (24, 4272), (4272, 4272), (22, 4271), (4271, 4271), (20, 4270), (4270, 4270),
    (18, 4269), (4269, 4269), (16, 4268), (4268, 4268), (14, 4267), (4267, 4267), (12, 4266), (4266, 4266), (10,
    4265), (4265, 4265), (8, 4263), (4263, 4263), (6, 4180), (4180, 4180), (4, 5102), (5102, 5102), (2, 5652)] =
    some (false, [(2, 5652), (5102, 5102), (4, 5102), (4180, 4180), (6, 4180), (4263, 4263), (8, 4263), (4265, 4265), (10,
    4265), (4266, 4266), (12, 4266), (4267, 4267), (14, 4267), (4268, 4268), (16, 4268), (4269, 4269), (18, 4269),
    (4270, 4270), (20, 4270), (4271, 4271), (22, 4271), (4272, 4272), (24, 4272), (4273, 4273), (26, 4273), (4274,
    4274), (28, 4274), (4275, 4275), (30, 4275), (4276, 4276), (32, 4276), (4277, 4277), (34, 4277), (4278, 4278),
    (36, 4278), (4279, 4279), (38, 4279), (4280, 4280), (40, 4280), (4281, 4281), (42, 4281), (4282, 4282), (44,
    4282), (4283, 4283), (46, 4283), (4284, 4284), (48, 4284), (4285, 4285), (50, 4285), (4286, 4286), (52, 4286),
    (4287, 4287), (54, 4287), (4288, 4288), (56, 4288), (4289, 4289), (58, 4289), (4290, 4290), (60, 4290), (4291,
    4291), (62, 4291), (4292, 4292), (64, 4292), (4293, 4293), (66, 4293), (5026, 5026), (68, 5026), (5025, 5025),
    (70, 5025), (5024, 5024), (72, 5024), (5023, 5023), (74, 5023), (5022, 5022), (76, 5022), (5020, 5020), (78,
    5020), (5018, 5018), (80, 5018), (5017, 5017), (82, 5017), (5015, 5015), (84, 5015), (5013, 5013), (86, 5013),
    (5012, 5012), (88, 5012), (5010, 5010), (90, 5010), (5008, 5008), (92, 5008), (5007, 5007), (94, 5007), (5005,
    5005), (96, 5005), (5003, 5003), (98, 5003), (5002, 5002), (100, 5002), (5000, 5000), (102, 5000), (4998,
    4998), (104, 4998), (4997, 4997), (106, 4997), (4995, 4995), (108, 4995), (4993, 4993), (110, 4993), (4992,
    4992), (112, 4992), (4990, 4990), (114, 4990), (4988, 4988), (116, 4988), (4987, 4987), (118, 4987), (4985,
    4985), (120, 4985), (4983, 4983), (122, 4983), (4982, 4982), (124, 4982), (4980, 4980), (126, 4980), (4978,
    4978), (128, 4978), (5453, 5453), (130, 5453), (4313, 4313), (132, 4313), (4315, 4315), (134, 4315), (4317,
    4317), (136, 4317), (4319, 4319), (4320, 4320), (137, 4318), (4318, 4318), (135, 4316), (4316, 4316), (133,
    4314), (4314, 4314), (131, 4312), (4312, 4312), (129, 4977), (4977, 4977), (127, 4975), (4975, 4975), (125,
    4973), (4973, 4973), (123, 4972), (4972, 4972), (121, 4970), (4970, 4970), (119, 4968), (4968, 4968), (117,
    4967), (4967, 4967), (115, 4965), (4965, 4965), (113, 4963), (4963, 4963), (111, 4962), (4962, 4962), (109,
    4961), (4961, 4961), (107, 4960), (4960, 4960), (105, 4959), (4959, 4959), (103, 4958), (4958, 4958), (101,
    5110), (5110, 5110), (99, 5111), (5111, 5111), (97, 5112), (5112, 5112), (95, 5113), (5113, 5113), (93, 5114),
    (5114, 5114), (91, 5115), (5115, 5115), (89, 5116), (5116, 5116), (87, 5117), (5117, 5117), (85, 5118), (5118,
    5118), (83, 5119), (5119, 5119), (81, 5120), (5120, 5120), (79, 5121), (5121, 5121), (77, 5122), (5122, 5122),
    (75, 5123), (5123, 5123), (73, 5124), (5124, 5124), (71, 5125), (5125, 5125), (69, 5126), (5126, 5126), (67,
    4297), (4297, 4297), (65, 4298), (4298, 4298), (63, 4299), (4299, 4299), (61, 4300), (4300, 4300), (59, 4301),
    (4301, 4301), (57, 4302), (4302, 4302), (55, 4303), (4303, 4303), (53, 4304), (4304, 4304), (51, 4305), (4305,
    4305), (49, 4306), (4306, 4306), (47, 4307), (4307, 4307), (45, 4308), (4308, 4308), (43, 4309), (4309, 4309),
    (41, 4310), (4310, 4310), (39, 4311), (4311, 4311), (37, 4246), (4246, 4246), (35, 4475), (4475, 4475), (33,
    4474), (4474, 4474), (31, 4476), (4476, 4476), (29, 4473), (4473, 4473), (27, 4477), (4477, 4477), (25, 4472),
    (4472, 4472), (23, 4250), (4250, 4250), (21, 4249), (4249, 4249), (19, 4248), (4248, 4248), (17, 4247), (4247,
    4247), (15, 4181), (4181, 4181), (13, 4182), (4182, 4182), (11, 4183), (4183, 4183), (9, 4264), (4264, 4264),
    (7, 4115), (4115, 4115), (5, 5542), (5542, 5542), (3, 5100), (5100, 5100)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_750 : pullRC (((((((((((((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).take 1500).take 1425).take 1350).take 1275).take 1200).take 1125).take 1050).take 975).take 900).take 825).drop 750).reverse false
    [(2, 5652), (5102, 5102), (4, 5102), (4180, 4180), (6, 4180), (4263, 4263), (8, 4263), (4265, 4265), (10,
    4265), (4266, 4266), (12, 4266), (4267, 4267), (14, 4267), (4268, 4268), (16, 4268), (4269, 4269), (18, 4269),
    (4270, 4270), (20, 4270), (4271, 4271), (22, 4271), (4272, 4272), (24, 4272), (4273, 4273), (26, 4273), (4274,
    4274), (28, 4274), (4275, 4275), (30, 4275), (4276, 4276), (32, 4276), (4277, 4277), (34, 4277), (4278, 4278),
    (36, 4278), (4279, 4279), (38, 4279), (4280, 4280), (40, 4280), (4281, 4281), (42, 4281), (4282, 4282), (44,
    4282), (4283, 4283), (46, 4283), (4284, 4284), (48, 4284), (4285, 4285), (50, 4285), (4286, 4286), (52, 4286),
    (4287, 4287), (54, 4287), (4288, 4288), (56, 4288), (4289, 4289), (58, 4289), (4290, 4290), (60, 4290), (4291,
    4291), (62, 4291), (4292, 4292), (64, 4292), (4293, 4293), (66, 4293), (5026, 5026), (68, 5026), (5025, 5025),
    (70, 5025), (5024, 5024), (72, 5024), (5023, 5023), (74, 5023), (5022, 5022), (76, 5022), (5020, 5020), (78,
    5020), (5018, 5018), (80, 5018), (5017, 5017), (82, 5017), (5015, 5015), (84, 5015), (5013, 5013), (86, 5013),
    (5012, 5012), (88, 5012), (5010, 5010), (90, 5010), (5008, 5008), (92, 5008), (5007, 5007), (94, 5007), (5005,
    5005), (96, 5005), (5003, 5003), (98, 5003), (5002, 5002), (100, 5002), (5000, 5000), (102, 5000), (4998,
    4998), (104, 4998), (4997, 4997), (106, 4997), (4995, 4995), (108, 4995), (4993, 4993), (110, 4993), (4992,
    4992), (112, 4992), (4990, 4990), (114, 4990), (4988, 4988), (116, 4988), (4987, 4987), (118, 4987), (4985,
    4985), (120, 4985), (4983, 4983), (122, 4983), (4982, 4982), (124, 4982), (4980, 4980), (126, 4980), (4978,
    4978), (128, 4978), (5453, 5453), (130, 5453), (4313, 4313), (132, 4313), (4315, 4315), (134, 4315), (4317,
    4317), (136, 4317), (4319, 4319), (138, 4319), (4321, 4321), (140, 4321), (4323, 4323), (142, 4323), (4325,
    4325), (144, 4325), (4327, 4327), (146, 4327), (4329, 4329), (148, 4329), (4331, 4331), (150, 4331), (4333,
    4333), (152, 4333), (4335, 4335), (154, 4335), (4337, 4337), (156, 4337), (4339, 4339), (158, 4339), (4341,
    4341), (160, 4341), (4343, 4343), (162, 4343), (4345, 4345), (164, 4345), (4347, 4347), (166, 4347), (4349,
    4349), (168, 4349), (4351, 4351), (170, 4351), (4353, 4353), (172, 4353), (4355, 4355), (174, 4355), (4357,
    4357), (176, 4357), (4359, 4359), (178, 4359), (4361, 4361), (180, 4361), (4363, 4363), (182, 4363), (4365,
    4365), (184, 4365), (4367, 4367), (186, 4367), (4369, 4369), (4370, 4370), (187, 4368), (4368, 4368), (185,
    4366), (4366, 4366), (183, 4364), (4364, 4364), (181, 4362), (4362, 4362), (179, 4360), (4360, 4360), (177,
    4358), (4358, 4358), (175, 4356), (4356, 4356), (173, 4354), (4354, 4354), (171, 4352), (4352, 4352), (169,
    4350), (4350, 4350), (167, 4348), (4348, 4348), (165, 4346), (4346, 4346), (163, 4344), (4344, 4344), (161,
    4342), (4342, 4342), (159, 4340), (4340, 4340), (157, 4338), (4338, 4338), (155, 4336), (4336, 4336), (153,
    4334), (4334, 4334), (151, 4332), (4332, 4332), (149, 4330), (4330, 4330), (147, 4328), (4328, 4328), (145,
    4326), (4326, 4326), (143, 4324), (4324, 4324), (141, 4322), (4322, 4322), (139, 4320), (4320, 4320), (137,
    4318), (4318, 4318), (135, 4316), (4316, 4316), (133, 4314), (4314, 4314), (131, 4312), (4312, 4312), (129,
    4977), (4977, 4977), (127, 4975), (4975, 4975), (125, 4973), (4973, 4973), (123, 4972), (4972, 4972), (121,
    4970), (4970, 4970), (119, 4968), (4968, 4968), (117, 4967), (4967, 4967), (115, 4965), (4965, 4965), (113,
    4963), (4963, 4963), (111, 4962), (4962, 4962), (109, 4961), (4961, 4961), (107, 4960), (4960, 4960), (105,
    4959), (4959, 4959), (103, 4958), (4958, 4958), (101, 5110), (5110, 5110), (99, 5111), (5111, 5111), (97,
    5112), (5112, 5112), (95, 5113), (5113, 5113), (93, 5114), (5114, 5114), (91, 5115), (5115, 5115), (89, 5116),
    (5116, 5116), (87, 5117), (5117, 5117), (85, 5118), (5118, 5118), (83, 5119), (5119, 5119), (81, 5120), (5120,
    5120), (79, 5121), (5121, 5121), (77, 5122), (5122, 5122), (75, 5123), (5123, 5123), (73, 5124), (5124, 5124),
    (71, 5125), (5125, 5125), (69, 5126), (5126, 5126), (67, 4297), (4297, 4297), (65, 4298), (4298, 4298), (63,
    4299), (4299, 4299), (61, 4300), (4300, 4300), (59, 4301), (4301, 4301), (57, 4302), (4302, 4302), (55, 4303),
    (4303, 4303), (53, 4304), (4304, 4304), (51, 4305), (4305, 4305), (49, 4306), (4306, 4306), (47, 4307), (4307,
    4307), (45, 4308), (4308, 4308), (43, 4309), (4309, 4309), (41, 4310), (4310, 4310), (39, 4311), (4311, 4311),
    (37, 4246), (4246, 4246), (35, 4475), (4475, 4475), (33, 4474), (4474, 4474), (31, 4476), (4476, 4476), (29,
    4473), (4473, 4473), (27, 4477), (4477, 4477), (25, 4472), (4472, 4472), (23, 4250), (4250, 4250), (21, 4249),
    (4249, 4249), (19, 4248), (4248, 4248), (17, 4247), (4247, 4247), (15, 4181), (4181, 4181), (13, 4182), (4182,
    4182), (11, 4183), (4183, 4183), (9, 4264), (4264, 4264), (7, 4115), (4115, 4115), (5, 5542), (5542, 5542), (3,
    5100), (5100, 5100)] =
    some (false, [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (13, 4182), (4181, 4181), (15, 4181), (4247, 4247), (17, 4247), (4248, 4248),
    (19, 4248), (4249, 4249), (21, 4249), (4250, 4250), (23, 4250), (4472, 4472), (25, 4472), (4477, 4477), (27,
    4477), (4473, 4473), (29, 4473), (4476, 4476), (31, 4476), (4474, 4474), (33, 4474), (4475, 4475), (35, 4475),
    (4246, 4246), (37, 4246), (4311, 4311), (39, 4311), (4310, 4310), (41, 4310), (4309, 4309), (43, 4309), (4308,
    4308), (45, 4308), (4307, 4307), (47, 4307), (4306, 4306), (49, 4306), (4305, 4305), (51, 4305), (4304, 4304),
    (53, 4304), (4303, 4303), (55, 4303), (4302, 4302), (57, 4302), (4301, 4301), (59, 4301), (4300, 4300), (61,
    4300), (4299, 4299), (63, 4299), (4298, 4298), (65, 4298), (4297, 4297), (67, 4297), (5126, 5126), (69, 5126),
    (5125, 5125), (71, 5125), (5124, 5124), (73, 5124), (5123, 5123), (75, 5123), (5122, 5122), (77, 5122), (5121,
    5121), (79, 5121), (5120, 5120), (81, 5120), (5119, 5119), (83, 5119), (5118, 5118), (85, 5118), (5117, 5117),
    (87, 5117), (5116, 5116), (89, 5116), (5115, 5115), (91, 5115), (5114, 5114), (93, 5114), (5113, 5113), (95,
    5113), (5112, 5112), (97, 5112), (5111, 5111), (99, 5111), (5110, 5110), (101, 5110), (4958, 4958), (103,
    4958), (4959, 4959), (105, 4959), (4960, 4960), (107, 4960), (4961, 4961), (109, 4961), (4962, 4962), (111,
    4962), (4963, 4963), (113, 4963), (4965, 4965), (115, 4965), (4967, 4967), (117, 4967), (4968, 4968), (119,
    4968), (4970, 4970), (121, 4970), (4972, 4972), (123, 4972), (4973, 4973), (125, 4973), (4975, 4975), (127,
    4975), (4977, 4977), (129, 4977), (4312, 4312), (131, 4312), (4314, 4314), (133, 4314), (4316, 4316), (135,
    4316), (4318, 4318), (137, 4318), (4320, 4320), (139, 4320), (4322, 4322), (141, 4322), (4324, 4324), (143,
    4324), (4326, 4326), (145, 4326), (4328, 4328), (147, 4328), (4330, 4330), (149, 4330), (4332, 4332), (151,
    4332), (4334, 4334), (153, 4334), (4336, 4336), (155, 4336), (4338, 4338), (157, 4338), (4340, 4340), (159,
    4340), (4342, 4342), (161, 4342), (4344, 4344), (4345, 4345), (162, 4343), (4343, 4343), (160, 4341), (4341,
    4341), (158, 4339), (4339, 4339), (156, 4337), (4337, 4337), (154, 4335), (4335, 4335), (152, 4333), (4333,
    4333), (150, 4331), (4331, 4331), (148, 4329), (4329, 4329), (146, 4327), (4327, 4327), (144, 4325), (4325,
    4325), (142, 4323), (4323, 4323), (140, 4321), (4321, 4321), (138, 4319), (4319, 4319), (136, 4317), (4317,
    4317), (134, 4315), (4315, 4315), (132, 4313), (4313, 4313), (130, 5453), (5453, 5453), (128, 4978), (4978,
    4978), (126, 4980), (4980, 4980), (124, 4982), (4982, 4982), (122, 4983), (4983, 4983), (120, 4985), (4985,
    4985), (118, 4987), (4987, 4987), (116, 4988), (4988, 4988), (114, 4990), (4990, 4990), (112, 4992), (4992,
    4992), (110, 4993), (4993, 4993), (108, 4995), (4995, 4995), (106, 4997), (4997, 4997), (104, 4998), (4998,
    4998), (102, 5000), (5000, 5000), (100, 5002), (5002, 5002), (98, 5003), (5003, 5003), (96, 5005), (5005,
    5005), (94, 5007), (5007, 5007), (92, 5008), (5008, 5008), (90, 5010), (5010, 5010), (88, 5012), (5012, 5012),
    (86, 5013), (5013, 5013), (84, 5015), (5015, 5015), (82, 5017), (5017, 5017), (80, 5018), (5018, 5018), (78,
    5020), (5020, 5020), (76, 5022), (5022, 5022), (74, 5023), (5023, 5023), (72, 5024), (5024, 5024), (70, 5025),
    (5025, 5025), (68, 5026), (5026, 5026), (66, 4293), (4293, 4293), (64, 4292), (4292, 4292), (62, 4291), (4291,
    4291), (60, 4290), (4290, 4290), (58, 4289), (4289, 4289), (56, 4288), (4288, 4288), (54, 4287), (4287, 4287),
    (52, 4286), (4286, 4286), (50, 4285), (4285, 4285), (48, 4284), (4284, 4284), (46, 4283), (4283, 4283), (44,
    4282), (4282, 4282), (42, 4281), (4281, 4281), (40, 4280), (4280, 4280), (38, 4279), (4279, 4279), (36, 4278),
    (4278, 4278), (34, 4277), (4277, 4277), (32, 4276), (4276, 4276), (30, 4275), (4275, 4275), (28, 4274), (4274,
    4274), (26, 4273), (4273, 4273), (24, 4272), (4272, 4272), (22, 4271), (4271, 4271), (20, 4270), (4270, 4270),
    (18, 4269), (4269, 4269), (16, 4268), (4268, 4268), (14, 4267), (4267, 4267), (12, 4266), (4266, 4266), (10,
    4265), (4265, 4265), (8, 4263), (4263, 4263), (6, 4180), (4180, 4180), (4, 5102), (5102, 5102), (2, 5652)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_825 : pullRC ((((((((((((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).take 1500).take 1425).take 1350).take 1275).take 1200).take 1125).take 1050).take 975).take 900).drop 825).reverse false
    [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (13, 4182), (4181, 4181), (15, 4181), (4247, 4247), (17, 4247), (4248, 4248),
    (19, 4248), (4249, 4249), (21, 4249), (4250, 4250), (23, 4250), (4472, 4472), (25, 4472), (4477, 4477), (27,
    4477), (4473, 4473), (29, 4473), (4476, 4476), (31, 4476), (4474, 4474), (33, 4474), (4475, 4475), (35, 4475),
    (4246, 4246), (37, 4246), (4311, 4311), (39, 4311), (4310, 4310), (41, 4310), (4309, 4309), (43, 4309), (4308,
    4308), (45, 4308), (4307, 4307), (47, 4307), (4306, 4306), (49, 4306), (4305, 4305), (51, 4305), (4304, 4304),
    (53, 4304), (4303, 4303), (55, 4303), (4302, 4302), (57, 4302), (4301, 4301), (59, 4301), (4300, 4300), (61,
    4300), (4299, 4299), (63, 4299), (4298, 4298), (65, 4298), (4297, 4297), (67, 4297), (5126, 5126), (69, 5126),
    (5125, 5125), (71, 5125), (5124, 5124), (73, 5124), (5123, 5123), (75, 5123), (5122, 5122), (77, 5122), (5121,
    5121), (79, 5121), (5120, 5120), (81, 5120), (5119, 5119), (83, 5119), (5118, 5118), (85, 5118), (5117, 5117),
    (87, 5117), (5116, 5116), (89, 5116), (5115, 5115), (91, 5115), (5114, 5114), (93, 5114), (5113, 5113), (95,
    5113), (5112, 5112), (97, 5112), (5111, 5111), (99, 5111), (5110, 5110), (101, 5110), (4958, 4958), (103,
    4958), (4959, 4959), (105, 4959), (4960, 4960), (107, 4960), (4961, 4961), (109, 4961), (4962, 4962), (111,
    4962), (4963, 4963), (113, 4963), (4965, 4965), (115, 4965), (4967, 4967), (117, 4967), (4968, 4968), (119,
    4968), (4970, 4970), (121, 4970), (4972, 4972), (123, 4972), (4973, 4973), (125, 4973), (4975, 4975), (127,
    4975), (4977, 4977), (129, 4977), (4312, 4312), (131, 4312), (4314, 4314), (133, 4314), (4316, 4316), (135,
    4316), (4318, 4318), (137, 4318), (4320, 4320), (139, 4320), (4322, 4322), (141, 4322), (4324, 4324), (143,
    4324), (4326, 4326), (145, 4326), (4328, 4328), (147, 4328), (4330, 4330), (149, 4330), (4332, 4332), (151,
    4332), (4334, 4334), (153, 4334), (4336, 4336), (155, 4336), (4338, 4338), (157, 4338), (4340, 4340), (159,
    4340), (4342, 4342), (161, 4342), (4344, 4344), (163, 4344), (4346, 4346), (165, 4346), (4348, 4348), (167,
    4348), (4350, 4350), (169, 4350), (4352, 4352), (171, 4352), (4354, 4354), (173, 4354), (4356, 4356), (175,
    4356), (4358, 4358), (177, 4358), (4360, 4360), (179, 4360), (4362, 4362), (181, 4362), (4364, 4364), (183,
    4364), (4366, 4366), (185, 4366), (4368, 4368), (187, 4368), (4370, 4370), (189, 4370), (4372, 4372), (191,
    4372), (4374, 4374), (193, 4374), (4892, 4892), (195, 4892), (4890, 4890), (197, 4890), (4888, 4888), (199,
    4888), (4886, 4886), (201, 4886), (4629, 4629), (203, 4629), (4627, 4627), (205, 4627), (4625, 4625), (207,
    4625), (4623, 4623), (209, 4623), (4621, 4621), (211, 4621), (4619, 4619), (4618, 4618), (212, 4620), (4620,
    4620), (210, 4622), (4622, 4622), (208, 4624), (4624, 4624), (206, 4626), (4626, 4626), (204, 4628), (4628,
    4628), (202, 4832), (4832, 4832), (200, 4887), (4887, 4887), (198, 4889), (4889, 4889), (196, 4891), (4891,
    4891), (194, 4375), (4375, 4375), (192, 4373), (4373, 4373), (190, 4371), (4371, 4371), (188, 4369), (4369,
    4369), (186, 4367), (4367, 4367), (184, 4365), (4365, 4365), (182, 4363), (4363, 4363), (180, 4361), (4361,
    4361), (178, 4359), (4359, 4359), (176, 4357), (4357, 4357), (174, 4355), (4355, 4355), (172, 4353), (4353,
    4353), (170, 4351), (4351, 4351), (168, 4349), (4349, 4349), (166, 4347), (4347, 4347), (164, 4345), (4345,
    4345), (162, 4343), (4343, 4343), (160, 4341), (4341, 4341), (158, 4339), (4339, 4339), (156, 4337), (4337,
    4337), (154, 4335), (4335, 4335), (152, 4333), (4333, 4333), (150, 4331), (4331, 4331), (148, 4329), (4329,
    4329), (146, 4327), (4327, 4327), (144, 4325), (4325, 4325), (142, 4323), (4323, 4323), (140, 4321), (4321,
    4321), (138, 4319), (4319, 4319), (136, 4317), (4317, 4317), (134, 4315), (4315, 4315), (132, 4313), (4313,
    4313), (130, 5453), (5453, 5453), (128, 4978), (4978, 4978), (126, 4980), (4980, 4980), (124, 4982), (4982,
    4982), (122, 4983), (4983, 4983), (120, 4985), (4985, 4985), (118, 4987), (4987, 4987), (116, 4988), (4988,
    4988), (114, 4990), (4990, 4990), (112, 4992), (4992, 4992), (110, 4993), (4993, 4993), (108, 4995), (4995,
    4995), (106, 4997), (4997, 4997), (104, 4998), (4998, 4998), (102, 5000), (5000, 5000), (100, 5002), (5002,
    5002), (98, 5003), (5003, 5003), (96, 5005), (5005, 5005), (94, 5007), (5007, 5007), (92, 5008), (5008, 5008),
    (90, 5010), (5010, 5010), (88, 5012), (5012, 5012), (86, 5013), (5013, 5013), (84, 5015), (5015, 5015), (82,
    5017), (5017, 5017), (80, 5018), (5018, 5018), (78, 5020), (5020, 5020), (76, 5022), (5022, 5022), (74, 5023),
    (5023, 5023), (72, 5024), (5024, 5024), (70, 5025), (5025, 5025), (68, 5026), (5026, 5026), (66, 4293), (4293,
    4293), (64, 4292), (4292, 4292), (62, 4291), (4291, 4291), (60, 4290), (4290, 4290), (58, 4289), (4289, 4289),
    (56, 4288), (4288, 4288), (54, 4287), (4287, 4287), (52, 4286), (4286, 4286), (50, 4285), (4285, 4285), (48,
    4284), (4284, 4284), (46, 4283), (4283, 4283), (44, 4282), (4282, 4282), (42, 4281), (4281, 4281), (40, 4280),
    (4280, 4280), (38, 4279), (4279, 4279), (36, 4278), (4278, 4278), (34, 4277), (4277, 4277), (32, 4276), (4276,
    4276), (30, 4275), (4275, 4275), (28, 4274), (4274, 4274), (26, 4273), (4273, 4273), (24, 4272), (4272, 4272),
    (22, 4271), (4271, 4271), (20, 4270), (4270, 4270), (18, 4269), (4269, 4269), (16, 4268), (4268, 4268), (14,
    4267), (4267, 4267), (12, 4266), (4266, 4266), (10, 4265), (4265, 4265), (8, 4263), (4263, 4263), (6, 4180),
    (4180, 4180), (4, 5102), (5102, 5102), (2, 5652)] =
    some (false, [(2, 5652), (5102, 5102), (4, 5102), (4180, 4180), (6, 4180), (4263, 4263), (8, 4263), (4265, 4265), (10,
    4265), (4266, 4266), (12, 4266), (4267, 4267), (14, 4267), (4268, 4268), (16, 4268), (4269, 4269), (18, 4269),
    (4270, 4270), (20, 4270), (4271, 4271), (22, 4271), (4272, 4272), (24, 4272), (4273, 4273), (26, 4273), (4274,
    4274), (28, 4274), (4275, 4275), (30, 4275), (4276, 4276), (32, 4276), (4277, 4277), (34, 4277), (4278, 4278),
    (36, 4278), (4279, 4279), (38, 4279), (4280, 4280), (40, 4280), (4281, 4281), (42, 4281), (4282, 4282), (44,
    4282), (4283, 4283), (46, 4283), (4284, 4284), (48, 4284), (4285, 4285), (50, 4285), (4286, 4286), (52, 4286),
    (4287, 4287), (54, 4287), (4288, 4288), (56, 4288), (4289, 4289), (58, 4289), (4290, 4290), (60, 4290), (4291,
    4291), (62, 4291), (4292, 4292), (64, 4292), (4293, 4293), (66, 4293), (5026, 5026), (68, 5026), (5025, 5025),
    (70, 5025), (5024, 5024), (72, 5024), (5023, 5023), (74, 5023), (5022, 5022), (76, 5022), (5020, 5020), (78,
    5020), (5018, 5018), (80, 5018), (5017, 5017), (82, 5017), (5015, 5015), (84, 5015), (5013, 5013), (86, 5013),
    (5012, 5012), (88, 5012), (5010, 5010), (90, 5010), (5008, 5008), (92, 5008), (5007, 5007), (94, 5007), (5005,
    5005), (96, 5005), (5003, 5003), (98, 5003), (5002, 5002), (100, 5002), (5000, 5000), (102, 5000), (4998,
    4998), (104, 4998), (4997, 4997), (106, 4997), (4995, 4995), (108, 4995), (4993, 4993), (110, 4993), (4992,
    4992), (112, 4992), (4990, 4990), (114, 4990), (4988, 4988), (116, 4988), (4987, 4987), (118, 4987), (4985,
    4985), (120, 4985), (4983, 4983), (122, 4983), (4982, 4982), (124, 4982), (4980, 4980), (126, 4980), (4978,
    4978), (128, 4978), (5453, 5453), (130, 5453), (4313, 4313), (132, 4313), (4315, 4315), (134, 4315), (4317,
    4317), (136, 4317), (4319, 4319), (138, 4319), (4321, 4321), (140, 4321), (4323, 4323), (142, 4323), (4325,
    4325), (144, 4325), (4327, 4327), (146, 4327), (4329, 4329), (148, 4329), (4331, 4331), (150, 4331), (4333,
    4333), (152, 4333), (4335, 4335), (154, 4335), (4337, 4337), (156, 4337), (4339, 4339), (158, 4339), (4341,
    4341), (160, 4341), (4343, 4343), (162, 4343), (4345, 4345), (164, 4345), (4347, 4347), (166, 4347), (4349,
    4349), (168, 4349), (4351, 4351), (170, 4351), (4353, 4353), (172, 4353), (4355, 4355), (174, 4355), (4357,
    4357), (176, 4357), (4359, 4359), (178, 4359), (4361, 4361), (180, 4361), (4363, 4363), (182, 4363), (4365,
    4365), (184, 4365), (4367, 4367), (186, 4367), (4369, 4369), (4370, 4370), (187, 4368), (4368, 4368), (185,
    4366), (4366, 4366), (183, 4364), (4364, 4364), (181, 4362), (4362, 4362), (179, 4360), (4360, 4360), (177,
    4358), (4358, 4358), (175, 4356), (4356, 4356), (173, 4354), (4354, 4354), (171, 4352), (4352, 4352), (169,
    4350), (4350, 4350), (167, 4348), (4348, 4348), (165, 4346), (4346, 4346), (163, 4344), (4344, 4344), (161,
    4342), (4342, 4342), (159, 4340), (4340, 4340), (157, 4338), (4338, 4338), (155, 4336), (4336, 4336), (153,
    4334), (4334, 4334), (151, 4332), (4332, 4332), (149, 4330), (4330, 4330), (147, 4328), (4328, 4328), (145,
    4326), (4326, 4326), (143, 4324), (4324, 4324), (141, 4322), (4322, 4322), (139, 4320), (4320, 4320), (137,
    4318), (4318, 4318), (135, 4316), (4316, 4316), (133, 4314), (4314, 4314), (131, 4312), (4312, 4312), (129,
    4977), (4977, 4977), (127, 4975), (4975, 4975), (125, 4973), (4973, 4973), (123, 4972), (4972, 4972), (121,
    4970), (4970, 4970), (119, 4968), (4968, 4968), (117, 4967), (4967, 4967), (115, 4965), (4965, 4965), (113,
    4963), (4963, 4963), (111, 4962), (4962, 4962), (109, 4961), (4961, 4961), (107, 4960), (4960, 4960), (105,
    4959), (4959, 4959), (103, 4958), (4958, 4958), (101, 5110), (5110, 5110), (99, 5111), (5111, 5111), (97,
    5112), (5112, 5112), (95, 5113), (5113, 5113), (93, 5114), (5114, 5114), (91, 5115), (5115, 5115), (89, 5116),
    (5116, 5116), (87, 5117), (5117, 5117), (85, 5118), (5118, 5118), (83, 5119), (5119, 5119), (81, 5120), (5120,
    5120), (79, 5121), (5121, 5121), (77, 5122), (5122, 5122), (75, 5123), (5123, 5123), (73, 5124), (5124, 5124),
    (71, 5125), (5125, 5125), (69, 5126), (5126, 5126), (67, 4297), (4297, 4297), (65, 4298), (4298, 4298), (63,
    4299), (4299, 4299), (61, 4300), (4300, 4300), (59, 4301), (4301, 4301), (57, 4302), (4302, 4302), (55, 4303),
    (4303, 4303), (53, 4304), (4304, 4304), (51, 4305), (4305, 4305), (49, 4306), (4306, 4306), (47, 4307), (4307,
    4307), (45, 4308), (4308, 4308), (43, 4309), (4309, 4309), (41, 4310), (4310, 4310), (39, 4311), (4311, 4311),
    (37, 4246), (4246, 4246), (35, 4475), (4475, 4475), (33, 4474), (4474, 4474), (31, 4476), (4476, 4476), (29,
    4473), (4473, 4473), (27, 4477), (4477, 4477), (25, 4472), (4472, 4472), (23, 4250), (4250, 4250), (21, 4249),
    (4249, 4249), (19, 4248), (4248, 4248), (17, 4247), (4247, 4247), (15, 4181), (4181, 4181), (13, 4182), (4182,
    4182), (11, 4183), (4183, 4183), (9, 4264), (4264, 4264), (7, 4115), (4115, 4115), (5, 5542), (5542, 5542), (3,
    5100), (5100, 5100)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_900 : pullRC (((((((((((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).take 1500).take 1425).take 1350).take 1275).take 1200).take 1125).take 1050).take 975).drop 900).reverse false
    [(2, 5652), (5102, 5102), (4, 5102), (4180, 4180), (6, 4180), (4263, 4263), (8, 4263), (4265, 4265), (10,
    4265), (4266, 4266), (12, 4266), (4267, 4267), (14, 4267), (4268, 4268), (16, 4268), (4269, 4269), (18, 4269),
    (4270, 4270), (20, 4270), (4271, 4271), (22, 4271), (4272, 4272), (24, 4272), (4273, 4273), (26, 4273), (4274,
    4274), (28, 4274), (4275, 4275), (30, 4275), (4276, 4276), (32, 4276), (4277, 4277), (34, 4277), (4278, 4278),
    (36, 4278), (4279, 4279), (38, 4279), (4280, 4280), (40, 4280), (4281, 4281), (42, 4281), (4282, 4282), (44,
    4282), (4283, 4283), (46, 4283), (4284, 4284), (48, 4284), (4285, 4285), (50, 4285), (4286, 4286), (52, 4286),
    (4287, 4287), (54, 4287), (4288, 4288), (56, 4288), (4289, 4289), (58, 4289), (4290, 4290), (60, 4290), (4291,
    4291), (62, 4291), (4292, 4292), (64, 4292), (4293, 4293), (66, 4293), (5026, 5026), (68, 5026), (5025, 5025),
    (70, 5025), (5024, 5024), (72, 5024), (5023, 5023), (74, 5023), (5022, 5022), (76, 5022), (5020, 5020), (78,
    5020), (5018, 5018), (80, 5018), (5017, 5017), (82, 5017), (5015, 5015), (84, 5015), (5013, 5013), (86, 5013),
    (5012, 5012), (88, 5012), (5010, 5010), (90, 5010), (5008, 5008), (92, 5008), (5007, 5007), (94, 5007), (5005,
    5005), (96, 5005), (5003, 5003), (98, 5003), (5002, 5002), (100, 5002), (5000, 5000), (102, 5000), (4998,
    4998), (104, 4998), (4997, 4997), (106, 4997), (4995, 4995), (108, 4995), (4993, 4993), (110, 4993), (4992,
    4992), (112, 4992), (4990, 4990), (114, 4990), (4988, 4988), (116, 4988), (4987, 4987), (118, 4987), (4985,
    4985), (120, 4985), (4983, 4983), (122, 4983), (4982, 4982), (124, 4982), (4980, 4980), (126, 4980), (4978,
    4978), (128, 4978), (5453, 5453), (130, 5453), (4313, 4313), (132, 4313), (4315, 4315), (134, 4315), (4317,
    4317), (136, 4317), (4319, 4319), (138, 4319), (4321, 4321), (140, 4321), (4323, 4323), (142, 4323), (4325,
    4325), (144, 4325), (4327, 4327), (146, 4327), (4329, 4329), (148, 4329), (4331, 4331), (150, 4331), (4333,
    4333), (152, 4333), (4335, 4335), (154, 4335), (4337, 4337), (156, 4337), (4339, 4339), (158, 4339), (4341,
    4341), (160, 4341), (4343, 4343), (162, 4343), (4345, 4345), (164, 4345), (4347, 4347), (166, 4347), (4349,
    4349), (168, 4349), (4351, 4351), (170, 4351), (4353, 4353), (172, 4353), (4355, 4355), (174, 4355), (4357,
    4357), (176, 4357), (4359, 4359), (178, 4359), (4361, 4361), (180, 4361), (4363, 4363), (182, 4363), (4365,
    4365), (184, 4365), (4367, 4367), (186, 4367), (4369, 4369), (188, 4369), (4371, 4371), (190, 4371), (4373,
    4373), (192, 4373), (4375, 4375), (194, 4375), (4891, 4891), (196, 4891), (4889, 4889), (198, 4889), (4887,
    4887), (200, 4887), (4832, 4832), (202, 4832), (4628, 4628), (204, 4628), (4626, 4626), (206, 4626), (4624,
    4624), (208, 4624), (4622, 4622), (210, 4622), (4620, 4620), (212, 4620), (4618, 4618), (214, 4618), (4616,
    4616), (216, 4616), (4614, 4614), (218, 4614), (4612, 4612), (220, 4612), (4610, 4610), (222, 4610), (4608,
    4608), (224, 4608), (4606, 4606), (226, 4606), (4604, 4604), (227, 4605), (4605, 4605), (225, 4607), (4607,
    4607), (223, 4609), (4609, 4609), (221, 4611), (4611, 4611), (219, 4613), (4613, 4613), (217, 4615), (4615,
    4615), (215, 4617), (4617, 4617), (213, 4619), (4619, 4619), (211, 4621), (4621, 4621), (209, 4623), (4623,
    4623), (207, 4625), (4625, 4625), (205, 4627), (4627, 4627), (203, 4629), (4629, 4629), (201, 4886), (4886,
    4886), (199, 4888), (4888, 4888), (197, 4890), (4890, 4890), (195, 4892), (4892, 4892), (193, 4374), (4374,
    4374), (191, 4372), (4372, 4372), (189, 4370), (4370, 4370), (187, 4368), (4368, 4368), (185, 4366), (4366,
    4366), (183, 4364), (4364, 4364), (181, 4362), (4362, 4362), (179, 4360), (4360, 4360), (177, 4358), (4358,
    4358), (175, 4356), (4356, 4356), (173, 4354), (4354, 4354), (171, 4352), (4352, 4352), (169, 4350), (4350,
    4350), (167, 4348), (4348, 4348), (165, 4346), (4346, 4346), (163, 4344), (4344, 4344), (161, 4342), (4342,
    4342), (159, 4340), (4340, 4340), (157, 4338), (4338, 4338), (155, 4336), (4336, 4336), (153, 4334), (4334,
    4334), (151, 4332), (4332, 4332), (149, 4330), (4330, 4330), (147, 4328), (4328, 4328), (145, 4326), (4326,
    4326), (143, 4324), (4324, 4324), (141, 4322), (4322, 4322), (139, 4320), (4320, 4320), (137, 4318), (4318,
    4318), (135, 4316), (4316, 4316), (133, 4314), (4314, 4314), (131, 4312), (4312, 4312), (129, 4977), (4977,
    4977), (127, 4975), (4975, 4975), (125, 4973), (4973, 4973), (123, 4972), (4972, 4972), (121, 4970), (4970,
    4970), (119, 4968), (4968, 4968), (117, 4967), (4967, 4967), (115, 4965), (4965, 4965), (113, 4963), (4963,
    4963), (111, 4962), (4962, 4962), (109, 4961), (4961, 4961), (107, 4960), (4960, 4960), (105, 4959), (4959,
    4959), (103, 4958), (4958, 4958), (101, 5110), (5110, 5110), (99, 5111), (5111, 5111), (97, 5112), (5112,
    5112), (95, 5113), (5113, 5113), (93, 5114), (5114, 5114), (91, 5115), (5115, 5115), (89, 5116), (5116, 5116),
    (87, 5117), (5117, 5117), (85, 5118), (5118, 5118), (83, 5119), (5119, 5119), (81, 5120), (5120, 5120), (79,
    5121), (5121, 5121), (77, 5122), (5122, 5122), (75, 5123), (5123, 5123), (73, 5124), (5124, 5124), (71, 5125),
    (5125, 5125), (69, 5126), (5126, 5126), (67, 4297), (4297, 4297), (65, 4298), (4298, 4298), (63, 4299), (4299,
    4299), (61, 4300), (4300, 4300), (59, 4301), (4301, 4301), (57, 4302), (4302, 4302), (55, 4303), (4303, 4303),
    (53, 4304), (4304, 4304), (51, 4305), (4305, 4305), (49, 4306), (4306, 4306), (47, 4307), (4307, 4307), (45,
    4308), (4308, 4308), (43, 4309), (4309, 4309), (41, 4310), (4310, 4310), (39, 4311), (4311, 4311), (37, 4246),
    (4246, 4246), (35, 4475), (4475, 4475), (33, 4474), (4474, 4474), (31, 4476), (4476, 4476), (29, 4473), (4473,
    4473), (27, 4477), (4477, 4477), (25, 4472), (4472, 4472), (23, 4250), (4250, 4250), (21, 4249), (4249, 4249),
    (19, 4248), (4248, 4248), (17, 4247), (4247, 4247), (15, 4181), (4181, 4181), (13, 4182), (4182, 4182), (11,
    4183), (4183, 4183), (9, 4264), (4264, 4264), (7, 4115), (4115, 4115), (5, 5542), (5542, 5542), (3, 5100),
    (5100, 5100)] =
    some (false, [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (13, 4182), (4181, 4181), (15, 4181), (4247, 4247), (17, 4247), (4248, 4248),
    (19, 4248), (4249, 4249), (21, 4249), (4250, 4250), (23, 4250), (4472, 4472), (25, 4472), (4477, 4477), (27,
    4477), (4473, 4473), (29, 4473), (4476, 4476), (31, 4476), (4474, 4474), (33, 4474), (4475, 4475), (35, 4475),
    (4246, 4246), (37, 4246), (4311, 4311), (39, 4311), (4310, 4310), (41, 4310), (4309, 4309), (43, 4309), (4308,
    4308), (45, 4308), (4307, 4307), (47, 4307), (4306, 4306), (49, 4306), (4305, 4305), (51, 4305), (4304, 4304),
    (53, 4304), (4303, 4303), (55, 4303), (4302, 4302), (57, 4302), (4301, 4301), (59, 4301), (4300, 4300), (61,
    4300), (4299, 4299), (63, 4299), (4298, 4298), (65, 4298), (4297, 4297), (67, 4297), (5126, 5126), (69, 5126),
    (5125, 5125), (71, 5125), (5124, 5124), (73, 5124), (5123, 5123), (75, 5123), (5122, 5122), (77, 5122), (5121,
    5121), (79, 5121), (5120, 5120), (81, 5120), (5119, 5119), (83, 5119), (5118, 5118), (85, 5118), (5117, 5117),
    (87, 5117), (5116, 5116), (89, 5116), (5115, 5115), (91, 5115), (5114, 5114), (93, 5114), (5113, 5113), (95,
    5113), (5112, 5112), (97, 5112), (5111, 5111), (99, 5111), (5110, 5110), (101, 5110), (4958, 4958), (103,
    4958), (4959, 4959), (105, 4959), (4960, 4960), (107, 4960), (4961, 4961), (109, 4961), (4962, 4962), (111,
    4962), (4963, 4963), (113, 4963), (4965, 4965), (115, 4965), (4967, 4967), (117, 4967), (4968, 4968), (119,
    4968), (4970, 4970), (121, 4970), (4972, 4972), (123, 4972), (4973, 4973), (125, 4973), (4975, 4975), (127,
    4975), (4977, 4977), (129, 4977), (4312, 4312), (131, 4312), (4314, 4314), (133, 4314), (4316, 4316), (135,
    4316), (4318, 4318), (137, 4318), (4320, 4320), (139, 4320), (4322, 4322), (141, 4322), (4324, 4324), (143,
    4324), (4326, 4326), (145, 4326), (4328, 4328), (147, 4328), (4330, 4330), (149, 4330), (4332, 4332), (151,
    4332), (4334, 4334), (153, 4334), (4336, 4336), (155, 4336), (4338, 4338), (157, 4338), (4340, 4340), (159,
    4340), (4342, 4342), (161, 4342), (4344, 4344), (163, 4344), (4346, 4346), (165, 4346), (4348, 4348), (167,
    4348), (4350, 4350), (169, 4350), (4352, 4352), (171, 4352), (4354, 4354), (173, 4354), (4356, 4356), (175,
    4356), (4358, 4358), (177, 4358), (4360, 4360), (179, 4360), (4362, 4362), (181, 4362), (4364, 4364), (183,
    4364), (4366, 4366), (185, 4366), (4368, 4368), (187, 4368), (4370, 4370), (189, 4370), (4372, 4372), (191,
    4372), (4374, 4374), (193, 4374), (4892, 4892), (195, 4892), (4890, 4890), (197, 4890), (4888, 4888), (199,
    4888), (4886, 4886), (201, 4886), (4629, 4629), (203, 4629), (4627, 4627), (205, 4627), (4625, 4625), (207,
    4625), (4623, 4623), (209, 4623), (4621, 4621), (211, 4621), (4619, 4619), (4618, 4618), (212, 4620), (4620,
    4620), (210, 4622), (4622, 4622), (208, 4624), (4624, 4624), (206, 4626), (4626, 4626), (204, 4628), (4628,
    4628), (202, 4832), (4832, 4832), (200, 4887), (4887, 4887), (198, 4889), (4889, 4889), (196, 4891), (4891,
    4891), (194, 4375), (4375, 4375), (192, 4373), (4373, 4373), (190, 4371), (4371, 4371), (188, 4369), (4369,
    4369), (186, 4367), (4367, 4367), (184, 4365), (4365, 4365), (182, 4363), (4363, 4363), (180, 4361), (4361,
    4361), (178, 4359), (4359, 4359), (176, 4357), (4357, 4357), (174, 4355), (4355, 4355), (172, 4353), (4353,
    4353), (170, 4351), (4351, 4351), (168, 4349), (4349, 4349), (166, 4347), (4347, 4347), (164, 4345), (4345,
    4345), (162, 4343), (4343, 4343), (160, 4341), (4341, 4341), (158, 4339), (4339, 4339), (156, 4337), (4337,
    4337), (154, 4335), (4335, 4335), (152, 4333), (4333, 4333), (150, 4331), (4331, 4331), (148, 4329), (4329,
    4329), (146, 4327), (4327, 4327), (144, 4325), (4325, 4325), (142, 4323), (4323, 4323), (140, 4321), (4321,
    4321), (138, 4319), (4319, 4319), (136, 4317), (4317, 4317), (134, 4315), (4315, 4315), (132, 4313), (4313,
    4313), (130, 5453), (5453, 5453), (128, 4978), (4978, 4978), (126, 4980), (4980, 4980), (124, 4982), (4982,
    4982), (122, 4983), (4983, 4983), (120, 4985), (4985, 4985), (118, 4987), (4987, 4987), (116, 4988), (4988,
    4988), (114, 4990), (4990, 4990), (112, 4992), (4992, 4992), (110, 4993), (4993, 4993), (108, 4995), (4995,
    4995), (106, 4997), (4997, 4997), (104, 4998), (4998, 4998), (102, 5000), (5000, 5000), (100, 5002), (5002,
    5002), (98, 5003), (5003, 5003), (96, 5005), (5005, 5005), (94, 5007), (5007, 5007), (92, 5008), (5008, 5008),
    (90, 5010), (5010, 5010), (88, 5012), (5012, 5012), (86, 5013), (5013, 5013), (84, 5015), (5015, 5015), (82,
    5017), (5017, 5017), (80, 5018), (5018, 5018), (78, 5020), (5020, 5020), (76, 5022), (5022, 5022), (74, 5023),
    (5023, 5023), (72, 5024), (5024, 5024), (70, 5025), (5025, 5025), (68, 5026), (5026, 5026), (66, 4293), (4293,
    4293), (64, 4292), (4292, 4292), (62, 4291), (4291, 4291), (60, 4290), (4290, 4290), (58, 4289), (4289, 4289),
    (56, 4288), (4288, 4288), (54, 4287), (4287, 4287), (52, 4286), (4286, 4286), (50, 4285), (4285, 4285), (48,
    4284), (4284, 4284), (46, 4283), (4283, 4283), (44, 4282), (4282, 4282), (42, 4281), (4281, 4281), (40, 4280),
    (4280, 4280), (38, 4279), (4279, 4279), (36, 4278), (4278, 4278), (34, 4277), (4277, 4277), (32, 4276), (4276,
    4276), (30, 4275), (4275, 4275), (28, 4274), (4274, 4274), (26, 4273), (4273, 4273), (24, 4272), (4272, 4272),
    (22, 4271), (4271, 4271), (20, 4270), (4270, 4270), (18, 4269), (4269, 4269), (16, 4268), (4268, 4268), (14,
    4267), (4267, 4267), (12, 4266), (4266, 4266), (10, 4265), (4265, 4265), (8, 4263), (4263, 4263), (6, 4180),
    (4180, 4180), (4, 5102), (5102, 5102), (2, 5652)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_975 : pullRC ((((((((((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).take 1500).take 1425).take 1350).take 1275).take 1200).take 1125).take 1050).drop 975).reverse false
    [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (13, 4182), (4181, 4181), (15, 4181), (4247, 4247), (17, 4247), (4248, 4248),
    (19, 4248), (4249, 4249), (21, 4249), (4250, 4250), (23, 4250), (4472, 4472), (25, 4472), (4477, 4477), (27,
    4477), (4473, 4473), (29, 4473), (4476, 4476), (31, 4476), (4474, 4474), (33, 4474), (4475, 4475), (35, 4475),
    (4246, 4246), (37, 4246), (4311, 4311), (39, 4311), (4310, 4310), (41, 4310), (4309, 4309), (43, 4309), (4308,
    4308), (45, 4308), (4307, 4307), (47, 4307), (4306, 4306), (49, 4306), (4305, 4305), (51, 4305), (4304, 4304),
    (53, 4304), (4303, 4303), (55, 4303), (4302, 4302), (57, 4302), (4301, 4301), (59, 4301), (4300, 4300), (61,
    4300), (4299, 4299), (63, 4299), (4298, 4298), (65, 4298), (4297, 4297), (67, 4297), (5126, 5126), (69, 5126),
    (5125, 5125), (71, 5125), (5124, 5124), (73, 5124), (5123, 5123), (75, 5123), (5122, 5122), (77, 5122), (5121,
    5121), (79, 5121), (5120, 5120), (81, 5120), (5119, 5119), (83, 5119), (5118, 5118), (85, 5118), (5117, 5117),
    (87, 5117), (5116, 5116), (89, 5116), (5115, 5115), (91, 5115), (5114, 5114), (93, 5114), (5113, 5113), (95,
    5113), (5112, 5112), (97, 5112), (5111, 5111), (99, 5111), (5110, 5110), (101, 5110), (4958, 4958), (103,
    4958), (4959, 4959), (105, 4959), (4960, 4960), (107, 4960), (4961, 4961), (109, 4961), (4962, 4962), (111,
    4962), (4963, 4963), (113, 4963), (4965, 4965), (115, 4965), (4967, 4967), (117, 4967), (4968, 4968), (119,
    4968), (4970, 4970), (121, 4970), (4972, 4972), (123, 4972), (4973, 4973), (125, 4973), (4975, 4975), (127,
    4975), (4977, 4977), (129, 4977), (4312, 4312), (131, 4312), (4314, 4314), (133, 4314), (4316, 4316), (135,
    4316), (4318, 4318), (137, 4318), (4320, 4320), (139, 4320), (4322, 4322), (141, 4322), (4324, 4324), (143,
    4324), (4326, 4326), (145, 4326), (4328, 4328), (147, 4328), (4330, 4330), (149, 4330), (4332, 4332), (151,
    4332), (4334, 4334), (153, 4334), (4336, 4336), (155, 4336), (4338, 4338), (157, 4338), (4340, 4340), (159,
    4340), (4342, 4342), (161, 4342), (4344, 4344), (163, 4344), (4346, 4346), (165, 4346), (4348, 4348), (167,
    4348), (4350, 4350), (169, 4350), (4352, 4352), (171, 4352), (4354, 4354), (173, 4354), (4356, 4356), (175,
    4356), (4358, 4358), (177, 4358), (4360, 4360), (179, 4360), (4362, 4362), (181, 4362), (4364, 4364), (183,
    4364), (4366, 4366), (185, 4366), (4368, 4368), (187, 4368), (4370, 4370), (189, 4370), (4372, 4372), (191,
    4372), (4374, 4374), (193, 4374), (4892, 4892), (195, 4892), (4890, 4890), (197, 4890), (4888, 4888), (199,
    4888), (4886, 4886), (201, 4886), (4629, 4629), (203, 4629), (4627, 4627), (205, 4627), (4625, 4625), (207,
    4625), (4623, 4623), (209, 4623), (4621, 4621), (211, 4621), (4619, 4619), (213, 4619), (4617, 4617), (215,
    4617), (4615, 4615), (217, 4615), (4613, 4613), (219, 4613), (4611, 4611), (221, 4611), (4609, 4609), (223,
    4609), (4607, 4607), (225, 4607), (4605, 4605), (227, 4605), (4604, 4604), (226, 4606), (4606, 4606), (224,
    4608), (4608, 4608), (222, 4610), (4610, 4610), (220, 4612), (4612, 4612), (218, 4614), (4614, 4614), (216,
    4616), (4616, 4616), (214, 4618), (4618, 4618), (212, 4620), (4620, 4620), (210, 4622), (4622, 4622), (208,
    4624), (4624, 4624), (206, 4626), (4626, 4626), (204, 4628), (4628, 4628), (202, 4832), (4832, 4832), (200,
    4887), (4887, 4887), (198, 4889), (4889, 4889), (196, 4891), (4891, 4891), (194, 4375), (4375, 4375), (192,
    4373), (4373, 4373), (190, 4371), (4371, 4371), (188, 4369), (4369, 4369), (186, 4367), (4367, 4367), (184,
    4365), (4365, 4365), (182, 4363), (4363, 4363), (180, 4361), (4361, 4361), (178, 4359), (4359, 4359), (176,
    4357), (4357, 4357), (174, 4355), (4355, 4355), (172, 4353), (4353, 4353), (170, 4351), (4351, 4351), (168,
    4349), (4349, 4349), (166, 4347), (4347, 4347), (164, 4345), (4345, 4345), (162, 4343), (4343, 4343), (160,
    4341), (4341, 4341), (158, 4339), (4339, 4339), (156, 4337), (4337, 4337), (154, 4335), (4335, 4335), (152,
    4333), (4333, 4333), (150, 4331), (4331, 4331), (148, 4329), (4329, 4329), (146, 4327), (4327, 4327), (144,
    4325), (4325, 4325), (142, 4323), (4323, 4323), (140, 4321), (4321, 4321), (138, 4319), (4319, 4319), (136,
    4317), (4317, 4317), (134, 4315), (4315, 4315), (132, 4313), (4313, 4313), (130, 5453), (5453, 5453), (128,
    4978), (4978, 4978), (126, 4980), (4980, 4980), (124, 4982), (4982, 4982), (122, 4983), (4983, 4983), (120,
    4985), (4985, 4985), (118, 4987), (4987, 4987), (116, 4988), (4988, 4988), (114, 4990), (4990, 4990), (112,
    4992), (4992, 4992), (110, 4993), (4993, 4993), (108, 4995), (4995, 4995), (106, 4997), (4997, 4997), (104,
    4998), (4998, 4998), (102, 5000), (5000, 5000), (100, 5002), (5002, 5002), (98, 5003), (5003, 5003), (96,
    5005), (5005, 5005), (94, 5007), (5007, 5007), (92, 5008), (5008, 5008), (90, 5010), (5010, 5010), (88, 5012),
    (5012, 5012), (86, 5013), (5013, 5013), (84, 5015), (5015, 5015), (82, 5017), (5017, 5017), (80, 5018), (5018,
    5018), (78, 5020), (5020, 5020), (76, 5022), (5022, 5022), (74, 5023), (5023, 5023), (72, 5024), (5024, 5024),
    (70, 5025), (5025, 5025), (68, 5026), (5026, 5026), (66, 4293), (4293, 4293), (64, 4292), (4292, 4292), (62,
    4291), (4291, 4291), (60, 4290), (4290, 4290), (58, 4289), (4289, 4289), (56, 4288), (4288, 4288), (54, 4287),
    (4287, 4287), (52, 4286), (4286, 4286), (50, 4285), (4285, 4285), (48, 4284), (4284, 4284), (46, 4283), (4283,
    4283), (44, 4282), (4282, 4282), (42, 4281), (4281, 4281), (40, 4280), (4280, 4280), (38, 4279), (4279, 4279),
    (36, 4278), (4278, 4278), (34, 4277), (4277, 4277), (32, 4276), (4276, 4276), (30, 4275), (4275, 4275), (28,
    4274), (4274, 4274), (26, 4273), (4273, 4273), (24, 4272), (4272, 4272), (22, 4271), (4271, 4271), (20, 4270),
    (4270, 4270), (18, 4269), (4269, 4269), (16, 4268), (4268, 4268), (14, 4267), (4267, 4267), (12, 4266), (4266,
    4266), (10, 4265), (4265, 4265), (8, 4263), (4263, 4263), (6, 4180), (4180, 4180), (4, 5102), (5102, 5102), (2,
    5652)] =
    some (false, [(2, 5652), (5102, 5102), (4, 5102), (4180, 4180), (6, 4180), (4263, 4263), (8, 4263), (4265, 4265), (10,
    4265), (4266, 4266), (12, 4266), (4267, 4267), (14, 4267), (4268, 4268), (16, 4268), (4269, 4269), (18, 4269),
    (4270, 4270), (20, 4270), (4271, 4271), (22, 4271), (4272, 4272), (24, 4272), (4273, 4273), (26, 4273), (4274,
    4274), (28, 4274), (4275, 4275), (30, 4275), (4276, 4276), (32, 4276), (4277, 4277), (34, 4277), (4278, 4278),
    (36, 4278), (4279, 4279), (38, 4279), (4280, 4280), (40, 4280), (4281, 4281), (42, 4281), (4282, 4282), (44,
    4282), (4283, 4283), (46, 4283), (4284, 4284), (48, 4284), (4285, 4285), (50, 4285), (4286, 4286), (52, 4286),
    (4287, 4287), (54, 4287), (4288, 4288), (56, 4288), (4289, 4289), (58, 4289), (4290, 4290), (60, 4290), (4291,
    4291), (62, 4291), (4292, 4292), (64, 4292), (4293, 4293), (66, 4293), (5026, 5026), (68, 5026), (5025, 5025),
    (70, 5025), (5024, 5024), (72, 5024), (5023, 5023), (74, 5023), (5022, 5022), (76, 5022), (5020, 5020), (78,
    5020), (5018, 5018), (80, 5018), (5017, 5017), (82, 5017), (5015, 5015), (84, 5015), (5013, 5013), (86, 5013),
    (5012, 5012), (88, 5012), (5010, 5010), (90, 5010), (5008, 5008), (92, 5008), (5007, 5007), (94, 5007), (5005,
    5005), (96, 5005), (5003, 5003), (98, 5003), (5002, 5002), (100, 5002), (5000, 5000), (102, 5000), (4998,
    4998), (104, 4998), (4997, 4997), (106, 4997), (4995, 4995), (108, 4995), (4993, 4993), (110, 4993), (4992,
    4992), (112, 4992), (4990, 4990), (114, 4990), (4988, 4988), (116, 4988), (4987, 4987), (118, 4987), (4985,
    4985), (120, 4985), (4983, 4983), (122, 4983), (4982, 4982), (124, 4982), (4980, 4980), (126, 4980), (4978,
    4978), (128, 4978), (5453, 5453), (130, 5453), (4313, 4313), (132, 4313), (4315, 4315), (134, 4315), (4317,
    4317), (136, 4317), (4319, 4319), (138, 4319), (4321, 4321), (140, 4321), (4323, 4323), (142, 4323), (4325,
    4325), (144, 4325), (4327, 4327), (146, 4327), (4329, 4329), (148, 4329), (4331, 4331), (150, 4331), (4333,
    4333), (152, 4333), (4335, 4335), (154, 4335), (4337, 4337), (156, 4337), (4339, 4339), (158, 4339), (4341,
    4341), (160, 4341), (4343, 4343), (162, 4343), (4345, 4345), (164, 4345), (4347, 4347), (166, 4347), (4349,
    4349), (168, 4349), (4351, 4351), (170, 4351), (4353, 4353), (172, 4353), (4355, 4355), (174, 4355), (4357,
    4357), (176, 4357), (4359, 4359), (178, 4359), (4361, 4361), (180, 4361), (4363, 4363), (182, 4363), (4365,
    4365), (184, 4365), (4367, 4367), (186, 4367), (4369, 4369), (188, 4369), (4371, 4371), (190, 4371), (4373,
    4373), (192, 4373), (4375, 4375), (194, 4375), (4891, 4891), (196, 4891), (4889, 4889), (198, 4889), (4887,
    4887), (200, 4887), (4832, 4832), (202, 4832), (4628, 4628), (204, 4628), (4626, 4626), (206, 4626), (4624,
    4624), (208, 4624), (4622, 4622), (210, 4622), (4620, 4620), (212, 4620), (4618, 4618), (214, 4618), (4616,
    4616), (216, 4616), (4614, 4614), (218, 4614), (4612, 4612), (220, 4612), (4610, 4610), (222, 4610), (4608,
    4608), (224, 4608), (4606, 4606), (226, 4606), (4604, 4604), (227, 4605), (4605, 4605), (225, 4607), (4607,
    4607), (223, 4609), (4609, 4609), (221, 4611), (4611, 4611), (219, 4613), (4613, 4613), (217, 4615), (4615,
    4615), (215, 4617), (4617, 4617), (213, 4619), (4619, 4619), (211, 4621), (4621, 4621), (209, 4623), (4623,
    4623), (207, 4625), (4625, 4625), (205, 4627), (4627, 4627), (203, 4629), (4629, 4629), (201, 4886), (4886,
    4886), (199, 4888), (4888, 4888), (197, 4890), (4890, 4890), (195, 4892), (4892, 4892), (193, 4374), (4374,
    4374), (191, 4372), (4372, 4372), (189, 4370), (4370, 4370), (187, 4368), (4368, 4368), (185, 4366), (4366,
    4366), (183, 4364), (4364, 4364), (181, 4362), (4362, 4362), (179, 4360), (4360, 4360), (177, 4358), (4358,
    4358), (175, 4356), (4356, 4356), (173, 4354), (4354, 4354), (171, 4352), (4352, 4352), (169, 4350), (4350,
    4350), (167, 4348), (4348, 4348), (165, 4346), (4346, 4346), (163, 4344), (4344, 4344), (161, 4342), (4342,
    4342), (159, 4340), (4340, 4340), (157, 4338), (4338, 4338), (155, 4336), (4336, 4336), (153, 4334), (4334,
    4334), (151, 4332), (4332, 4332), (149, 4330), (4330, 4330), (147, 4328), (4328, 4328), (145, 4326), (4326,
    4326), (143, 4324), (4324, 4324), (141, 4322), (4322, 4322), (139, 4320), (4320, 4320), (137, 4318), (4318,
    4318), (135, 4316), (4316, 4316), (133, 4314), (4314, 4314), (131, 4312), (4312, 4312), (129, 4977), (4977,
    4977), (127, 4975), (4975, 4975), (125, 4973), (4973, 4973), (123, 4972), (4972, 4972), (121, 4970), (4970,
    4970), (119, 4968), (4968, 4968), (117, 4967), (4967, 4967), (115, 4965), (4965, 4965), (113, 4963), (4963,
    4963), (111, 4962), (4962, 4962), (109, 4961), (4961, 4961), (107, 4960), (4960, 4960), (105, 4959), (4959,
    4959), (103, 4958), (4958, 4958), (101, 5110), (5110, 5110), (99, 5111), (5111, 5111), (97, 5112), (5112,
    5112), (95, 5113), (5113, 5113), (93, 5114), (5114, 5114), (91, 5115), (5115, 5115), (89, 5116), (5116, 5116),
    (87, 5117), (5117, 5117), (85, 5118), (5118, 5118), (83, 5119), (5119, 5119), (81, 5120), (5120, 5120), (79,
    5121), (5121, 5121), (77, 5122), (5122, 5122), (75, 5123), (5123, 5123), (73, 5124), (5124, 5124), (71, 5125),
    (5125, 5125), (69, 5126), (5126, 5126), (67, 4297), (4297, 4297), (65, 4298), (4298, 4298), (63, 4299), (4299,
    4299), (61, 4300), (4300, 4300), (59, 4301), (4301, 4301), (57, 4302), (4302, 4302), (55, 4303), (4303, 4303),
    (53, 4304), (4304, 4304), (51, 4305), (4305, 4305), (49, 4306), (4306, 4306), (47, 4307), (4307, 4307), (45,
    4308), (4308, 4308), (43, 4309), (4309, 4309), (41, 4310), (4310, 4310), (39, 4311), (4311, 4311), (37, 4246),
    (4246, 4246), (35, 4475), (4475, 4475), (33, 4474), (4474, 4474), (31, 4476), (4476, 4476), (29, 4473), (4473,
    4473), (27, 4477), (4477, 4477), (25, 4472), (4472, 4472), (23, 4250), (4250, 4250), (21, 4249), (4249, 4249),
    (19, 4248), (4248, 4248), (17, 4247), (4247, 4247), (15, 4181), (4181, 4181), (13, 4182), (4182, 4182), (11,
    4183), (4183, 4183), (9, 4264), (4264, 4264), (7, 4115), (4115, 4115), (5, 5542), (5542, 5542), (3, 5100),
    (5100, 5100)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_1050 : pullRC (((((((((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).take 1500).take 1425).take 1350).take 1275).take 1200).take 1125).drop 1050).reverse false
    [(2, 5652), (5102, 5102), (4, 5102), (4180, 4180), (6, 4180), (4263, 4263), (8, 4263), (4265, 4265), (10,
    4265), (4266, 4266), (12, 4266), (4267, 4267), (14, 4267), (4268, 4268), (16, 4268), (4269, 4269), (18, 4269),
    (4270, 4270), (20, 4270), (4271, 4271), (22, 4271), (4272, 4272), (24, 4272), (4273, 4273), (26, 4273), (4274,
    4274), (28, 4274), (4275, 4275), (30, 4275), (4276, 4276), (32, 4276), (4277, 4277), (34, 4277), (4278, 4278),
    (36, 4278), (4279, 4279), (38, 4279), (4280, 4280), (40, 4280), (4281, 4281), (42, 4281), (4282, 4282), (44,
    4282), (4283, 4283), (46, 4283), (4284, 4284), (48, 4284), (4285, 4285), (50, 4285), (4286, 4286), (52, 4286),
    (4287, 4287), (54, 4287), (4288, 4288), (56, 4288), (4289, 4289), (58, 4289), (4290, 4290), (60, 4290), (4291,
    4291), (62, 4291), (4292, 4292), (64, 4292), (4293, 4293), (66, 4293), (5026, 5026), (68, 5026), (5025, 5025),
    (70, 5025), (5024, 5024), (72, 5024), (5023, 5023), (74, 5023), (5022, 5022), (76, 5022), (5020, 5020), (78,
    5020), (5018, 5018), (80, 5018), (5017, 5017), (82, 5017), (5015, 5015), (84, 5015), (5013, 5013), (86, 5013),
    (5012, 5012), (88, 5012), (5010, 5010), (90, 5010), (5008, 5008), (92, 5008), (5007, 5007), (94, 5007), (5005,
    5005), (96, 5005), (5003, 5003), (98, 5003), (5002, 5002), (100, 5002), (5000, 5000), (102, 5000), (4998,
    4998), (104, 4998), (4997, 4997), (106, 4997), (4995, 4995), (108, 4995), (4993, 4993), (110, 4993), (4992,
    4992), (112, 4992), (4990, 4990), (114, 4990), (4988, 4988), (116, 4988), (4987, 4987), (118, 4987), (4985,
    4985), (120, 4985), (4983, 4983), (122, 4983), (4982, 4982), (124, 4982), (4980, 4980), (126, 4980), (4978,
    4978), (128, 4978), (5453, 5453), (130, 5453), (4313, 4313), (132, 4313), (4315, 4315), (134, 4315), (4317,
    4317), (136, 4317), (4319, 4319), (138, 4319), (4321, 4321), (140, 4321), (4323, 4323), (142, 4323), (4325,
    4325), (144, 4325), (4327, 4327), (146, 4327), (4329, 4329), (148, 4329), (4331, 4331), (150, 4331), (4333,
    4333), (152, 4333), (4335, 4335), (154, 4335), (4337, 4337), (156, 4337), (4339, 4339), (158, 4339), (4341,
    4341), (160, 4341), (4343, 4343), (162, 4343), (4345, 4345), (164, 4345), (4347, 4347), (166, 4347), (4349,
    4349), (168, 4349), (4351, 4351), (170, 4351), (4353, 4353), (172, 4353), (4355, 4355), (174, 4355), (4357,
    4357), (176, 4357), (4359, 4359), (178, 4359), (4361, 4361), (180, 4361), (4363, 4363), (182, 4363), (4365,
    4365), (184, 4365), (4367, 4367), (186, 4367), (4369, 4369), (188, 4369), (4371, 4371), (190, 4371), (4373,
    4373), (192, 4373), (4375, 4375), (194, 4375), (4891, 4891), (196, 4891), (4889, 4889), (198, 4889), (4887,
    4887), (200, 4887), (4832, 4832), (202, 4832), (4628, 4628), (204, 4628), (4626, 4626), (206, 4626), (4624,
    4624), (208, 4624), (4622, 4622), (210, 4622), (4620, 4620), (212, 4620), (4618, 4618), (214, 4618), (4616,
    4616), (216, 4616), (4614, 4614), (218, 4614), (4612, 4612), (220, 4612), (4610, 4610), (222, 4610), (4608,
    4608), (224, 4608), (4606, 4606), (226, 4606), (4604, 4604), (227, 4605), (4605, 4605), (225, 4607), (4607,
    4607), (223, 4609), (4609, 4609), (221, 4611), (4611, 4611), (219, 4613), (4613, 4613), (217, 4615), (4615,
    4615), (215, 4617), (4617, 4617), (213, 4619), (4619, 4619), (211, 4621), (4621, 4621), (209, 4623), (4623,
    4623), (207, 4625), (4625, 4625), (205, 4627), (4627, 4627), (203, 4629), (4629, 4629), (201, 4886), (4886,
    4886), (199, 4888), (4888, 4888), (197, 4890), (4890, 4890), (195, 4892), (4892, 4892), (193, 4374), (4374,
    4374), (191, 4372), (4372, 4372), (189, 4370), (4370, 4370), (187, 4368), (4368, 4368), (185, 4366), (4366,
    4366), (183, 4364), (4364, 4364), (181, 4362), (4362, 4362), (179, 4360), (4360, 4360), (177, 4358), (4358,
    4358), (175, 4356), (4356, 4356), (173, 4354), (4354, 4354), (171, 4352), (4352, 4352), (169, 4350), (4350,
    4350), (167, 4348), (4348, 4348), (165, 4346), (4346, 4346), (163, 4344), (4344, 4344), (161, 4342), (4342,
    4342), (159, 4340), (4340, 4340), (157, 4338), (4338, 4338), (155, 4336), (4336, 4336), (153, 4334), (4334,
    4334), (151, 4332), (4332, 4332), (149, 4330), (4330, 4330), (147, 4328), (4328, 4328), (145, 4326), (4326,
    4326), (143, 4324), (4324, 4324), (141, 4322), (4322, 4322), (139, 4320), (4320, 4320), (137, 4318), (4318,
    4318), (135, 4316), (4316, 4316), (133, 4314), (4314, 4314), (131, 4312), (4312, 4312), (129, 4977), (4977,
    4977), (127, 4975), (4975, 4975), (125, 4973), (4973, 4973), (123, 4972), (4972, 4972), (121, 4970), (4970,
    4970), (119, 4968), (4968, 4968), (117, 4967), (4967, 4967), (115, 4965), (4965, 4965), (113, 4963), (4963,
    4963), (111, 4962), (4962, 4962), (109, 4961), (4961, 4961), (107, 4960), (4960, 4960), (105, 4959), (4959,
    4959), (103, 4958), (4958, 4958), (101, 5110), (5110, 5110), (99, 5111), (5111, 5111), (97, 5112), (5112,
    5112), (95, 5113), (5113, 5113), (93, 5114), (5114, 5114), (91, 5115), (5115, 5115), (89, 5116), (5116, 5116),
    (87, 5117), (5117, 5117), (85, 5118), (5118, 5118), (83, 5119), (5119, 5119), (81, 5120), (5120, 5120), (79,
    5121), (5121, 5121), (77, 5122), (5122, 5122), (75, 5123), (5123, 5123), (73, 5124), (5124, 5124), (71, 5125),
    (5125, 5125), (69, 5126), (5126, 5126), (67, 4297), (4297, 4297), (65, 4298), (4298, 4298), (63, 4299), (4299,
    4299), (61, 4300), (4300, 4300), (59, 4301), (4301, 4301), (57, 4302), (4302, 4302), (55, 4303), (4303, 4303),
    (53, 4304), (4304, 4304), (51, 4305), (4305, 4305), (49, 4306), (4306, 4306), (47, 4307), (4307, 4307), (45,
    4308), (4308, 4308), (43, 4309), (4309, 4309), (41, 4310), (4310, 4310), (39, 4311), (4311, 4311), (37, 4246),
    (4246, 4246), (35, 4475), (4475, 4475), (33, 4474), (4474, 4474), (31, 4476), (4476, 4476), (29, 4473), (4473,
    4473), (27, 4477), (4477, 4477), (25, 4472), (4472, 4472), (23, 4250), (4250, 4250), (21, 4249), (4249, 4249),
    (19, 4248), (4248, 4248), (17, 4247), (4247, 4247), (15, 4181), (4181, 4181), (13, 4182), (4182, 4182), (11,
    4183), (4183, 4183), (9, 4264), (4264, 4264), (7, 4115), (4115, 4115), (5, 5542), (5542, 5542), (3, 5100),
    (5100, 5100)] =
    some (false, [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (13, 4182), (4181, 4181), (15, 4181), (4247, 4247), (17, 4247), (4248, 4248),
    (19, 4248), (4249, 4249), (21, 4249), (4250, 4250), (23, 4250), (4472, 4472), (25, 4472), (4477, 4477), (27,
    4477), (4473, 4473), (29, 4473), (4476, 4476), (31, 4476), (4474, 4474), (33, 4474), (4475, 4475), (35, 4475),
    (4246, 4246), (37, 4246), (4311, 4311), (39, 4311), (4310, 4310), (41, 4310), (4309, 4309), (43, 4309), (4308,
    4308), (45, 4308), (4307, 4307), (47, 4307), (4306, 4306), (49, 4306), (4305, 4305), (51, 4305), (4304, 4304),
    (53, 4304), (4303, 4303), (55, 4303), (4302, 4302), (57, 4302), (4301, 4301), (59, 4301), (4300, 4300), (61,
    4300), (4299, 4299), (63, 4299), (4298, 4298), (65, 4298), (4297, 4297), (67, 4297), (5126, 5126), (69, 5126),
    (5125, 5125), (71, 5125), (5124, 5124), (73, 5124), (5123, 5123), (75, 5123), (5122, 5122), (77, 5122), (5121,
    5121), (79, 5121), (5120, 5120), (81, 5120), (5119, 5119), (83, 5119), (5118, 5118), (85, 5118), (5117, 5117),
    (87, 5117), (5116, 5116), (89, 5116), (5115, 5115), (91, 5115), (5114, 5114), (93, 5114), (5113, 5113), (95,
    5113), (5112, 5112), (97, 5112), (5111, 5111), (99, 5111), (5110, 5110), (101, 5110), (4958, 4958), (103,
    4958), (4959, 4959), (105, 4959), (4960, 4960), (107, 4960), (4961, 4961), (109, 4961), (4962, 4962), (111,
    4962), (4963, 4963), (113, 4963), (4965, 4965), (115, 4965), (4967, 4967), (117, 4967), (4968, 4968), (119,
    4968), (4970, 4970), (121, 4970), (4972, 4972), (123, 4972), (4973, 4973), (125, 4973), (4975, 4975), (127,
    4975), (4977, 4977), (129, 4977), (4312, 4312), (131, 4312), (4314, 4314), (133, 4314), (4316, 4316), (135,
    4316), (4318, 4318), (137, 4318), (4320, 4320), (139, 4320), (4322, 4322), (141, 4322), (4324, 4324), (143,
    4324), (4326, 4326), (145, 4326), (4328, 4328), (147, 4328), (4330, 4330), (149, 4330), (4332, 4332), (151,
    4332), (4334, 4334), (153, 4334), (4336, 4336), (155, 4336), (4338, 4338), (157, 4338), (4340, 4340), (159,
    4340), (4342, 4342), (161, 4342), (4344, 4344), (163, 4344), (4346, 4346), (165, 4346), (4348, 4348), (167,
    4348), (4350, 4350), (169, 4350), (4352, 4352), (171, 4352), (4354, 4354), (173, 4354), (4356, 4356), (175,
    4356), (4358, 4358), (177, 4358), (4360, 4360), (179, 4360), (4362, 4362), (181, 4362), (4364, 4364), (183,
    4364), (4366, 4366), (185, 4366), (4368, 4368), (187, 4368), (4370, 4370), (189, 4370), (4372, 4372), (191,
    4372), (4374, 4374), (193, 4374), (4892, 4892), (195, 4892), (4890, 4890), (197, 4890), (4888, 4888), (199,
    4888), (4886, 4886), (201, 4886), (4629, 4629), (203, 4629), (4627, 4627), (205, 4627), (4625, 4625), (207,
    4625), (4623, 4623), (209, 4623), (4621, 4621), (211, 4621), (4619, 4619), (213, 4619), (4617, 4617), (215,
    4617), (4615, 4615), (217, 4615), (4613, 4613), (219, 4613), (4611, 4611), (221, 4611), (4609, 4609), (223,
    4609), (4607, 4607), (225, 4607), (4605, 4605), (227, 4605), (4604, 4604), (226, 4606), (4606, 4606), (224,
    4608), (4608, 4608), (222, 4610), (4610, 4610), (220, 4612), (4612, 4612), (218, 4614), (4614, 4614), (216,
    4616), (4616, 4616), (214, 4618), (4618, 4618), (212, 4620), (4620, 4620), (210, 4622), (4622, 4622), (208,
    4624), (4624, 4624), (206, 4626), (4626, 4626), (204, 4628), (4628, 4628), (202, 4832), (4832, 4832), (200,
    4887), (4887, 4887), (198, 4889), (4889, 4889), (196, 4891), (4891, 4891), (194, 4375), (4375, 4375), (192,
    4373), (4373, 4373), (190, 4371), (4371, 4371), (188, 4369), (4369, 4369), (186, 4367), (4367, 4367), (184,
    4365), (4365, 4365), (182, 4363), (4363, 4363), (180, 4361), (4361, 4361), (178, 4359), (4359, 4359), (176,
    4357), (4357, 4357), (174, 4355), (4355, 4355), (172, 4353), (4353, 4353), (170, 4351), (4351, 4351), (168,
    4349), (4349, 4349), (166, 4347), (4347, 4347), (164, 4345), (4345, 4345), (162, 4343), (4343, 4343), (160,
    4341), (4341, 4341), (158, 4339), (4339, 4339), (156, 4337), (4337, 4337), (154, 4335), (4335, 4335), (152,
    4333), (4333, 4333), (150, 4331), (4331, 4331), (148, 4329), (4329, 4329), (146, 4327), (4327, 4327), (144,
    4325), (4325, 4325), (142, 4323), (4323, 4323), (140, 4321), (4321, 4321), (138, 4319), (4319, 4319), (136,
    4317), (4317, 4317), (134, 4315), (4315, 4315), (132, 4313), (4313, 4313), (130, 5453), (5453, 5453), (128,
    4978), (4978, 4978), (126, 4980), (4980, 4980), (124, 4982), (4982, 4982), (122, 4983), (4983, 4983), (120,
    4985), (4985, 4985), (118, 4987), (4987, 4987), (116, 4988), (4988, 4988), (114, 4990), (4990, 4990), (112,
    4992), (4992, 4992), (110, 4993), (4993, 4993), (108, 4995), (4995, 4995), (106, 4997), (4997, 4997), (104,
    4998), (4998, 4998), (102, 5000), (5000, 5000), (100, 5002), (5002, 5002), (98, 5003), (5003, 5003), (96,
    5005), (5005, 5005), (94, 5007), (5007, 5007), (92, 5008), (5008, 5008), (90, 5010), (5010, 5010), (88, 5012),
    (5012, 5012), (86, 5013), (5013, 5013), (84, 5015), (5015, 5015), (82, 5017), (5017, 5017), (80, 5018), (5018,
    5018), (78, 5020), (5020, 5020), (76, 5022), (5022, 5022), (74, 5023), (5023, 5023), (72, 5024), (5024, 5024),
    (70, 5025), (5025, 5025), (68, 5026), (5026, 5026), (66, 4293), (4293, 4293), (64, 4292), (4292, 4292), (62,
    4291), (4291, 4291), (60, 4290), (4290, 4290), (58, 4289), (4289, 4289), (56, 4288), (4288, 4288), (54, 4287),
    (4287, 4287), (52, 4286), (4286, 4286), (50, 4285), (4285, 4285), (48, 4284), (4284, 4284), (46, 4283), (4283,
    4283), (44, 4282), (4282, 4282), (42, 4281), (4281, 4281), (40, 4280), (4280, 4280), (38, 4279), (4279, 4279),
    (36, 4278), (4278, 4278), (34, 4277), (4277, 4277), (32, 4276), (4276, 4276), (30, 4275), (4275, 4275), (28,
    4274), (4274, 4274), (26, 4273), (4273, 4273), (24, 4272), (4272, 4272), (22, 4271), (4271, 4271), (20, 4270),
    (4270, 4270), (18, 4269), (4269, 4269), (16, 4268), (4268, 4268), (14, 4267), (4267, 4267), (12, 4266), (4266,
    4266), (10, 4265), (4265, 4265), (8, 4263), (4263, 4263), (6, 4180), (4180, 4180), (4, 5102), (5102, 5102), (2,
    5652)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_1125 : pullRC ((((((((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).take 1500).take 1425).take 1350).take 1275).take 1200).drop 1125).reverse false
    [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (13, 4182), (4181, 4181), (15, 4181), (4247, 4247), (17, 4247), (4248, 4248),
    (19, 4248), (4249, 4249), (21, 4249), (4250, 4250), (23, 4250), (4472, 4472), (25, 4472), (4477, 4477), (27,
    4477), (4473, 4473), (29, 4473), (4476, 4476), (31, 4476), (4474, 4474), (33, 4474), (4475, 4475), (35, 4475),
    (4246, 4246), (37, 4246), (4311, 4311), (39, 4311), (4310, 4310), (41, 4310), (4309, 4309), (43, 4309), (4308,
    4308), (45, 4308), (4307, 4307), (47, 4307), (4306, 4306), (49, 4306), (4305, 4305), (51, 4305), (4304, 4304),
    (53, 4304), (4303, 4303), (55, 4303), (4302, 4302), (57, 4302), (4301, 4301), (59, 4301), (4300, 4300), (61,
    4300), (4299, 4299), (63, 4299), (4298, 4298), (65, 4298), (4297, 4297), (67, 4297), (5126, 5126), (69, 5126),
    (5125, 5125), (71, 5125), (5124, 5124), (73, 5124), (5123, 5123), (75, 5123), (5122, 5122), (77, 5122), (5121,
    5121), (79, 5121), (5120, 5120), (81, 5120), (5119, 5119), (83, 5119), (5118, 5118), (85, 5118), (5117, 5117),
    (87, 5117), (5116, 5116), (89, 5116), (5115, 5115), (91, 5115), (5114, 5114), (93, 5114), (5113, 5113), (95,
    5113), (5112, 5112), (97, 5112), (5111, 5111), (99, 5111), (5110, 5110), (101, 5110), (4958, 4958), (103,
    4958), (4959, 4959), (105, 4959), (4960, 4960), (107, 4960), (4961, 4961), (109, 4961), (4962, 4962), (111,
    4962), (4963, 4963), (113, 4963), (4965, 4965), (115, 4965), (4967, 4967), (117, 4967), (4968, 4968), (119,
    4968), (4970, 4970), (121, 4970), (4972, 4972), (123, 4972), (4973, 4973), (125, 4973), (4975, 4975), (127,
    4975), (4977, 4977), (129, 4977), (4312, 4312), (131, 4312), (4314, 4314), (133, 4314), (4316, 4316), (135,
    4316), (4318, 4318), (137, 4318), (4320, 4320), (139, 4320), (4322, 4322), (141, 4322), (4324, 4324), (143,
    4324), (4326, 4326), (145, 4326), (4328, 4328), (147, 4328), (4330, 4330), (149, 4330), (4332, 4332), (151,
    4332), (4334, 4334), (153, 4334), (4336, 4336), (155, 4336), (4338, 4338), (157, 4338), (4340, 4340), (159,
    4340), (4342, 4342), (161, 4342), (4344, 4344), (163, 4344), (4346, 4346), (165, 4346), (4348, 4348), (167,
    4348), (4350, 4350), (169, 4350), (4352, 4352), (171, 4352), (4354, 4354), (173, 4354), (4356, 4356), (175,
    4356), (4358, 4358), (177, 4358), (4360, 4360), (179, 4360), (4362, 4362), (181, 4362), (4364, 4364), (183,
    4364), (4366, 4366), (185, 4366), (4368, 4368), (187, 4368), (4370, 4370), (189, 4370), (4372, 4372), (191,
    4372), (4374, 4374), (193, 4374), (4892, 4892), (195, 4892), (4890, 4890), (197, 4890), (4888, 4888), (199,
    4888), (4886, 4886), (201, 4886), (4629, 4629), (203, 4629), (4627, 4627), (205, 4627), (4625, 4625), (207,
    4625), (4623, 4623), (209, 4623), (4621, 4621), (211, 4621), (4619, 4619), (4620, 4620), (210, 4622), (4622,
    4622), (208, 4624), (4624, 4624), (206, 4626), (4626, 4626), (204, 4628), (4628, 4628), (202, 4832), (4832,
    4832), (200, 4887), (4887, 4887), (198, 4889), (4889, 4889), (196, 4891), (4891, 4891), (194, 4375), (4375,
    4375), (192, 4373), (4373, 4373), (190, 4371), (4371, 4371), (188, 4369), (4369, 4369), (186, 4367), (4367,
    4367), (184, 4365), (4365, 4365), (182, 4363), (4363, 4363), (180, 4361), (4361, 4361), (178, 4359), (4359,
    4359), (176, 4357), (4357, 4357), (174, 4355), (4355, 4355), (172, 4353), (4353, 4353), (170, 4351), (4351,
    4351), (168, 4349), (4349, 4349), (166, 4347), (4347, 4347), (164, 4345), (4345, 4345), (162, 4343), (4343,
    4343), (160, 4341), (4341, 4341), (158, 4339), (4339, 4339), (156, 4337), (4337, 4337), (154, 4335), (4335,
    4335), (152, 4333), (4333, 4333), (150, 4331), (4331, 4331), (148, 4329), (4329, 4329), (146, 4327), (4327,
    4327), (144, 4325), (4325, 4325), (142, 4323), (4323, 4323), (140, 4321), (4321, 4321), (138, 4319), (4319,
    4319), (136, 4317), (4317, 4317), (134, 4315), (4315, 4315), (132, 4313), (4313, 4313), (130, 5453), (5453,
    5453), (128, 4978), (4978, 4978), (126, 4980), (4980, 4980), (124, 4982), (4982, 4982), (122, 4983), (4983,
    4983), (120, 4985), (4985, 4985), (118, 4987), (4987, 4987), (116, 4988), (4988, 4988), (114, 4990), (4990,
    4990), (112, 4992), (4992, 4992), (110, 4993), (4993, 4993), (108, 4995), (4995, 4995), (106, 4997), (4997,
    4997), (104, 4998), (4998, 4998), (102, 5000), (5000, 5000), (100, 5002), (5002, 5002), (98, 5003), (5003,
    5003), (96, 5005), (5005, 5005), (94, 5007), (5007, 5007), (92, 5008), (5008, 5008), (90, 5010), (5010, 5010),
    (88, 5012), (5012, 5012), (86, 5013), (5013, 5013), (84, 5015), (5015, 5015), (82, 5017), (5017, 5017), (80,
    5018), (5018, 5018), (78, 5020), (5020, 5020), (76, 5022), (5022, 5022), (74, 5023), (5023, 5023), (72, 5024),
    (5024, 5024), (70, 5025), (5025, 5025), (68, 5026), (5026, 5026), (66, 4293), (4293, 4293), (64, 4292), (4292,
    4292), (62, 4291), (4291, 4291), (60, 4290), (4290, 4290), (58, 4289), (4289, 4289), (56, 4288), (4288, 4288),
    (54, 4287), (4287, 4287), (52, 4286), (4286, 4286), (50, 4285), (4285, 4285), (48, 4284), (4284, 4284), (46,
    4283), (4283, 4283), (44, 4282), (4282, 4282), (42, 4281), (4281, 4281), (40, 4280), (4280, 4280), (38, 4279),
    (4279, 4279), (36, 4278), (4278, 4278), (34, 4277), (4277, 4277), (32, 4276), (4276, 4276), (30, 4275), (4275,
    4275), (28, 4274), (4274, 4274), (26, 4273), (4273, 4273), (24, 4272), (4272, 4272), (22, 4271), (4271, 4271),
    (20, 4270), (4270, 4270), (18, 4269), (4269, 4269), (16, 4268), (4268, 4268), (14, 4267), (4267, 4267), (12,
    4266), (4266, 4266), (10, 4265), (4265, 4265), (8, 4263), (4263, 4263), (6, 4180), (4180, 4180), (4, 5102),
    (5102, 5102), (2, 5652)] =
    some (false, [(2, 5652), (5102, 5102), (4, 5102), (4180, 4180), (6, 4180), (4263, 4263), (8, 4263), (4265, 4265), (10,
    4265), (4266, 4266), (12, 4266), (4267, 4267), (14, 4267), (4268, 4268), (16, 4268), (4269, 4269), (18, 4269),
    (4270, 4270), (20, 4270), (4271, 4271), (22, 4271), (4272, 4272), (24, 4272), (4273, 4273), (26, 4273), (4274,
    4274), (28, 4274), (4275, 4275), (30, 4275), (4276, 4276), (32, 4276), (4277, 4277), (34, 4277), (4278, 4278),
    (36, 4278), (4279, 4279), (38, 4279), (4280, 4280), (40, 4280), (4281, 4281), (42, 4281), (4282, 4282), (44,
    4282), (4283, 4283), (46, 4283), (4284, 4284), (48, 4284), (4285, 4285), (50, 4285), (4286, 4286), (52, 4286),
    (4287, 4287), (54, 4287), (4288, 4288), (56, 4288), (4289, 4289), (58, 4289), (4290, 4290), (60, 4290), (4291,
    4291), (62, 4291), (4292, 4292), (64, 4292), (4293, 4293), (66, 4293), (5026, 5026), (68, 5026), (5025, 5025),
    (70, 5025), (5024, 5024), (72, 5024), (5023, 5023), (74, 5023), (5022, 5022), (76, 5022), (5020, 5020), (78,
    5020), (5018, 5018), (80, 5018), (5017, 5017), (82, 5017), (5015, 5015), (84, 5015), (5013, 5013), (86, 5013),
    (5012, 5012), (88, 5012), (5010, 5010), (90, 5010), (5008, 5008), (92, 5008), (5007, 5007), (94, 5007), (5005,
    5005), (96, 5005), (5003, 5003), (98, 5003), (5002, 5002), (100, 5002), (5000, 5000), (102, 5000), (4998,
    4998), (104, 4998), (4997, 4997), (106, 4997), (4995, 4995), (108, 4995), (4993, 4993), (110, 4993), (4992,
    4992), (112, 4992), (4990, 4990), (114, 4990), (4988, 4988), (116, 4988), (4987, 4987), (118, 4987), (4985,
    4985), (120, 4985), (4983, 4983), (122, 4983), (4982, 4982), (124, 4982), (4980, 4980), (126, 4980), (4978,
    4978), (128, 4978), (5453, 5453), (130, 5453), (4313, 4313), (132, 4313), (4315, 4315), (134, 4315), (4317,
    4317), (136, 4317), (4319, 4319), (138, 4319), (4321, 4321), (140, 4321), (4323, 4323), (142, 4323), (4325,
    4325), (144, 4325), (4327, 4327), (146, 4327), (4329, 4329), (148, 4329), (4331, 4331), (150, 4331), (4333,
    4333), (152, 4333), (4335, 4335), (154, 4335), (4337, 4337), (156, 4337), (4339, 4339), (158, 4339), (4341,
    4341), (160, 4341), (4343, 4343), (162, 4343), (4345, 4345), (164, 4345), (4347, 4347), (166, 4347), (4349,
    4349), (168, 4349), (4351, 4351), (170, 4351), (4353, 4353), (172, 4353), (4355, 4355), (174, 4355), (4357,
    4357), (176, 4357), (4359, 4359), (178, 4359), (4361, 4361), (180, 4361), (4363, 4363), (182, 4363), (4365,
    4365), (184, 4365), (4367, 4367), (186, 4367), (4369, 4369), (188, 4369), (4371, 4371), (190, 4371), (4373,
    4373), (192, 4373), (4375, 4375), (194, 4375), (4891, 4891), (196, 4891), (4889, 4889), (198, 4889), (4887,
    4887), (200, 4887), (4832, 4832), (202, 4832), (4628, 4628), (204, 4628), (4626, 4626), (206, 4626), (4624,
    4624), (208, 4624), (4622, 4622), (210, 4622), (4620, 4620), (212, 4620), (4618, 4618), (214, 4618), (4616,
    4616), (216, 4616), (4614, 4614), (218, 4614), (4612, 4612), (220, 4612), (4610, 4610), (222, 4610), (4608,
    4608), (224, 4608), (4606, 4606), (226, 4606), (4604, 4604), (227, 4605), (4605, 4605), (225, 4607), (4607,
    4607), (223, 4609), (4609, 4609), (221, 4611), (4611, 4611), (219, 4613), (4613, 4613), (217, 4615), (4615,
    4615), (215, 4617), (4617, 4617), (213, 4619), (4619, 4619), (211, 4621), (4621, 4621), (209, 4623), (4623,
    4623), (207, 4625), (4625, 4625), (205, 4627), (4627, 4627), (203, 4629), (4629, 4629), (201, 4886), (4886,
    4886), (199, 4888), (4888, 4888), (197, 4890), (4890, 4890), (195, 4892), (4892, 4892), (193, 4374), (4374,
    4374), (191, 4372), (4372, 4372), (189, 4370), (4370, 4370), (187, 4368), (4368, 4368), (185, 4366), (4366,
    4366), (183, 4364), (4364, 4364), (181, 4362), (4362, 4362), (179, 4360), (4360, 4360), (177, 4358), (4358,
    4358), (175, 4356), (4356, 4356), (173, 4354), (4354, 4354), (171, 4352), (4352, 4352), (169, 4350), (4350,
    4350), (167, 4348), (4348, 4348), (165, 4346), (4346, 4346), (163, 4344), (4344, 4344), (161, 4342), (4342,
    4342), (159, 4340), (4340, 4340), (157, 4338), (4338, 4338), (155, 4336), (4336, 4336), (153, 4334), (4334,
    4334), (151, 4332), (4332, 4332), (149, 4330), (4330, 4330), (147, 4328), (4328, 4328), (145, 4326), (4326,
    4326), (143, 4324), (4324, 4324), (141, 4322), (4322, 4322), (139, 4320), (4320, 4320), (137, 4318), (4318,
    4318), (135, 4316), (4316, 4316), (133, 4314), (4314, 4314), (131, 4312), (4312, 4312), (129, 4977), (4977,
    4977), (127, 4975), (4975, 4975), (125, 4973), (4973, 4973), (123, 4972), (4972, 4972), (121, 4970), (4970,
    4970), (119, 4968), (4968, 4968), (117, 4967), (4967, 4967), (115, 4965), (4965, 4965), (113, 4963), (4963,
    4963), (111, 4962), (4962, 4962), (109, 4961), (4961, 4961), (107, 4960), (4960, 4960), (105, 4959), (4959,
    4959), (103, 4958), (4958, 4958), (101, 5110), (5110, 5110), (99, 5111), (5111, 5111), (97, 5112), (5112,
    5112), (95, 5113), (5113, 5113), (93, 5114), (5114, 5114), (91, 5115), (5115, 5115), (89, 5116), (5116, 5116),
    (87, 5117), (5117, 5117), (85, 5118), (5118, 5118), (83, 5119), (5119, 5119), (81, 5120), (5120, 5120), (79,
    5121), (5121, 5121), (77, 5122), (5122, 5122), (75, 5123), (5123, 5123), (73, 5124), (5124, 5124), (71, 5125),
    (5125, 5125), (69, 5126), (5126, 5126), (67, 4297), (4297, 4297), (65, 4298), (4298, 4298), (63, 4299), (4299,
    4299), (61, 4300), (4300, 4300), (59, 4301), (4301, 4301), (57, 4302), (4302, 4302), (55, 4303), (4303, 4303),
    (53, 4304), (4304, 4304), (51, 4305), (4305, 4305), (49, 4306), (4306, 4306), (47, 4307), (4307, 4307), (45,
    4308), (4308, 4308), (43, 4309), (4309, 4309), (41, 4310), (4310, 4310), (39, 4311), (4311, 4311), (37, 4246),
    (4246, 4246), (35, 4475), (4475, 4475), (33, 4474), (4474, 4474), (31, 4476), (4476, 4476), (29, 4473), (4473,
    4473), (27, 4477), (4477, 4477), (25, 4472), (4472, 4472), (23, 4250), (4250, 4250), (21, 4249), (4249, 4249),
    (19, 4248), (4248, 4248), (17, 4247), (4247, 4247), (15, 4181), (4181, 4181), (13, 4182), (4182, 4182), (11,
    4183), (4183, 4183), (9, 4264), (4264, 4264), (7, 4115), (4115, 4115), (5, 5542), (5542, 5542), (3, 5100),
    (5100, 5100)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_1200 : pullRC (((((((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).take 1500).take 1425).take 1350).take 1275).drop 1200).reverse false
    [(2, 5652), (5102, 5102), (4, 5102), (4180, 4180), (6, 4180), (4263, 4263), (8, 4263), (4265, 4265), (10,
    4265), (4266, 4266), (12, 4266), (4267, 4267), (14, 4267), (4268, 4268), (16, 4268), (4269, 4269), (18, 4269),
    (4270, 4270), (20, 4270), (4271, 4271), (22, 4271), (4272, 4272), (24, 4272), (4273, 4273), (26, 4273), (4274,
    4274), (28, 4274), (4275, 4275), (30, 4275), (4276, 4276), (32, 4276), (4277, 4277), (34, 4277), (4278, 4278),
    (36, 4278), (4279, 4279), (38, 4279), (4280, 4280), (40, 4280), (4281, 4281), (42, 4281), (4282, 4282), (44,
    4282), (4283, 4283), (46, 4283), (4284, 4284), (48, 4284), (4285, 4285), (50, 4285), (4286, 4286), (52, 4286),
    (4287, 4287), (54, 4287), (4288, 4288), (56, 4288), (4289, 4289), (58, 4289), (4290, 4290), (60, 4290), (4291,
    4291), (62, 4291), (4292, 4292), (64, 4292), (4293, 4293), (66, 4293), (5026, 5026), (68, 5026), (5025, 5025),
    (70, 5025), (5024, 5024), (72, 5024), (5023, 5023), (74, 5023), (5022, 5022), (76, 5022), (5020, 5020), (78,
    5020), (5018, 5018), (80, 5018), (5017, 5017), (82, 5017), (5015, 5015), (84, 5015), (5013, 5013), (86, 5013),
    (5012, 5012), (88, 5012), (5010, 5010), (90, 5010), (5008, 5008), (92, 5008), (5007, 5007), (94, 5007), (5005,
    5005), (96, 5005), (5003, 5003), (98, 5003), (5002, 5002), (100, 5002), (5000, 5000), (102, 5000), (4998,
    4998), (104, 4998), (4997, 4997), (106, 4997), (4995, 4995), (108, 4995), (4993, 4993), (110, 4993), (4992,
    4992), (112, 4992), (4990, 4990), (114, 4990), (4988, 4988), (116, 4988), (4987, 4987), (118, 4987), (4985,
    4985), (120, 4985), (4983, 4983), (122, 4983), (4982, 4982), (124, 4982), (4980, 4980), (126, 4980), (4978,
    4978), (128, 4978), (5453, 5453), (130, 5453), (4313, 4313), (132, 4313), (4315, 4315), (134, 4315), (4317,
    4317), (136, 4317), (4319, 4319), (138, 4319), (4321, 4321), (140, 4321), (4323, 4323), (142, 4323), (4325,
    4325), (144, 4325), (4327, 4327), (146, 4327), (4329, 4329), (148, 4329), (4331, 4331), (150, 4331), (4333,
    4333), (152, 4333), (4335, 4335), (154, 4335), (4337, 4337), (156, 4337), (4339, 4339), (158, 4339), (4341,
    4341), (160, 4341), (4343, 4343), (162, 4343), (4345, 4345), (164, 4345), (4347, 4347), (166, 4347), (4349,
    4349), (168, 4349), (4351, 4351), (170, 4351), (4353, 4353), (172, 4353), (4355, 4355), (174, 4355), (4357,
    4357), (176, 4357), (4359, 4359), (178, 4359), (4361, 4361), (180, 4361), (4363, 4363), (182, 4363), (4365,
    4365), (184, 4365), (4367, 4367), (186, 4367), (4369, 4369), (4368, 4368), (185, 4366), (4366, 4366), (183,
    4364), (4364, 4364), (181, 4362), (4362, 4362), (179, 4360), (4360, 4360), (177, 4358), (4358, 4358), (175,
    4356), (4356, 4356), (173, 4354), (4354, 4354), (171, 4352), (4352, 4352), (169, 4350), (4350, 4350), (167,
    4348), (4348, 4348), (165, 4346), (4346, 4346), (163, 4344), (4344, 4344), (161, 4342), (4342, 4342), (159,
    4340), (4340, 4340), (157, 4338), (4338, 4338), (155, 4336), (4336, 4336), (153, 4334), (4334, 4334), (151,
    4332), (4332, 4332), (149, 4330), (4330, 4330), (147, 4328), (4328, 4328), (145, 4326), (4326, 4326), (143,
    4324), (4324, 4324), (141, 4322), (4322, 4322), (139, 4320), (4320, 4320), (137, 4318), (4318, 4318), (135,
    4316), (4316, 4316), (133, 4314), (4314, 4314), (131, 4312), (4312, 4312), (129, 4977), (4977, 4977), (127,
    4975), (4975, 4975), (125, 4973), (4973, 4973), (123, 4972), (4972, 4972), (121, 4970), (4970, 4970), (119,
    4968), (4968, 4968), (117, 4967), (4967, 4967), (115, 4965), (4965, 4965), (113, 4963), (4963, 4963), (111,
    4962), (4962, 4962), (109, 4961), (4961, 4961), (107, 4960), (4960, 4960), (105, 4959), (4959, 4959), (103,
    4958), (4958, 4958), (101, 5110), (5110, 5110), (99, 5111), (5111, 5111), (97, 5112), (5112, 5112), (95, 5113),
    (5113, 5113), (93, 5114), (5114, 5114), (91, 5115), (5115, 5115), (89, 5116), (5116, 5116), (87, 5117), (5117,
    5117), (85, 5118), (5118, 5118), (83, 5119), (5119, 5119), (81, 5120), (5120, 5120), (79, 5121), (5121, 5121),
    (77, 5122), (5122, 5122), (75, 5123), (5123, 5123), (73, 5124), (5124, 5124), (71, 5125), (5125, 5125), (69,
    5126), (5126, 5126), (67, 4297), (4297, 4297), (65, 4298), (4298, 4298), (63, 4299), (4299, 4299), (61, 4300),
    (4300, 4300), (59, 4301), (4301, 4301), (57, 4302), (4302, 4302), (55, 4303), (4303, 4303), (53, 4304), (4304,
    4304), (51, 4305), (4305, 4305), (49, 4306), (4306, 4306), (47, 4307), (4307, 4307), (45, 4308), (4308, 4308),
    (43, 4309), (4309, 4309), (41, 4310), (4310, 4310), (39, 4311), (4311, 4311), (37, 4246), (4246, 4246), (35,
    4475), (4475, 4475), (33, 4474), (4474, 4474), (31, 4476), (4476, 4476), (29, 4473), (4473, 4473), (27, 4477),
    (4477, 4477), (25, 4472), (4472, 4472), (23, 4250), (4250, 4250), (21, 4249), (4249, 4249), (19, 4248), (4248,
    4248), (17, 4247), (4247, 4247), (15, 4181), (4181, 4181), (13, 4182), (4182, 4182), (11, 4183), (4183, 4183),
    (9, 4264), (4264, 4264), (7, 4115), (4115, 4115), (5, 5542), (5542, 5542), (3, 5100), (5100, 5100)] =
    some (false, [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (13, 4182), (4181, 4181), (15, 4181), (4247, 4247), (17, 4247), (4248, 4248),
    (19, 4248), (4249, 4249), (21, 4249), (4250, 4250), (23, 4250), (4472, 4472), (25, 4472), (4477, 4477), (27,
    4477), (4473, 4473), (29, 4473), (4476, 4476), (31, 4476), (4474, 4474), (33, 4474), (4475, 4475), (35, 4475),
    (4246, 4246), (37, 4246), (4311, 4311), (39, 4311), (4310, 4310), (41, 4310), (4309, 4309), (43, 4309), (4308,
    4308), (45, 4308), (4307, 4307), (47, 4307), (4306, 4306), (49, 4306), (4305, 4305), (51, 4305), (4304, 4304),
    (53, 4304), (4303, 4303), (55, 4303), (4302, 4302), (57, 4302), (4301, 4301), (59, 4301), (4300, 4300), (61,
    4300), (4299, 4299), (63, 4299), (4298, 4298), (65, 4298), (4297, 4297), (67, 4297), (5126, 5126), (69, 5126),
    (5125, 5125), (71, 5125), (5124, 5124), (73, 5124), (5123, 5123), (75, 5123), (5122, 5122), (77, 5122), (5121,
    5121), (79, 5121), (5120, 5120), (81, 5120), (5119, 5119), (83, 5119), (5118, 5118), (85, 5118), (5117, 5117),
    (87, 5117), (5116, 5116), (89, 5116), (5115, 5115), (91, 5115), (5114, 5114), (93, 5114), (5113, 5113), (95,
    5113), (5112, 5112), (97, 5112), (5111, 5111), (99, 5111), (5110, 5110), (101, 5110), (4958, 4958), (103,
    4958), (4959, 4959), (105, 4959), (4960, 4960), (107, 4960), (4961, 4961), (109, 4961), (4962, 4962), (111,
    4962), (4963, 4963), (113, 4963), (4965, 4965), (115, 4965), (4967, 4967), (117, 4967), (4968, 4968), (119,
    4968), (4970, 4970), (121, 4970), (4972, 4972), (123, 4972), (4973, 4973), (125, 4973), (4975, 4975), (127,
    4975), (4977, 4977), (129, 4977), (4312, 4312), (131, 4312), (4314, 4314), (133, 4314), (4316, 4316), (135,
    4316), (4318, 4318), (137, 4318), (4320, 4320), (139, 4320), (4322, 4322), (141, 4322), (4324, 4324), (143,
    4324), (4326, 4326), (145, 4326), (4328, 4328), (147, 4328), (4330, 4330), (149, 4330), (4332, 4332), (151,
    4332), (4334, 4334), (153, 4334), (4336, 4336), (155, 4336), (4338, 4338), (157, 4338), (4340, 4340), (159,
    4340), (4342, 4342), (161, 4342), (4344, 4344), (163, 4344), (4346, 4346), (165, 4346), (4348, 4348), (167,
    4348), (4350, 4350), (169, 4350), (4352, 4352), (171, 4352), (4354, 4354), (173, 4354), (4356, 4356), (175,
    4356), (4358, 4358), (177, 4358), (4360, 4360), (179, 4360), (4362, 4362), (181, 4362), (4364, 4364), (183,
    4364), (4366, 4366), (185, 4366), (4368, 4368), (187, 4368), (4370, 4370), (189, 4370), (4372, 4372), (191,
    4372), (4374, 4374), (193, 4374), (4892, 4892), (195, 4892), (4890, 4890), (197, 4890), (4888, 4888), (199,
    4888), (4886, 4886), (201, 4886), (4629, 4629), (203, 4629), (4627, 4627), (205, 4627), (4625, 4625), (207,
    4625), (4623, 4623), (209, 4623), (4621, 4621), (211, 4621), (4619, 4619), (4620, 4620), (210, 4622), (4622,
    4622), (208, 4624), (4624, 4624), (206, 4626), (4626, 4626), (204, 4628), (4628, 4628), (202, 4832), (4832,
    4832), (200, 4887), (4887, 4887), (198, 4889), (4889, 4889), (196, 4891), (4891, 4891), (194, 4375), (4375,
    4375), (192, 4373), (4373, 4373), (190, 4371), (4371, 4371), (188, 4369), (4369, 4369), (186, 4367), (4367,
    4367), (184, 4365), (4365, 4365), (182, 4363), (4363, 4363), (180, 4361), (4361, 4361), (178, 4359), (4359,
    4359), (176, 4357), (4357, 4357), (174, 4355), (4355, 4355), (172, 4353), (4353, 4353), (170, 4351), (4351,
    4351), (168, 4349), (4349, 4349), (166, 4347), (4347, 4347), (164, 4345), (4345, 4345), (162, 4343), (4343,
    4343), (160, 4341), (4341, 4341), (158, 4339), (4339, 4339), (156, 4337), (4337, 4337), (154, 4335), (4335,
    4335), (152, 4333), (4333, 4333), (150, 4331), (4331, 4331), (148, 4329), (4329, 4329), (146, 4327), (4327,
    4327), (144, 4325), (4325, 4325), (142, 4323), (4323, 4323), (140, 4321), (4321, 4321), (138, 4319), (4319,
    4319), (136, 4317), (4317, 4317), (134, 4315), (4315, 4315), (132, 4313), (4313, 4313), (130, 5453), (5453,
    5453), (128, 4978), (4978, 4978), (126, 4980), (4980, 4980), (124, 4982), (4982, 4982), (122, 4983), (4983,
    4983), (120, 4985), (4985, 4985), (118, 4987), (4987, 4987), (116, 4988), (4988, 4988), (114, 4990), (4990,
    4990), (112, 4992), (4992, 4992), (110, 4993), (4993, 4993), (108, 4995), (4995, 4995), (106, 4997), (4997,
    4997), (104, 4998), (4998, 4998), (102, 5000), (5000, 5000), (100, 5002), (5002, 5002), (98, 5003), (5003,
    5003), (96, 5005), (5005, 5005), (94, 5007), (5007, 5007), (92, 5008), (5008, 5008), (90, 5010), (5010, 5010),
    (88, 5012), (5012, 5012), (86, 5013), (5013, 5013), (84, 5015), (5015, 5015), (82, 5017), (5017, 5017), (80,
    5018), (5018, 5018), (78, 5020), (5020, 5020), (76, 5022), (5022, 5022), (74, 5023), (5023, 5023), (72, 5024),
    (5024, 5024), (70, 5025), (5025, 5025), (68, 5026), (5026, 5026), (66, 4293), (4293, 4293), (64, 4292), (4292,
    4292), (62, 4291), (4291, 4291), (60, 4290), (4290, 4290), (58, 4289), (4289, 4289), (56, 4288), (4288, 4288),
    (54, 4287), (4287, 4287), (52, 4286), (4286, 4286), (50, 4285), (4285, 4285), (48, 4284), (4284, 4284), (46,
    4283), (4283, 4283), (44, 4282), (4282, 4282), (42, 4281), (4281, 4281), (40, 4280), (4280, 4280), (38, 4279),
    (4279, 4279), (36, 4278), (4278, 4278), (34, 4277), (4277, 4277), (32, 4276), (4276, 4276), (30, 4275), (4275,
    4275), (28, 4274), (4274, 4274), (26, 4273), (4273, 4273), (24, 4272), (4272, 4272), (22, 4271), (4271, 4271),
    (20, 4270), (4270, 4270), (18, 4269), (4269, 4269), (16, 4268), (4268, 4268), (14, 4267), (4267, 4267), (12,
    4266), (4266, 4266), (10, 4265), (4265, 4265), (8, 4263), (4263, 4263), (6, 4180), (4180, 4180), (4, 5102),
    (5102, 5102), (2, 5652)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_1275 : pullRC ((((((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).take 1500).take 1425).take 1350).drop 1275).reverse false
    [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (13, 4182), (4181, 4181), (15, 4181), (4247, 4247), (17, 4247), (4248, 4248),
    (19, 4248), (4249, 4249), (21, 4249), (4250, 4250), (23, 4250), (4472, 4472), (25, 4472), (4477, 4477), (27,
    4477), (4473, 4473), (29, 4473), (4476, 4476), (31, 4476), (4474, 4474), (33, 4474), (4475, 4475), (35, 4475),
    (4246, 4246), (37, 4246), (4311, 4311), (39, 4311), (4310, 4310), (41, 4310), (4309, 4309), (43, 4309), (4308,
    4308), (45, 4308), (4307, 4307), (47, 4307), (4306, 4306), (49, 4306), (4305, 4305), (51, 4305), (4304, 4304),
    (53, 4304), (4303, 4303), (55, 4303), (4302, 4302), (57, 4302), (4301, 4301), (59, 4301), (4300, 4300), (61,
    4300), (4299, 4299), (63, 4299), (4298, 4298), (65, 4298), (4297, 4297), (67, 4297), (5126, 5126), (69, 5126),
    (5125, 5125), (71, 5125), (5124, 5124), (73, 5124), (5123, 5123), (75, 5123), (5122, 5122), (77, 5122), (5121,
    5121), (79, 5121), (5120, 5120), (81, 5120), (5119, 5119), (83, 5119), (5118, 5118), (85, 5118), (5117, 5117),
    (87, 5117), (5116, 5116), (89, 5116), (5115, 5115), (91, 5115), (5114, 5114), (93, 5114), (5113, 5113), (95,
    5113), (5112, 5112), (97, 5112), (5111, 5111), (99, 5111), (5110, 5110), (101, 5110), (4958, 4958), (103,
    4958), (4959, 4959), (105, 4959), (4960, 4960), (107, 4960), (4961, 4961), (109, 4961), (4962, 4962), (111,
    4962), (4963, 4963), (113, 4963), (4965, 4965), (115, 4965), (4967, 4967), (117, 4967), (4968, 4968), (119,
    4968), (4970, 4970), (121, 4970), (4972, 4972), (123, 4972), (4973, 4973), (125, 4973), (4975, 4975), (127,
    4975), (4977, 4977), (129, 4977), (4312, 4312), (131, 4312), (4314, 4314), (133, 4314), (4316, 4316), (135,
    4316), (4318, 4318), (137, 4318), (4320, 4320), (139, 4320), (4322, 4322), (141, 4322), (4324, 4324), (143,
    4324), (4326, 4326), (145, 4326), (4328, 4328), (147, 4328), (4330, 4330), (149, 4330), (4332, 4332), (151,
    4332), (4334, 4334), (153, 4334), (4336, 4336), (155, 4336), (4338, 4338), (157, 4338), (4340, 4340), (159,
    4340), (4342, 4342), (161, 4342), (4344, 4344), (4343, 4343), (160, 4341), (4341, 4341), (158, 4339), (4339,
    4339), (156, 4337), (4337, 4337), (154, 4335), (4335, 4335), (152, 4333), (4333, 4333), (150, 4331), (4331,
    4331), (148, 4329), (4329, 4329), (146, 4327), (4327, 4327), (144, 4325), (4325, 4325), (142, 4323), (4323,
    4323), (140, 4321), (4321, 4321), (138, 4319), (4319, 4319), (136, 4317), (4317, 4317), (134, 4315), (4315,
    4315), (132, 4313), (4313, 4313), (130, 5453), (5453, 5453), (128, 4978), (4978, 4978), (126, 4980), (4980,
    4980), (124, 4982), (4982, 4982), (122, 4983), (4983, 4983), (120, 4985), (4985, 4985), (118, 4987), (4987,
    4987), (116, 4988), (4988, 4988), (114, 4990), (4990, 4990), (112, 4992), (4992, 4992), (110, 4993), (4993,
    4993), (108, 4995), (4995, 4995), (106, 4997), (4997, 4997), (104, 4998), (4998, 4998), (102, 5000), (5000,
    5000), (100, 5002), (5002, 5002), (98, 5003), (5003, 5003), (96, 5005), (5005, 5005), (94, 5007), (5007, 5007),
    (92, 5008), (5008, 5008), (90, 5010), (5010, 5010), (88, 5012), (5012, 5012), (86, 5013), (5013, 5013), (84,
    5015), (5015, 5015), (82, 5017), (5017, 5017), (80, 5018), (5018, 5018), (78, 5020), (5020, 5020), (76, 5022),
    (5022, 5022), (74, 5023), (5023, 5023), (72, 5024), (5024, 5024), (70, 5025), (5025, 5025), (68, 5026), (5026,
    5026), (66, 4293), (4293, 4293), (64, 4292), (4292, 4292), (62, 4291), (4291, 4291), (60, 4290), (4290, 4290),
    (58, 4289), (4289, 4289), (56, 4288), (4288, 4288), (54, 4287), (4287, 4287), (52, 4286), (4286, 4286), (50,
    4285), (4285, 4285), (48, 4284), (4284, 4284), (46, 4283), (4283, 4283), (44, 4282), (4282, 4282), (42, 4281),
    (4281, 4281), (40, 4280), (4280, 4280), (38, 4279), (4279, 4279), (36, 4278), (4278, 4278), (34, 4277), (4277,
    4277), (32, 4276), (4276, 4276), (30, 4275), (4275, 4275), (28, 4274), (4274, 4274), (26, 4273), (4273, 4273),
    (24, 4272), (4272, 4272), (22, 4271), (4271, 4271), (20, 4270), (4270, 4270), (18, 4269), (4269, 4269), (16,
    4268), (4268, 4268), (14, 4267), (4267, 4267), (12, 4266), (4266, 4266), (10, 4265), (4265, 4265), (8, 4263),
    (4263, 4263), (6, 4180), (4180, 4180), (4, 5102), (5102, 5102), (2, 5652)] =
    some (false, [(2, 5652), (5102, 5102), (4, 5102), (4180, 4180), (6, 4180), (4263, 4263), (8, 4263), (4265, 4265), (10,
    4265), (4266, 4266), (12, 4266), (4267, 4267), (14, 4267), (4268, 4268), (16, 4268), (4269, 4269), (18, 4269),
    (4270, 4270), (20, 4270), (4271, 4271), (22, 4271), (4272, 4272), (24, 4272), (4273, 4273), (26, 4273), (4274,
    4274), (28, 4274), (4275, 4275), (30, 4275), (4276, 4276), (32, 4276), (4277, 4277), (34, 4277), (4278, 4278),
    (36, 4278), (4279, 4279), (38, 4279), (4280, 4280), (40, 4280), (4281, 4281), (42, 4281), (4282, 4282), (44,
    4282), (4283, 4283), (46, 4283), (4284, 4284), (48, 4284), (4285, 4285), (50, 4285), (4286, 4286), (52, 4286),
    (4287, 4287), (54, 4287), (4288, 4288), (56, 4288), (4289, 4289), (58, 4289), (4290, 4290), (60, 4290), (4291,
    4291), (62, 4291), (4292, 4292), (64, 4292), (4293, 4293), (66, 4293), (5026, 5026), (68, 5026), (5025, 5025),
    (70, 5025), (5024, 5024), (72, 5024), (5023, 5023), (74, 5023), (5022, 5022), (76, 5022), (5020, 5020), (78,
    5020), (5018, 5018), (80, 5018), (5017, 5017), (82, 5017), (5015, 5015), (84, 5015), (5013, 5013), (86, 5013),
    (5012, 5012), (88, 5012), (5010, 5010), (90, 5010), (5008, 5008), (92, 5008), (5007, 5007), (94, 5007), (5005,
    5005), (96, 5005), (5003, 5003), (98, 5003), (5002, 5002), (100, 5002), (5000, 5000), (102, 5000), (4998,
    4998), (104, 4998), (4997, 4997), (106, 4997), (4995, 4995), (108, 4995), (4993, 4993), (110, 4993), (4992,
    4992), (112, 4992), (4990, 4990), (114, 4990), (4988, 4988), (116, 4988), (4987, 4987), (118, 4987), (4985,
    4985), (120, 4985), (4983, 4983), (122, 4983), (4982, 4982), (124, 4982), (4980, 4980), (126, 4980), (4978,
    4978), (128, 4978), (5453, 5453), (130, 5453), (4313, 4313), (132, 4313), (4315, 4315), (134, 4315), (4317,
    4317), (136, 4317), (4319, 4319), (138, 4319), (4321, 4321), (140, 4321), (4323, 4323), (142, 4323), (4325,
    4325), (144, 4325), (4327, 4327), (146, 4327), (4329, 4329), (148, 4329), (4331, 4331), (150, 4331), (4333,
    4333), (152, 4333), (4335, 4335), (154, 4335), (4337, 4337), (156, 4337), (4339, 4339), (158, 4339), (4341,
    4341), (160, 4341), (4343, 4343), (162, 4343), (4345, 4345), (164, 4345), (4347, 4347), (166, 4347), (4349,
    4349), (168, 4349), (4351, 4351), (170, 4351), (4353, 4353), (172, 4353), (4355, 4355), (174, 4355), (4357,
    4357), (176, 4357), (4359, 4359), (178, 4359), (4361, 4361), (180, 4361), (4363, 4363), (182, 4363), (4365,
    4365), (184, 4365), (4367, 4367), (186, 4367), (4369, 4369), (4368, 4368), (185, 4366), (4366, 4366), (183,
    4364), (4364, 4364), (181, 4362), (4362, 4362), (179, 4360), (4360, 4360), (177, 4358), (4358, 4358), (175,
    4356), (4356, 4356), (173, 4354), (4354, 4354), (171, 4352), (4352, 4352), (169, 4350), (4350, 4350), (167,
    4348), (4348, 4348), (165, 4346), (4346, 4346), (163, 4344), (4344, 4344), (161, 4342), (4342, 4342), (159,
    4340), (4340, 4340), (157, 4338), (4338, 4338), (155, 4336), (4336, 4336), (153, 4334), (4334, 4334), (151,
    4332), (4332, 4332), (149, 4330), (4330, 4330), (147, 4328), (4328, 4328), (145, 4326), (4326, 4326), (143,
    4324), (4324, 4324), (141, 4322), (4322, 4322), (139, 4320), (4320, 4320), (137, 4318), (4318, 4318), (135,
    4316), (4316, 4316), (133, 4314), (4314, 4314), (131, 4312), (4312, 4312), (129, 4977), (4977, 4977), (127,
    4975), (4975, 4975), (125, 4973), (4973, 4973), (123, 4972), (4972, 4972), (121, 4970), (4970, 4970), (119,
    4968), (4968, 4968), (117, 4967), (4967, 4967), (115, 4965), (4965, 4965), (113, 4963), (4963, 4963), (111,
    4962), (4962, 4962), (109, 4961), (4961, 4961), (107, 4960), (4960, 4960), (105, 4959), (4959, 4959), (103,
    4958), (4958, 4958), (101, 5110), (5110, 5110), (99, 5111), (5111, 5111), (97, 5112), (5112, 5112), (95, 5113),
    (5113, 5113), (93, 5114), (5114, 5114), (91, 5115), (5115, 5115), (89, 5116), (5116, 5116), (87, 5117), (5117,
    5117), (85, 5118), (5118, 5118), (83, 5119), (5119, 5119), (81, 5120), (5120, 5120), (79, 5121), (5121, 5121),
    (77, 5122), (5122, 5122), (75, 5123), (5123, 5123), (73, 5124), (5124, 5124), (71, 5125), (5125, 5125), (69,
    5126), (5126, 5126), (67, 4297), (4297, 4297), (65, 4298), (4298, 4298), (63, 4299), (4299, 4299), (61, 4300),
    (4300, 4300), (59, 4301), (4301, 4301), (57, 4302), (4302, 4302), (55, 4303), (4303, 4303), (53, 4304), (4304,
    4304), (51, 4305), (4305, 4305), (49, 4306), (4306, 4306), (47, 4307), (4307, 4307), (45, 4308), (4308, 4308),
    (43, 4309), (4309, 4309), (41, 4310), (4310, 4310), (39, 4311), (4311, 4311), (37, 4246), (4246, 4246), (35,
    4475), (4475, 4475), (33, 4474), (4474, 4474), (31, 4476), (4476, 4476), (29, 4473), (4473, 4473), (27, 4477),
    (4477, 4477), (25, 4472), (4472, 4472), (23, 4250), (4250, 4250), (21, 4249), (4249, 4249), (19, 4248), (4248,
    4248), (17, 4247), (4247, 4247), (15, 4181), (4181, 4181), (13, 4182), (4182, 4182), (11, 4183), (4183, 4183),
    (9, 4264), (4264, 4264), (7, 4115), (4115, 4115), (5, 5542), (5542, 5542), (3, 5100), (5100, 5100)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_1350 : pullRC (((((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).take 1500).take 1425).drop 1350).reverse false
    [(2, 5652), (5102, 5102), (4, 5102), (4180, 4180), (6, 4180), (4263, 4263), (8, 4263), (4265, 4265), (10,
    4265), (4266, 4266), (12, 4266), (4267, 4267), (14, 4267), (4268, 4268), (16, 4268), (4269, 4269), (18, 4269),
    (4270, 4270), (20, 4270), (4271, 4271), (22, 4271), (4272, 4272), (24, 4272), (4273, 4273), (26, 4273), (4274,
    4274), (28, 4274), (4275, 4275), (30, 4275), (4276, 4276), (32, 4276), (4277, 4277), (34, 4277), (4278, 4278),
    (36, 4278), (4279, 4279), (38, 4279), (4280, 4280), (40, 4280), (4281, 4281), (42, 4281), (4282, 4282), (44,
    4282), (4283, 4283), (46, 4283), (4284, 4284), (48, 4284), (4285, 4285), (50, 4285), (4286, 4286), (52, 4286),
    (4287, 4287), (54, 4287), (4288, 4288), (56, 4288), (4289, 4289), (58, 4289), (4290, 4290), (60, 4290), (4291,
    4291), (62, 4291), (4292, 4292), (64, 4292), (4293, 4293), (66, 4293), (5026, 5026), (68, 5026), (5025, 5025),
    (70, 5025), (5024, 5024), (72, 5024), (5023, 5023), (74, 5023), (5022, 5022), (76, 5022), (5020, 5020), (78,
    5020), (5018, 5018), (80, 5018), (5017, 5017), (82, 5017), (5015, 5015), (84, 5015), (5013, 5013), (86, 5013),
    (5012, 5012), (88, 5012), (5010, 5010), (90, 5010), (5008, 5008), (92, 5008), (5007, 5007), (94, 5007), (5005,
    5005), (96, 5005), (5003, 5003), (98, 5003), (5002, 5002), (100, 5002), (5000, 5000), (102, 5000), (4998,
    4998), (104, 4998), (4997, 4997), (106, 4997), (4995, 4995), (108, 4995), (4993, 4993), (110, 4993), (4992,
    4992), (112, 4992), (4990, 4990), (114, 4990), (4988, 4988), (116, 4988), (4987, 4987), (118, 4987), (4985,
    4985), (120, 4985), (4983, 4983), (122, 4983), (4982, 4982), (124, 4982), (4980, 4980), (126, 4980), (4978,
    4978), (128, 4978), (5453, 5453), (130, 5453), (4313, 4313), (132, 4313), (4315, 4315), (134, 4315), (4317,
    4317), (136, 4317), (4319, 4319), (4318, 4318), (135, 4316), (4316, 4316), (133, 4314), (4314, 4314), (131,
    4312), (4312, 4312), (129, 4977), (4977, 4977), (127, 4975), (4975, 4975), (125, 4973), (4973, 4973), (123,
    4972), (4972, 4972), (121, 4970), (4970, 4970), (119, 4968), (4968, 4968), (117, 4967), (4967, 4967), (115,
    4965), (4965, 4965), (113, 4963), (4963, 4963), (111, 4962), (4962, 4962), (109, 4961), (4961, 4961), (107,
    4960), (4960, 4960), (105, 4959), (4959, 4959), (103, 4958), (4958, 4958), (101, 5110), (5110, 5110), (99,
    5111), (5111, 5111), (97, 5112), (5112, 5112), (95, 5113), (5113, 5113), (93, 5114), (5114, 5114), (91, 5115),
    (5115, 5115), (89, 5116), (5116, 5116), (87, 5117), (5117, 5117), (85, 5118), (5118, 5118), (83, 5119), (5119,
    5119), (81, 5120), (5120, 5120), (79, 5121), (5121, 5121), (77, 5122), (5122, 5122), (75, 5123), (5123, 5123),
    (73, 5124), (5124, 5124), (71, 5125), (5125, 5125), (69, 5126), (5126, 5126), (67, 4297), (4297, 4297), (65,
    4298), (4298, 4298), (63, 4299), (4299, 4299), (61, 4300), (4300, 4300), (59, 4301), (4301, 4301), (57, 4302),
    (4302, 4302), (55, 4303), (4303, 4303), (53, 4304), (4304, 4304), (51, 4305), (4305, 4305), (49, 4306), (4306,
    4306), (47, 4307), (4307, 4307), (45, 4308), (4308, 4308), (43, 4309), (4309, 4309), (41, 4310), (4310, 4310),
    (39, 4311), (4311, 4311), (37, 4246), (4246, 4246), (35, 4475), (4475, 4475), (33, 4474), (4474, 4474), (31,
    4476), (4476, 4476), (29, 4473), (4473, 4473), (27, 4477), (4477, 4477), (25, 4472), (4472, 4472), (23, 4250),
    (4250, 4250), (21, 4249), (4249, 4249), (19, 4248), (4248, 4248), (17, 4247), (4247, 4247), (15, 4181), (4181,
    4181), (13, 4182), (4182, 4182), (11, 4183), (4183, 4183), (9, 4264), (4264, 4264), (7, 4115), (4115, 4115),
    (5, 5542), (5542, 5542), (3, 5100), (5100, 5100)] =
    some (false, [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (13, 4182), (4181, 4181), (15, 4181), (4247, 4247), (17, 4247), (4248, 4248),
    (19, 4248), (4249, 4249), (21, 4249), (4250, 4250), (23, 4250), (4472, 4472), (25, 4472), (4477, 4477), (27,
    4477), (4473, 4473), (29, 4473), (4476, 4476), (31, 4476), (4474, 4474), (33, 4474), (4475, 4475), (35, 4475),
    (4246, 4246), (37, 4246), (4311, 4311), (39, 4311), (4310, 4310), (41, 4310), (4309, 4309), (43, 4309), (4308,
    4308), (45, 4308), (4307, 4307), (47, 4307), (4306, 4306), (49, 4306), (4305, 4305), (51, 4305), (4304, 4304),
    (53, 4304), (4303, 4303), (55, 4303), (4302, 4302), (57, 4302), (4301, 4301), (59, 4301), (4300, 4300), (61,
    4300), (4299, 4299), (63, 4299), (4298, 4298), (65, 4298), (4297, 4297), (67, 4297), (5126, 5126), (69, 5126),
    (5125, 5125), (71, 5125), (5124, 5124), (73, 5124), (5123, 5123), (75, 5123), (5122, 5122), (77, 5122), (5121,
    5121), (79, 5121), (5120, 5120), (81, 5120), (5119, 5119), (83, 5119), (5118, 5118), (85, 5118), (5117, 5117),
    (87, 5117), (5116, 5116), (89, 5116), (5115, 5115), (91, 5115), (5114, 5114), (93, 5114), (5113, 5113), (95,
    5113), (5112, 5112), (97, 5112), (5111, 5111), (99, 5111), (5110, 5110), (101, 5110), (4958, 4958), (103,
    4958), (4959, 4959), (105, 4959), (4960, 4960), (107, 4960), (4961, 4961), (109, 4961), (4962, 4962), (111,
    4962), (4963, 4963), (113, 4963), (4965, 4965), (115, 4965), (4967, 4967), (117, 4967), (4968, 4968), (119,
    4968), (4970, 4970), (121, 4970), (4972, 4972), (123, 4972), (4973, 4973), (125, 4973), (4975, 4975), (127,
    4975), (4977, 4977), (129, 4977), (4312, 4312), (131, 4312), (4314, 4314), (133, 4314), (4316, 4316), (135,
    4316), (4318, 4318), (137, 4318), (4320, 4320), (139, 4320), (4322, 4322), (141, 4322), (4324, 4324), (143,
    4324), (4326, 4326), (145, 4326), (4328, 4328), (147, 4328), (4330, 4330), (149, 4330), (4332, 4332), (151,
    4332), (4334, 4334), (153, 4334), (4336, 4336), (155, 4336), (4338, 4338), (157, 4338), (4340, 4340), (159,
    4340), (4342, 4342), (161, 4342), (4344, 4344), (4343, 4343), (160, 4341), (4341, 4341), (158, 4339), (4339,
    4339), (156, 4337), (4337, 4337), (154, 4335), (4335, 4335), (152, 4333), (4333, 4333), (150, 4331), (4331,
    4331), (148, 4329), (4329, 4329), (146, 4327), (4327, 4327), (144, 4325), (4325, 4325), (142, 4323), (4323,
    4323), (140, 4321), (4321, 4321), (138, 4319), (4319, 4319), (136, 4317), (4317, 4317), (134, 4315), (4315,
    4315), (132, 4313), (4313, 4313), (130, 5453), (5453, 5453), (128, 4978), (4978, 4978), (126, 4980), (4980,
    4980), (124, 4982), (4982, 4982), (122, 4983), (4983, 4983), (120, 4985), (4985, 4985), (118, 4987), (4987,
    4987), (116, 4988), (4988, 4988), (114, 4990), (4990, 4990), (112, 4992), (4992, 4992), (110, 4993), (4993,
    4993), (108, 4995), (4995, 4995), (106, 4997), (4997, 4997), (104, 4998), (4998, 4998), (102, 5000), (5000,
    5000), (100, 5002), (5002, 5002), (98, 5003), (5003, 5003), (96, 5005), (5005, 5005), (94, 5007), (5007, 5007),
    (92, 5008), (5008, 5008), (90, 5010), (5010, 5010), (88, 5012), (5012, 5012), (86, 5013), (5013, 5013), (84,
    5015), (5015, 5015), (82, 5017), (5017, 5017), (80, 5018), (5018, 5018), (78, 5020), (5020, 5020), (76, 5022),
    (5022, 5022), (74, 5023), (5023, 5023), (72, 5024), (5024, 5024), (70, 5025), (5025, 5025), (68, 5026), (5026,
    5026), (66, 4293), (4293, 4293), (64, 4292), (4292, 4292), (62, 4291), (4291, 4291), (60, 4290), (4290, 4290),
    (58, 4289), (4289, 4289), (56, 4288), (4288, 4288), (54, 4287), (4287, 4287), (52, 4286), (4286, 4286), (50,
    4285), (4285, 4285), (48, 4284), (4284, 4284), (46, 4283), (4283, 4283), (44, 4282), (4282, 4282), (42, 4281),
    (4281, 4281), (40, 4280), (4280, 4280), (38, 4279), (4279, 4279), (36, 4278), (4278, 4278), (34, 4277), (4277,
    4277), (32, 4276), (4276, 4276), (30, 4275), (4275, 4275), (28, 4274), (4274, 4274), (26, 4273), (4273, 4273),
    (24, 4272), (4272, 4272), (22, 4271), (4271, 4271), (20, 4270), (4270, 4270), (18, 4269), (4269, 4269), (16,
    4268), (4268, 4268), (14, 4267), (4267, 4267), (12, 4266), (4266, 4266), (10, 4265), (4265, 4265), (8, 4263),
    (4263, 4263), (6, 4180), (4180, 4180), (4, 5102), (5102, 5102), (2, 5652)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_1425 : pullRC ((((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).take 1500).drop 1425).reverse false
    [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (13, 4182), (4181, 4181), (15, 4181), (4247, 4247), (17, 4247), (4248, 4248),
    (19, 4248), (4249, 4249), (21, 4249), (4250, 4250), (23, 4250), (4472, 4472), (25, 4472), (4477, 4477), (27,
    4477), (4473, 4473), (29, 4473), (4476, 4476), (31, 4476), (4474, 4474), (33, 4474), (4475, 4475), (35, 4475),
    (4246, 4246), (37, 4246), (4311, 4311), (39, 4311), (4310, 4310), (41, 4310), (4309, 4309), (43, 4309), (4308,
    4308), (45, 4308), (4307, 4307), (47, 4307), (4306, 4306), (49, 4306), (4305, 4305), (51, 4305), (4304, 4304),
    (53, 4304), (4303, 4303), (55, 4303), (4302, 4302), (57, 4302), (4301, 4301), (59, 4301), (4300, 4300), (61,
    4300), (4299, 4299), (63, 4299), (4298, 4298), (65, 4298), (4297, 4297), (67, 4297), (5126, 5126), (69, 5126),
    (5125, 5125), (71, 5125), (5124, 5124), (73, 5124), (5123, 5123), (75, 5123), (5122, 5122), (77, 5122), (5121,
    5121), (79, 5121), (5120, 5120), (81, 5120), (5119, 5119), (83, 5119), (5118, 5118), (85, 5118), (5117, 5117),
    (87, 5117), (5116, 5116), (89, 5116), (5115, 5115), (91, 5115), (5114, 5114), (93, 5114), (5113, 5113), (95,
    5113), (5112, 5112), (97, 5112), (5111, 5111), (99, 5111), (5110, 5110), (101, 5110), (4958, 4958), (103,
    4958), (4959, 4959), (105, 4959), (4960, 4960), (107, 4960), (4961, 4961), (109, 4961), (4962, 4962), (111,
    4962), (4963, 4963), (4992, 4992), (110, 4993), (4993, 4993), (108, 4995), (4995, 4995), (106, 4997), (4997,
    4997), (104, 4998), (4998, 4998), (102, 5000), (5000, 5000), (100, 5002), (5002, 5002), (98, 5003), (5003,
    5003), (96, 5005), (5005, 5005), (94, 5007), (5007, 5007), (92, 5008), (5008, 5008), (90, 5010), (5010, 5010),
    (88, 5012), (5012, 5012), (86, 5013), (5013, 5013), (84, 5015), (5015, 5015), (82, 5017), (5017, 5017), (80,
    5018), (5018, 5018), (78, 5020), (5020, 5020), (76, 5022), (5022, 5022), (74, 5023), (5023, 5023), (72, 5024),
    (5024, 5024), (70, 5025), (5025, 5025), (68, 5026), (5026, 5026), (66, 4293), (4293, 4293), (64, 4292), (4292,
    4292), (62, 4291), (4291, 4291), (60, 4290), (4290, 4290), (58, 4289), (4289, 4289), (56, 4288), (4288, 4288),
    (54, 4287), (4287, 4287), (52, 4286), (4286, 4286), (50, 4285), (4285, 4285), (48, 4284), (4284, 4284), (46,
    4283), (4283, 4283), (44, 4282), (4282, 4282), (42, 4281), (4281, 4281), (40, 4280), (4280, 4280), (38, 4279),
    (4279, 4279), (36, 4278), (4278, 4278), (34, 4277), (4277, 4277), (32, 4276), (4276, 4276), (30, 4275), (4275,
    4275), (28, 4274), (4274, 4274), (26, 4273), (4273, 4273), (24, 4272), (4272, 4272), (22, 4271), (4271, 4271),
    (20, 4270), (4270, 4270), (18, 4269), (4269, 4269), (16, 4268), (4268, 4268), (14, 4267), (4267, 4267), (12,
    4266), (4266, 4266), (10, 4265), (4265, 4265), (8, 4263), (4263, 4263), (6, 4180), (4180, 4180), (4, 5102),
    (5102, 5102), (2, 5652)] =
    some (false, [(2, 5652), (5102, 5102), (4, 5102), (4180, 4180), (6, 4180), (4263, 4263), (8, 4263), (4265, 4265), (10,
    4265), (4266, 4266), (12, 4266), (4267, 4267), (14, 4267), (4268, 4268), (16, 4268), (4269, 4269), (18, 4269),
    (4270, 4270), (20, 4270), (4271, 4271), (22, 4271), (4272, 4272), (24, 4272), (4273, 4273), (26, 4273), (4274,
    4274), (28, 4274), (4275, 4275), (30, 4275), (4276, 4276), (32, 4276), (4277, 4277), (34, 4277), (4278, 4278),
    (36, 4278), (4279, 4279), (38, 4279), (4280, 4280), (40, 4280), (4281, 4281), (42, 4281), (4282, 4282), (44,
    4282), (4283, 4283), (46, 4283), (4284, 4284), (48, 4284), (4285, 4285), (50, 4285), (4286, 4286), (52, 4286),
    (4287, 4287), (54, 4287), (4288, 4288), (56, 4288), (4289, 4289), (58, 4289), (4290, 4290), (60, 4290), (4291,
    4291), (62, 4291), (4292, 4292), (64, 4292), (4293, 4293), (66, 4293), (5026, 5026), (68, 5026), (5025, 5025),
    (70, 5025), (5024, 5024), (72, 5024), (5023, 5023), (74, 5023), (5022, 5022), (76, 5022), (5020, 5020), (78,
    5020), (5018, 5018), (80, 5018), (5017, 5017), (82, 5017), (5015, 5015), (84, 5015), (5013, 5013), (86, 5013),
    (5012, 5012), (88, 5012), (5010, 5010), (90, 5010), (5008, 5008), (92, 5008), (5007, 5007), (94, 5007), (5005,
    5005), (96, 5005), (5003, 5003), (98, 5003), (5002, 5002), (100, 5002), (5000, 5000), (102, 5000), (4998,
    4998), (104, 4998), (4997, 4997), (106, 4997), (4995, 4995), (108, 4995), (4993, 4993), (110, 4993), (4992,
    4992), (112, 4992), (4990, 4990), (114, 4990), (4988, 4988), (116, 4988), (4987, 4987), (118, 4987), (4985,
    4985), (120, 4985), (4983, 4983), (122, 4983), (4982, 4982), (124, 4982), (4980, 4980), (126, 4980), (4978,
    4978), (128, 4978), (5453, 5453), (130, 5453), (4313, 4313), (132, 4313), (4315, 4315), (134, 4315), (4317,
    4317), (136, 4317), (4319, 4319), (4318, 4318), (135, 4316), (4316, 4316), (133, 4314), (4314, 4314), (131,
    4312), (4312, 4312), (129, 4977), (4977, 4977), (127, 4975), (4975, 4975), (125, 4973), (4973, 4973), (123,
    4972), (4972, 4972), (121, 4970), (4970, 4970), (119, 4968), (4968, 4968), (117, 4967), (4967, 4967), (115,
    4965), (4965, 4965), (113, 4963), (4963, 4963), (111, 4962), (4962, 4962), (109, 4961), (4961, 4961), (107,
    4960), (4960, 4960), (105, 4959), (4959, 4959), (103, 4958), (4958, 4958), (101, 5110), (5110, 5110), (99,
    5111), (5111, 5111), (97, 5112), (5112, 5112), (95, 5113), (5113, 5113), (93, 5114), (5114, 5114), (91, 5115),
    (5115, 5115), (89, 5116), (5116, 5116), (87, 5117), (5117, 5117), (85, 5118), (5118, 5118), (83, 5119), (5119,
    5119), (81, 5120), (5120, 5120), (79, 5121), (5121, 5121), (77, 5122), (5122, 5122), (75, 5123), (5123, 5123),
    (73, 5124), (5124, 5124), (71, 5125), (5125, 5125), (69, 5126), (5126, 5126), (67, 4297), (4297, 4297), (65,
    4298), (4298, 4298), (63, 4299), (4299, 4299), (61, 4300), (4300, 4300), (59, 4301), (4301, 4301), (57, 4302),
    (4302, 4302), (55, 4303), (4303, 4303), (53, 4304), (4304, 4304), (51, 4305), (4305, 4305), (49, 4306), (4306,
    4306), (47, 4307), (4307, 4307), (45, 4308), (4308, 4308), (43, 4309), (4309, 4309), (41, 4310), (4310, 4310),
    (39, 4311), (4311, 4311), (37, 4246), (4246, 4246), (35, 4475), (4475, 4475), (33, 4474), (4474, 4474), (31,
    4476), (4476, 4476), (29, 4473), (4473, 4473), (27, 4477), (4477, 4477), (25, 4472), (4472, 4472), (23, 4250),
    (4250, 4250), (21, 4249), (4249, 4249), (19, 4248), (4248, 4248), (17, 4247), (4247, 4247), (15, 4181), (4181,
    4181), (13, 4182), (4182, 4182), (11, 4183), (4183, 4183), (9, 4264), (4264, 4264), (7, 4115), (4115, 4115),
    (5, 5542), (5542, 5542), (3, 5100), (5100, 5100)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_1500 : pullRC (((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).take 1575).drop 1500).reverse false
    [(2, 5652), (5102, 5102), (4, 5102), (4180, 4180), (6, 4180), (4263, 4263), (8, 4263), (4265, 4265), (10,
    4265), (4266, 4266), (12, 4266), (4267, 4267), (14, 4267), (4268, 4268), (16, 4268), (4269, 4269), (18, 4269),
    (4270, 4270), (20, 4270), (4271, 4271), (22, 4271), (4272, 4272), (24, 4272), (4273, 4273), (26, 4273), (4274,
    4274), (28, 4274), (4275, 4275), (30, 4275), (4276, 4276), (32, 4276), (4277, 4277), (34, 4277), (4278, 4278),
    (36, 4278), (4279, 4279), (38, 4279), (4280, 4280), (40, 4280), (4281, 4281), (42, 4281), (4282, 4282), (44,
    4282), (4283, 4283), (46, 4283), (4284, 4284), (48, 4284), (4285, 4285), (50, 4285), (4286, 4286), (52, 4286),
    (4287, 4287), (54, 4287), (4288, 4288), (56, 4288), (4289, 4289), (58, 4289), (4290, 4290), (60, 4290), (4291,
    4291), (62, 4291), (4292, 4292), (64, 4292), (4293, 4293), (66, 4293), (5026, 5026), (68, 5026), (5025, 5025),
    (70, 5025), (5024, 5024), (72, 5024), (5023, 5023), (74, 5023), (5022, 5022), (76, 5022), (5020, 5020), (78,
    5020), (5018, 5018), (80, 5018), (5017, 5017), (82, 5017), (5015, 5015), (84, 5015), (5013, 5013), (86, 5013),
    (5012, 5012), (5117, 5117), (85, 5118), (5118, 5118), (83, 5119), (5119, 5119), (81, 5120), (5120, 5120), (79,
    5121), (5121, 5121), (77, 5122), (5122, 5122), (75, 5123), (5123, 5123), (73, 5124), (5124, 5124), (71, 5125),
    (5125, 5125), (69, 5126), (5126, 5126), (67, 4297), (4297, 4297), (65, 4298), (4298, 4298), (63, 4299), (4299,
    4299), (61, 4300), (4300, 4300), (59, 4301), (4301, 4301), (57, 4302), (4302, 4302), (55, 4303), (4303, 4303),
    (53, 4304), (4304, 4304), (51, 4305), (4305, 4305), (49, 4306), (4306, 4306), (47, 4307), (4307, 4307), (45,
    4308), (4308, 4308), (43, 4309), (4309, 4309), (41, 4310), (4310, 4310), (39, 4311), (4311, 4311), (37, 4246),
    (4246, 4246), (35, 4475), (4475, 4475), (33, 4474), (4474, 4474), (31, 4476), (4476, 4476), (29, 4473), (4473,
    4473), (27, 4477), (4477, 4477), (25, 4472), (4472, 4472), (23, 4250), (4250, 4250), (21, 4249), (4249, 4249),
    (19, 4248), (4248, 4248), (17, 4247), (4247, 4247), (15, 4181), (4181, 4181), (13, 4182), (4182, 4182), (11,
    4183), (4183, 4183), (9, 4264), (4264, 4264), (7, 4115), (4115, 4115), (5, 5542), (5542, 5542), (3, 5100),
    (5100, 5100)] =
    some (false, [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (13, 4182), (4181, 4181), (15, 4181), (4247, 4247), (17, 4247), (4248, 4248),
    (19, 4248), (4249, 4249), (21, 4249), (4250, 4250), (23, 4250), (4472, 4472), (25, 4472), (4477, 4477), (27,
    4477), (4473, 4473), (29, 4473), (4476, 4476), (31, 4476), (4474, 4474), (33, 4474), (4475, 4475), (35, 4475),
    (4246, 4246), (37, 4246), (4311, 4311), (39, 4311), (4310, 4310), (41, 4310), (4309, 4309), (43, 4309), (4308,
    4308), (45, 4308), (4307, 4307), (47, 4307), (4306, 4306), (49, 4306), (4305, 4305), (51, 4305), (4304, 4304),
    (53, 4304), (4303, 4303), (55, 4303), (4302, 4302), (57, 4302), (4301, 4301), (59, 4301), (4300, 4300), (61,
    4300), (4299, 4299), (63, 4299), (4298, 4298), (65, 4298), (4297, 4297), (67, 4297), (5126, 5126), (69, 5126),
    (5125, 5125), (71, 5125), (5124, 5124), (73, 5124), (5123, 5123), (75, 5123), (5122, 5122), (77, 5122), (5121,
    5121), (79, 5121), (5120, 5120), (81, 5120), (5119, 5119), (83, 5119), (5118, 5118), (85, 5118), (5117, 5117),
    (87, 5117), (5116, 5116), (89, 5116), (5115, 5115), (91, 5115), (5114, 5114), (93, 5114), (5113, 5113), (95,
    5113), (5112, 5112), (97, 5112), (5111, 5111), (99, 5111), (5110, 5110), (101, 5110), (4958, 4958), (103,
    4958), (4959, 4959), (105, 4959), (4960, 4960), (107, 4960), (4961, 4961), (109, 4961), (4962, 4962), (111,
    4962), (4963, 4963), (4992, 4992), (110, 4993), (4993, 4993), (108, 4995), (4995, 4995), (106, 4997), (4997,
    4997), (104, 4998), (4998, 4998), (102, 5000), (5000, 5000), (100, 5002), (5002, 5002), (98, 5003), (5003,
    5003), (96, 5005), (5005, 5005), (94, 5007), (5007, 5007), (92, 5008), (5008, 5008), (90, 5010), (5010, 5010),
    (88, 5012), (5012, 5012), (86, 5013), (5013, 5013), (84, 5015), (5015, 5015), (82, 5017), (5017, 5017), (80,
    5018), (5018, 5018), (78, 5020), (5020, 5020), (76, 5022), (5022, 5022), (74, 5023), (5023, 5023), (72, 5024),
    (5024, 5024), (70, 5025), (5025, 5025), (68, 5026), (5026, 5026), (66, 4293), (4293, 4293), (64, 4292), (4292,
    4292), (62, 4291), (4291, 4291), (60, 4290), (4290, 4290), (58, 4289), (4289, 4289), (56, 4288), (4288, 4288),
    (54, 4287), (4287, 4287), (52, 4286), (4286, 4286), (50, 4285), (4285, 4285), (48, 4284), (4284, 4284), (46,
    4283), (4283, 4283), (44, 4282), (4282, 4282), (42, 4281), (4281, 4281), (40, 4280), (4280, 4280), (38, 4279),
    (4279, 4279), (36, 4278), (4278, 4278), (34, 4277), (4277, 4277), (32, 4276), (4276, 4276), (30, 4275), (4275,
    4275), (28, 4274), (4274, 4274), (26, 4273), (4273, 4273), (24, 4272), (4272, 4272), (22, 4271), (4271, 4271),
    (20, 4270), (4270, 4270), (18, 4269), (4269, 4269), (16, 4268), (4268, 4268), (14, 4267), (4267, 4267), (12,
    4266), (4266, 4266), (10, 4265), (4265, 4265), (8, 4263), (4263, 4263), (6, 4180), (4180, 4180), (4, 5102),
    (5102, 5102), (2, 5652)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_1575 : pullRC ((((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).take 1650).drop 1575).reverse false
    [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (13, 4182), (4181, 4181), (15, 4181), (4247, 4247), (17, 4247), (4248, 4248),
    (19, 4248), (4249, 4249), (21, 4249), (4250, 4250), (23, 4250), (4472, 4472), (25, 4472), (4477, 4477), (27,
    4477), (4473, 4473), (29, 4473), (4476, 4476), (31, 4476), (4474, 4474), (33, 4474), (4475, 4475), (35, 4475),
    (4246, 4246), (37, 4246), (4311, 4311), (39, 4311), (4310, 4310), (41, 4310), (4309, 4309), (43, 4309), (4308,
    4308), (45, 4308), (4307, 4307), (47, 4307), (4306, 4306), (49, 4306), (4305, 4305), (51, 4305), (4304, 4304),
    (53, 4304), (4303, 4303), (55, 4303), (4302, 4302), (57, 4302), (4301, 4301), (59, 4301), (4300, 4300), (61,
    4300), (4299, 4299), (4291, 4291), (60, 4290), (4290, 4290), (58, 4289), (4289, 4289), (56, 4288), (4288,
    4288), (54, 4287), (4287, 4287), (52, 4286), (4286, 4286), (50, 4285), (4285, 4285), (48, 4284), (4284, 4284),
    (46, 4283), (4283, 4283), (44, 4282), (4282, 4282), (42, 4281), (4281, 4281), (40, 4280), (4280, 4280), (38,
    4279), (4279, 4279), (36, 4278), (4278, 4278), (34, 4277), (4277, 4277), (32, 4276), (4276, 4276), (30, 4275),
    (4275, 4275), (28, 4274), (4274, 4274), (26, 4273), (4273, 4273), (24, 4272), (4272, 4272), (22, 4271), (4271,
    4271), (20, 4270), (4270, 4270), (18, 4269), (4269, 4269), (16, 4268), (4268, 4268), (14, 4267), (4267, 4267),
    (12, 4266), (4266, 4266), (10, 4265), (4265, 4265), (8, 4263), (4263, 4263), (6, 4180), (4180, 4180), (4,
    5102), (5102, 5102), (2, 5652)] =
    some (false, [(2, 5652), (5102, 5102), (4, 5102), (4180, 4180), (6, 4180), (4263, 4263), (8, 4263), (4265, 4265), (10,
    4265), (4266, 4266), (12, 4266), (4267, 4267), (14, 4267), (4268, 4268), (16, 4268), (4269, 4269), (18, 4269),
    (4270, 4270), (20, 4270), (4271, 4271), (22, 4271), (4272, 4272), (24, 4272), (4273, 4273), (26, 4273), (4274,
    4274), (28, 4274), (4275, 4275), (30, 4275), (4276, 4276), (32, 4276), (4277, 4277), (34, 4277), (4278, 4278),
    (36, 4278), (4279, 4279), (38, 4279), (4280, 4280), (40, 4280), (4281, 4281), (42, 4281), (4282, 4282), (44,
    4282), (4283, 4283), (46, 4283), (4284, 4284), (48, 4284), (4285, 4285), (50, 4285), (4286, 4286), (52, 4286),
    (4287, 4287), (54, 4287), (4288, 4288), (56, 4288), (4289, 4289), (58, 4289), (4290, 4290), (60, 4290), (4291,
    4291), (62, 4291), (4292, 4292), (64, 4292), (4293, 4293), (66, 4293), (5026, 5026), (68, 5026), (5025, 5025),
    (70, 5025), (5024, 5024), (72, 5024), (5023, 5023), (74, 5023), (5022, 5022), (76, 5022), (5020, 5020), (78,
    5020), (5018, 5018), (80, 5018), (5017, 5017), (82, 5017), (5015, 5015), (84, 5015), (5013, 5013), (86, 5013),
    (5012, 5012), (5117, 5117), (85, 5118), (5118, 5118), (83, 5119), (5119, 5119), (81, 5120), (5120, 5120), (79,
    5121), (5121, 5121), (77, 5122), (5122, 5122), (75, 5123), (5123, 5123), (73, 5124), (5124, 5124), (71, 5125),
    (5125, 5125), (69, 5126), (5126, 5126), (67, 4297), (4297, 4297), (65, 4298), (4298, 4298), (63, 4299), (4299,
    4299), (61, 4300), (4300, 4300), (59, 4301), (4301, 4301), (57, 4302), (4302, 4302), (55, 4303), (4303, 4303),
    (53, 4304), (4304, 4304), (51, 4305), (4305, 4305), (49, 4306), (4306, 4306), (47, 4307), (4307, 4307), (45,
    4308), (4308, 4308), (43, 4309), (4309, 4309), (41, 4310), (4310, 4310), (39, 4311), (4311, 4311), (37, 4246),
    (4246, 4246), (35, 4475), (4475, 4475), (33, 4474), (4474, 4474), (31, 4476), (4476, 4476), (29, 4473), (4473,
    4473), (27, 4477), (4477, 4477), (25, 4472), (4472, 4472), (23, 4250), (4250, 4250), (21, 4249), (4249, 4249),
    (19, 4248), (4248, 4248), (17, 4247), (4247, 4247), (15, 4181), (4181, 4181), (13, 4182), (4182, 4182), (11,
    4183), (4183, 4183), (9, 4264), (4264, 4264), (7, 4115), (4115, 4115), (5, 5542), (5542, 5542), (3, 5100),
    (5100, 5100)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_1650 : pullRC (((((qfCut2.drop (3902 + 1)).take 1829).take 1800).take 1725).drop 1650).reverse false
    [(2, 5652), (5102, 5102), (4, 5102), (4180, 4180), (6, 4180), (4263, 4263), (8, 4263), (4265, 4265), (10,
    4265), (4266, 4266), (12, 4266), (4267, 4267), (14, 4267), (4268, 4268), (16, 4268), (4269, 4269), (18, 4269),
    (4270, 4270), (20, 4270), (4271, 4271), (22, 4271), (4272, 4272), (24, 4272), (4273, 4273), (26, 4273), (4274,
    4274), (28, 4274), (4275, 4275), (30, 4275), (4276, 4276), (32, 4276), (4277, 4277), (34, 4277), (4278, 4278),
    (36, 4278), (4279, 4279), (4246, 4246), (35, 4475), (4475, 4475), (33, 4474), (4474, 4474), (31, 4476), (4476,
    4476), (29, 4473), (4473, 4473), (27, 4477), (4477, 4477), (25, 4472), (4472, 4472), (23, 4250), (4250, 4250),
    (21, 4249), (4249, 4249), (19, 4248), (4248, 4248), (17, 4247), (4247, 4247), (15, 4181), (4181, 4181), (13,
    4182), (4182, 4182), (11, 4183), (4183, 4183), (9, 4264), (4264, 4264), (7, 4115), (4115, 4115), (5, 5542),
    (5542, 5542), (3, 5100), (5100, 5100)] =
    some (false, [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (13, 4182), (4181, 4181), (15, 4181), (4247, 4247), (17, 4247), (4248, 4248),
    (19, 4248), (4249, 4249), (21, 4249), (4250, 4250), (23, 4250), (4472, 4472), (25, 4472), (4477, 4477), (27,
    4477), (4473, 4473), (29, 4473), (4476, 4476), (31, 4476), (4474, 4474), (33, 4474), (4475, 4475), (35, 4475),
    (4246, 4246), (37, 4246), (4311, 4311), (39, 4311), (4310, 4310), (41, 4310), (4309, 4309), (43, 4309), (4308,
    4308), (45, 4308), (4307, 4307), (47, 4307), (4306, 4306), (49, 4306), (4305, 4305), (51, 4305), (4304, 4304),
    (53, 4304), (4303, 4303), (55, 4303), (4302, 4302), (57, 4302), (4301, 4301), (59, 4301), (4300, 4300), (61,
    4300), (4299, 4299), (4291, 4291), (60, 4290), (4290, 4290), (58, 4289), (4289, 4289), (56, 4288), (4288,
    4288), (54, 4287), (4287, 4287), (52, 4286), (4286, 4286), (50, 4285), (4285, 4285), (48, 4284), (4284, 4284),
    (46, 4283), (4283, 4283), (44, 4282), (4282, 4282), (42, 4281), (4281, 4281), (40, 4280), (4280, 4280), (38,
    4279), (4279, 4279), (36, 4278), (4278, 4278), (34, 4277), (4277, 4277), (32, 4276), (4276, 4276), (30, 4275),
    (4275, 4275), (28, 4274), (4274, 4274), (26, 4273), (4273, 4273), (24, 4272), (4272, 4272), (22, 4271), (4271,
    4271), (20, 4270), (4270, 4270), (18, 4269), (4269, 4269), (16, 4268), (4268, 4268), (14, 4267), (4267, 4267),
    (12, 4266), (4266, 4266), (10, 4265), (4265, 4265), (8, 4263), (4263, 4263), (6, 4180), (4180, 4180), (4,
    5102), (5102, 5102), (2, 5652)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_1725 : pullRC ((((qfCut2.drop (3902 + 1)).take 1829).take 1800).drop 1725).reverse false
    [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (4266, 4266), (10, 4265), (4265, 4265), (8, 4263), (4263, 4263), (6, 4180),
    (4180, 4180), (4, 5102), (5102, 5102), (2, 5652)] =
    some (false, [(2, 5652), (5102, 5102), (4, 5102), (4180, 4180), (6, 4180), (4263, 4263), (8, 4263), (4265, 4265), (10,
    4265), (4266, 4266), (12, 4266), (4267, 4267), (14, 4267), (4268, 4268), (16, 4268), (4269, 4269), (18, 4269),
    (4270, 4270), (20, 4270), (4271, 4271), (22, 4271), (4272, 4272), (24, 4272), (4273, 4273), (26, 4273), (4274,
    4274), (28, 4274), (4275, 4275), (30, 4275), (4276, 4276), (32, 4276), (4277, 4277), (34, 4277), (4278, 4278),
    (36, 4278), (4279, 4279), (4246, 4246), (35, 4475), (4475, 4475), (33, 4474), (4474, 4474), (31, 4476), (4476,
    4476), (29, 4473), (4473, 4473), (27, 4477), (4477, 4477), (25, 4472), (4472, 4472), (23, 4250), (4250, 4250),
    (21, 4249), (4249, 4249), (19, 4248), (4248, 4248), (17, 4247), (4247, 4247), (15, 4181), (4181, 4181), (13,
    4182), (4182, 4182), (11, 4183), (4183, 4183), (9, 4264), (4264, 4264), (7, 4115), (4115, 4115), (5, 5542),
    (5542, 5542), (3, 5100), (5100, 5100)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000000 in
theorem okQ2_seg_1800 : pullRC (((qfCut2.drop (3902 + 1)).take 1829).drop 1800).reverse false
    (anchor 5100 [] [.CZ 5652 2]) =
    some (false, [(5100, 5100), (3, 5100), (5542, 5542), (5, 5542), (4115, 4115), (7, 4115), (4264, 4264), (9, 4264), (4183,
    4183), (11, 4183), (4182, 4182), (4266, 4266), (10, 4265), (4265, 4265), (8, 4263), (4263, 4263), (6, 4180),
    (4180, 4180), (4, 5102), (5102, 5102), (2, 5652)]) := by
  rw [qfCut2, qfCut_eq, qpCut_eq, foldRevCut_eq]; decide +kernel

/-- Assembly of the per-segment certificates via `pullRC_split`; no
`decide` here, so this declaration does not re-force the whole window. -/
theorem okQ2_pull : pullR ((qfCut2.drop (3902 + 1)).take 1829).reverse
    (anchor 5100 [] [.CZ 5652 2]) = some [(5100, 5100)] := by
  unfold pullR
  rw [pullRC_split _ 1800, okQ2_seg_1800]
  simp only [Option.bind_some]
  rw [pullRC_split _ 1725, okQ2_seg_1725]
  simp only [Option.bind_some]
  rw [pullRC_split _ 1650, okQ2_seg_1650]
  simp only [Option.bind_some]
  rw [pullRC_split _ 1575, okQ2_seg_1575]
  simp only [Option.bind_some]
  rw [pullRC_split _ 1500, okQ2_seg_1500]
  simp only [Option.bind_some]
  rw [pullRC_split _ 1425, okQ2_seg_1425]
  simp only [Option.bind_some]
  rw [pullRC_split _ 1350, okQ2_seg_1350]
  simp only [Option.bind_some]
  rw [pullRC_split _ 1275, okQ2_seg_1275]
  simp only [Option.bind_some]
  rw [pullRC_split _ 1200, okQ2_seg_1200]
  simp only [Option.bind_some]
  rw [pullRC_split _ 1125, okQ2_seg_1125]
  simp only [Option.bind_some]
  rw [pullRC_split _ 1050, okQ2_seg_1050]
  simp only [Option.bind_some]
  rw [pullRC_split _ 975, okQ2_seg_975]
  simp only [Option.bind_some]
  rw [pullRC_split _ 900, okQ2_seg_900]
  simp only [Option.bind_some]
  rw [pullRC_split _ 825, okQ2_seg_825]
  simp only [Option.bind_some]
  rw [pullRC_split _ 750, okQ2_seg_750]
  simp only [Option.bind_some]
  rw [pullRC_split _ 675, okQ2_seg_675]
  simp only [Option.bind_some]
  rw [pullRC_split _ 600, okQ2_seg_600]
  simp only [Option.bind_some]
  rw [pullRC_split _ 525, okQ2_seg_525]
  simp only [Option.bind_some]
  rw [pullRC_split _ 450, okQ2_seg_450]
  simp only [Option.bind_some]
  rw [pullRC_split _ 375, okQ2_seg_375]
  simp only [Option.bind_some]
  rw [pullRC_split _ 300, okQ2_seg_300]
  simp only [Option.bind_some]
  rw [pullRC_split _ 225, okQ2_seg_225]
  simp only [Option.bind_some]
  rw [pullRC_split _ 150, okQ2_seg_150]
  simp only [Option.bind_some]
  rw [pullRC_split _ 75, okQ2_seg_75]
  simp only [Option.bind_some]
  rw [okQ2_seg_0]

def qfCut3 : Program := qfCut2.take 3902 ++ .measureX 5100 [] [.CZ 5527 12] :: qfCut2.drop (3902 + 1)

theorem cutQ2 : Cut qfCut2 qfCut3 1 :=
  cut_at qfCut2 3902 1829 5527 12 5100 [] [.CZ 5652 2] okQ2_k okQ2_m (by decide) (by decide)
    okQ2_pull

/-- `coreO24_Opt38` with twelve uncompute Toffolis replaced by measured clears (`42,211 T`). -/
def coreO24_Cut : Program := preQP ++ (qfCut3 ++ postFR)

attribute [local irreducible] preQP qfCut qfCut2 qfCut3 postFR in
theorem coreO24_Cut_ref : Ref OptSquareMidCutV2.coreO24_Opt38 coreO24_Cut 12 :=
  (coreO24_Cut10_ref.trans ((Ref.of_cut preQP postFR cutR).cast rfl rfl)).trans
    ((Ref.of_cut preQP postFR cutQ2).cast rfl rfl)

attribute [local irreducible] coreO24_Cut OptSquareMidCutV2.coreO24_Opt38 in
theorem coreO24_Cut_spec : W4_Toom4_Outer.CoreToom4Spec coreO24_Cut := by
  intro X M Bc hX hM s m' hG hOut hMv hPool
  have hph : ∀ m, (run OptSquareMidCutV2.coreO24_Opt38 m s).phase = s.phase :=
    fun m => (OptSquareMidCutV2.coreO24_Opt38_spec X M Bc hX hM s m hG hOut hMv hPool).1
  obtain ⟨m, e⟩ := coreO24_Cut_ref.sim s hph m'
  rw [e]
  exact OptSquareMidCutV2.coreO24_Opt38_spec X M Bc hX hM s m hG hOut hMv hPool

attribute [local irreducible] coreO24_Cut OptSquareMidCutV2.coreO24_Opt38 in
theorem coreO24_Cut_static :
    (∀ w ∈ wires coreO24_Cut, w ∈ toom4U) ∧
    ECDSAAdd.Arithmetic.GatePhysical coreO24_Cut ∧
    toffoliCount coreO24_Cut = 42211 ∧
    measurementCount coreO24_Cut ≤ 44312 ∧
    Challenge.gateSlots coreO24_Cut ≤ 712012 := by
  obtain ⟨hW, hP, hT, hM, hS⟩ := OptSquareMidCutV2.coreO24_Opt38_static
  have r := coreO24_Cut_ref
  refine ⟨fun w hw => hW w (r.ws hw), r.ph hP, ?_, ?_, ?_⟩
  · have := r.tof; omega
  · have := r.mc; omega
  · have := r.sl; omega

/-- `squareOpt` over the measured-clear core `coreO24_Cut`. -/
def squareCut (k : Fp) : Program :=
  SquareOdd.fanY ++
    renameProgram SquareOdd.rotY coreO24_Cut ++
    SquareOdd.fanY ++
    W4_Q1518_SquareB.routed24 (k + ((ControlLoan1589BFFold.K : Fp) + (foldDelta : Fp)))

theorem squareCut_oddNC (k : Fp) : SqOddContract.SquareOddNC (squareCut k) k :=
  W4_Toom4_Outer.squareToom4_oddNC_gen coreO24_Cut coreO24_Cut_spec k

end ECDSAAdd.Entrant.OptSquare
end
