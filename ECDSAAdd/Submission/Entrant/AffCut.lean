import ECDSAAdd.Submission.Entrant.MainDefs

/-!
# `AffCut`: affine known-bit Toffoli cuts in the multiply exit

One module, three parts (kept together so that the replay runs them as one task):

* `KnownAff`: a kernel-friendly affine (XOR-linear) known-bit scanner;
* `AffCut380`: the cut of gate 2,477 of `core380To410R_S` (`-1 T`), and the multiply exit with holes for the
  archive row 450, the 410 row and the 380 core;
* `AffCut410`: the twin cut of gate 2,451 of `core410To425R_S` (`-1 T`).

The two window scans are evaluated on the fast numeric placement (`AffCut380.RtF`).
`KnownAff` and `AffCut380`: Claude Opus 5.5 (Claude Code), Dec 2026. `AffCut410`, the row holes and the fast
placement: Claude Mythos 5.2 (Claude Code), Dec 2026.
-/

/-! # `KnownAff`: an affine (XOR-linear) known-bit interpreter with fresh symbols

Each tracked wire carries a form `(m, b)` meaning `value = b xor parity(m ∧ σ)` for a hidden assignment `σ` of
symbols. Nonlinear writes get a fresh symbol, measurements reset to the constant `0`. A Toffoli with a control
whose form is constant is rewritten by the existing `KnownBitCompilerResearch.rewrite`. -/

namespace ECDSAAdd.Entrant.KnownAff
open ECDSAAdd Arithmetic Challenge KnownBitCompilerResearch KnownBitWindowSplice
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

def par (σ : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, m => par σ n m ^^ (m.testBit n && σ n)

theorem par_xor (σ : Nat → Bool) (n a b : Nat) : par σ n (a ^^^ b) = (par σ n a ^^ par σ n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [par, ih, Nat.testBit_xor]
    cases par σ n a <;> cases par σ n b <;> cases a.testBit n <;> cases b.testBit n <;> cases σ n <;> rfl

theorem par_low (σ : Nat → Bool) (n m : Nat) (h : ∀ i < n, m.testBit i = false) : par σ n m = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [par, ih (fun i hi => h i (by omega)), h n (by omega), Bool.false_and, Bool.xor_false]

theorem par_zero (σ : Nat → Bool) (n : Nat) : par σ n 0 = false :=
  par_low σ n 0 (fun i _ => Nat.zero_testBit i)

theorem par_congr (σ τ : Nat → Bool) (n m : Nat) (h : ∀ i < n, σ i = τ i) : par σ n m = par τ n m := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [par, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem par_ext (σ : Nat → Bool) (n m : Nat) (v : Bool) (hm : m < 2 ^ n) :
    par (Function.update σ n v) (n + 1) m = par σ n m := by
  simp only [par, Nat.testBit_lt_two_pow hm, Bool.false_and, Bool.xor_false]
  exact par_congr _ _ n m (fun i hi => Function.update_of_ne (by omega) _ _)

theorem par_pow (σ : Nat → Bool) (n : Nat) (v : Bool) :
    par (Function.update σ n v) (n + 1) (2 ^ n) = v := by
  have hl : par (Function.update σ n v) n (2 ^ n) = false :=
    par_low _ n _ (fun i hi => by rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not]; omega)
  simp only [par, hl, Nat.testBit_two_pow_self, Function.update_self, Bool.true_and, Bool.false_xor]

/-! ## Environments: a fuel-bounded binary trie keyed by wire -/

abbrev Val := Option (Nat × Bool)

inductive Tr where
  | nil : Tr
  | node (v : Val) (l r : Tr) : Tr

def Tr.v : Tr → Val
  | .nil => none
  | .node v _ _ => v
def Tr.l : Tr → Tr
  | .nil => .nil
  | .node _ l _ => l
def Tr.r : Tr → Tr
  | .nil => .nil
  | .node _ _ r => r

/-- child index: odd `w` goes left to `w / 2`, even nonzero `w` goes right to `w / 2 - 1`. -/
def tget : Nat → Tr → Nat → Val
  | _, .nil, _ => none
  | 0, .node v _ _, w => if Nat.beq w 0 then v else none
  | f + 1, .node v l r, w =>
    if Nat.beq w 0 then v else if Nat.beq (w % 2) 1 then tget f l (w / 2) else tget f r (w / 2 - 1)

def tset : Nat → Tr → Nat → Val → Tr
  | 0, t, w, x => if Nat.beq w 0 then .node x t.l t.r else t
  | f + 1, t, w, x =>
    if Nat.beq w 0 then .node x t.l t.r
    else if Nat.beq (w % 2) 1 then .node t.v (tset f t.l (w / 2) x) t.r
    else .node t.v t.l (tset f t.r (w / 2 - 1) x)

def fits : Nat → Nat → Bool
  | 0, w => Nat.beq w 0
  | f + 1, w => Nat.beq w 0 || (if Nat.beq (w % 2) 1 then fits f (w / 2) else fits f (w / 2 - 1))

theorem beq_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem beq_eq_decide (a b : Nat) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [Nat.beq_refl]
  · simp [beq_ne h, h]

theorem tget_root (f : Nat) (t : Tr) : tget f t 0 = t.v := by
  cases f <;> cases t <;> simp [tget, Tr.v, Nat.beq_refl]

theorem tget_set (f : Nat) (t : Tr) (w q : Nat) (x : Val) :
    tget f (tset f t w x) q = if q = w then (if fits f w then x else tget f t q) else tget f t q := by
  induction f generalizing t w q with
  | zero =>
    by_cases hw : w = 0
    · subst hw
      cases t <;> by_cases hq : q = 0 <;> simp_all [tset, tget, fits, Nat.beq_refl, beq_eq_decide, Tr.l, Tr.r]
    · cases t <;> simp_all [tset, tget, fits, beq_eq_decide]
  | succ f ih =>
    by_cases hw : w = 0
    · subst hw
      by_cases hq : q = 0
      · subst hq; cases t <;> simp [tset, tget, fits, Nat.beq_refl, Tr.l, Tr.r, Tr.v]
      · cases t <;> simp [tset, tget, fits, beq_eq_decide, hq, Tr.l, Tr.r]
    · by_cases hq : q = 0
      · subst hq
        have : (0 = w) = False := by simp; omega
        by_cases hwo : w % 2 = 1 <;> cases t <;>
          simp [tset, tget, fits, beq_eq_decide, hw, hwo, Tr.v, Tr.l, Tr.r, this, Nat.beq_refl]
      · by_cases hwo : w % 2 = 1
        · by_cases hqo : q % 2 = 1
          · have := ih t.l (w / 2) (q / 2)
            have e : (q / 2 = w / 2) = (q = w) := by apply propext; constructor <;> intro h <;> omega
            cases t <;> simp_all [tset, tget, fits, beq_eq_decide, Tr.v, Tr.l, Tr.r]
          · have e : (q = w) = False := by simp; omega
            cases t <;> simp_all [tset, tget, fits, beq_eq_decide, Tr.v, Tr.l, Tr.r]
        · by_cases hqo : q % 2 = 1
          · have e : (q = w) = False := by simp; omega
            cases t <;> simp_all [tset, tget, fits, beq_eq_decide, Tr.v, Tr.l, Tr.r]
          · have := ih t.r (w / 2 - 1) (q / 2 - 1)
            have e : (q / 2 - 1 = w / 2 - 1) = (q = w) := by apply propext; constructor <;> intro h <;> omega
            cases t <;> simp_all [tset, tget, fits, beq_eq_decide, Tr.v, Tr.l, Tr.r]

theorem tget_nofit (f : Nat) (t : Tr) (w : Nat) (h : fits f w = false) : tget f t w = none := by
  induction f generalizing t w with
  | zero => cases t <;> simp_all [tget, fits, beq_eq_decide]
  | succ f ih =>
    cases t with
    | nil => rfl
    | node v l r =>
      simp only [fits, Bool.or_eq_false_iff] at h
      obtain ⟨h0, h1⟩ := h
      simp only [tget, h0, Bool.false_eq_true, ite_false]
      split
      · rename_i hp; rw [hp] at h1; simp at h1; exact ih l _ h1
      · rename_i hp; simp only [hp, Bool.false_eq_true, ite_false] at h1; exact ih r _ h1

def DEPTH : Nat := 13

def look (E : Tr) (w : Nat) : Option (Nat × Bool) := tget DEPTH E w
def erase (E : Tr) (w : Nat) : Tr := tset DEPTH E w none

theorem look_erase_self (E : Tr) (w : Nat) : look (erase E w) w = none := by
  unfold look erase; rw [tget_set]; simp only [ite_true]
  cases h : fits DEPTH w
  · simp only [Bool.false_eq_true, ite_false]; exact tget_nofit _ _ _ h
  · rfl

theorem look_erase_ne (E : Tr) (w q : Nat) (hq : q ≠ w) : look (erase E w) q = look E q := by
  unfold look erase; rw [tget_set]; simp [hq]

def putE (E : Tr) (w : Nat) (m : Nat) (b : Bool) : Tr := tset DEPTH E w (some (m, b))

theorem look_put (E : Tr) (w m : Nat) (b : Bool) (q : Nat) :
    look (putE E w m b) q = if q = w then (if fits DEPTH w then some (m, b) else none) else look E q := by
  unfold look putE; rw [tget_set]
  by_cases hq : q = w
  · subst hq; cases h : fits DEPTH q
    · simp [tget_nofit _ _ _ h]
    · simp
  · simp [hq]

structure St where
  K : Nat
  E : Tr

def SoundW (σ : Nat → Bool) (K : Nat) (E : Tr) (bs : BasisState) : Prop :=
  ∀ w m b, look E w = some (m, b) → m < 2 ^ K ∧ bs w = (b ^^ par σ K m)

def Snd (st : St) (bs : BasisState) : Prop := ∃ σ, SoundW σ st.K st.E bs

def put (st : St) (w m : Nat) (b : Bool) : St := ⟨st.K, putE st.E w m b⟩
def fresh (st : St) (w : Nat) : St := ⟨st.K + 1, putE st.E w (2 ^ st.K) false⟩
def forget (st : St) (w : Nat) : St := ⟨st.K, erase st.E w⟩

theorem put_sound {σ : Nat → Bool} {st : St} {bs bs' : BasisState} {t m : Nat} {b : Bool}
    (h : SoundW σ st.K st.E bs) (hag : ∀ q, q ≠ t → bs' q = bs q)
    (hm : m < 2 ^ st.K) (hv : bs' t = (b ^^ par σ st.K m)) :
    Snd (put st t m b) bs' := by
  refine ⟨σ, fun q m' b' hq => ?_⟩
  simp only [put, look_put] at hq
  by_cases hqt : q = t
  · simp only [hqt, ite_true] at hq
    split at hq
    · simp only [Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      exact ⟨hm, hqt ▸ hv⟩
    · cases hq
  · simp only [hqt, ite_false] at hq
    rw [hag q hqt]; exact h q m' b' hq

theorem forget_sound {σ : Nat → Bool} {st : St} {bs bs' : BasisState} {t : Nat}
    (h : SoundW σ st.K st.E bs) (hag : ∀ q, q ≠ t → bs' q = bs q) :
    Snd (forget st t) bs' := by
  refine ⟨σ, fun q m' b' hq => ?_⟩
  simp only [forget] at hq
  by_cases hqt : q = t
  · subst hqt; rw [look_erase_self] at hq; cases hq
  · rw [look_erase_ne _ _ _ hqt] at hq
    rw [hag q hqt]; exact h q m' b' hq

theorem fresh_sound {σ : Nat → Bool} {st : St} {bs bs' : BasisState} {t : Nat}
    (h : SoundW σ st.K st.E bs) (hag : ∀ q, q ≠ t → bs' q = bs q) :
    Snd (fresh st t) bs' := by
  refine ⟨Function.update σ st.K (bs' t), fun q m' b' hq => ?_⟩
  simp only [fresh, look_put] at hq ⊢
  by_cases hqt : q = t
  · simp only [hqt, ite_true] at hq
    split at hq
    · simp only [Option.some.injEq, Prod.mk.injEq] at hq
      obtain ⟨rfl, rfl⟩ := hq
      refine ⟨Nat.pow_lt_pow_succ (by omega), ?_⟩
      rw [par_pow, hqt]; simp
    · cases hq
  · simp only [hqt, ite_false] at hq
    obtain ⟨hlt, hv⟩ := h q m' b' hq
    refine ⟨lt_trans hlt (Nat.pow_lt_pow_succ (by omega)), ?_⟩
    rw [hag q hqt, par_ext _ _ _ _ hlt]; exact hv

/-- Constant view of the affine environment. -/
def cE (E : Tr) : Env := fun w =>
  match look E w with
  | some (m, b) => if Nat.beq m 0 then some b else none
  | none => none

theorem cE_val {σ : Nat → Bool} {K : Nat} {E : Tr} {bs : BasisState}
    (h : SoundW σ K E bs) (w : Nat) (v : Bool) (hw : cE E w = some v) : bs w = v := by
  unfold cE at hw
  split at hw
  · rename_i m b hl
    by_cases hm : m = 0
    · subst hm
      simp only [Nat.beq_refl, ite_true, Option.some.injEq] at hw
      subst hw
      have := (h w 0 b hl).2
      rw [par_zero, Bool.xor_false] at this; exact this
    · simp [beq_ne hm] at hw
  · cases hw

theorem cE_sound {σ : Nat → Bool} {K : Nat} {E : Tr} {s : State}
    (h : SoundW σ K E s.basis) : KnownBitCompilerResearch.Sound (cE E) s := by
  intro q
  cases hq : cE E q with
  | none => trivial
  | some v => exact (cE_val h q v hq).symm

def cxStep (st : St) (a t : Nat) : St :=
  match look st.E t, look st.E a with
  | some (m, b), some (m', b') => put st t (m ^^^ m') (b ^^ b')
  | _, _ => forget st t

theorem cxStep_sound {st : St} {bs : BasisState} (a t : Nat) (h : Snd st bs) :
    Snd (cxStep st a t) (Function.update bs t (bs t ^^ bs a)) := by
  obtain ⟨σ, hs⟩ := h
  have hag : ∀ q, q ≠ t → Function.update bs t (bs t ^^ bs a) q = bs q :=
    fun q hq => Function.update_of_ne hq _ _
  unfold cxStep
  split
  · rename_i m b m' b' ht ha
    obtain ⟨hmt, hvt⟩ := hs t m b ht
    obtain ⟨hma, hva⟩ := hs a m' b' ha
    refine put_sound hs hag (Nat.xor_lt_two_pow hmt hma) ?_
    rw [Function.update_self, hvt, hva, par_xor]
    cases b <;> cases b' <;> cases par σ st.K m <;> cases par σ st.K m' <;> rfl
  · exact forget_sound hs hag

def nextA (st : St) : Instr → St
  | .X t =>
    match look st.E t with
    | some (m, b) => put st t m (!b)
    | none => st
  | .CX a t => cxStep st a t
  | .CCX a b t =>
    if cE st.E a = some false ∨ cE st.E b = some false then st
    else if cE st.E a = some true then cxStep st b t
    else if cE st.E b = some true then cxStep st a t
    else fresh st t
  | .measureX t _ _ => put st t 0 false

theorem nextA_sound (st : St) (i : Instr) (s : State) (m : List Bool) (h : Snd st s.basis) :
    Snd (nextA st i) (run [i] m s).basis := by
  obtain ⟨σ, hs⟩ := h
  cases i with
  | X t =>
    have hag : ∀ q, q ≠ t → Function.update s.basis t (!s.basis t) q = s.basis q :=
      fun q hq => Function.update_of_ne hq _ _
    simp only [run, writeBit, nextA]
    split
    · rename_i m0 b0 ht
      obtain ⟨hmt, hvt⟩ := hs t m0 b0 ht
      refine put_sound hs hag hmt ?_
      rw [Function.update_self, hvt]; cases b0 <;> cases par σ st.K m0 <;> rfl
    · rename_i ht
      refine ⟨σ, fun q m' b' hq => ?_⟩
      by_cases hqt : q = t
      · subst hqt; rw [ht] at hq; cases hq
      · rw [hag q hqt]; exact hs q m' b' hq
  | CX a t =>
    simp only [run, writeBit, nextA]
    exact cxStep_sound a t ⟨σ, hs⟩
  | CCX a b t =>
    simp only [run, writeBit, nextA]
    have keep : ∀ (v : Bool), s.basis a = false ∨ s.basis b = false →
        Snd st (Function.update s.basis t (s.basis t ^^ (s.basis a && s.basis b))) := by
      intro _ hab
      have he : Function.update s.basis t (s.basis t ^^ (s.basis a && s.basis b)) = s.basis := by
        rcases hab with hab | hab <;> simp [hab]
      rw [he]; exact ⟨σ, hs⟩
    split_ifs with h1 h2 h3
    · rcases h1 with ha | hb
      · exact keep true (Or.inl (cE_val hs a false ha))
      · exact keep true (Or.inr (cE_val hs b false hb))
    · have ha := h2
      have : s.basis a = true := cE_val hs a true ha
      rw [this, Bool.true_and]; exact cxStep_sound b t ⟨σ, hs⟩
    · have hb := h3
      have : s.basis b = true := cE_val hs b true hb
      rw [this, Bool.and_true]; exact cxStep_sound a t ⟨σ, hs⟩
    · exact fresh_sound hs (fun q hq => Function.update_of_ne hq _ _)
  | measureX t c0 c1 =>
    simp only [run, measureAndCorrect, correct_basis, writeBit, nextA]
    refine put_sound hs (fun q hq => Function.update_of_ne hq _ _) (Nat.two_pow_pos _) ?_
    rw [Function.update_self, par_zero]; rfl

/-! ## Compiler -/

def compileAux : St → Program → Program
  | _, [] => []
  | st, i :: p => rewrite (cE st.E) i ++ compileAux (nextA st i) p

theorem compileAux_run (st : St) (p : Program) (s : State) (m : List Bool) (h : Snd st s.basis) :
    run (compileAux st p) m s = run p m s := by
  induction p generalizing st s m with
  | nil => rfl
  | cons i p ih =>
    obtain ⟨σ, hs⟩ := h
    have hrw := rewrite_run (cE st.E) i s (m.take (measurementCount [i])) (cE_sound hs)
    have hns := nextA_sound st i s (m.take (measurementCount [i])) ⟨σ, hs⟩
    change run (rewrite (cE st.E) i ++ compileAux (nextA st i) p) m s = run ([i] ++ p) m s
    rw [run_append, run_append, rewrite_measurements, hrw]
    exact ih _ _ _ hns

theorem compileAux_measurements (st : St) (p : Program) :
    measurementCount (compileAux st p) = measurementCount p := by
  induction p generalizing st with
  | nil => rfl
  | cons i p ih =>
    simp only [compileAux, measurementCount_append, rewrite_measurements, ih]
    exact (measurementCount_append [i] p).symm

theorem compileAux_slots (st : St) (p : Program) :
    gateSlots (compileAux st p) ≤ gateSlots p := by
  induction p generalizing st with
  | nil => exact Nat.le_refl _
  | cons i p ih =>
    have h1 := ih (nextA st i)
    have h2 := rewrite_slots (cE st.E) i
    have h3 : gateSlots (i :: p) = gateSlots [i] + gateSlots p := gateSlots_append [i] p
    rw [compileAux, gateSlots_append, h3]
    omega

theorem compileAux_support (st : St) (p : Program) :
    wires (compileAux st p) ⊆ wires p := by
  induction p generalizing st with
  | nil => exact Finset.Subset.refl _
  | cons i p ih =>
    change wires (rewrite (cE st.E) i ++ compileAux (nextA st i) p) ⊆ wires ([i] ++ p)
    rw [wires_append, wires_append]
    exact Finset.union_subset_union (rewrite_support _ i) (ih _)

theorem compileAux_physical (st : St) (p : Program) (h : GatePhysical p) :
    GatePhysical (compileAux st p) := by
  induction p generalizing st with
  | nil => exact h
  | cons i p ih =>
    rw [compileAux, gatePhysical_append]
    refine ⟨rewrite_physical _ i (fun j hj => ?_), ih _ (fun j hj => h j (List.mem_cons_of_mem i hj))⟩
    obtain rfl := List.mem_singleton.mp hj
    exact h _ (by simp)

/-- Start state: every wire in `ws` gets its own symbol. -/
def initSt (ws : List Nat) : St := ws.foldl fresh ⟨0, .nil⟩

theorem initSt_sound (ws : List Nat) (bs : BasisState) : Snd (initSt ws) bs := by
  suffices ∀ st, Snd st bs → Snd (ws.foldl fresh st) bs from
    this _ ⟨fun _ => false, fun q m b hq => by
      have : look Tr.nil q = none := by unfold look; cases DEPTH <;> rfl
      rw [this] at hq; cases hq⟩
  induction ws with
  | nil => intro st h; exact h
  | cons w r ih =>
    intro st h
    obtain ⟨σ, hs⟩ := h
    exact ih _ (fresh_sound hs (fun _ _ => rfl))

def compileA (ws : List Nat) (p : Program) : Program := compileAux (initSt ws) p

theorem refinementA (ws : List Nat) (p : Program) (n : Nat)
    (h : toffoliCount (compileA ws p) + n = toffoliCount p) : Refinement p (compileA ws p) n :=
  ⟨fun m s => compileAux_run _ p s m (initSt_sound ws s.basis), compileAux_measurements _ p, h,
    compileAux_slots _ p, compileAux_support _ p, compileAux_physical _ p⟩


/-! ## Counting scan (kernel-facing): never materialises the compiled program -/

def savedI (E : Tr) : Instr → Nat
  | .CCX a b _ =>
    match cE E a, cE E b with
    | some _, _ => 1
    | _, some _ => 1
    | _, _ => 0
  | _ => 0

theorem savedI_eq (E : Tr) (i : Instr) :
    toffoliCount (rewrite (cE E) i) + savedI E i = toffoliCount [i] := by
  cases i with
  | X t => rfl
  | CX a t => rfl
  | measureX t c0 c1 => rfl
  | CCX a b t =>
    simp only [rewrite, savedI]
    cases ha : cE E a with
    | none =>
      cases hb : cE E b with
      | none => simp [toffoliCount]
      | some vb => cases vb <;> simp [toffoliCount]
    | some va =>
      cases hb : cE E b with
      | none => cases va <;> simp [toffoliCount]
      | some vb => cases va <;> cases vb <;> simp [toffoliCount]

/-- Tail-recursive saved counter, by the raw list recursor (no `brecOn`). The match on the per-step saving keeps
the accumulator a literal. -/
noncomputable def scanA (p : Program) : St → Nat → Nat :=
  @List.rec Instr (fun _ => St → Nat → Nat) (fun _ acc => acc)
    (fun i _ ih st acc =>
      match savedI st.E i with
      | 0 => ih (nextA st i) acc
      | s + 1 => ih (nextA st i) (acc + (s + 1))) p

theorem scanA_cons (i : Instr) (p : Program) (st : St) (acc : Nat) :
    scanA (i :: p) st acc = scanA p (nextA st i) (acc + savedI st.E i) := by
  show (match savedI st.E i with
      | 0 => scanA p (nextA st i) acc
      | s + 1 => scanA p (nextA st i) (acc + (s + 1))) = _
  cases savedI st.E i <;> rfl

theorem compileAux_toffoli (st : St) (p : Program) (acc : Nat) :
    toffoliCount (compileAux st p) + scanA p st acc = toffoliCount p + acc := by
  induction p generalizing st acc with
  | nil => show 0 + acc = 0 + acc; rfl
  | cons i p ih =>
    have h1 := ih (nextA st i) (acc + savedI st.E i)
    have h2 := savedI_eq st.E i
    have h3 : toffoliCount (i :: p) = toffoliCount [i] + toffoliCount p := toffoliCount_append [i] p
    rw [compileAux, toffoliCount_append, scanA_cons, h3]
    omega

theorem refinementScan (ws : List Nat) (p : Program) (n : Nat)
    (h : scanA p (initSt ws) 0 = n) : Refinement p (compileA ws p) n :=
  refinementA ws p n (by have := compileAux_toffoli (initSt ws) p 0; rw [h] at this; unfold compileA; omega)

/-! ## Point rewrites certified by a window prefix scan -/

/-- Environment after scanning `p` (raw recursor). The match on the per-step saving forces the environment at
every step, so the kernel never builds a deep chain of pending steps. -/
noncomputable def runSt (p : Program) : St → St :=
  @List.rec Instr (fun _ => St → St) (fun st => st)
    (fun i _ ih st =>
      match savedI st.E i with
      | 0 => ih (nextA st i)
      | _ + 1 => ih (nextA st i)) p

theorem runSt_cons (i : Instr) (p : Program) (st : St) : runSt (i :: p) st = runSt p (nextA st i) := by
  show (match savedI st.E i with
      | 0 => runSt p (nextA st i)
      | _ + 1 => runSt p (nextA st i)) = _
  cases savedI st.E i <;> rfl

theorem runSt_sound (p : Program) (st : St) (s : State) (m : List Bool) (h : Snd st s.basis) :
    Snd (runSt p st) (run p m s).basis := by
  induction p generalizing st s m with
  | nil => exact h
  | cons i p ih =>
    rw [runSt_cons]
    have hns := nextA_sound st i s (m.take (measurementCount [i])) h
    have := ih (nextA st i) (run [i] (m.take (measurementCount [i])) s) (m.drop (measurementCount [i])) hns
    rw [show i :: p = [i] ++ p from rfl, run_append]; exact this

/-- Each `(old, new)` pair is a consecutive gate whose certified rewrite is exactly `[new]`, saving one Toffoli. -/
noncomputable def hitsOK (gs : List (Instr × Instr)) : St → Bool :=
  @List.rec (Instr × Instr) (fun _ => St → Bool) (fun _ => true)
    (fun gg _ ih st =>
      (decide (rewrite (cE st.E) gg.1 = [gg.2]) && Nat.beq (savedI st.E gg.1) 1) && ih (nextA st gg.1)) gs

theorem hitsOK_cons (g g' : Instr) (gs : List (Instr × Instr)) (st : St) :
    hitsOK ((g, g') :: gs) st =
      ((decide (rewrite (cE st.E) g = [g']) && Nat.beq (savedI st.E g) 1) && hitsOK gs (nextA st g)) := rfl

theorem hits_facts (gs : List (Instr × Instr)) (st : St) (h : hitsOK gs st = true) :
    (∀ s m, Snd st s.basis → run (gs.map Prod.snd) m s = run (gs.map Prod.fst) m s) ∧
    measurementCount (gs.map Prod.snd) = measurementCount (gs.map Prod.fst) ∧
    toffoliCount (gs.map Prod.snd) + gs.length = toffoliCount (gs.map Prod.fst) ∧
    gateSlots (gs.map Prod.snd) ≤ gateSlots (gs.map Prod.fst) ∧
    wires (gs.map Prod.snd) ⊆ wires (gs.map Prod.fst) ∧
    (GatePhysical (gs.map Prod.fst) → GatePhysical (gs.map Prod.snd)) := by
  induction gs generalizing st with
  | nil => exact ⟨fun _ _ _ => rfl, rfl, rfl, le_rfl, Finset.Subset.refl _, id⟩
  | cons gg gs ih =>
    obtain ⟨g, g'⟩ := gg
    rw [hitsOK_cons] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hrw, hsv⟩, hrest⟩ := h
    have hsv' : savedI st.E g = 1 := Nat.eq_of_beq_eq_true hsv
    obtain ⟨ihr, ihm, iht, ihs, ihw, ihp⟩ := ih (nextA st g) hrest
    have e1 : [g'] = rewrite (cE st.E) g := hrw.symm
    have hm1 : measurementCount [g'] = measurementCount [g] := by rw [e1, rewrite_measurements]
    have ht1 : toffoliCount [g'] + 1 = toffoliCount [g] := by rw [e1, ← hsv']; exact savedI_eq st.E g
    have hs1 : gateSlots [g'] ≤ gateSlots [g] := by rw [e1]; exact rewrite_slots _ g
    have hw1 : wires [g'] ⊆ wires [g] := by rw [e1]; exact rewrite_support _ g
    simp only [List.map_cons, List.length_cons]
    rw [show g' :: gs.map Prod.snd = [g'] ++ gs.map Prod.snd from rfl,
      show g :: gs.map Prod.fst = [g] ++ gs.map Prod.fst from rfl]
    refine ⟨fun s m hs => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨σ, hσ⟩ := hs
      rw [run_append, run_append, hm1, e1, rewrite_run _ g s _ (cE_sound hσ)]
      exact ihr _ _ (nextA_sound st g s _ ⟨σ, hσ⟩)
    · simp only [measurementCount_append, hm1, ihm]
    · simp only [toffoliCount_append]; omega
    · simp only [gateSlots_append]; omega
    · simp only [wires_append]; exact Finset.union_subset_union hw1 ihw
    · intro hp
      rw [gatePhysical_append] at hp ⊢
      refine ⟨?_, ihp hp.2⟩
      rw [e1]; exact rewrite_physical _ g hp.1

/-- A window `P` followed by consecutive certified point rewrites. -/
theorem refine_hits (ws : List Nat) (P : Program) (gs : List (Instr × Instr))
    (h : hitsOK gs (runSt P (initSt ws)) = true) :
    Refinement (P ++ gs.map Prod.fst) (P ++ gs.map Prod.snd) gs.length := by
  obtain ⟨hr, hm, ht, hs, hw, hp⟩ := hits_facts gs _ h
  refine ⟨fun m s => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [run_append, run_append]
    exact hr _ _ (runSt_sound P _ s _ (initSt_sound ws s.basis))
  · simp only [measurementCount_append, hm]
  · simp only [toffoliCount_append]; omega
  · simp only [gateSlots_append]; omega
  · simp only [wires_append]; exact Finset.union_subset_union (Finset.Subset.refl _) hw
  · intro h'
    rw [gatePhysical_append] at h' ⊢
    exact ⟨h'.1, hp h'.2⟩

end ECDSAAdd.Entrant.KnownAff

/-!
# `AffCut380`: an affine known-bit Toffoli cut in the multiply's 380 row (`-1 T`)

In `kernelPlace exitFieldHosted_Stack`, the Toffoli `CCX 4524 4894 4525` at position 2,477 of
`core380To410R_S` has control `4894` provably equal to `1`. The proof is an affine (XOR-linear) known-bit scan
(`KnownAff`) of the 6,358-gate window that starts at the trailing `emitDowns` of the last `addTopLoan` in the
row-380 packet 76, crosses the sign bracket, the 410 unpack and the 102→132 move, and ends just before the gate.
The gate becomes `CX 4524 4525`.

This file only needs the definitions in `MainDefs`; the window scan is a single `decide +kernel`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.AffSfx
open ECDSAAdd

/-- `T` is a suffix of `X`. -/
def Sfx (T X : Program) : Prop := ∃ pre, X = pre ++ T

theorem Sfx.refl (T : Program) : Sfx T T := ⟨[], rfl⟩

theorem Sfx.left {T X : Program} (A : Program) (h : Sfx T X) : Sfx T (A ++ X) := by
  obtain ⟨p, rfl⟩ := h; exact ⟨A ++ p, by simp only [List.append_assoc]⟩

theorem Sfx.right {T X : Program} (B : Program) (h : Sfx T X) : Sfx (T ++ B) (X ++ B) := by
  obtain ⟨p, rfl⟩ := h; exact ⟨p, by simp only [List.append_assoc]⟩

theorem Sfx.ren {T X : Program} (f : Wire → Wire) (h : Sfx T X) :
    Sfx (renameProgram f T) (renameProgram f X) := by
  obtain ⟨p, rfl⟩ := h; exact ⟨renameProgram f p, by simp only [renameProgram, List.map_append]⟩

theorem Sfx.rebind {T X : Program} (r hs : List Wire) (h : Sfx T X) :
    Sfx (StairLoan.rebindMany r hs T) (StairLoan.rebindMany r hs X) := by
  induction r generalizing hs with
  | nil => exact h
  | cons r rs ih =>
    cases hs with
    | nil => exact h
    | cons h' hs => exact Sfx.ren _ (ih hs)

/-- `W x` sits inside `X x` with a context independent of the hole `x`. -/
def Ctx (W X : Instr → Program) : Prop := ∃ pre post, ∀ x, X x = pre ++ W x ++ post

theorem Ctx.left {W X : Instr → Program} (A : Program) (h : Ctx W X) : Ctx W (fun x => A ++ X x) := by
  obtain ⟨p, q, hx⟩ := h
  exact ⟨A ++ p, q, fun x => by simp only [hx x, List.append_assoc]⟩

theorem Ctx.right {W X : Instr → Program} (B : Program) (h : Ctx W X) : Ctx W (fun x => X x ++ B) := by
  obtain ⟨p, q, hx⟩ := h
  exact ⟨p, q ++ B, fun x => by simp only [hx x, List.append_assoc]⟩

theorem Ctx.ren {W X : Instr → Program} (f : Wire → Wire) (h : Ctx W X) :
    Ctx (fun x => renameProgram f (W x)) (fun x => renameProgram f (X x)) := by
  obtain ⟨p, q, hx⟩ := h
  exact ⟨renameProgram f p, renameProgram f q, fun x => by
    simp only [hx x, renameProgram, List.map_append]⟩

end ECDSAAdd.Entrant.AffSfx

/-! ## The row-380 packet-76 tail -/

namespace ECDSAAdd.Entrant.W4_Q1518_LoanDefs
open ECDSAAdd Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open BalancedCircuit StairLoan StairPhysicalLayout StairSiteAvoidance StairCertificate
open W4_Q1518_Walk380 ECDSAAdd.Entrant.AffSfx

/-- The tail of `rawSubLoan24` from the final `emitDowns` of its `addTopLoan`. -/
def rawSubTail24 (d : Nat) (L : BalancedCircuit.Layout) : Program :=
  let xs := GuardCompression.source L
  let ys := BalancedCircuit.rawTarget L
  let cs := (Q6Structural.q6Carry L).take 255
  let a := xs.getD 0 0
  let b := ys.getD 0 0
  let c := cs.getD 0 0
  Q6LifetimeResearch.move (base 760) b
      (emitDowns ((addTopLayers (xs.drop 1) (ys.drop 1) (cs.drop 1) c).take (d + 1))) ++
    [.CX L.parity b, .X b] ++ OddFullPass.P1LifeLoan.orErase a b c ++ [.CX a b, .X b] ++
    notRegister ys ++ signComplement L.sign L.y ++
    [.CX b L.parity, .CX (L.ylow.getD 0 0) L.parity, .CX L.sign L.parity,
     .X L.parity, .CX L.rmsb L.one]

theorem addTopLoan_sfx (d : Nat) (roles as bs cs : List Wire) (cin : Wire) :
    Sfx (emitDowns ((addTopLayers as bs cs cin).take (d + 1))) (addTopLoan d roles as bs cs cin) :=
  ⟨_, rfl⟩

theorem rawSubLoan24_sfx (d : Nat) (L : BalancedCircuit.Layout) : Sfx (rawSubTail24 d L) (rawSubLoan24 d L) := by
  dsimp only [rawSubLoan24, rawSubTail24]
  refine Sfx.right _ (Sfx.right _ (Sfx.right _ (Sfx.right _ (Sfx.right _ (Sfx.right _ ?_)))))
  exact Sfx.left _ (Sfx.ren _ (addTopLoan_sfx _ _ _ _ _ _))

theorem half760OddLoan24_false_sfx (d : Nat) :
    Sfx (rawSubTail24 d (Q6EndpointCell.ports base (base 2409)) ++ [.X (base 2409)]) (half760OddLoan24 d false) := by
  dsimp only [half760OddLoan24, inverseLoan24, Bool.false_eq_true, ite_false]
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Sfx.right _ (Sfx.left _ (Sfx.left _ (rawSubLoan24_sfx _ _)))

end ECDSAAdd.Entrant.W4_Q1518_LoanDefs

namespace ECDSAAdd.Entrant.AffCut380
open ECDSAAdd ECDSAAdd.Entrant Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog StairPhysicalLayout StairSiteAvoidance Stair44PointMap
open Stair44Outer StairConcreteAssembly StairPacket W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs
open W4_Q1518_ShadowBridge W4_Q1518_Assembly W4_Q1518_Late450 W4_Q1518_Late450_Stack
open ECDSAAdd.Entrant.AffSfx

/-- Tail of `halfWindowExt24 false d j active hole` (inside the loan window). -/
def hwTail (d j active hole : Nat) : Program :=
  renameProgram (Equiv.swap (packetCarryExt24 j) (Rolling1588.g j active))
      (renameProgram (Equiv.swap (base 719) (Rolling1588.s j hole))
        (rawSubTail24 d (Q6EndpointCell.ports base (base 2409)) ++ [.X (base 2409)])) ++
    [.CX (base 2409) (Rolling1588.g j active), .measureX (base 2409) [] [.Z (Rolling1588.g j active)]]

theorem halfWindowExt24_false_sfx (d j active hole : Nat) :
    Sfx (hwTail d j active hole) (halfWindowExt24 false d j active hole) := by
  unfold halfWindowExt24 ControlLoan1589.loanWindow hwTail
  exact Sfx.right _ (Sfx.left _ (Sfx.ren _ (Sfx.ren _ (half760OddLoan24_false_sfx d))))

/-- Tail of the multiply packet `basePacketExt24 false d j`. -/
def pkTail (d j : Nat) : Program :=
  hwTail d j 3 2 ++ Rolling1588.onPacket j (ParityCodec5New.twist ++ Rolling1588.ep)

theorem basePacketExt24_false_sfx (d j : Nat) : Sfx (pkTail d j) (basePacketExt24 false d j) := by
  unfold basePacketExt24 pkTail
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Sfx.right _ (Sfx.left _ ?_)
  unfold cellExt24
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Sfx.left _ (Sfx.left _ (halfWindowExt24_false_sfx d j 3 2))

/-- Tail of the row-380 group of packet 76. -/
def rowTail : Program :=
  StairLoan.rebindMany (exclusiveRoles68.drop (depth1518 102 false)) (hosts1518 102 false)
    (renameProgram (OB5.sig 511) (renameProgram (shifted (piExt24 76)) (pkTail (depth1518 102 false) 76)))

theorem rowGroup76_sfx : Sfx rowTail (rowGroupExt24 false 102 false 76 1) := by
  unfold rowGroupExt24 hostedGroupExt24 placedGroupsExt24 groupsExt24 rowTail
  simp only [PacketSequence.program, Bool.false_eq_true, ↓reduceIte, List.nil_append]
  exact Sfx.rebind _ _ (Sfx.ren _ (by unfold packetExt24; exact Sfx.ren _ (basePacketExt24_false_sfx _ _)))

theorem row380PacketsMul_sfx : Sfx (rowTail ++ signBracketPay (signPayUpTo 81)) row380PacketsMul := by
  unfold row380PacketsMul
  exact Sfx.right _ (Sfx.left _ rowGroup76_sfx)

/-! ## The multiply exit with the archive row 450 (`A`), the 410 row (`R`) and the 380 core (`C`) as parameters

`A` and `R` are holes for the other, disjoint cuts (`MuCut` cuts inside the archive row 450). -/

def cutRow380MulC (C : Program) : Program :=
  row380PacketsMul ++ unpack410BodyG0_S ++ move102To132Full ++ C ++ moveF3_380_out ++ pack380BodyG0

def exitHeadSuffixC (A R C : Program) : Program :=
  reverseLastExt24_PC ++
    cutRowHighMul_PC 22 12 490 500 98 2 ++
    cutRowHighMul_PC 32 22 480 490 96 2 ++
    cutRowHighMul_PC 47 32 465 480 93 3 ++
    cutRowHighMul_PC 62 47 450 465 90 3 ++
    A ++
    R ++
    cutRow380MulC C ++
    group75SignExt24 false

def exitFieldHostedC (A R C : Program) : Program :=
  WindowFieldParity.setup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename exitLowPrefix_Stack ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin ++
    StairSchedule.fieldRename
      (renameProgram Prefix1590.borrow (exitHeadSuffixC A R C) ++
        FourScratchWindow.unprefix ++ firstPacketQ1518 false)

theorem exitFieldHosted_Stack_eq : exitFieldHosted_Stack =
    exitFieldHostedC (archiveRow450Ext24Mul_S clean450MulLogical) cutRow410Mul_PC core380To410R_S := rfl

/-- Renaming from the 380 core's coordinates to the multiply's. -/
def Rt (P : Program) : Program :=
  kernelPlace (StairSchedule.fieldRename (renameProgram Prefix1590.borrow P))

theorem Rt_app (A B : Program) : Rt (A ++ B) = Rt A ++ Rt B := by
  simp only [Rt, kernelPlace, StairSchedule.fieldRename, StairSchedule.parityRename, renameProgram,
    List.map_append]

/-- The exit-field placement over the borrowed head suffix, as one wire map. -/
def exitG : Wire → Wire :=
  wireFn2 layout ∘ ⇑(Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host) ∘
    HostOB5.hostSwap ∘ ⇑Prefix1590.borrow

/-- `exitG` through the fast numeric form of the point placement (`StairPlaceFast.wireFn2_eqN`). -/
def exitGF : Wire → Wire := fun q =>
  StairPlaceFast.pwN (StairPlaceFast.sw 785 1813
    ((⇑(Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host) ∘ HostOB5.hostSwap ∘
      ⇑Prefix1590.borrow) q) - 16)

theorem exitG_eqF : exitG = exitGF := funext fun _ => StairPlaceFast.wireFn2_eqN _

/-- `Rt` with the fast placement: the form the kernel scans evaluate. -/
def RtF (P : Program) : Program := renameProgram exitGF P

theorem Rt_eqG (P : Program) : Rt P = renameProgram exitG P := by
  unfold Rt Stair44Outer.kernelPlace StairSchedule.fieldRename StairSchedule.parityRename
  rw [renameProgram_comp, renameProgram_comp, renameProgram_comp]
  rfl

theorem Rt_eqF (P : Program) : Rt P = RtF P := by
  rw [Rt_eqG, exitG_eqF]; rfl

/-- Window prefix before the hole, in the 380 core's coordinates. -/
def preWin : Program :=
  rowTail ++ signBracketPay (signPayUpTo 81) ++ unpack410BodyG0_S ++ move102To132Full

theorem exitFieldHostedC_ctx (A R4 H R : Program) :
    Ctx (fun x => Rt (preWin ++ H ++ [x]))
      (fun x => kernelPlace (exitFieldHostedC A R4 (H ++ [x] ++ R))) := by
  have h0 : Ctx (fun x => preWin ++ H ++ [x]) (fun x => cutRow380MulC (H ++ [x] ++ R)) := by
    obtain ⟨pre, hpre⟩ := row380PacketsMul_sfx
    refine ⟨pre, R ++ moveF3_380_out ++ pack380BodyG0, fun x => ?_⟩
    simp only [cutRow380MulC, preWin, hpre, List.append_assoc]
  have h1 : Ctx (fun x => preWin ++ H ++ [x]) (fun x => exitHeadSuffixC A R4 (H ++ [x] ++ R)) :=
    Ctx.right _ (Ctx.left _ h0)
  have h2 := Ctx.ren Prefix1590.borrow h1
  have h3 := Ctx.right (firstPacketQ1518 false) (Ctx.right FourScratchWindow.unprefix h2)
  have h4 := Ctx.ren (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host)
    (Ctx.ren HostOB5.hostSwap h3)
  have h5 := Ctx.left (WindowFieldParity.setup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename exitLowPrefix_Stack ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin) h4
  have h6 := Ctx.ren (wireFn2 layout) h5
  exact h6

/-! ## The certified point rewrite -/

/-- Wires given their own symbol at the window start (found offline; any list is sound). -/
def ws380 : List Nat :=
  [4626, 4498, 5528, 4499, 5529, 4495, 5531, 4497, 4887, 4888, 4116, 4117, 4118, 4119, 4890, 4120, 4892, 4121,
    4893, 4122, 4123, 4895, 4124, 4125, 4897, 4126, 4898, 4127, 4128, 4900, 4129, 4130, 4902, 4131, 4903, 4132,
    4133, 4905, 4134, 4135, 4907, 4136, 4908, 4137, 4138, 4910, 4139, 4140, 4912, 4141, 4913, 4142, 4143, 4915,
    4144, 4145, 4917, 4146, 4918, 4147, 4148, 4920, 4149, 4150, 4922, 4151, 4923, 4152, 4153, 4925, 4154, 4155,
    4927, 4156, 4928, 4157, 4158, 4930, 4159, 4160, 4932, 4161, 4933, 4162, 4163, 4935, 4164, 4165, 4937, 4166,
    4938, 4167, 4168, 4940, 4169, 4170, 4942, 4171, 4943, 4172, 4173, 4945, 4174, 4175, 4947, 4176, 4948, 4177,
    4178, 4950, 4179, 4180, 4952, 4181, 4953, 4182, 4183, 4955, 4184, 4185, 4957, 4186, 4958, 4187, 4188, 4960,
    4189, 4190, 4962, 4191, 4963, 4192, 4193, 4965, 4194, 4195, 4967, 4196, 4968, 4197, 4198, 4970, 4199, 4200,
    4972, 4201, 4973, 4202, 4203, 4975, 4204, 4205, 4977, 4206, 4978, 4207, 4208, 4980, 4209, 4210, 4982, 4211,
    4983, 4212, 4213, 4985, 4214, 4215, 4987, 4216, 4988, 4217, 4218, 4990, 4219, 4220, 4992, 4221, 4993, 4222,
    4223, 4995, 4224, 4225, 4997, 4226, 4998, 4227, 4228, 5000, 4229, 4230, 5002, 4231, 5003, 4232, 4233, 5005,
    4234, 4235, 5007, 4236, 5008, 4237, 4238, 5010, 4239, 4240, 5012, 4241, 5013, 4242, 4243, 5015, 4244, 4245,
    5017, 4246, 5018, 4247, 4248, 5020, 4249, 4250, 5022, 4251, 5023, 4252, 4253, 5025, 4254, 4255, 5027, 4256,
    5028, 4257, 4258, 5030, 4259, 4260, 5032, 4261, 5033, 4262, 4263, 5035, 4264, 4265, 5037, 4266, 5038, 4267,
    4268, 5040, 4269, 4270, 5042, 4271, 5043, 4272, 4273, 5045, 4274, 4275, 5047, 4276, 5048, 4277, 4278, 5050,
    4279, 4280, 5052, 4281, 5053, 4282, 4283, 5055, 4284, 4285, 5057, 4286, 5058, 4287, 4288, 5060, 4289, 4290,
    5062, 4291, 5063, 4292, 4293, 5065, 4294, 4295, 5067, 4296, 5068, 4297, 4298, 5070, 4299, 4300, 5072, 4301,
    5073, 4302, 4303, 5075, 4304, 4305, 5077, 4306, 5078, 4307, 4308, 5080, 4309, 4310, 5082, 4311, 5083, 4312,
    4313, 5085, 4314, 4315, 5087, 4316, 5088, 4317, 4318, 5090, 4319, 4320, 5092, 4321, 5093, 4322, 4323, 5095,
    4324, 4325, 5097, 4326, 5098, 4327, 4328, 5100, 4329, 4330, 5102, 4331, 5103, 4332, 4333, 5105, 4334, 4335,
    5107, 4336, 5108, 4337, 4338, 5110, 4339, 4340, 5112, 4341, 5113, 4342, 4343, 5115, 4344, 4345, 5117, 4346,
    5118, 4347, 4348, 5120, 4349, 4350, 5122, 4351, 5123, 4352, 4353, 5125, 4354, 4355, 5127, 4356, 5128, 4357,
    4358, 5130, 4359, 4360, 5132, 4361, 5133, 4362, 4363, 5135, 4364, 4365, 5137, 4366, 5138, 4367, 4368, 5140,
    4369, 4370, 5142, 4371, 5143, 4372, 4373, 5654, 4374, 4375, 5652, 4376, 5651, 4377, 4378, 5649, 4379, 4380,
    5647, 4381, 5646, 4382, 4383, 5644, 4384, 4385, 5642, 4386, 5641, 4387, 4388, 5639, 4389, 4390, 5637, 4391,
    5636, 4392, 4393, 5634, 4394, 4395, 5632, 4396, 5631, 4397, 4398, 5629, 4399, 4400, 5627, 4401, 5626, 4402,
    4403, 5624, 4404, 4405, 5622, 4406, 5621, 4407, 4408, 5619, 4409, 4410, 5617, 4411, 5616, 4412, 4413, 5614,
    4414, 4415, 5612, 4416, 5611, 4417, 4418, 5609, 4419, 4420, 5607, 4421, 5606, 4422, 4423, 5604, 4424, 4425,
    5602, 4426, 5601, 4427, 4428, 5599, 4429, 4430, 5597, 4431, 5596, 4432, 4433, 5594, 4434, 4435, 5592, 4436,
    5591, 4437, 4438, 5589, 4439, 4440, 5587, 4441, 5586, 4442, 4443, 5584, 4444, 4445, 5582, 4446, 5581, 4447,
    4448, 5579, 4449, 4450, 5577, 4451, 5576, 4452, 4453, 5574, 4454, 4455, 5572, 4456, 5571, 4457, 4458, 5569,
    4459, 4460, 5567, 4461, 5566, 4462, 4463, 5564, 4464, 4465, 5562, 4466, 5561, 4467, 4468, 5559, 4469, 4470,
    5557, 4471, 5556, 4472, 4473, 5554, 4474, 4475, 5552, 4476, 5551, 4477, 4478, 5549, 4479, 4480, 5547, 4481,
    5546, 4482, 4483, 5544, 4484, 4485, 5542, 4486, 5541, 4487, 4488, 5539, 4489, 4490, 5537, 4491, 5536, 4492,
    4493, 5534, 4494, 5532, 4496, 4500, 5527, 4501, 5526, 4502, 4503, 5524, 4504, 4505, 5522, 4506, 5521, 4507,
    4508, 5519, 4509, 4510, 5517, 4511, 5516, 4512, 4513, 5514, 4514, 4515, 5512, 4516, 5511, 4517, 4518, 5509,
    4519, 4520, 5507, 4521, 5506, 4522, 4523, 5504, 4524, 5056, 4525, 5413]

/-- Head and rest of `core380To410R_S` around the cut gate. -/
def coreHead : Program := core380To410R_S.take 2477
def coreRest : Program := core380To410R_S.drop 2478

/-- The new 380 core: gate 2,477 `CCX 425 1051 426` becomes `CX 425 426`. -/
def core380Cut : Program := coreHead ++ [.CX 425 426] ++ coreRest

theorem core380_get : core380To410R_S[2477]? = some (.CCX 425 1051 426) := by
  decide +kernel

theorem core380_split : core380To410R_S = coreHead ++ [.CCX 425 1051 426] ++ coreRest := by
  have h := List.take_append_drop 2478 core380To410R_S
  rw [List.take_add_one, core380_get] at h
  exact h.symm

theorem Rt_old : Rt [.CCX 425 1051 426] = [.CCX 4524 4894 4525] := by decide +kernel
theorem Rt_new : Rt [.CX 425 426] = [.CX 4524 4525] := by decide +kernel

/-- The window, in the multiply's coordinates. -/
def win380 : Program := Rt (preWin ++ coreHead)

set_option maxHeartbeats 0 in
/-- The kernel scan (on the fast placement): after `win380`, wire `4894` is the constant `1`. -/
theorem hit380F :
    KnownAff.hitsOK [(.CCX 4524 4894 4525, .CX 4524 4525)]
      (KnownAff.runSt (RtF (preWin ++ coreHead)) (KnownAff.initSt ws380)) = true := by
  decide +kernel

theorem hit380 :
    KnownAff.hitsOK [(.CCX 4524 4894 4525, .CX 4524 4525)] (KnownAff.runSt win380 (KnownAff.initSt ws380)) = true := by
  rw [win380, Rt_eqF]; exact hit380F

theorem win380_refinement :
    KnownBitWindowSplice.Refinement (win380 ++ [.CCX 4524 4894 4525]) (win380 ++ [.CX 4524 4525]) 1 :=
  KnownAff.refine_hits ws380 win380 [(.CCX 4524 4894 4525, .CX 4524 4525)] hit380

def mulAfterExitC (A R C : Program) (k : Nat) : Program :=
  phasePlace (renameProgram Stair44WalkMap.rest (Shadow7.exitLoadP 450 false ++ Rolling1588TickGap.forward false 451 54)) ++
  phasePlace forwardEnd ++
  kernelPlace (exitFieldHostedC A R C) ++
  phasePlace firstUnpack380Head_S ++
  phasePlace walkTrue380R_S ++
  exitX1518 k

theorem mulAfterExitC_ctx (A R4 H R : Program) (k : Nat) :
    Ctx (fun x => Rt (preWin ++ H ++ [x])) (fun x => mulAfterExitC A R4 (H ++ [x] ++ R) k) :=
  Ctx.right _ (Ctx.right _ (Ctx.right _ (Ctx.left _ (exitFieldHostedC_ctx A R4 H R))))

/-- The stock and cut multiply exits share everything outside the window and the gate. -/
theorem mulAfterExitC_window (A R4 : Program) (k : Nat) : ∃ pre post,
    mulAfterExitC A R4 core380To410R_S k = pre ++ (win380 ++ [.CCX 4524 4894 4525]) ++ post ∧
    mulAfterExitC A R4 core380Cut k = pre ++ (win380 ++ [.CX 4524 4525]) ++ post := by
  obtain ⟨pre, post, h⟩ := mulAfterExitC_ctx A R4 coreHead coreRest k
  refine ⟨pre, post, ?_, ?_⟩
  · have h' := h (.CCX 425 1051 426)
    simp only at h'
    rw [core380_split, h', Rt_app, Rt_old]; rfl
  · have h' := h (.CX 425 426)
    simp only at h'
    rw [core380Cut, h', Rt_app, Rt_new]; rfl

end ECDSAAdd.Entrant.AffCut380

/-!
# `AffCut410`: an affine known-bit Toffoli cut in the multiply's 410 row (`-1 T`)

The twin of `AffCut380` one row earlier. In `kernelPlace exitFieldHosted_Stack`, the Toffoli `CCX 4539 4894 4540`
at position 2,451 of `core410To425R_S` has control `4894` provably equal to `1`: the same carry-chain identity as
in the 380 row. The proof is an affine (XOR-linear) known-bit scan (`KnownAff`) of the 6,477-gate window that
starts at the trailing `emitDowns` of the last `addTopLoan` in the row-410 packet 82, crosses the sign bracket, the
425 unpack and the 87→102 move, and ends just before the gate. The gate becomes `CX 4539 4540`.

The 410 row is the hole `R` of `AffCut380.exitFieldHostedC`, so this cut composes with the `AffCut380` cut (hole `C`)
and the `MuCut` cuts (hole `A`). The window scan is a single `decide +kernel`, replayed in parallel with the other
cuts. Claude Mythos 5.2 (Claude Code), Dec 2026, after the `AffCut380` section of Claude Opus 5.5.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.AffCut410
open ECDSAAdd ECDSAAdd.Entrant Arithmetic Challenge RecordedQuantum MappedCompressed Secp256k1 BalancedField
open Baselines ControlledPointLayout CompressedPointDialog StairPhysicalLayout StairSiteAvoidance Stair44PointMap
open Stair44Outer StairConcreteAssembly StairPacket W4_Q1518_Walk380 W4_Q1518_OuterSquare W4_Q1518_LoanDefs
open W4_Q1518_ShadowBridge W4_Q1518_Assembly W4_Q1518_Late450 W4_Q1518_Late450_Stack
open ECDSAAdd.Entrant.AffSfx ECDSAAdd.Entrant.AffCut380

/-! ## The row-410 packet-82 tail -/

/-- Tail of the multiply packet `basePacketExt24NoEp d j`. -/
def pkTailNoEp (d j : Nat) : Program :=
  hwTail d j 3 2 ++ Rolling1588.onPacket j ParityCodec5New.twist

theorem basePacketExt24NoEp_sfx (d j : Nat) : Sfx (pkTailNoEp d j) (basePacketExt24NoEp d j) := by
  unfold basePacketExt24NoEp pkTailNoEp
  refine Sfx.right _ (Sfx.left _ ?_)
  unfold cellExt24
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact Sfx.left _ (Sfx.left _ (halfWindowExt24_false_sfx d j 3 2))

/-- Tail of the row-410 packet 82. -/
def rowTail410 : Program :=
  StairLoan.rebindMany (exclusiveRoles68.drop (depth1518 87 false)) (hosts1518 87 false)
    (renameProgram (OB5.sig 511) (renameProgram (shifted (piExt24 82)) (pkTailNoEp (depth1518 87 false) 82)))

theorem hostedPacket82_sfx :
    Sfx rowTail410 (hostedPacket24NoEp (hosts1518 87 false) (depth1518 87 false) 82) := by
  unfold hostedPacket24NoEp rowTail410
  exact Sfx.rebind _ _ (Sfx.ren _ (Sfx.ren _ (basePacketExt24NoEp_sfx _ _)))

/-! ## The 410 row with its core as a parameter -/

def cutRow410MulC (C : Program) : Program :=
  (signErasePay (signPayUpTo 84) ++
    oten87_24 83 true ++
    hostedPacket24NoEp (hosts1518 87 false) (depth1518 87 false) 82 ++
    signBracketPay (signPayUpToOpen 84 82)) ++
    unpack425BodyG0 ++ move87To102Full ++ C ++ pack410BodyG0

theorem cutRow410Mul_PC_eq : cutRow410Mul_PC = cutRow410MulC core410To425R_S := rfl

/-- Window prefix before the hole, in the 410 core's coordinates. -/
def preWin410 : Program :=
  rowTail410 ++ signBracketPay (signPayUpToOpen 84 82) ++ unpack425BodyG0 ++ move87To102Full

theorem exitFieldHostedC_ctx410 (A C H R : Program) :
    Ctx (fun x => Rt (preWin410 ++ H ++ [x]))
      (fun x => kernelPlace (exitFieldHostedC A (cutRow410MulC (H ++ [x] ++ R)) C)) := by
  have h0 : Ctx (fun x => preWin410 ++ H ++ [x]) (fun x => cutRow410MulC (H ++ [x] ++ R)) := by
    obtain ⟨pre, hpre⟩ := hostedPacket82_sfx
    refine ⟨signErasePay (signPayUpTo 84) ++ oten87_24 83 true ++ pre, R ++ pack410BodyG0, fun x => ?_⟩
    simp only [cutRow410MulC, preWin410, hpre, List.append_assoc]
  have h1 : Ctx (fun x => preWin410 ++ H ++ [x]) (fun x => exitHeadSuffixC A (cutRow410MulC (H ++ [x] ++ R)) C) :=
    Ctx.right _ (Ctx.right _ (Ctx.left _ h0))
  have h2 := Ctx.ren Prefix1590.borrow h1
  have h3 := Ctx.right (firstPacketQ1518 false) (Ctx.right FourScratchWindow.unprefix h2)
  have h4 := Ctx.ren (Equiv.swap FrontierEntry1591Field.work FrontierEntry1591Field.host)
    (Ctx.ren HostOB5.hostSwap h3)
  have h5 := Ctx.left (WindowFieldParity.setup ++ StairSchedule.hostedX ++
    StairSchedule.fieldRename exitLowPrefix_Stack ++
    setupOpen100 ++ StairSchedule.hostedX ++ WindowParityCaller.signWin) h4
  have h6 := Ctx.ren (wireFn2 layout) h5
  exact h6

/-! ## The certified point rewrite -/

/-- Wires given their own symbol at the window start (found offline; any list is sound). -/
def ws410 : List Nat :=
  [5498, 4529, 4887, 4888, 4116, 4117, 4118, 4119, 4890, 4120, 4892, 4121, 4893, 4122, 4123, 4895, 4124, 4125,
    4897, 4126, 4898, 4127, 4128, 4900, 4129, 4130, 4902, 4131, 4903, 4132, 4133, 4905, 4134, 4135, 4907, 4136,
    4908, 4137, 4138, 4910, 4139, 4140, 4912, 4141, 4913, 4142, 4143, 4915, 4144, 4145, 4917, 4146, 4918, 4147,
    4148, 4920, 4149, 4150, 4922, 4151, 4923, 4152, 4153, 4925, 4154, 4155, 4927, 4156, 4928, 4157, 4158, 4930,
    4159, 4160, 4932, 4161, 4933, 4162, 4163, 4935, 4164, 4165, 4937, 4166, 4938, 4167, 4168, 4940, 4169, 4170,
    4942, 4171, 4943, 4172, 4173, 4945, 4174, 4175, 4947, 4176, 4948, 4177, 4178, 4950, 4179, 4180, 4952, 4181,
    4953, 4182, 4183, 4955, 4184, 4185, 4957, 4186, 4958, 4187, 4188, 4960, 4189, 4190, 4962, 4191, 4963, 4192,
    4193, 4965, 4194, 4195, 4967, 4196, 4968, 4197, 4198, 4970, 4199, 4200, 4972, 4201, 4973, 4202, 4203, 4975,
    4204, 4205, 4977, 4206, 4978, 4207, 4208, 4980, 4209, 4210, 4982, 4211, 4983, 4212, 4213, 4985, 4214, 4215,
    4987, 4216, 4988, 4217, 4218, 4990, 4219, 4220, 4992, 4221, 4993, 4222, 4223, 4995, 4224, 4225, 4997, 4226,
    4998, 4227, 4228, 5000, 4229, 4230, 5002, 4231, 5003, 4232, 4233, 5005, 4234, 4235, 5007, 4236, 5008, 4237,
    4238, 5010, 4239, 4240, 5012, 4241, 5013, 4242, 4243, 5015, 4244, 4245, 5017, 4246, 5018, 4247, 4248, 5020,
    4249, 4250, 5022, 4251, 5023, 4252, 4253, 5025, 4254, 4255, 5027, 4256, 5028, 4257, 4258, 5030, 4259, 4260,
    5032, 4261, 5033, 4262, 4263, 5035, 4264, 4265, 5037, 4266, 5038, 4267, 4268, 5040, 4269, 4270, 5042, 4271,
    5043, 4272, 4273, 5045, 4274, 4275, 5047, 4276, 5048, 4277, 4278, 5050, 4279, 4280, 5052, 4281, 5053, 4282,
    4283, 5055, 4284, 4285, 5057, 4286, 5058, 4287, 4288, 5060, 4289, 4290, 5062, 4291, 5063, 4292, 4293, 5065,
    4294, 4295, 5067, 4296, 5068, 4297, 4298, 5070, 4299, 4300, 5072, 4301, 5073, 4302, 4303, 5075, 4304, 4305,
    5077, 4306, 5078, 4307, 4308, 5080, 4309, 4310, 5082, 4311, 5083, 4312, 4313, 5085, 4314, 4315, 5087, 4316,
    5088, 4317, 4318, 5090, 4319, 4320, 5092, 4321, 5093, 4322, 4323, 5095, 4324, 4325, 5097, 4326, 5098, 4327,
    4328, 5100, 4329, 4330, 5102, 4331, 5103, 4332, 4333, 5105, 4334, 4335, 5107, 4336, 5108, 4337, 4338, 5110,
    4339, 4340, 5112, 4341, 5113, 4342, 4343, 5115, 4344, 4345, 5117, 4346, 5118, 4347, 4348, 5120, 4349, 4350,
    5122, 4351, 5123, 4352, 4353, 5125, 4354, 4355, 5127, 4356, 5128, 4357, 4358, 5130, 4359, 4360, 5132, 4361,
    5133, 4362, 4363, 5135, 4364, 4365, 5137, 4366, 5138, 4367, 4368, 5140, 4369, 4370, 5142, 4371, 5143, 4372,
    4373, 5654, 4374, 4375, 5652, 4376, 5651, 4377, 4378, 5649, 4379, 4380, 5647, 4381, 5646, 4382, 4383, 5644,
    4384, 4385, 5642, 4386, 5641, 4387, 4388, 5639, 4389, 4390, 5637, 4391, 5636, 4392, 4393, 5634, 4394, 4395,
    5632, 4396, 5631, 4397, 4398, 5629, 4399, 4400, 5627, 4401, 5626, 4402, 4403, 5624, 4404, 4405, 5622, 4406,
    5621, 4407, 4408, 5619, 4409, 4410, 5617, 4411, 5616, 4412, 4413, 5614, 4414, 4415, 5612, 4416, 5611, 4417,
    4418, 5609, 4419, 4420, 5607, 4421, 5606, 4422, 4423, 5604, 4424, 4425, 5602, 4426, 5601, 4427, 4428, 5599,
    4429, 4430, 5597, 4431, 5596, 4432, 4433, 5594, 4434, 4435, 5592, 4436, 5591, 4437, 4438, 5589, 4439, 4440,
    5587, 4441, 5586, 4442, 4443, 5584, 4444, 4445, 5582, 4446, 5581, 4447, 4448, 5579, 4449, 4450, 5577, 4451,
    5576, 4452, 4453, 5574, 4454, 4455, 5572, 4456, 5571, 4457, 4458, 5569, 4459, 4460, 5567, 4461, 5566, 4462,
    4463, 5564, 4464, 4465, 5562, 4466, 5561, 4467, 4468, 5559, 4469, 4470, 5557, 4471, 5556, 4472, 4473, 5554,
    4474, 4475, 5552, 4476, 5551, 4477, 4478, 5549, 4479, 4480, 5547, 4481, 5546, 4482, 4483, 5544, 4484, 4485,
    5542, 4486, 5541, 4487, 4488, 5539, 4489, 4490, 5537, 4491, 5536, 4492, 4493, 5534, 4494, 4495, 5532, 4496,
    5531, 4497, 4498, 5529, 4499, 4500, 5527, 4501, 5526, 4502, 4503, 5524, 4504, 4505, 5522, 4506, 5521, 4507,
    4508, 5519, 4509, 4510, 5517, 4511, 5516, 4512, 4513, 5514, 4514, 4515, 5512, 4516, 5511, 4517, 4518, 5509,
    4519, 4520, 5507, 4521, 5506, 4522, 4523, 5504, 4524, 4525, 5502, 4526, 5501, 4527, 5499, 4530, 5497, 4531,
    5496, 4532, 4533, 5494, 4534, 4535, 5492, 4536, 5491, 4537, 4538, 5489, 4539, 5403, 4540, 5608]

/-- Head and rest of `core410To425R_S` around the cut gate. -/
def coreHead : Program := core410To425R_S.take 2451
def coreRest : Program := core410To425R_S.drop 2452

/-- The new 410 core: gate 2,451 `CCX 440 1051 441` becomes `CX 440 441`. -/
def core410Cut : Program := coreHead ++ [.CX 440 441] ++ coreRest

theorem core410_get : core410To425R_S[2451]? = some (.CCX 440 1051 441) := by
  decide +kernel

theorem core410_split : core410To425R_S = coreHead ++ [.CCX 440 1051 441] ++ coreRest := by
  have h := List.take_append_drop 2452 core410To425R_S
  rw [List.take_add_one, core410_get] at h
  exact h.symm

theorem Rt_old : Rt [.CCX 440 1051 441] = [.CCX 4539 4894 4540] := by decide +kernel
theorem Rt_new : Rt [.CX 440 441] = [.CX 4539 4540] := by decide +kernel

/-- The window, in the multiply's coordinates. -/
def win410 : Program := Rt (preWin410 ++ coreHead)

set_option maxHeartbeats 0 in
/-- The kernel scan (on the fast placement): after `win410`, wire `4894` is the constant `1`. -/
theorem hit410F :
    KnownAff.hitsOK [(.CCX 4539 4894 4540, .CX 4539 4540)]
      (KnownAff.runSt (RtF (preWin410 ++ coreHead)) (KnownAff.initSt ws410)) = true := by
  decide +kernel

theorem hit410 :
    KnownAff.hitsOK [(.CCX 4539 4894 4540, .CX 4539 4540)] (KnownAff.runSt win410 (KnownAff.initSt ws410)) = true := by
  rw [win410, Rt_eqF]; exact hit410F

theorem win410_refinement :
    KnownBitWindowSplice.Refinement (win410 ++ [.CCX 4539 4894 4540]) (win410 ++ [.CX 4539 4540]) 1 :=
  KnownAff.refine_hits ws410 win410 [(.CCX 4539 4894 4540, .CX 4539 4540)] hit410

theorem mulAfterExitC_ctx410 (A C H R : Program) (k : Nat) :
    Ctx (fun x => Rt (preWin410 ++ H ++ [x])) (fun x => mulAfterExitC A (cutRow410MulC (H ++ [x] ++ R)) C k) :=
  Ctx.right _ (Ctx.right _ (Ctx.right _ (Ctx.left _ (exitFieldHostedC_ctx410 A C H R))))

/-- The stock and cut multiply exits share everything outside the window and the gate. -/
theorem mulAfterExitC_window410 (A C : Program) (k : Nat) : ∃ pre post,
    mulAfterExitC A (cutRow410MulC core410To425R_S) C k = pre ++ (win410 ++ [.CCX 4539 4894 4540]) ++ post ∧
    mulAfterExitC A (cutRow410MulC core410Cut) C k = pre ++ (win410 ++ [.CX 4539 4540]) ++ post := by
  obtain ⟨pre, post, h⟩ := mulAfterExitC_ctx410 A C coreHead coreRest k
  refine ⟨pre, post, ?_, ?_⟩
  · have h' := h (.CCX 440 1051 441)
    simp only at h'
    rw [core410_split, h', Rt_app, Rt_old]; rfl
  · have h' := h (.CX 440 441)
    simp only at h'
    rw [core410Cut, h', Rt_app, Rt_new]; rfl

end ECDSAAdd.Entrant.AffCut410
