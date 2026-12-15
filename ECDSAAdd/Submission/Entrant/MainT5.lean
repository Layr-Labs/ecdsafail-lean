import ECDSAAdd.Submission.Entrant.MainT4

/-!
# `OptSquareMidCutV2` over the carry-out-cut reverse stages

The pruned middle stages `toom4MidOpt38` (`83fa3800`, bidirectional `Val`/`Env` known-bit pruning: forward
tables from the leaf facts, backward tables from the restored leaves at the end of the reverse interpolation)
re-derived for the reverse stages of `91cdda5e` (measurement-based carry-out clears in the reverse adders).
Only the forward tables `eRF_3`, `eRF_8`, `eRF_12`, `eRF_13` of the reverse interpolation change; every other
table, pool and stage literal is unchanged. The core `coreO24_Opt38 = leavesMakeOpt ++ toom4MidOpt38 ++
leavesClearOpt` gets its specification from `OptSquare.coreO24_Opt_spec_gen` (strengthened hypothesis in
`MainT4`) and its counts from `OptSquare.coreO24_Opt_static`: `42,705 - 38 = 42,667`.
-/

section
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace ECDSAAdd.Entrant.OptSquareMidCutV2

open ECDSAAdd ECDSAAdd.Arithmetic

inductive Val where
  | const (b : Bool)
  | var (w : Wire) (flip : Bool)
  deriving BEq, DecidableEq

abbrev Env := List (Wire × Val)

def Val.eval (b : BasisState) : Val → Bool
  | .const v => v
  | .var w f => b w ^^ f

def Val.tracked (trk : Wire → Bool) : Val → Bool
  | .const _ => true
  | .var r _ => trk r

def EnvHolds (e : Env) (b : BasisState) : Prop :=
  ∀ p ∈ e, b p.1 = p.2.eval b

def AllTracked (trk : Wire → Bool) (e : Env) : Prop :=
  ∀ p ∈ e, trk p.1 = true ∧ p.2.tracked trk = true

def lookupValAux : Env → Wire → Val
  | [], w => .var w false
  | (u, v) :: rest, w => if u == w then v else lookupValAux rest w

def lookupVal (trk : Wire → Bool) (e : Env) (w : Wire) : Val :=
  if trk w then lookupValAux e w else .var w false

theorem lookupValAux_sound (e : Env) (w : Wire) (b : BasisState) (h : EnvHolds e b) :
    (lookupValAux e w).eval b = b w := by
  induction e with
  | nil => simp [lookupValAux, Val.eval]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [lookupValAux]
    by_cases hu : u = w
    · subst hu; simp only [beq_self_eq_true, ↓reduceIte]; exact (h (u, v) (by simp)).symm
    · rw [beq_false_of_ne hu]; exact ih (fun q hq => h q (by simp [hq]))

theorem lookupValAux_tracked (trk : Wire → Bool) (e : Env) (w : Wire)
    (ht : AllTracked trk e) (hw : trk w = true) :
    (lookupValAux e w).tracked trk = true := by
  induction e with
  | nil => simpa [lookupValAux, Val.tracked] using hw
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [lookupValAux]
    by_cases hu : u = w
    · subst hu; simp only [beq_self_eq_true, ↓reduceIte]; exact (ht (u, v) (by simp)).2
    · rw [beq_false_of_ne hu]; exact ih (fun q hq => ht q (by simp [hq]))

theorem lookupVal_sound (trk : Wire → Bool) (e : Env) (w : Wire) (b : BasisState) (h : EnvHolds e b) :
    (lookupVal trk e w).eval b = b w := by
  unfold lookupVal
  split_ifs
  · exact lookupValAux_sound e w b h
  · simp [Val.eval]

def cleanTAux (e : Env) (t : Wire) : Env :=
  let vt := lookupValAux e t
  e.filterMap fun (u, v) =>
    if u == t then none
    else match v with
      | .const c => some (u, .const c)
      | .var r f =>
        if r == t then
          match vt with
          | .const c => some (u, .const (c ^^ f))
          | .var r' f' =>
            if r' == t || r' == u then none
            else some (u, .var r' (f' ^^ f))
        else some (u, .var r f)

def cleanT (trk : Wire → Bool) (e : Env) (t : Wire) : Env :=
  if trk t then cleanTAux e t else e

theorem cleanT_sound (trk : Wire → Bool) (e : Env) (t : Wire) (b : BasisState) (newVal : Bool)
    (ht : AllTracked trk e) (h : EnvHolds e b) :
    AllTracked trk (cleanT trk e t) ∧ EnvHolds (cleanT trk e t) (writeBit b t newVal) := by
  unfold cleanT
  by_cases htr : trk t = true
  · simp only [htr, ↓reduceIte]
    have hvt_tr := lookupValAux_tracked trk e t ht htr
    constructor
    · intro q hq
      simp only [cleanTAux, List.mem_filterMap] at hq
      rcases hq with ⟨⟨u, v⟩, hmem, hsome⟩
      have hutr := ht (u, v) hmem
      by_cases hut : u = t
      · simp [hut] at hsome
      · simp only [beq_false_of_ne hut, Bool.false_eq_true, ↓reduceIte] at hsome
        cases v with
        | const c =>
          simp only [Option.some.injEq] at hsome; subst hsome
          exact ⟨hutr.1, rfl⟩
        | var r f =>
          by_cases hrt : r = t
          · subst hrt
            simp only [beq_self_eq_true, ↓reduceIte] at hsome
            cases hlu : lookupValAux e r with
            | const c =>
              rw [hlu] at hsome; simp only [Option.some.injEq] at hsome; subst hsome
              exact ⟨hutr.1, rfl⟩
            | var r' f' =>
              rw [hlu] at hsome hvt_tr
              by_cases hbad : r' = r ∨ r' = u
              · have hbt : (r' == r || r' == u) = true := by rcases hbad with rfl | rfl <;> simp
                simp [hbt] at hsome
              · push_neg at hbad
                have hbf : (r' == r || r' == u) = false := by simp [beq_false_of_ne hbad.1, beq_false_of_ne hbad.2]
                simp only [hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome; subst hsome
                exact ⟨hutr.1, hvt_tr⟩
          · simp only [beq_false_of_ne hrt, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome; subst hsome
            exact hutr
    · intro q hq
      simp only [cleanTAux, List.mem_filterMap] at hq
      rcases hq with ⟨⟨u, v⟩, hmem, hsome⟩
      have huv : b u = v.eval b := h (u, v) hmem
      by_cases hut : u = t
      · simp [hut] at hsome
      · simp only [beq_false_of_ne hut, Bool.false_eq_true, ↓reduceIte] at hsome
        cases v with
        | const c =>
          simp only [Option.some.injEq] at hsome; subst hsome
          simpa [writeBit, Function.update_of_ne hut, Val.eval] using huv
        | var r f =>
          by_cases hrt : r = t
          · subst hrt
            simp only [beq_self_eq_true, ↓reduceIte] at hsome
            have hvt := lookupValAux_sound e r b h
            cases hlu : lookupValAux e r with
            | const c =>
              rw [hlu] at hsome hvt; simp only [Option.some.injEq] at hsome; subst hsome
              simp only [writeBit, Function.update_of_ne hut, Val.eval] at huv hvt ⊢
              rw [huv, ← hvt]
            | var r' f' =>
              rw [hlu] at hsome hvt
              by_cases hbad : r' = r ∨ r' = u
              · have hbt : (r' == r || r' == u) = true := by rcases hbad with rfl | rfl <;> simp
                simp [hbt] at hsome
              · push_neg at hbad
                have hbf : (r' == r || r' == u) = false := by simp [beq_false_of_ne hbad.1, beq_false_of_ne hbad.2]
                simp only [hbf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome; subst hsome
                simp only [writeBit, Function.update_of_ne hut, Function.update_of_ne hbad.1, Val.eval] at huv hvt ⊢
                rw [huv, ← hvt, Bool.xor_assoc]
          · simp only [beq_false_of_ne hrt, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome; subst hsome
            simpa [writeBit, Function.update_of_ne hut, Function.update_of_ne hrt, Val.eval] using huv
  · have htrf : trk t = false := by simpa using htr
    simp only [htrf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨ht, fun q hq => ?_⟩
    rcases q with ⟨u, v⟩
    have hutr := ht (u, v) hq
    have hut : u ≠ t := fun heq => by subst heq; exact absurd hutr.1 (by simp [htrf])
    have huv := h (u, v) hq
    cases v with
    | const c => simpa [writeBit, Function.update_of_ne hut, Val.eval] using huv
    | var r f =>
      have hrt : r ≠ t := fun heq => by subst heq; exact absurd hutr.2 (by simp [Val.tracked, htrf])
      simpa [writeBit, Function.update_of_ne hut, Function.update_of_ne hrt, Val.eval] using huv

def flipWireAux (e : Env) (t : Wire) : Env :=
  e.map fun (u, v) =>
    match v with
    | .const c => (u, .const (if u == t then !c else c))
    | .var r f =>
      let f1 := if u == t then !f else f
      let f2 := if r == t then !f1 else f1
      (u, .var r f2)

def flipWire (trk : Wire → Bool) (e : Env) (t : Wire) : Env :=
  if trk t then flipWireAux e t else e

theorem flipWire_sound (trk : Wire → Bool) (e : Env) (t : Wire) (b : BasisState)
    (ht : AllTracked trk e) (h : EnvHolds e b) :
    AllTracked trk (flipWire trk e t) ∧ EnvHolds (flipWire trk e t) (writeBit b t (!b t)) := by
  unfold flipWire
  by_cases htr : trk t = true
  · simp only [htr, ↓reduceIte]
    constructor
    · intro q hq
      simp only [flipWireAux, List.mem_map] at hq
      rcases hq with ⟨⟨u, v⟩, hmem, rfl⟩
      have hutr := ht (u, v) hmem
      cases v <;> exact hutr
    · intro q hq
      simp only [flipWireAux, List.mem_map] at hq
      rcases hq with ⟨⟨u, v⟩, hmem, rfl⟩
      have huv : b u = v.eval b := h (u, v) hmem
      cases v with
      | const c =>
        by_cases hut : u = t
        · subst hut
          simp only [beq_self_eq_true, ↓reduceIte, writeBit, Function.update_self, Val.eval] at huv ⊢
          rw [huv]
        · simp only [beq_false_of_ne hut, Bool.false_eq_true, ↓reduceIte, writeBit,
            Function.update_of_ne hut, Val.eval] at huv ⊢
          exact huv
      | var r f =>
        by_cases hut : u = t <;> by_cases hrt : r = t
        · subst hut; subst hrt
          simp only [beq_self_eq_true, ↓reduceIte, writeBit, Function.update_self, Val.eval] at huv ⊢
          cases f <;> simp_all
        · subst hut
          simp only [beq_self_eq_true, beq_false_of_ne hrt, Bool.false_eq_true, ↓reduceIte,
            writeBit, Function.update_self, Function.update_of_ne hrt, Val.eval] at huv ⊢
          cases hbr : b r <;> cases f <;> simp_all
        · subst hrt
          simp only [beq_false_of_ne hut, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
            writeBit, Function.update_of_ne hut, Function.update_self, Val.eval] at huv ⊢
          cases hbu : b u <;> cases f <;> simp_all
        · simp only [beq_false_of_ne hut, beq_false_of_ne hrt, Bool.false_eq_true, ↓reduceIte,
            writeBit, Function.update_of_ne hut, Function.update_of_ne hrt, Val.eval] at huv ⊢
          exact huv
  · have htrf : trk t = false := by simpa using htr
    simp only [htrf, Bool.false_eq_true, ↓reduceIte]
    refine ⟨ht, fun q hq => ?_⟩
    rcases q with ⟨u, v⟩
    have hutr := ht (u, v) hq
    have hut : u ≠ t := fun heq => by subst heq; exact absurd hutr.1 (by simp [htrf])
    have huv := h (u, v) hq
    cases v with
    | const c => simpa [writeBit, Function.update_of_ne hut, Val.eval] using huv
    | var r f =>
      have hrt : r ≠ t := fun heq => by subst heq; exact absurd hutr.2 (by simp [Val.tracked, htrf])
      simpa [writeBit, Function.update_of_ne hut, Function.update_of_ne hrt, Val.eval] using huv

def stepFwd (trk : Wire → Bool) (e : Env) : Instr → Env
  | .X t => flipWire trk e t
  | .CX c t =>
    if !trk t then e
    else if c == t then cleanT trk e t
    else
      let vc := lookupVal trk e c
      let vt := lookupVal trk e t
      match vc with
      | .const false => e
      | .const true => flipWire trk e t
      | .var rc fc =>
        let e1 := cleanT trk e t
        match vt with
        | .const ct =>
          if rc == t || !trk rc then e1
          else (t, .var rc (fc ^^ ct)) :: e1
        | .var rt ft =>
          if rc == rt then (t, .const (fc ^^ ft)) :: e1
          else e1
  | .CCX _ _ t => cleanT trk e t
  | .measureX t _ _ =>
    if trk t then (t, .const false) :: cleanTAux e t else e

theorem stepFwd_sound (trk : Wire → Bool) (e : Env) (i : Instr) (m : List Bool) (s : State)
    (ht : AllTracked trk e) (h : EnvHolds e s.basis) :
    AllTracked trk (stepFwd trk e i) ∧ EnvHolds (stepFwd trk e i) (run [i] m s).basis := by
  cases i with
  | X t =>
    simpa [stepFwd, run] using flipWire_sound trk e t s.basis ht h
  | CX c t =>
    simp only [stepFwd, run]
    by_cases htrt : trk t = true
    · simp only [htrt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hct : c = t
      · subst hct; simp only [beq_self_eq_true, ↓reduceIte]
        exact cleanT_sound trk e c s.basis (s.basis c ^^ s.basis c) ht h
      · simp only [beq_false_of_ne hct, Bool.false_eq_true, ↓reduceIte]
        have hvc := lookupVal_sound trk e c s.basis h
        have hvt := lookupVal_sound trk e t s.basis h
        cases hlc : lookupVal trk e c with
        | const bc =>
          rw [hlc] at hvc
          cases bc
          · simp only [Val.eval] at hvc
            have hupd : writeBit s.basis t (s.basis t ^^ s.basis c) = s.basis := by
              funext w; by_cases hw : w = t
              · subst hw; simp [writeBit, ← hvc]
              · simp [writeBit, Function.update_of_ne hw]
            rw [hupd]; exact ⟨ht, h⟩
          · simp only [Val.eval] at hvc
            have hupd : writeBit s.basis t (s.basis t ^^ s.basis c) = writeBit s.basis t (!s.basis t) := by
              funext w; by_cases hw : w = t
              · subst hw; simp [writeBit, ← hvc]
              · simp [writeBit, Function.update_of_ne hw]
            rw [hupd]; exact flipWire_sound trk e t s.basis ht h
        | var rc fc =>
          rw [hlc] at hvc
          obtain ⟨he1_tr, he1_h⟩ := cleanT_sound trk e t s.basis (s.basis t ^^ s.basis c) ht h
          cases hlt : lookupVal trk e t with
          | const ct =>
            rw [hlt] at hvt
            by_cases hbad : rc = t ∨ trk rc = false
            · have hbt : (rc == t || !trk rc) = true := by
                rcases hbad with rfl | h0
                · simp
                · simp [h0]
              simp only [hbt, ↓reduceIte]
              exact ⟨he1_tr, he1_h⟩
            · push_neg at hbad
              have hrc_tr : trk rc = true := by cases h0 : trk rc <;> simp_all
              have hbf : (rc == t || !trk rc) = false := by simp [beq_false_of_ne hbad.1, hrc_tr]
              simp only [hbf, Bool.false_eq_true, ↓reduceIte]
              constructor
              · intro q hq
                rcases List.mem_cons.mp hq with rfl | hq
                · exact ⟨htrt, hrc_tr⟩
                · exact he1_tr q hq
              · intro q hq
                rcases List.mem_cons.mp hq with rfl | hq
                · simp only [writeBit, Function.update_self, Function.update_of_ne hbad.1, Val.eval] at hvc hvt ⊢
                  rw [← hvt, ← hvc]
                  cases s.basis rc <;> cases fc <;> cases ct <;> rfl
                · exact he1_h q hq
          | var rt ft =>
            rw [hlt] at hvt
            by_cases hrr : rc = rt
            · subst hrr
              simp only [beq_self_eq_true, ↓reduceIte]
              constructor
              · intro q hq
                rcases List.mem_cons.mp hq with rfl | hq
                · exact ⟨htrt, rfl⟩
                · exact he1_tr q hq
              · intro q hq
                rcases List.mem_cons.mp hq with rfl | hq
                · simp only [writeBit, Function.update_self, Val.eval] at hvc hvt ⊢
                  rw [← hvt, ← hvc]
                  cases s.basis rc <;> cases fc <;> cases ft <;> rfl
                · exact he1_h q hq
            · simp only [beq_false_of_ne hrr, Bool.false_eq_true, ↓reduceIte]
              exact ⟨he1_tr, he1_h⟩
    · have htrf : trk t = false := by simpa using htrt
      simp only [htrf, Bool.not_false, ↓reduceIte]
      simpa [cleanT, htrf] using cleanT_sound trk e t s.basis (s.basis t ^^ s.basis c) ht h
  | CCX a b t =>
    simpa [stepFwd, run] using cleanT_sound trk e t s.basis (s.basis t ^^ (s.basis a && s.basis b)) ht h
  | measureX t c₀ c₁ =>
    simp only [stepFwd, run, measureAndCorrect, correct_basis]
    have hcl := cleanT_sound trk e t s.basis false ht h
    by_cases htrt : trk t = true
    · simp only [htrt, ↓reduceIte]
      simp only [cleanT, htrt, ↓reduceIte] at hcl
      refine ⟨fun q hq => ?_, fun q hq => ?_⟩
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨htrt, rfl⟩
        · exact hcl.1 q hq
      · rcases List.mem_cons.mp hq with rfl | hq
        · simp [writeBit, Val.eval]
        · exact hcl.2 q hq
    · have htrf : trk t = false := by simpa using htrt
      simp only [htrf, Bool.false_eq_true, ↓reduceIte]
      simpa [cleanT, htrf] using hcl

def stepBwd (trk : Wire → Bool) (e : Env) : Instr → Env
  | .X t => flipWire trk e t
  | .CX c t => stepFwd trk e (.CX c t)
  | .CCX _ _ t => cleanT trk e t
  | .measureX t _ _ =>
    if !trk t then e
    else
      let vt := lookupValAux e t
      let e1 := e.filterMap fun (u, v) =>
        if u == t then none
        else match v with
          | .const c => some (u, .const c)
          | .var r f => if r == t then some (u, .const f) else some (u, .var r f)
      match vt with
      | .var r f =>
        if r != t && trk r then (r, .const f) :: e1 else e1
      | .const _ => e1

theorem stepBwd_sound (trk : Wire → Bool) (e : Env) (i : Instr) (m : List Bool) (s : State)
    (ht : AllTracked trk e) (h : EnvHolds e (run [i] m s).basis) :
    AllTracked trk (stepBwd trk e i) ∧ EnvHolds (stepBwd trk e i) s.basis := by
  cases i with
  | X t =>
    have hinv : s.basis = writeBit (run [.X t] m s).basis t (!(run [.X t] m s).basis t) := by
      funext w; by_cases hw : w = t
      · subst hw; simp [run, writeBit]
      · simp [run, writeBit, Function.update_of_ne hw]
    rw [hinv]; exact flipWire_sound trk e t (run [.X t] m s).basis ht h
  | CX c t =>
    by_cases hct : c = t
    · subst hct
      by_cases htrc : trk c = true
      · simp only [stepBwd, stepFwd, htrc, Bool.not_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
        have hinv : s.basis = writeBit (run [.CX c c] m s).basis c (s.basis c) := by
          funext w; by_cases hw : w = c
          · subst hw; simp [writeBit]
          · simp [run, writeBit, Function.update_of_ne hw]
        rw [hinv]; exact cleanT_sound trk e c (run [.CX c c] m s).basis (s.basis c) ht h
      · have htrf : trk c = false := by simpa using htrc
        simp only [stepBwd, stepFwd, htrf, Bool.not_false, ↓reduceIte]
        have hinv : s.basis = writeBit (run [.CX c c] m s).basis c (s.basis c) := by
          funext w; by_cases hw : w = c
          · subst hw; simp [writeBit]
          · simp [run, writeBit, Function.update_of_ne hw]
        rw [hinv]; simpa [cleanT, htrf] using cleanT_sound trk e c (run [.CX c c] m s).basis (s.basis c) ht h
    · have hinv : s.basis = (run [.CX c t] m (run [.CX c t] m s)).basis := by
        funext w; by_cases hw : w = t
        · subst hw
          simp only [run, writeBit, Function.update_self, Function.update_of_ne hct]
          cases s.basis w <;> cases s.basis c <;> rfl
        · simp [run, writeBit, Function.update_of_ne hw]
      rw [hinv]; exact stepFwd_sound trk e (.CX c t) m (run [.CX c t] m s) ht h
  | CCX a b t =>
    have hinv : s.basis = writeBit (run [.CCX a b t] m s).basis t (s.basis t) := by
      funext w; by_cases hw : w = t
      · subst hw; simp [writeBit]
      · simp [run, writeBit, Function.update_of_ne hw]
    rw [hinv]; exact cleanT_sound trk e t (run [.CCX a b t] m s).basis (s.basis t) ht h
  | measureX t c₀ c₁ =>
    simp only [stepBwd]
    simp only [run, measureAndCorrect, correct_basis] at h
    by_cases htrt : trk t = true
    · simp only [htrt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have he1_tr : AllTracked trk (e.filterMap fun (u, v) =>
          if u == t then none
          else match v with
            | .const c => some (u, .const c)
            | .var r f => if r == t then some (u, .const f) else some (u, .var r f)) := by
        intro q hq
        simp only [List.mem_filterMap] at hq
        rcases hq with ⟨⟨u, v⟩, hmem, hsome⟩
        have hutr := ht (u, v) hmem
        by_cases hut : u = t
        · simp [hut] at hsome
        · simp only [beq_false_of_ne hut, Bool.false_eq_true, ↓reduceIte] at hsome
          cases v with
          | const c => simp only [Option.some.injEq] at hsome; subst hsome; exact ⟨hutr.1, rfl⟩
          | var r f =>
            by_cases hrt : r = t
            · subst hrt; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hsome; subst hsome
              exact ⟨hutr.1, rfl⟩
            · simp only [beq_false_of_ne hrt, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome; subst hsome
              exact hutr
      have he1 : EnvHolds (e.filterMap fun (u, v) =>
          if u == t then none
          else match v with
            | .const c => some (u, .const c)
            | .var r f => if r == t then some (u, .const f) else some (u, .var r f)) s.basis := by
        intro q hq
        simp only [List.mem_filterMap] at hq
        rcases hq with ⟨⟨u, v⟩, hmem, hsome⟩
        have huv := h (u, v) hmem
        by_cases hut : u = t
        · simp [hut] at hsome
        · simp only [beq_false_of_ne hut, Bool.false_eq_true, ↓reduceIte] at hsome
          cases v with
          | const c =>
            simp only [Option.some.injEq] at hsome; subst hsome
            simpa [writeBit, Function.update_of_ne hut, Val.eval] using huv
          | var r f =>
            by_cases hrt : r = t
            · subst hrt
              simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hsome; subst hsome
              simpa [writeBit, Function.update_of_ne hut, Function.update_self, Val.eval] using huv
            · simp only [beq_false_of_ne hrt, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hsome; subst hsome
              simpa [writeBit, Function.update_of_ne hut, Function.update_of_ne hrt, Val.eval] using huv
      have hvt := lookupValAux_sound e t (writeBit s.basis t false) h
      cases hlu : lookupValAux e t with
      | const _ => exact ⟨he1_tr, he1⟩
      | var r f =>
        rw [hlu] at hvt
        by_cases hok : r ≠ t ∧ trk r = true
        · have hcond : (r != t && trk r) = true := by simp [bne_iff_ne, hok.1, hok.2]
          simp only [hcond, ↓reduceIte]
          refine ⟨fun q hq => ?_, fun q hq => ?_⟩
          · rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨hok.2, rfl⟩
            · exact he1_tr q hq
          · rcases List.mem_cons.mp hq with rfl | hq
            · simp only [writeBit, Function.update_self, Function.update_of_ne hok.1, Val.eval] at hvt ⊢
              cases hsr : s.basis r <;> cases f <;> simp_all
            · exact he1 q hq
        · have hcond : (r != t && trk r) = false := by
            by_cases h1 : r = t
            · simp [h1]
            · have h2 : trk r = false := by cases htr : trk r <;> [rfl; exact absurd ⟨h1, htr⟩ hok]
              simp [h2]
          simp only [hcond, Bool.false_eq_true, ↓reduceIte]
          exact ⟨he1_tr, he1⟩
    · have htrf : trk t = false := by simpa using htrt
      simp only [htrf, Bool.not_false, ↓reduceIte]
      have hinv : s.basis = writeBit (writeBit s.basis t false) t (s.basis t) := by
        funext w; by_cases hw : w = t
        · subst hw; simp [writeBit]
        · simp [writeBit, Function.update_of_ne hw]
      rw [hinv]; simpa [cleanT, htrf] using cleanT_sound trk e t (writeBit s.basis t false) (s.basis t) ht h

def rewriteGate (trk : Wire → Bool) (e : Env) (checkDisj : Bool) : Instr → Option Instr × Nat
  | .CX c t =>
    if !trk c || (checkDisj && (c == t)) then (some (.CX c t), 0)
    else match lookupValAux e c with
      | .const false => (none, 0)
      | .const true => (some (.X t), 0)
      | .var _ _ => (some (.CX c t), 0)
  | .CCX a b t =>
    if (!trk a && !trk b) || (checkDisj && (a == t || b == t)) then (some (.CCX a b t), 0)
    else match lookupVal trk e a, lookupVal trk e b with
      | .const false, _ => (none, 1)
      | _, .const false => (none, 1)
      | .const true, .const true => (some (.X t), 1)
      | .const true, .var _ _ => (some (.CX b t), 1)
      | .var _ _, .const true => (some (.CX a t), 1)
      | .var wa fa, .var wb fb =>
        if wa == wb then
          if fa != fb then (none, 1) else (some (.CX a t), 1)
        else (some (.CCX a b t), 0)
  | i => (some i, 0)

def optInstrList : Option Instr → Program
  | none => []
  | some i => [i]

theorem rewriteGate_sameRun_fwd (trk : Wire → Bool) (e : Env) (i : Instr) (m : List Bool) (s : State)
    (h : EnvHolds e s.basis) :
    run (optInstrList (rewriteGate trk e false i).1) m s = run [i] m s := by
  have stateEq : ∀ {b1 b2 : BasisState}, b1 = b2 → (⟨s.phase, b1⟩ : State) = ⟨s.phase, b2⟩ :=
    fun hb => by rw [hb]
  have stateId : ∀ {b2 : BasisState}, s.basis = b2 → s = ⟨s.phase, b2⟩ := by
    intro b2 hb; cases s; simp only [State.mk.injEq, true_and]; exact hb
  cases i with
  | X t => rfl
  | measureX t c₀ c₁ => rfl
  | CX c t =>
    simp only [rewriteGate, Bool.false_and, Bool.or_false]
    by_cases htc : trk c = true
    · simp only [htc, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hvc := lookupValAux_sound e c s.basis h
      cases hlc : lookupValAux e c with
      | const bc =>
        rw [hlc] at hvc
        cases bc <;> simp only [Val.eval] at hvc <;> simp only [optInstrList, run]
        · apply stateId; funext w; by_cases hw : w = t <;> [subst hw; skip] <;> simp [writeBit, ← hvc]
        · apply stateEq; funext w; by_cases hw : w = t <;> [subst hw; skip] <;> simp [writeBit, ← hvc]
      | var _ _ => rfl
    · have htcf : trk c = false := by simpa using htc
      simp [htcf, optInstrList]
  | CCX a b t =>
    simp only [rewriteGate, Bool.false_and, Bool.or_false]
    split_ifs
    · rfl
    · have hva := lookupVal_sound trk e a s.basis h
      have hvb := lookupVal_sound trk e b s.basis h
      have hnop : (s.basis a && s.basis b) = false → run (optInstrList none) m s = run [.CCX a b t] m s := by
        intro hab; simp only [optInstrList, run, hab, Bool.xor_false]
        apply stateId; funext w; by_cases hw : w = t <;> [subst hw; skip] <;> simp [writeBit]
      have hX : (s.basis a && s.basis b) = true → run (optInstrList (some (.X t))) m s = run [.CCX a b t] m s := by
        intro hab; simp only [optInstrList, run, hab]
        apply stateEq; funext w; by_cases hw : w = t <;> [subst hw; skip] <;> simp [writeBit]
      have hCX : ∀ ctrl, s.basis ctrl = (s.basis a && s.basis b) →
          run (optInstrList (some (.CX ctrl t))) m s = run [.CCX a b t] m s := by
        intro ctrl hc; simp only [optInstrList, run, hc]
      cases hla : lookupVal trk e a with
      | const ba =>
        rw [hla] at hva
        cases ba
        · exact hnop (by simp [← hva, Val.eval])
        · cases hlb : lookupVal trk e b with
          | const bb =>
            rw [hlb] at hvb
            cases bb
            · exact hnop (by simp [← hvb, Val.eval])
            · exact hX (by simp [← hva, ← hvb, Val.eval])
          | var _ _ => exact hCX b (by simp [← hva, Val.eval])
      | var wa fa =>
        rw [hla] at hva
        cases hlb : lookupVal trk e b with
        | const bb =>
          rw [hlb] at hvb
          cases bb
          · exact hnop (by simp [← hvb, Val.eval])
          · exact hCX a (by simp [← hvb, Val.eval])
        | var wb fb =>
          rw [hlb] at hvb
          by_cases hw : wa = wb
          · subst hw
            simp only [beq_self_eq_true, ↓reduceIte]
            by_cases hf : fa = fb
            · subst hf
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              exact hCX a (by
                have heq : s.basis a = s.basis b := by rw [← hva, ← hvb]
                rw [heq]; cases s.basis b <;> rfl)
            · simp only [bne_iff_ne.mpr hf, ↓reduceIte]
              exact hnop (by
                rw [← hva, ← hvb]; simp only [Val.eval]
                cases s.basis wa <;> cases fa <;> cases fb <;> first | rfl | exact absurd rfl hf)
          · simp only [beq_false_of_ne hw, Bool.false_eq_true, ↓reduceIte]; rfl

theorem rewriteGate_sameRun_bwd (trk : Wire → Bool) (e : Env) (i : Instr) (m : List Bool) (s : State)
    (h : EnvHolds e (run [i] m s).basis) :
    run (optInstrList (rewriteGate trk e true i).1) m s = run [i] m s := by
  have stateEq : ∀ {b1 b2 : BasisState}, b1 = b2 → (⟨s.phase, b1⟩ : State) = ⟨s.phase, b2⟩ :=
    fun hb => by rw [hb]
  have stateId : ∀ {b2 : BasisState}, s.basis = b2 → s = ⟨s.phase, b2⟩ := by
    intro b2 hb; cases s; simp only [State.mk.injEq, true_and]; exact hb
  cases i with
  | X t => rfl
  | measureX t c₀ c₁ => rfl
  | CX c t =>
    simp only [rewriteGate, Bool.true_and]
    by_cases hskip : (!trk c || (c == t)) = true
    · simp [hskip, optInstrList]
    · have hsf : (!trk c || (c == t)) = false := by simpa using hskip
      have hct : c ≠ t := by
        intro heq; subst heq; simp at hsf
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      have hvc := lookupValAux_sound e c (run [.CX c t] m s).basis h
      have hcs : (run [.CX c t] m s).basis c = s.basis c := by simp [run, writeBit, Function.update_of_ne hct]
      rw [hcs] at hvc
      cases hlc : lookupValAux e c with
      | const bc =>
        rw [hlc] at hvc
        cases bc <;> simp only [Val.eval] at hvc <;> simp only [optInstrList, run]
        · apply stateId; funext w; by_cases hw : w = t <;> [subst hw; skip] <;> simp [writeBit, ← hvc]
        · apply stateEq; funext w; by_cases hw : w = t <;> [subst hw; skip] <;> simp [writeBit, ← hvc]
      | var _ _ => rfl
  | CCX a b t =>
    simp only [rewriteGate, Bool.true_and]
    by_cases hskip : ((!trk a && !trk b) || (a == t || b == t)) = true
    · simp [hskip, optInstrList]
    · have hsf : ((!trk a && !trk b) || (a == t || b == t)) = false := by simpa using hskip
      have hat : a ≠ t := by intro heq; subst heq; simp at hsf
      have hbt : b ≠ t := by intro heq; subst heq; simp at hsf
      simp only [hsf, Bool.false_eq_true, ↓reduceIte]
      have hva := lookupVal_sound trk e a (run [.CCX a b t] m s).basis h
      have hvb := lookupVal_sound trk e b (run [.CCX a b t] m s).basis h
      have has : (run [.CCX a b t] m s).basis a = s.basis a := by simp [run, writeBit, Function.update_of_ne hat]
      have hbs : (run [.CCX a b t] m s).basis b = s.basis b := by simp [run, writeBit, Function.update_of_ne hbt]
      rw [has] at hva; rw [hbs] at hvb
      have hnop : (s.basis a && s.basis b) = false → run (optInstrList none) m s = run [.CCX a b t] m s := by
        intro hab; simp only [optInstrList, run, hab, Bool.xor_false]
        apply stateId; funext w; by_cases hw : w = t <;> [subst hw; skip] <;> simp [writeBit]
      have hX : (s.basis a && s.basis b) = true → run (optInstrList (some (.X t))) m s = run [.CCX a b t] m s := by
        intro hab; simp only [optInstrList, run, hab]
        apply stateEq; funext w; by_cases hw : w = t <;> [subst hw; skip] <;> simp [writeBit]
      have hCX : ∀ ctrl, s.basis ctrl = (s.basis a && s.basis b) →
          run (optInstrList (some (.CX ctrl t))) m s = run [.CCX a b t] m s := by
        intro ctrl hc; simp only [optInstrList, run, hc]
      cases hla : lookupVal trk e a with
      | const ba =>
        rw [hla] at hva
        cases ba
        · exact hnop (by simp [← hva, Val.eval])
        · cases hlb : lookupVal trk e b with
          | const bb =>
            rw [hlb] at hvb
            cases bb
            · exact hnop (by simp [← hvb, Val.eval])
            · exact hX (by simp [← hva, ← hvb, Val.eval])
          | var _ _ => exact hCX b (by simp [← hva, Val.eval])
      | var wa fa =>
        rw [hla] at hva
        cases hlb : lookupVal trk e b with
        | const bb =>
          rw [hlb] at hvb
          cases bb
          · exact hnop (by simp [← hvb, Val.eval])
          · exact hCX a (by simp [← hvb, Val.eval])
        | var wb fb =>
          rw [hlb] at hvb
          by_cases hw : wa = wb
          · subst hw
            simp only [beq_self_eq_true, ↓reduceIte]
            by_cases hf : fa = fb
            · subst hf
              simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              exact hCX a (by
                have heq : s.basis a = s.basis b := by rw [← hva, ← hvb]
                rw [heq]; cases s.basis b <;> rfl)
            · simp only [bne_iff_ne.mpr hf, ↓reduceIte]
              exact hnop (by
                rw [← hva, ← hvb]; simp only [Val.eval]
                cases (run [.CCX a b t] m s).basis wa <;> cases fa <;> cases fb <;> first | rfl | exact absurd rfl hf)
          · simp only [beq_false_of_ne hw, Bool.false_eq_true, ↓reduceIte]; rfl

theorem rewriteGate_static (trk : Wire → Bool) (e : Env) (cd : Bool) (i : Instr) :
    let r := rewriteGate trk e cd i
    toffoliCount (optInstrList r.1) + r.2 = toffoliCount [i] ∧
    measurementCount (optInstrList r.1) = measurementCount [i] ∧
    Challenge.gateSlots (optInstrList r.1) ≤ Challenge.gateSlots [i] ∧
    wires (optInstrList r.1) ⊆ wires [i] ∧
    (GatePhysical [i] → GatePhysical (optInstrList r.1)) := by
  have hsubX : ∀ {t a b : Wire}, wires [.X t] ⊆ wires [.CCX a b t] := by
    intro t a b w hw; simp [wires, Instr.wires] at hw ⊢; exact .inr (.inr hw)
  have hsubXa : ∀ {t c : Wire}, wires [.X t] ⊆ wires [.CX c t] := by
    intro t c w hw; simp [wires, Instr.wires] at hw ⊢; exact .inr hw
  have hsubCXa : ∀ {a b t : Wire}, wires [.CX a t] ⊆ wires [.CCX a b t] := by
    intro a b t w hw; simp [wires, Instr.wires] at hw ⊢; rcases hw with rfl | rfl <;> simp
  have hsubCXb : ∀ {a b t : Wire}, wires [.CX b t] ⊆ wires [.CCX a b t] := by
    intro a b t w hw; simp [wires, Instr.wires] at hw ⊢; rcases hw with rfl | rfl <;> simp
  cases i with
  | X t => exact ⟨rfl, rfl, le_rfl, Finset.Subset.refl _, id⟩
  | measureX t c₀ c₁ => exact ⟨rfl, rfl, le_rfl, Finset.Subset.refl _, id⟩
  | CX c t =>
    simp only [rewriteGate]
    split_ifs
    · exact ⟨rfl, rfl, le_rfl, Finset.Subset.refl _, id⟩
    · cases lookupValAux e c with
      | const bc =>
        cases bc
        · exact ⟨rfl, rfl, by simp [optInstrList, Challenge.gateSlots], Finset.empty_subset _, fun _ _ h => by simp [optInstrList] at h⟩
        · exact ⟨rfl, rfl, by simp [optInstrList, Challenge.gateSlots, Challenge.instructionSlots], hsubXa, fun _ _ h => by simp [optInstrList] at h; subst h; trivial⟩
      | var _ _ => exact ⟨rfl, rfl, le_rfl, Finset.Subset.refl _, id⟩
  | CCX a b t =>
    simp only [rewriteGate]
    split_ifs
    · exact ⟨rfl, rfl, le_rfl, Finset.Subset.refl _, id⟩
    · have hnone : toffoliCount (optInstrList none) + 1 = toffoliCount [.CCX a b t] ∧
          measurementCount (optInstrList none) = measurementCount [.CCX a b t] ∧
          Challenge.gateSlots (optInstrList none) ≤ Challenge.gateSlots [.CCX a b t] ∧
          wires (optInstrList none) ⊆ wires [.CCX a b t] ∧
          (GatePhysical [.CCX a b t] → GatePhysical (optInstrList none)) :=
        ⟨rfl, rfl, by simp [optInstrList, Challenge.gateSlots], Finset.empty_subset _, fun _ _ h => by simp [optInstrList] at h⟩
      have hX : toffoliCount (optInstrList (some (.X t))) + 1 = toffoliCount [.CCX a b t] ∧
          measurementCount (optInstrList (some (.X t))) = measurementCount [.CCX a b t] ∧
          Challenge.gateSlots (optInstrList (some (.X t))) ≤ Challenge.gateSlots [.CCX a b t] ∧
          wires (optInstrList (some (.X t))) ⊆ wires [.CCX a b t] ∧
          (GatePhysical [.CCX a b t] → GatePhysical (optInstrList (some (.X t)))) :=
        ⟨rfl, rfl, by simp [optInstrList, Challenge.gateSlots, Challenge.instructionSlots], hsubX, fun _ _ h => by simp [optInstrList] at h; subst h; trivial⟩
      have hCXa : toffoliCount (optInstrList (some (.CX a t))) + 1 = toffoliCount [.CCX a b t] ∧
          measurementCount (optInstrList (some (.CX a t))) = measurementCount [.CCX a b t] ∧
          Challenge.gateSlots (optInstrList (some (.CX a t))) ≤ Challenge.gateSlots [.CCX a b t] ∧
          wires (optInstrList (some (.CX a t))) ⊆ wires [.CCX a b t] ∧
          (GatePhysical [.CCX a b t] → GatePhysical (optInstrList (some (.CX a t)))) :=
        ⟨rfl, rfl, by simp [optInstrList, Challenge.gateSlots, Challenge.instructionSlots], hsubCXa, fun hgp _ h => by
          simp [optInstrList] at h; subst h; exact (hgp (.CCX a b t) (by simp)).1⟩
      have hCXb : toffoliCount (optInstrList (some (.CX b t))) + 1 = toffoliCount [.CCX a b t] ∧
          measurementCount (optInstrList (some (.CX b t))) = measurementCount [.CCX a b t] ∧
          Challenge.gateSlots (optInstrList (some (.CX b t))) ≤ Challenge.gateSlots [.CCX a b t] ∧
          wires (optInstrList (some (.CX b t))) ⊆ wires [.CCX a b t] ∧
          (GatePhysical [.CCX a b t] → GatePhysical (optInstrList (some (.CX b t)))) :=
        ⟨rfl, rfl, by simp [optInstrList, Challenge.gateSlots, Challenge.instructionSlots], hsubCXb, fun hgp _ h => by
          simp [optInstrList] at h; subst h; exact (hgp (.CCX a b t) (by simp)).2⟩
      cases lookupVal trk e a with
      | const ba =>
        cases ba
        · exact hnone
        · cases lookupVal trk e b with
          | const bb => cases bb <;> [exact hnone; exact hX]
          | var _ _ => exact hCXb
      | var wa fa =>
        cases lookupVal trk e b with
        | const bb => cases bb <;> [exact hnone; exact hCXa]
        | var wb fb =>
          dsimp only
          split_ifs
          · exact hnone
          · exact hCXa
          · exact ⟨rfl, rfl, le_rfl, Finset.Subset.refl _, id⟩

def optFwdLoop (trk : Wire → Bool) (e : Env) (acc : Program) (saved : Nat) : Program → Program × Nat
  | [] => (acc.reverse, saved)
  | i :: rest =>
    let r := rewriteGate trk e false i
    match r.1 with
    | none => optFwdLoop trk e acc (saved + r.2) rest
    | some i' => optFwdLoop trk (stepFwd trk e i') (i' :: acc) (saved + r.2) rest

def optFwd (trk : Wire → Bool) (e : Env) (p : Program) : Program × Nat := optFwdLoop trk e [] 0 p

private def optFwdRec (trk : Wire → Bool) (e : Env) : Program → Program × Nat
  | [] => ([], 0)
  | i :: rest =>
    let r := rewriteGate trk e false i
    let e' := match r.1 with | none => e | some i' => stepFwd trk e i'
    let tail := optFwdRec trk e' rest
    (optInstrList r.1 ++ tail.1, r.2 + tail.2)

private theorem optFwdLoop_eq (trk : Wire → Bool) (p : Program) : ∀ e acc saved,
    optFwdLoop trk e acc saved p = (acc.reverse ++ (optFwdRec trk e p).1, saved + (optFwdRec trk e p).2) := by
  induction p with
  | nil => intro e acc saved; simp [optFwdLoop, optFwdRec]
  | cons i rest ih =>
    intro e acc saved
    simp only [optFwdLoop, optFwdRec]
    cases h : (rewriteGate trk e false i).1 with
    | none => dsimp only; rw [ih]; simp [optInstrList, Nat.add_assoc]
    | some i' => dsimp only; rw [ih]; simp [optInstrList, List.reverse_cons, List.append_assoc, Nat.add_assoc]

theorem optFwd_spec (trk : Wire → Bool) (e : Env) (p : Program) :
    let res := optFwd trk e p
    (∀ m s, AllTracked trk e → EnvHolds e s.basis → run res.1 m s = run p m s) ∧
    toffoliCount res.1 + res.2 = toffoliCount p ∧
    measurementCount res.1 = measurementCount p ∧
    Challenge.gateSlots res.1 ≤ Challenge.gateSlots p ∧
    wires res.1 ⊆ wires p ∧
    (GatePhysical p → GatePhysical res.1) := by
  have heq : optFwd trk e p = optFwdRec trk e p := by
    unfold optFwd; rw [optFwdLoop_eq]; simp
  rw [heq]; clear heq
  induction p generalizing e with
  | nil => exact ⟨fun _ _ _ _ => rfl, rfl, rfl, le_rfl, Finset.Subset.refl _, id⟩
  | cons i rest ih =>
    simp only [optFwdRec]
    have hst := rewriteGate_static trk e false i
    set r := rewriteGate trk e false i
    set e' := match r.1 with | none => e | some i' => stepFwd trk e i'
    obtain ⟨hrun, htc, hmc, hsl, hsub, hgp⟩ := ih e'
    have he'_sound : ∀ m s, AllTracked trk e → EnvHolds e s.basis →
        AllTracked trk e' ∧ EnvHolds e' (run [i] m s).basis := by
      intro m s ht he
      have hsr := rewriteGate_sameRun_fwd trk e i m s he
      rw [← hsr]
      cases h1 : r.1 with
      | none => simpa [e', h1, optInstrList, run] using And.intro ht he
      | some i' =>
        simp only [e', h1, optInstrList]
        exact stepFwd_sound trk e i' m s ht he
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m s ht he
      rw [run_append]
      have h1 := rewriteGate_sameRun_fwd trk e i (m.take (measurementCount (optInstrList r.1))) s he
      rw [h1, hst.2.1]
      have hsplit : run (i :: rest) m s = run rest (m.drop (measurementCount [i])) (run [i] (m.take (measurementCount [i])) s) :=
        run_append [i] rest m s
      rw [hsplit]
      obtain ⟨ht', he'⟩ := he'_sound _ _ ht he
      exact hrun _ _ ht' he'
    · have h1 := hst.1
      rw [show i :: rest = [i] ++ rest from rfl, toffoliCount_append, toffoliCount_append]; omega
    · have h1 := hst.2.1
      rw [show i :: rest = [i] ++ rest from rfl, measurementCount_append, measurementCount_append]; omega
    · have h1 := hst.2.2.1
      rw [show i :: rest = [i] ++ rest from rfl, Challenge.gateSlots_append, Challenge.gateSlots_append]; omega
    · rw [show i :: rest = [i] ++ rest from rfl, wires_append, wires_append]
      exact Finset.union_subset_union hst.2.2.2.1 hsub
    · intro hp
      rw [show i :: rest = [i] ++ rest from rfl, gatePhysical_append] at hp
      rw [gatePhysical_append]
      exact ⟨hst.2.2.2.2 hp.1, hgp hp.2⟩

def optBwdLoop (trk : Wire → Bool) (e : Env) (acc : Program) (saved : Nat) : Program → Program × Nat
  | [] => (acc, saved)
  | i :: rest =>
    let r := rewriteGate trk e true i
    match r.1 with
    | none => optBwdLoop trk e acc (saved + r.2) rest
    | some i' => optBwdLoop trk (stepBwd trk e i') (i' :: acc) (saved + r.2) rest

def optBwd (trk : Wire → Bool) (e : Env) (p : Program) : Program × Nat := optBwdLoop trk e [] 0 p.reverse

private def optBwdRec (trk : Wire → Bool) (e : Env) : Program → Program × Nat
  | [] => ([], 0)
  | i :: rest =>
    let r := rewriteGate trk e true i
    let e' := match r.1 with | none => e | some i' => stepBwd trk e i'
    let pre := optBwdRec trk e' rest
    (pre.1 ++ optInstrList r.1, pre.2 + r.2)

private theorem optBwdLoop_eq (trk : Wire → Bool) (r : Program) : ∀ e acc saved,
    optBwdLoop trk e acc saved r = ((optBwdRec trk e r).1 ++ acc, saved + (optBwdRec trk e r).2) := by
  induction r with
  | nil => intro e acc saved; simp [optBwdLoop, optBwdRec]
  | cons i rest ih =>
    intro e acc saved
    simp only [optBwdLoop, optBwdRec]
    cases h : (rewriteGate trk e true i).1 with
    | none => dsimp only; rw [ih]; simp [optInstrList]; omega
    | some i' => dsimp only; rw [ih]; simp [optInstrList, List.append_assoc]; omega

theorem optBwd_spec (trk : Wire → Bool) (e : Env) (p : Program) :
    let res := optBwd trk e p
    (∀ m s, AllTracked trk e → EnvHolds e (run p m s).basis → run res.1 m s = run p m s) ∧
    toffoliCount res.1 + res.2 = toffoliCount p ∧
    measurementCount res.1 = measurementCount p ∧
    Challenge.gateSlots res.1 ≤ Challenge.gateSlots p ∧
    wires res.1 ⊆ wires p ∧
    (GatePhysical p → GatePhysical res.1) := by
  have heq : optBwd trk e p = optBwdRec trk e p.reverse := by
    unfold optBwd; rw [optBwdLoop_eq]; simp
  rw [heq]; clear heq
  have main : ∀ r : Program, ∀ e : Env,
      let res := optBwdRec trk e r
      (∀ m s, AllTracked trk e → EnvHolds e (run r.reverse m s).basis → run res.1 m s = run r.reverse m s) ∧
      toffoliCount res.1 + res.2 = toffoliCount r.reverse ∧
      measurementCount res.1 = measurementCount r.reverse ∧
      Challenge.gateSlots res.1 ≤ Challenge.gateSlots r.reverse ∧
      wires res.1 ⊆ wires r.reverse ∧
      (GatePhysical r.reverse → GatePhysical res.1) := by
    intro r
    induction r with
    | nil => intro e; exact ⟨fun _ _ _ _ => rfl, rfl, rfl, le_rfl, Finset.Subset.refl _, id⟩
    | cons i rest ih =>
      intro e
      simp only [optBwdRec, List.reverse_cons]
      have hst := rewriteGate_static trk e true i
      set r := rewriteGate trk e true i
      set e' := match r.1 with | none => e | some i' => stepBwd trk e i'
      obtain ⟨hrun, htc, hmc, hsl, hsub, hgp⟩ := ih e'
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro m s ht hEnd
        rw [run_append] at hEnd ⊢
        set m1 := m.take (measurementCount rest.reverse)
        set m2 := m.drop (measurementCount rest.reverse)
        set s1 := run rest.reverse m1 s
        have hsr := rewriteGate_sameRun_bwd trk e i m2 s1 hEnd
        have he1 : AllTracked trk e' ∧ EnvHolds e' s1.basis := by
          cases h1 : r.1 with
          | none =>
            rw [h1, optInstrList, run] at hsr
            simpa [e', h1, ← hsr] using And.intro ht hEnd
          | some i' =>
            rw [h1, optInstrList] at hsr
            simp only [e', h1]
            rw [← hsr] at hEnd
            exact stepBwd_sound trk e i' m2 s1 ht hEnd
        rw [hmc]
        have hpre := hrun m1 s he1.1 he1.2
        rw [hpre, hsr]
        exact (run_append rest.reverse [i] m s).symm
      · have h1 := hst.1
        rw [toffoliCount_append, toffoliCount_append]; omega
      · have h1 := hst.2.1
        rw [measurementCount_append, measurementCount_append]; omega
      · have h1 := hst.2.2.1
        rw [Challenge.gateSlots_append, Challenge.gateSlots_append]; omega
      · rw [wires_append, wires_append]
        exact Finset.union_subset_union hsub hst.2.2.2.1
      · intro hp
        rw [gatePhysical_append] at hp ⊢
        exact ⟨hgp hp.1, hst.2.2.2.2 hp.2⟩
  simpa [List.reverse_reverse] using main p.reverse e

-- ===== Chunk-splitting Meta Helpers (O(chunk) kernel time, <500MB RSS!) =====

def optFwdMeta (trk : Wire → Bool) (e : Env) (saved : Nat) : Program → Env × Nat
  | [] => (e, saved)
  | i :: rest =>
    let r := rewriteGate trk e false i
    match r.1 with
    | none => optFwdMeta trk e (saved + r.2) rest
    | some i2 => optFwdMeta trk (stepFwd trk e i2) (saved + r.2) rest

theorem optFwdMeta_add (trk : Wire → Bool) (p : Program) : ∀ e s1 s2,
    optFwdMeta trk e (s1 + s2) p =
      let r := optFwdMeta trk e s2 p
      (r.1, s1 + r.2) := by
  induction p with
  | nil => intro e s1 s2; rfl
  | cons i rest ih =>
    intro e s1 s2
    simp only [optFwdMeta]
    cases (rewriteGate trk e false i).1 with
    | none => rw [Nat.add_assoc]; exact ih e s1 (s2 + (rewriteGate trk e false i).2)
    | some i2 => rw [Nat.add_assoc]; exact ih (stepFwd trk e i2) s1 (s2 + (rewriteGate trk e false i).2)

theorem optFwdMeta_append (trk : Wire → Bool) (p q : Program) : ∀ e s,
    optFwdMeta trk e s (p ++ q) =
      let r := optFwdMeta trk e s p
      optFwdMeta trk r.1 r.2 q := by
  induction p with
  | nil => intro e s; rfl
  | cons i rest ih =>
    intro e s
    simp only [List.cons_append, optFwdMeta]
    cases (rewriteGate trk e false i).1 with
    | none => exact ih e (s + (rewriteGate trk e false i).2)
    | some i2 => exact ih (stepFwd trk e i2) (s + (rewriteGate trk e false i).2)

theorem optFwd_snd_eq_meta (trk : Wire → Bool) (e : Env) (p : Program) :
    (optFwd trk e p).2 = (optFwdMeta trk e 0 p).2 := by
  have hgen : ∀ (p : Program) (e : Env) (acc : Program) (s : Nat),
      (optFwdLoop trk e acc s p).2 = (optFwdMeta trk e s p).2 := by
    intro p; induction p with
    | nil => intro e acc s; rfl
    | cons i rest ih =>
      intro e acc s
      simp only [optFwdLoop, optFwdMeta]
      cases (rewriteGate trk e false i).1 with
      | none => exact ih e acc (s + (rewriteGate trk e false i).2)
      | some i2 => exact ih (stepFwd trk e i2) (i2 :: acc) (s + (rewriteGate trk e false i).2)
  exact hgen p e [] 0

/-- Chunked forward optimizer: processes a list of chunks, verifying each chunk independently! -/
def optFwdChunks (trk : Wire → Bool) (e : Env) : List Program → Program × Env × Nat
  | [] => ([], e, 0)
  | c :: cs =>
    let r1 := optFwd trk e c
    let e1 := (optFwdMeta trk e 0 c).1
    let tail := optFwdChunks trk e1 cs
    (r1.1 ++ tail.1, tail.2.1, r1.2 + tail.2.2)

/-- Prove chunked forward pass is sound & tracks `Env` across chunks with ZERO monolithic `decide +kernel`! -/
theorem optFwd_endEnv (trk : Wire → Bool) (e : Env) (p : Program) :
    ∀ m s, AllTracked trk e → EnvHolds e s.basis →
      AllTracked trk (optFwdMeta trk e 0 p).1 ∧ EnvHolds (optFwdMeta trk e 0 p).1 (run p m s).basis := by
  have hgen : ∀ (p : Program) (e : Env) (sv : Nat) (m : List Bool) (s : State),
      AllTracked trk e → EnvHolds e s.basis →
      AllTracked trk (optFwdMeta trk e sv p).1 ∧ EnvHolds (optFwdMeta trk e sv p).1 (run p m s).basis := by
    intro p; induction p with
    | nil => intro e sv m s ht he; exact ⟨ht, he⟩
    | cons i rest ih =>
      intro e sv m s ht he
      simp only [optFwdMeta]
      have hsr := rewriteGate_sameRun_fwd trk e i (m.take (measurementCount [i])) s he
      have hsplit : run (i :: rest) m s = run rest (m.drop (measurementCount [i])) (run [i] (m.take (measurementCount [i])) s) :=
        run_append [i] rest m s
      rw [hsplit]
      cases h1 : (rewriteGate trk e false i).1 with
      | none =>
        rw [h1, optInstrList, run] at hsr
        rw [← hsr]
        exact ih e (sv + (rewriteGate trk e false i).2) _ s ht he
      | some i2 =>
        rw [h1, optInstrList] at hsr
        rw [← hsr]
        obtain ⟨ht', he'⟩ := stepFwd_sound trk e i2 (m.take (measurementCount [i])) s ht he
        exact ih (stepFwd trk e i2) (sv + (rewriteGate trk e false i).2) _ _ ht' he'
  intro m s ht he; exact hgen p e 0 m s ht he

def optBwdMetaRev (trk : Wire → Bool) (e : Env) (saved : Nat) : Program → Env × Nat
  | [] => (e, saved)
  | i :: rest =>
    let r := rewriteGate trk e true i
    match r.1 with
    | none => optBwdMetaRev trk e (saved + r.2) rest
    | some i2 => optBwdMetaRev trk (stepBwd trk e i2) (saved + r.2) rest

theorem optBwdMetaRev_add (trk : Wire → Bool) (r : Program) : ∀ e s1 s2,
    optBwdMetaRev trk e (s1 + s2) r =
      let x := optBwdMetaRev trk e s2 r
      (x.1, s1 + x.2) := by
  induction r with
  | nil => intro e s1 s2; rfl
  | cons i rest ih =>
    intro e s1 s2
    simp only [optBwdMetaRev]
    cases (rewriteGate trk e true i).1 with
    | none => rw [Nat.add_assoc]; exact ih e s1 (s2 + (rewriteGate trk e true i).2)
    | some i2 => rw [Nat.add_assoc]; exact ih (stepBwd trk e i2) s1 (s2 + (rewriteGate trk e true i).2)

theorem optBwd_snd_eq_meta (trk : Wire → Bool) (e : Env) (p : Program) :
    (optBwd trk e p).2 = (optBwdMetaRev trk e 0 p.reverse).2 := by
  have hgen : ∀ (r : Program) (e : Env) (acc : Program) (s : Nat),
      (optBwdLoop trk e acc s r).2 = (optBwdMetaRev trk e s r).2 := by
    intro r; induction r with
    | nil => intro e acc s; rfl
    | cons i rest ih =>
      intro e acc s
      simp only [optBwdLoop, optBwdMetaRev]
      cases (rewriteGate trk e true i).1 with
      | none => exact ih e acc (s + (rewriteGate trk e true i).2)
      | some i2 => exact ih (stepBwd trk e i2) (i2 :: acc) (s + (rewriteGate trk e true i).2)
  exact hgen p.reverse e [] 0

theorem optBwd_startEnv (trk : Wire → Bool) (e : Env) (p : Program) :
    ∀ m s, AllTracked trk e → EnvHolds e (run p m s).basis →
      AllTracked trk (optBwdMetaRev trk e 0 p.reverse).1 ∧
      EnvHolds (optBwdMetaRev trk e 0 p.reverse).1 s.basis := by
  have hgen : ∀ (r : Program) (e : Env) (sv : Nat) (m : List Bool) (s : State),
      AllTracked trk e → EnvHolds e (run r.reverse m s).basis →
      AllTracked trk (optBwdMetaRev trk e sv r).1 ∧ EnvHolds (optBwdMetaRev trk e sv r).1 s.basis := by
    intro r; induction r with
    | nil => intro e sv m s ht he; simpa [run] using And.intro ht he
    | cons i rest ih =>
      intro e sv m s ht hEnd
      simp only [optBwdMetaRev]
      simp only [List.reverse_cons, run_append] at hEnd
      set m1 := m.take (measurementCount rest.reverse)
      set m2 := m.drop (measurementCount rest.reverse)
      set s1 := run rest.reverse m1 s
      have hsr := rewriteGate_sameRun_bwd trk e i m2 s1 hEnd
      cases h1 : (rewriteGate trk e true i).1 with
      | none =>
        rw [h1, optInstrList, run] at hsr
        rw [← hsr] at hEnd
        exact ih e (sv + (rewriteGate trk e true i).2) m1 s ht hEnd
      | some i2 =>
        rw [h1, optInstrList] at hsr
        rw [← hsr] at hEnd
        obtain ⟨ht', he'⟩ := stepBwd_sound trk e i2 m2 s1 ht hEnd
        exact ih (stepBwd trk e i2) (sv + (rewriteGate trk e true i).2) m1 s ht' he'
  intro m s ht he
  simpa [List.reverse_reverse] using hgen p.reverse e 0 m s ht (by simpa [List.reverse_reverse] using he)

-- ===== Unified Pre/Post Refinement (`MidRefPP`) + Chunk Combinators =====

structure MidRefPP (P Q : BasisState → Prop) (orig opt : Program) (saved : Nat) : Prop where
  sameRun : ∀ m s, P s.basis → Q (run orig m s).basis → run opt m s = run orig m s
  tc      : toffoliCount opt + saved = toffoliCount orig
  mc      : measurementCount opt = measurementCount orig
  sl      : Challenge.gateSlots opt ≤ Challenge.gateSlots orig
  sub     : wires opt ⊆ wires orig
  gp      : GatePhysical orig → GatePhysical opt

theorem MidRefPP.refl (P Q : BasisState → Prop) (p : Program) : MidRefPP P Q p p 0 :=
  ⟨fun _ _ _ _ => rfl, rfl, rfl, le_rfl, Finset.Subset.refl _, id⟩

theorem MidRefPP.cast {P Q : BasisState → Prop} {p q : Program} {n m : Nat}
    (h : n = m) (hr : MidRefPP P Q p q n) : MidRefPP P Q p q m := by
  subst h; exact hr

theorem MidRefPP.weaken {P P' Q Q' : BasisState → Prop} {p q : Program} {n : Nat}
    (hP : ∀ b, P' b → P b) (hQ : ∀ b, Q' b → Q b) (hr : MidRefPP P Q p q n) :
    MidRefPP P' Q' p q n :=
  ⟨fun m s hp hq => hr.sameRun m s (hP _ hp) (hQ _ hq), hr.tc, hr.mc, hr.sl, hr.sub, hr.gp⟩

theorem MidRefPP.trans {P Q : BasisState → Prop} {p0 p1 p2 : Program} {n1 n2 : Nat}
    (h1 : MidRefPP P Q p0 p1 n1) (h2 : MidRefPP P Q p1 p2 n2) :
    MidRefPP P Q p0 p2 (n1 + n2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m s hP hQ
    have eq1 := h1.sameRun m s hP hQ
    rw [← eq1] at hQ
    exact (h2.sameRun m s hP hQ).trans eq1
  · have := h1.tc; have := h2.tc; omega
  · rw [h2.mc, h1.mc]
  · exact le_trans h2.sl h1.sl
  · exact Finset.Subset.trans h2.sub h1.sub
  · exact fun hp => h2.gp (h1.gp hp)

theorem MidRefPP.seq {P M Q : BasisState → Prop} {p1 q1 p2 q2 : Program} {n1 n2 : Nat}
    (hM : ∀ m s, P s.basis → M (run p1 m s).basis)
    (h1 : MidRefPP P (fun _ => True) p1 q1 n1)
    (h2 : MidRefPP M Q p2 q2 n2) :
    MidRefPP P Q (p1 ++ p2) (q1 ++ q2) (n1 + n2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m s hP hQ
    rw [run_append] at hQ ⊢
    rw [run_append, h1.mc, h1.sameRun _ _ hP trivial]
    exact h2.sameRun _ _ (hM _ _ hP) hQ
  · have := h1.tc; have := h2.tc; simp only [toffoliCount_append]; omega
  · simp only [measurementCount_append, h1.mc, h2.mc]
  · simp only [Challenge.gateSlots_append]; exact Nat.add_le_add h1.sl h2.sl
  · rw [wires_append, wires_append]; exact Finset.union_subset_union h1.sub h2.sub
  · intro hp; rw [gatePhysical_append] at hp ⊢; exact ⟨h1.gp hp.1, h2.gp hp.2⟩

theorem MidRefPP.seq_bwd {P M Q : BasisState → Prop} {p1 q1 p2 q2 : Program} {n1 n2 : Nat}
    (hM : ∀ m s, Q (run p2 m s).basis → M s.basis)
    (h1 : MidRefPP P M p1 q1 n1)
    (h2 : MidRefPP (fun _ => True) Q p2 q2 n2) :
    MidRefPP P Q (p1 ++ p2) (q1 ++ q2) (n1 + n2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m s hP hQ
    rw [run_append] at hQ ⊢
    have hM1 : M (run p1 (m.take (measurementCount p1)) s).basis := hM _ _ hQ
    rw [run_append, h1.mc, h1.sameRun _ _ hP hM1]
    exact h2.sameRun _ _ trivial hQ
  · have := h1.tc; have := h2.tc; simp only [toffoliCount_append]; omega
  · simp only [measurementCount_append, h1.mc, h2.mc]
  · simp only [Challenge.gateSlots_append]; exact Nat.add_le_add h1.sl h2.sl
  · rw [wires_append, wires_append]; exact Finset.union_subset_union h1.sub h2.sub
  · intro hp; rw [gatePhysical_append] at hp ⊢; exact ⟨h1.gp hp.1, h2.gp hp.2⟩

theorem MidRefPP.of_optFwd {P Q : BasisState → Prop} (trk : Wire → Bool) (e : Env) (p : Program) {n : Nat}
    (ht : AllTracked trk e) (hP : ∀ b, P b → EnvHolds e b)
    (hs : (optFwdMeta trk e 0 p).2 = n) :
    MidRefPP P Q p (optFwd trk e p).1 n := by
  obtain ⟨hrun, htc, hmc, hsl, hsub, hgp⟩ := optFwd_spec trk e p
  rw [optFwd_snd_eq_meta, hs] at htc
  exact ⟨fun m s hp _ => hrun m s ht (hP _ hp), htc, hmc, hsl, hsub, hgp⟩

theorem MidRefPP.of_optBwd {P Q : BasisState → Prop} (trk : Wire → Bool) (e : Env) (p : Program) {n : Nat}
    (ht : AllTracked trk e) (hQ : ∀ b, Q b → EnvHolds e b)
    (hs : (optBwdMetaRev trk e 0 p.reverse).2 = n) :
    MidRefPP P Q p (optBwd trk e p).1 n := by
  obtain ⟨hrun, htc, hmc, hsl, hsub, hgp⟩ := optBwd_spec trk e p
  rw [optBwd_snd_eq_meta, hs] at htc
  exact ⟨fun m s _ hq => hrun m s ht (hQ _ hq), htc, hmc, hsl, hsub, hgp⟩

theorem allTracked_of_all (trk : Wire → Bool) (e : Env)
    (h : e.all (fun p => trk p.1 && p.2.tracked trk) = true) : AllTracked trk e := by
  intro p hp
  have := List.all_eq_true.mp h p hp
  simpa [Bool.and_eq_true] using this

-- ===== Arithmetic Square Parity Helpers (for `leafEnv_holds`) =====

theorem sq_bit1 (n : Nat) : ((n * n) / 2) % 2 = 0 := by
  have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h2 with h | h <;>
  · have hq : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
    rw [hq, h]; ring_nf; omega

theorem odd_sq_mod8 (n : Nat) (ho : n % 2 = 1) : (n * n) % 8 = 1 := by
  have h4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases h4 with h | h <;>
  · have hq : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
    rw [hq, h]; ring_nf; omega

theorem sq_mod2 (n : Nat) : (n * n) % 2 = n % 2 := by
  have h2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases h2 with h | h <;>
  · have hq : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
    rw [hq, h]; ring_nf; omega

theorem natAbs_sub_parity (a c : Nat) : Int.natAbs ((a : Int) - (c : Int)) % 2 = (a + c) % 2 := by
  omega

end ECDSAAdd.Entrant.OptSquareMidCutV2

namespace ECDSAAdd.Entrant.OptSquareMidCutV2
open ECDSAAdd ECDSAAdd.Arithmetic ECDSAAdd.Entrant.W4_Toom4_Square ECDSAAdd.Entrant.W4_Toom4_Sem
open ECDSAAdd.Entrant.W4_Toom4_Sem7a ECDSAAdd.Entrant.W4_Toom4_L2

-- ===== Zero-Thunk Kernel-Fast Meta Evaluators =====

def optFwdMetaFast (trk : Wire → Bool) (e : Env) (saved : Nat) : Program → Env × Nat
  | [] => (e, saved)
  | i :: rest =>
    match i with
    | .X t => if trk t then optFwdMetaFast trk (flipWire trk e t) saved rest else optFwdMetaFast trk e saved rest
    | .measureX t _ _ => if trk t then optFwdMetaFast trk ((t, .const false) :: cleanTAux e t) saved rest else optFwdMetaFast trk e saved rest
    | .CX c t =>
      if !trk c && !trk t then optFwdMetaFast trk e saved rest
      else
        match rewriteGate trk e false (.CX c t) with
        | (none, _) => optFwdMetaFast trk e saved rest
        | (some i2, _) => optFwdMetaFast trk (stepFwd trk e i2) saved rest
    | .CCX a b t =>
      if !trk a && !trk b && !trk t then optFwdMetaFast trk e saved rest
      else
        match rewriteGate trk e false (.CCX a b t) with
        | (none, s) => optFwdMetaFast trk e (if s == 0 then saved else saved + s) rest
        | (some i2, s) => optFwdMetaFast trk (stepFwd trk e i2) (if s == 0 then saved else saved + s) rest

theorem optFwdMetaFast_eq (trk : Wire → Bool) (p : Program) :
    ∀ e s, optFwdMetaFast trk e s p = optFwdMeta trk e s p := by
  induction p with
  | nil => intro e s; rfl
  | cons i rest ih =>
    intro e s
    cases i with
    | X t =>
      simp only [optFwdMetaFast, optFwdMeta, rewriteGate, stepFwd, Nat.add_zero]
      by_cases h : trk t = true
      · simp [h, ih]
      · have hf : trk t = false := by simpa using h
        simp [hf, flipWire, ih]
    | measureX t c₀ c₁ =>
      simp only [optFwdMetaFast, optFwdMeta, rewriteGate, stepFwd, Nat.add_zero]
      by_cases h : trk t = true
      · simp [h, ih]
      · have hf : trk t = false := by simpa using h
        simp [hf, ih]
    | CX c t =>
      simp only [optFwdMetaFast, optFwdMeta]
      by_cases h : (!trk c && !trk t) = true
      · have hc : trk c = false := by simp_all
        have ht : trk t = false := by simp_all
        simp [h, rewriteGate, hc, stepFwd, ht, ih]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        have hs0 : (rewriteGate trk e false (.CX c t)).2 = 0 := by
          unfold rewriteGate; dsimp only; split_ifs <;> try rfl
          rcases lookupValAux e c with b | ⟨w, f⟩
          · cases b <;> rfl
          · rfl
        rcases hrg : rewriteGate trk e false (.CX c t) with ⟨o, sv⟩
        rw [hrg] at hs0; subst hs0
        cases o <;> simp [ih]
    | CCX a b t =>
      simp only [optFwdMetaFast, optFwdMeta]
      by_cases h : (!trk a && !trk b && !trk t) = true
      · have ha : trk a = false := by simp_all
        have hb : trk b = false := by simp_all
        have ht : trk t = false := by simp_all
        simp [h, rewriteGate, ha, hb, stepFwd, cleanT, ht, ih]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rcases hrg : rewriteGate trk e false (.CCX a b t) with ⟨o, sv⟩
        cases o <;> (cases sv <;> simp [ih])

def optBwdMetaRevFast (trk : Wire → Bool) (e : Env) (saved : Nat) : Program → Env × Nat
  | [] => (e, saved)
  | i :: rest =>
    match i with
    | .X t => if trk t then optBwdMetaRevFast trk (flipWire trk e t) saved rest else optBwdMetaRevFast trk e saved rest
    | .measureX t _ _ => if trk t then optBwdMetaRevFast trk (stepBwd trk e (.measureX t [] [])) saved rest else optBwdMetaRevFast trk e saved rest
    | .CX c t =>
      if !trk c && !trk t then optBwdMetaRevFast trk e saved rest
      else
        match rewriteGate trk e true (.CX c t) with
        | (none, _) => optBwdMetaRevFast trk e saved rest
        | (some i2, _) => optBwdMetaRevFast trk (stepBwd trk e i2) saved rest
    | .CCX a b t =>
      if !trk a && !trk b && !trk t then optBwdMetaRevFast trk e saved rest
      else
        match rewriteGate trk e true (.CCX a b t) with
        | (none, s) => optBwdMetaRevFast trk e (if s == 0 then saved else saved + s) rest
        | (some i2, s) => optBwdMetaRevFast trk (stepBwd trk e i2) (if s == 0 then saved else saved + s) rest

theorem optBwdMetaRevFast_eq (trk : Wire → Bool) (p : Program) :
    ∀ e s, optBwdMetaRevFast trk e s p = optBwdMetaRev trk e s p := by
  induction p with
  | nil => intro e s; rfl
  | cons i rest ih =>
    intro e s
    cases i with
    | X t =>
      simp only [optBwdMetaRevFast, optBwdMetaRev, rewriteGate, stepBwd, Nat.add_zero]
      by_cases h : trk t = true
      · simp [h, ih]
      · have hf : trk t = false := by simpa using h
        simp [hf, flipWire, ih]
    | measureX t c₀ c₁ =>
      simp only [optBwdMetaRevFast, optBwdMetaRev, rewriteGate, Nat.add_zero]
      by_cases h : trk t = true
      · simp [h, stepBwd, ih]
      · have hf : trk t = false := by simpa using h
        simp [hf, stepBwd, ih]
    | CX c t =>
      simp only [optBwdMetaRevFast, optBwdMetaRev]
      by_cases h : (!trk c && !trk t) = true
      · have hc : trk c = false := by simp_all
        have ht : trk t = false := by simp_all
        simp [h, rewriteGate, hc, stepBwd, stepFwd, ht, ih]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        have hs0 : (rewriteGate trk e true (.CX c t)).2 = 0 := by
          unfold rewriteGate; dsimp only; split_ifs <;> try rfl
          rcases lookupValAux e c with b | ⟨w, f⟩
          · cases b <;> rfl
          · rfl
        rcases hrg : rewriteGate trk e true (.CX c t) with ⟨o, sv⟩
        rw [hrg] at hs0; subst hs0
        cases o <;> simp [ih]
    | CCX a b t =>
      simp only [optBwdMetaRevFast, optBwdMetaRev]
      by_cases h : (!trk a && !trk b && !trk t) = true
      · have ha : trk a = false := by simp_all
        have hb : trk b = false := by simp_all
        have ht : trk t = false := by simp_all
        simp [h, rewriteGate, ha, hb, stepBwd, cleanT, ht, ih]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        rcases hrg : rewriteGate trk e true (.CCX a b t) with ⟨o, sv⟩
        cases o <;> (cases sv <;> simp [ih])

def keep4892Tgt : Instr → Bool
  | .X w => w != 4892
  | .CX _ t => t != 4892
  | .CCX _ _ t => t != 4892
  | .measureX w _ _ => w != 4892

private theorem correct_basis (cs : List Correction) (s : State) : (correct cs s).basis = s.basis := by
  induction cs generalizing s with
  | nil => rfl
  | cons c rest ih => cases c <;> simp [correct, ih]

theorem keep4892Tgt_pres (p : Program) (h : p.all keep4892Tgt = true) :
    ∀ m s, (run p m s).basis 4892 = s.basis 4892 := by
  induction p with
  | nil => intro m s; rfl
  | cons i rest ih =>
    intro m s
    simp only [List.all_cons, Bool.and_eq_true] at h
    rcases h with ⟨hi, hrest⟩
    cases i with
    | X w =>
      simp only [keep4892Tgt, bne_iff_ne] at hi
      rw [run, ih hrest]
      simp [writeBit, Function.update, Ne.symm hi]
    | CX c t =>
      simp only [keep4892Tgt, bne_iff_ne] at hi
      rw [run, ih hrest]
      simp [writeBit, Function.update, Ne.symm hi]
    | CCX a b t =>
      simp only [keep4892Tgt, bne_iff_ne] at hi
      rw [run, ih hrest]
      simp [writeBit, Function.update, Ne.symm hi]
    | measureX w c0 c1 =>
      simp only [keep4892Tgt, bne_iff_ne] at hi
      rw [run, ih hrest]
      simp [measureAndCorrect, correct_basis, writeBit, Function.update, Ne.symm hi]

theorem keep4892Tgt_bwd (p : Program) (h : p.all keep4892Tgt = true) :
    ∀ m s, EnvHolds [(4892, .const false)] (run p m s).basis → EnvHolds [(4892, .const false)] s.basis := by
  intro m s hpost q hq
  simp only [List.mem_singleton] at hq; subst hq
  have hp := hpost (4892, .const false) (by simp)
  simpa [Val.eval, keep4892Tgt_pres p h m s] using hp

theorem keep4892Tgt_fwd (p : Program) (h : p.all keep4892Tgt = true) :
    ∀ m s, EnvHolds [(4892, .const false)] s.basis → EnvHolds [(4892, .const false)] (run p m s).basis := by
  intro m s hpre q hq
  simp only [List.mem_singleton] at hq; subst hq
  have hp := hpre (4892, .const false) (by simp)
  simpa [Val.eval, keep4892Tgt_pres p h m s] using hp

-- Single-pass fused optFwdMetaFast + keep4892Tgt check (ZERO overhead on !trk29 fast path since trk29 4892 = true!)
def optFwdMetaFastK4892 (trk : Wire → Bool) (e : Env) (saved : Nat) (ok : Bool) : Program → Env × Nat × Bool
  | [] => (e, saved, ok)
  | i :: rest =>
    match i with
    | .X t =>
      if trk t then optFwdMetaFastK4892 trk (flipWire trk e t) saved (ok && (t != 4892)) rest
      else optFwdMetaFastK4892 trk e saved ok rest
    | .measureX t _ _ =>
      if trk t then optFwdMetaFastK4892 trk ((t, .const false) :: cleanTAux e t) saved (ok && (t != 4892)) rest
      else optFwdMetaFastK4892 trk e saved ok rest
    | .CX c t =>
      if !trk c && !trk t then optFwdMetaFastK4892 trk e saved ok rest
      else
        let ok' := ok && (t != 4892)
        match rewriteGate trk e false (.CX c t) with
        | (none, _) => optFwdMetaFastK4892 trk e saved ok' rest
        | (some i2, _) => optFwdMetaFastK4892 trk (stepFwd trk e i2) saved ok' rest
    | .CCX a b t =>
      if !trk a && !trk b && !trk t then optFwdMetaFastK4892 trk e saved ok rest
      else
        let ok' := ok && (t != 4892)
        match rewriteGate trk e false (.CCX a b t) with
        | (none, s) => optFwdMetaFastK4892 trk e (if s == 0 then saved else saved + s) ok' rest
        | (some i2, s) => optFwdMetaFastK4892 trk (stepFwd trk e i2) (if s == 0 then saved else saved + s) ok' rest

theorem optFwdMetaFastK4892_eq (trk : Wire → Bool) (ht4892 : trk 4892 = true) (p : Program) :
    ∀ e s ok, optFwdMetaFastK4892 trk e s ok p =
      ((optFwdMetaFast trk e s p).1, (optFwdMetaFast trk e s p).2, ok && p.all keep4892Tgt) := by
  have hne : ∀ w, trk w = false → (w != 4892) = true := by
    intro w hw
    simp only [bne_iff_ne]
    intro heq; subst heq; rw [ht4892] at hw; cases hw
  induction p with
  | nil => intro e s ok; simp [optFwdMetaFastK4892, optFwdMetaFast]
  | cons i rest ih =>
    intro e s ok
    cases i with
    | X t =>
      simp only [optFwdMetaFastK4892, optFwdMetaFast, List.all_cons, keep4892Tgt]
      by_cases h : trk t = true
      · simp [h, ih, Bool.and_assoc]
      · have hf : trk t = false := by simpa using h
        simp [hf, hne t hf, ih]
    | measureX t c0 c1 =>
      simp only [optFwdMetaFastK4892, optFwdMetaFast, List.all_cons, keep4892Tgt]
      by_cases h : trk t = true
      · simp [h, ih, Bool.and_assoc]
      · have hf : trk t = false := by simpa using h
        simp [hf, hne t hf, ih]
    | CX c t =>
      simp only [optFwdMetaFastK4892, optFwdMetaFast, List.all_cons, keep4892Tgt]
      by_cases h : (!trk c && !trk t) = true
      · have ht : trk t = false := by simp_all
        simp [h, hne t ht, ih]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        cases rewriteGate trk e false (.CX c t) with
        | mk o sv => cases o <;> simp [ih, Bool.and_assoc]
    | CCX a b t =>
      simp only [optFwdMetaFastK4892, optFwdMetaFast, List.all_cons, keep4892Tgt]
      by_cases h : (!trk a && !trk b && !trk t) = true
      · have ht : trk t = false := by simp_all
        simp [h, hne t ht, ih]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        cases rewriteGate trk e false (.CCX a b t) with
        | mk o sv => cases o <;> simp [ih, Bool.and_assoc]

def zEnv (ws : List Wire) : Env := ws.map (fun w => (w, .const false))

theorem zEnv_holds (ws : List Wire) (b : BasisState) (h : AllZero ws b) : EnvHolds (zEnv ws) b := by
  intro p hp
  simp only [zEnv, List.mem_map] at hp
  rcases hp with ⟨w, hw, rfl⟩
  exact h w hw

def filtEnv (trk : Wire → Bool) (e : Env) : Env :=
  e.filter (fun p => trk p.1 && p.2.tracked trk)

theorem filtEnv_holds (trk : Wire → Bool) (e : Env) (b : BasisState) (h : EnvHolds e b) :
    EnvHolds (filtEnv trk e) b := fun q hq => h q (List.mem_of_mem_filter hq)

theorem regBit_eq (r : List Wire) (b : BasisState) (i : Nat) (hi : i < r.length) :
    b ((r.drop i).headD 0) = decide ((regValue r b / 2 ^ i) % 2 = 1) := by
  have h1 := W4_Toom4_Sem.regValue_getElem_eq r i hi b
  have hpos : 0 < (r.drop i).length := by simp; omega
  have heq : (r.drop i).headD 0 = r[i] := by
    cases hd : r.drop i with
    | nil => simp [hd] at hpos
    | cons a l =>
      have : (r.drop i)[0] = a := by simp [hd]
      simpa [List.getElem_drop] using this.symm
  rw [heq]; exact h1

def leafEnv (y3_0 : Wire) (L : LeafRegs) (pool : Pool) : Env :=
  let r1_0 := L.r1.headD 0; let r1_1 := (L.r1.drop 1).headD 0
  let r2_0 := L.r2.headD 0; let r2_1 := (L.r2.drop 1).headD 0
  let r3_0 := L.r3.headD 0; let r3_1 := (L.r3.drop 1).headD 0; let r3_2 := (L.r3.drop 2).headD 0
  let r4_0 := L.r4.headD 0; let r4_1 := (L.r4.drop 1).headD 0; let r4_2 := (L.r4.drop 2).headD 0
  let r5_0 := L.r5.headD 0; let r5_1 := (L.r5.drop 1).headD 0
  [(r1_1, .const false),
   (r2_1, .const false),
   (r2_0, .var r1_0 false),
   (r3_0, .const true),
   (r3_1, .const false),
   (r3_2, .const false),
   (r4_0, .const true),
   (r4_1, .const false),
   (r4_2, .const false),
   (r5_0, .var y3_0 false),
   (r5_1, .const false)] ++ zEnv pool

theorem leafEnv_holds (y3_0 : Wire) (L : LeafRegs) (pool : Pool)
    (y0r y1 y2 y3 : Nat) (b : BasisState)
    (hLen : W4_Toom4_Sem7a.LeafRegsLen L)
    (hy3 : (b y3_0).toNat = y3 % 2)
    (hLv : LeafValues y0r y1 y2 y3 L b)
    (hPool : AllZero pool b) :
    EnvHolds (leafEnv y3_0 L pool) b := by
  have hy3b : b y3_0 = decide (y3 % 2 = 1) := by
    cases hbv : b y3_0 <;> simp [hbv] at hy3 ⊢ <;> omega
  obtain ⟨_, hr1l, hr2l, hr3l, hr4l, hr5l, _⟩ := hLen
  obtain ⟨_, hr1, hr2, hr3, hr4, hr5, _⟩ := hLv
  intro q hq
  simp only [leafEnv, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hzp
  · simp only [Val.eval]
    rw [regBit_eq L.r1 b 1 (by omega), hr1]; simp [sq_bit1]
  · simp only [Val.eval]
    rw [regBit_eq L.r2 b 1 (by omega), hr2]; simp [sq_bit1]
  · simp only [Val.eval, Bool.xor_false]
    have h1 := regBit_eq L.r1 b 0 (by omega)
    have h2 := regBit_eq L.r2 b 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h1 h2
    rw [h2, h1, hr1, hr2, sq_mod2, sq_mod2, natAbs_sub_parity]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  · simp only [Val.eval]
    have h := regBit_eq L.r3 b 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h
    rw [h, hr3]
    have hm := odd_sq_mod8 (2 * y0r + 1 + 2 * y1 + 4 * y2 + 8 * y3) (by omega)
    exact decide_eq_true (by omega)
  · simp only [Val.eval]
    rw [regBit_eq L.r3 b 1 (by omega), hr3]; simp [sq_bit1]
  · simp only [Val.eval]
    rw [regBit_eq L.r3 b 2 (by omega), hr3]
    have hm := odd_sq_mod8 (2 * y0r + 1 + 2 * y1 + 4 * y2 + 8 * y3) (by omega)
    exact decide_eq_false (by omega)
  · simp only [Val.eval]
    have h := regBit_eq L.r4 b 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h
    rw [h, hr4]
    have hm := odd_sq_mod8 (Int.natAbs (((2 * y0r + 1 + 4 * y2 : Nat) : Int) - 2 * ((y1 + 4 * y3 : Nat) : Int))) (by omega)
    exact decide_eq_true (by omega)
  · simp only [Val.eval]
    rw [regBit_eq L.r4 b 1 (by omega), hr4]; simp [sq_bit1]
  · simp only [Val.eval]
    rw [regBit_eq L.r4 b 2 (by omega), hr4]
    have hm := odd_sq_mod8 (Int.natAbs (((2 * y0r + 1 + 4 * y2 : Nat) : Int) - 2 * ((y1 + 4 * y3 : Nat) : Int))) (by omega)
    exact decide_eq_false (by omega)
  · simp only [Val.eval, Bool.xor_false]
    have h := regBit_eq L.r5 b 0 (by omega)
    simp only [List.drop_zero, Nat.pow_zero, Nat.div_one] at h
    rw [h, hr5, sq_mod2, hy3b]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  · simp only [Val.eval]
    rw [regBit_eq L.r5 b 1 (by omega), hr5]; simp [sq_bit1]
  · exact zEnv_holds pool b hPool q hzp

private def mask29Shift : Nat := 498083065454874812226914767677745742739968318901036217105544733072835095355606476061800775671140009493679838159927324486115536240705106781865279261606565524156076413265306206641819523351113605185400159076013601735990516128256074608343507762686287230840758238583447580992198767681647009008821044498500701442004312006976758302781045289685459165884016307360481782959479649365313819377511268454267414530127673462020044083954737
def trk29 (w : Wire) : Bool := w == 450 || (4251 ≤ w && Nat.testBit mask29Shift (w - 4251))
def trkFF1 (w : Wire) : Bool := w == 5652
def trk4892 (w : Wire) : Bool := w == 4892

-- LawfulBEq Val so `==` on `Env × Nat` reduces cleanly to `=`
private theorem val_beq_iff (a b : Val) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp [BEq.beq, instBEqVal.beq]

instance : LawfulBEq Val where
  eq_of_beq h := (val_beq_iff _ _).mp h
  rfl {a} := (val_beq_iff a a).mpr rfl

-- Strict match-based checkers so Lean's kernel reduces each op / builder ONCE (zero let-zeta duplication)!
private def checkFwdOp {K : Type} [DecidableEq K] (trk : Wire → Bool) (eIn eOut : Env) (s : Nat)
    (kExp : K) (pExp : Pool) (r : Program × K × Pool) : Bool :=
  match r with
  | (pr, k, p) => decide (k = kExp) && p == pExp && optFwdMetaFast trk eIn 0 pr == (eOut, s)

private theorem of_checkFwdOp {K : Type} [DecidableEq K] {trk : Wire → Bool} {eIn eOut : Env} {s : Nat}
    {kExp : K} {pExp : Pool} {r : Program × K × Pool}
    (h : checkFwdOp trk eIn eOut s kExp pExp r = true) :
    r.2 = (kExp, pExp) ∧ optFwdMetaFast trk eIn 0 r.1 = (eOut, s) := by
  rcases r with ⟨pr, k, p⟩
  simp only [checkFwdOp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨by rw [h.1.1, h.1.2], h.2⟩

private def checkFwdOpX {K : Type} [DecidableEq K] (trk : Wire → Bool) (xw : Wire) (eIn eOut : Env) (s : Nat)
    (kExp : K) (pExp : Pool) (r : Program × K × Pool) : Bool :=
  match r with
  | (pr, k, p) => decide (k = kExp) && p == pExp && optFwdMetaFast trk eIn 0 ([Instr.X xw] ++ pr ++ [Instr.X xw]) == (eOut, s)

private theorem of_checkFwdOpX {K : Type} [DecidableEq K] {trk : Wire → Bool} {xw : Wire} {eIn eOut : Env} {s : Nat}
    {kExp : K} {pExp : Pool} {r : Program × K × Pool}
    (h : checkFwdOpX trk xw eIn eOut s kExp pExp r = true) :
    r.2 = (kExp, pExp) ∧ optFwdMetaFast trk eIn 0 ([Instr.X xw] ++ r.1 ++ [Instr.X xw]) = (eOut, s) := by
  rcases r with ⟨pr, k, p⟩
  simp only [checkFwdOpX, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨by rw [h.1.1, h.1.2], h.2⟩

private def checkFwdOpSnd {K : Type} [DecidableEq K] (trk : Wire → Bool) (eIn : Env) (s : Nat)
    (kExp : K) (pExp : Pool) (r : Program × K × Pool) : Bool :=
  match r with
  | (pr, k, p) => decide (k = kExp) && p == pExp && (optFwdMetaFast trk eIn 0 pr).2 == s

private theorem of_checkFwdOpSnd {K : Type} [DecidableEq K] {trk : Wire → Bool} {eIn : Env} {s : Nat}
    {kExp : K} {pExp : Pool} {r : Program × K × Pool}
    (h : checkFwdOpSnd trk eIn s kExp pExp r = true) :
    r.2 = (kExp, pExp) ∧ (optFwdMetaFast trk eIn 0 r.1).2 = s := by
  rcases r with ⟨pr, k, p⟩
  simp only [checkFwdOpSnd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨by rw [h.1.1, h.1.2], h.2⟩

private def checkFwdOpXSnd {K : Type} [DecidableEq K] (trk : Wire → Bool) (xw : Wire) (eIn : Env) (s : Nat)
    (kExp : K) (pExp : Pool) (r : Program × K × Pool) : Bool :=
  match r with
  | (pr, k, p) => decide (k = kExp) && p == pExp && (optFwdMetaFast trk eIn 0 ([Instr.X xw] ++ pr)).2 == s

private theorem of_checkFwdOpXSnd {K : Type} [DecidableEq K] {trk : Wire → Bool} {xw : Wire} {eIn : Env} {s : Nat}
    {kExp : K} {pExp : Pool} {r : Program × K × Pool}
    (h : checkFwdOpXSnd trk xw eIn s kExp pExp r = true) :
    r.2 = (kExp, pExp) ∧ (optFwdMetaFast trk eIn 0 ([Instr.X xw] ++ r.1)).2 = s := by
  rcases r with ⟨pr, k, p⟩
  simp only [checkFwdOpXSnd, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨by rw [h.1.1, h.1.2], h.2⟩

private theorem h_trk29_4892 : trk29 4892 = true := by decide +kernel

private def checkRevOp13K (trkF : Wire → Bool) (eIn eOut : Env) (sF : Nat)
    (pExp : Pool) (r : Program × Pool) : Bool :=
  match r with
  | (pr, p) => p == pExp && optFwdMetaFastK4892 trkF eIn 0 true pr == (eOut, sF, true)

private theorem of_checkRevOp13K {eIn eOut : Env} {sF : Nat}
    {pExp : Pool} {r : Program × Pool}
    (h : checkRevOp13K trk29 eIn eOut sF pExp r = true) :
    r.2 = pExp ∧
    optFwdMetaFast trk29 eIn 0 r.1 = (eOut, sF) ∧
    r.1.all keep4892Tgt = true := by
  rcases r with ⟨pr, p⟩
  simp only [checkRevOp13K, Bool.and_eq_true, beq_iff_eq] at h
  rw [optFwdMetaFastK4892_eq trk29 h_trk29_4892 pr eIn 0 true] at h
  rcases h with ⟨hp, hfst⟩
  simp only [Bool.true_and, Prod.mk.injEq] at hfst
  refine ⟨hp, ?_, hfst.2.2⟩
  exact Prod.ext hfst.1 hfst.2.1

private def checkRevOp13KX (trkF : Wire → Bool) (xw : Wire) (eIn eOut : Env) (sF : Nat)
    (pExp : Pool) (r : Program × Pool) : Bool :=
  match r with
  | (pr, p) =>
    p == pExp && optFwdMetaFastK4892 trkF eIn 0 true ([Instr.X xw] ++ pr ++ [Instr.X xw]) == (eOut, sF, true)

private theorem of_checkRevOp13KX {xw : Wire} {eIn eOut : Env} {sF : Nat}
    {pExp : Pool} {r : Program × Pool}
    (h : checkRevOp13KX trk29 xw eIn eOut sF pExp r = true) :
    r.2 = pExp ∧
    optFwdMetaFast trk29 eIn 0 ([Instr.X xw] ++ r.1 ++ [Instr.X xw]) = (eOut, sF) ∧
    ([Instr.X xw] ++ r.1 ++ [Instr.X xw]).all keep4892Tgt = true := by
  rcases r with ⟨pr, p⟩
  simp only [checkRevOp13KX, Bool.and_eq_true, beq_iff_eq] at h
  rw [optFwdMetaFastK4892_eq trk29 h_trk29_4892 _ eIn 0 true] at h
  rcases h with ⟨hp, hfst⟩
  simp only [Bool.true_and, Prod.mk.injEq] at hfst
  refine ⟨hp, ?_, hfst.2.2⟩
  exact Prod.ext hfst.1 hfst.2.1

private def checkFwdOpK4892 {K : Type} [DecidableEq K]
    (kExp : K) (pExp : Pool) (r : Program × K × Pool) : Bool :=
  match r with
  | (pr, k, p) => decide (k = kExp) && p == pExp && pr.all keep4892Tgt

private theorem of_checkFwdOpK4892 {K : Type} [DecidableEq K]
    {kExp : K} {pExp : Pool} {r : Program × K × Pool}
    (h : checkFwdOpK4892 kExp pExp r = true) :
    r.2 = (kExp, pExp) ∧ r.1.all keep4892Tgt = true := by
  rcases r with ⟨pr, k, p⟩
  simp only [checkFwdOpK4892, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact ⟨by rw [h.1.1, h.1.2], h.2⟩

private def checkRevOpK4892 (pExp : Pool) (r : Program × Pool) : Bool :=
  match r with
  | (pr, p) => p == pExp && pr.all keep4892Tgt

private theorem of_checkRevOpK4892 {pExp : Pool} {r : Program × Pool}
    (h : checkRevOpK4892 pExp r = true) :
    r.2 = pExp ∧ r.1.all keep4892Tgt = true := by
  rcases r with ⟨pr, p⟩
  simp only [checkRevOpK4892, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, h.2⟩

private def checkRevOp13 (trkF : Wire → Bool) (eIn eOut : Env) (sF sB : Nat)
    (pExp : Pool) (r : Program × Pool) : Bool :=
  match r with
  | (pr, p) =>
    p == pExp &&
    optFwdMetaFast trkF eIn 0 pr == (eOut, sF) &&
    optBwdMetaRevFast trk4892 [(4892, .const false)] 0 pr.reverse == ([(4892, .const false)], sB)

private theorem of_checkRevOp13 {trkF : Wire → Bool} {eIn eOut : Env} {sF sB : Nat}
    {pExp : Pool} {r : Program × Pool}
    (h : checkRevOp13 trkF eIn eOut sF sB pExp r = true) :
    r.2 = pExp ∧
    optFwdMetaFast trkF eIn 0 r.1 = (eOut, sF) ∧
    optBwdMetaRevFast trk4892 [(4892, .const false)] 0 r.1.reverse = ([(4892, .const false)], sB) := by
  rcases r with ⟨pr, p⟩
  simp only [checkRevOp13, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private def checkRevOp13X (trkF : Wire → Bool) (xw : Wire) (eIn eOut : Env) (sF sB : Nat)
    (pExp : Pool) (r : Program × Pool) : Bool :=
  match r with
  | (pr, p) =>
    let q : Program := [Instr.X xw] ++ pr ++ [Instr.X xw]
    p == pExp &&
    optFwdMetaFast trkF eIn 0 q == (eOut, sF) &&
    optBwdMetaRevFast trk4892 [(4892, .const false)] 0 q.reverse == ([(4892, .const false)], sB)

private theorem of_checkRevOp13X {trkF : Wire → Bool} {xw : Wire} {eIn eOut : Env} {sF sB : Nat}
    {pExp : Pool} {r : Program × Pool}
    (h : checkRevOp13X trkF xw eIn eOut sF sB pExp r = true) :
    r.2 = pExp ∧
    optFwdMetaFast trkF eIn 0 ([Instr.X xw] ++ r.1 ++ [Instr.X xw]) = (eOut, sF) ∧
    optBwdMetaRevFast trk4892 [(4892, .const false)] 0 ([Instr.X xw] ++ r.1 ++ [Instr.X xw]).reverse = ([(4892, .const false)], sB) := by
  rcases r with ⟨pr, p⟩
  simp only [checkRevOp13X, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private def checkRevOpBwd (trk : Wire → Bool) (ePost ePre : Env) (sB : Nat)
    (pExp : Pool) (r : Program × Pool) : Bool :=
  match r with
  | (pr, p) => p == pExp && optBwdMetaRevFast trk ePost 0 pr.reverse == (ePre, sB)

private theorem of_checkRevOpBwd {trk : Wire → Bool} {ePost ePre : Env} {sB : Nat}
    {pExp : Pool} {r : Program × Pool}
    (h : checkRevOpBwd trk ePost ePre sB pExp r = true) :
    r.2 = pExp ∧ optBwdMetaRevFast trk ePost 0 r.1.reverse = (ePre, sB) := by
  rcases r with ⟨pr, p⟩
  simp only [checkRevOpBwd, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, h.2⟩

private def checkRevOpBwdX (trk : Wire → Bool) (xw : Wire) (ePost ePre : Env) (sB : Nat)
    (pExp : Pool) (r : Program × Pool) : Bool :=
  match r with
  | (pr, p) => p == pExp && optBwdMetaRevFast trk ePost 0 ([Instr.X xw] ++ pr ++ [Instr.X xw]).reverse == (ePre, sB)

private theorem of_checkRevOpBwdX {trk : Wire → Bool} {xw : Wire} {ePost ePre : Env} {sB : Nat}
    {pExp : Pool} {r : Program × Pool}
    (h : checkRevOpBwdX trk xw ePost ePre sB pExp r = true) :
    r.2 = pExp ∧ optBwdMetaRevFast trk ePost 0 ([Instr.X xw] ++ r.1 ++ [Instr.X xw]).reverse = (ePre, sB) := by
  rcases r with ⟨pr, p⟩
  simp only [checkRevOpBwdX, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, h.2⟩

private def checkRevOpBwdSnd (trk : Wire → Bool) (ePost : Env) (sB : Nat)
    (pExp : Pool) (r : Program × Pool) : Bool :=
  match r with
  | (pr, p) => p == pExp && (optBwdMetaRevFast trk ePost 0 pr.reverse).2 == sB

private theorem of_checkRevOpBwdSnd {trk : Wire → Bool} {ePost : Env} {sB : Nat}
    {pExp : Pool} {r : Program × Pool}
    (h : checkRevOpBwdSnd trk ePost sB pExp r = true) :
    r.2 = pExp ∧ (optBwdMetaRevFast trk ePost 0 r.1.reverse).2 = sB := by
  rcases r with ⟨pr, p⟩
  simp only [checkRevOpBwdSnd, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1, h.2⟩

private def lFast : LeafRegs := ⟨[4180, 4115, 4263, 4264, 4265, 4183, 4266, 4182, 4267, 4181, 4268, 4247, 4269, 4248, 4270, 4249, 4271, 4250, 4272, 4472, 4273, 4477, 4274, 4473, 4275, 4476, 4276, 4474, 4277, 4475, 4278, 4246, 4279, 4311, 4280, 4310, 4281, 4309, 4282, 4308, 4283, 4307, 4284, 4306, 4285, 4305, 4286, 4304, 4287, 4303, 4288, 4302, 4289, 4301, 4290, 4300, 4291, 4299, 4292, 4298, 4293, 4297, 4294, 4296, 4295, 5636, 5635, 5634, 5633, 5632, 5631, 5630, 5629, 5628, 5627, 5626, 5625, 5624, 5623, 5622, 5621, 5620, 5619, 5618, 5617, 5616, 5615, 5614, 5613, 5612, 5611, 5610, 5609, 5608, 5607, 5606, 5605, 5604, 5603, 5602, 5601, 5600, 5599, 5598, 5597, 5596, 5595, 5594, 5593, 5592, 5591, 5590, 5555, 5556, 5554, 5557, 5553, 5558, 5552, 5559, 5551, 5560, 5550, 5561, 5549], [4312, 4313, 4314, 4315, 4316, 4317, 4318, 4319, 4320, 4321, 4322, 4323, 4324, 4325, 4326, 4327, 4328, 4329, 4330, 4331, 4332, 4333, 4334, 4335, 4336, 4337, 4338, 4339, 4340, 4341, 4342, 4343, 4344, 4345, 4346, 4347, 4348, 4349, 4350, 4351, 4352, 4353, 4354, 4355, 4356, 4357, 4358, 4359, 4360, 4361, 4362, 4363, 4364, 4365, 4366, 4367, 4368, 4369, 4370, 4371, 4372, 4373, 4374, 4375, 4376, 4377, 4378, 4379, 4380, 4381, 4382, 4383, 4384, 4385, 4386, 4387, 4388, 4389, 4390, 4391, 4392, 4393, 4394, 4395, 4396, 4397, 4398, 4399, 4400, 4401, 4402, 4403, 4404, 4405, 4406, 4407, 4408, 4409, 4410, 4411, 4412, 4413, 4414, 4415, 4416, 4417, 4418, 4419, 4420, 4421, 4422, 4423, 4424, 4425, 4426, 4427, 4428, 4429, 4430, 4431, 4432, 4433, 4434, 4435, 4436, 4437, 4438, 4439, 4440, 4441, 4442, 4443], [4893, 4892, 4891, 4890, 4889, 4888, 4887, 4886, 4832, 4629, 4628, 4627, 4626, 4625, 4624, 4623, 4622, 4621, 4620, 4619, 4618, 4617, 4616, 4615, 4614, 4613, 4612, 4611, 4610, 4609, 4608, 4607, 4606, 4605, 4604, 4603, 4602, 4601, 4600, 4599, 4598, 4597, 4596, 4595, 4594, 4593, 4592, 4591, 4590, 4589, 4588, 4587, 4586, 4585, 4584, 4583, 4582, 4581, 4580, 4579, 4578, 4577, 4576, 4575, 4574, 4573, 4572, 4571, 4570, 4569, 4568, 4567, 4566, 4565, 4564, 4563, 4562, 4561, 4560, 4559, 4558, 4557, 4556, 4555, 4554, 4553, 4552, 4551, 4550, 4549, 4548, 4547, 4546, 4545, 4544, 4543, 4542, 4541, 4540, 4539, 4538, 4537, 4536, 4535, 4534, 4533, 4532, 4531, 4530, 4529, 4528, 4527, 4526, 4525, 4524, 4523, 4522, 4521, 4520, 4519, 4518, 4517, 4516, 4515, 4514, 4513, 4512, 4511, 4510, 4509], [4251, 5030, 5031, 5032, 5096, 5033, 5095, 5034, 5094, 5035, 5093, 5036, 5092, 5037, 5091, 5038, 5090, 5039, 5089, 5040, 5088, 5041, 5087, 5042, 5086, 5043, 5085, 5044, 5084, 5045, 5083, 5046, 5082, 5047, 5081, 5048, 5080, 5049, 5079, 5050, 5078, 5051, 5077, 5052, 5076, 5053, 5075, 5054, 5074, 5055, 5073, 5056, 5072, 5057, 5071, 5058, 5070, 5059, 5069, 5060, 5068, 5061, 5067, 5062, 5066, 5063, 5065, 5064, 5452, 5451, 5450, 5449, 5448, 5447, 5446, 5445, 5444, 5443, 5442, 5441, 5440, 5439, 5438, 5437, 5436, 5435, 5434, 5433, 5432, 5431, 5430, 5429, 5428, 5427, 5426, 5425, 5424, 5423, 5422, 5421, 5420, 5419, 5418, 5417, 5416, 5415, 5414, 5413, 5412, 5411, 5410, 5409, 5408, 5407, 5406, 5405, 5404, 5403, 5402, 5399, 5143, 5142, 5141, 5140, 5139, 5138, 5137, 5136, 5135, 5134, 5133, 5132, 5131, 5130, 5129, 5128], [5028, 5027, 5127, 5026, 5126, 5025, 5125, 5024, 5124, 5023, 5123, 5022, 5122, 5020, 5121, 5018, 5120, 5017, 5119, 5015, 5118, 5013, 5117, 5012, 5116, 5010, 5115, 5008, 5114, 5007, 5113, 5005, 5112, 5003, 5111, 5002, 5110, 5000, 4958, 4998, 4959, 4997, 4960, 4995, 4961, 4993, 4962, 4992, 4963, 4990, 4965, 4988, 4967, 4987, 4968, 4985, 4970, 4983, 4972, 4982, 4973, 4980, 4975, 4978, 4977, 5453, 5454, 5455, 5456, 5457, 5458, 5459, 5460, 5461, 5462, 5463, 5464, 5465, 5466, 5467, 5468, 5469, 5470, 5471, 5472, 5473, 5474, 5475, 5476, 5477, 5478, 5479, 5480, 5481, 5482, 5483, 5484, 5485, 5486, 5487, 5488, 5489, 5490, 5491, 5492, 5493, 5494, 5495, 5496, 5497, 5498, 5499, 5500, 5501, 5502, 5503, 5504, 5505, 5506, 5507, 5508, 5509, 5510, 5511, 5512, 5513, 5514, 5515, 5516, 5517, 5518, 5519, 5520, 5521, 5522], [4478, 4471, 4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103, 5102, 5101, 5100, 5099, 5098, 5097], [4179, 4178, 4177, 4176, 4175, 4174, 4173, 4172, 4171, 4170, 4169, 4168, 4167, 4166, 4165, 4164, 4163, 4162, 4161, 4160, 4159, 4158, 4157, 4156, 4155, 4154, 4153, 4152, 4151, 4150, 4149, 4148, 4147, 4146, 4145, 4144, 4143, 4142, 4141, 4140, 4139, 4138, 4137, 4136, 4135, 4134, 4133, 4132, 4131, 4130, 4129, 4128, 4127, 4126, 4125, 4124, 4123, 4122, 4121, 4120, 4119, 4118, 4117, 4116, 4245, 4244, 4243, 4242, 4241, 4240, 4239, 4238, 4237, 4236, 4235, 4234, 4233, 4232, 4231, 4230, 4229, 4228, 4227, 4226, 4225, 4224, 4223, 4222, 4221, 4220, 4219, 4218, 4217, 4216, 4215, 4214, 4213, 4212, 4211, 4210, 4209, 4208, 4207, 4206, 4205, 4204, 4203, 4202, 4201, 4200, 4199, 4198, 4197, 4196, 4195, 4194, 4193, 4192, 4191, 4190, 4189, 4188, 4187, 4186, 4185, 4184]⟩
private def p37Fast : Pool := [4258, 4257, 4256, 5562, 4255, 5548, 4254, 5563, 4253, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5544, 5524, 5567, 5586, 5543, 5525, 5568, 5585, 5542, 5526, 5569, 5584, 5541, 5527, 5570, 5583, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533, 5576, 5577, 5534, 4259, 4260, 4261, 4262, 5637, 5638, 5639, 5640, 5641, 5642, 5643, 5644, 5645, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5654, 5655]
private def iRegsFast : InterpRegs := ⟨[4180, 4115, 4263, 4264, 4265, 4183, 4266, 4182, 4267, 4181, 4268, 4247, 4269, 4248, 4270, 4249, 4271, 4250, 4272, 4472, 4273, 4477, 4274, 4473, 4275, 4476, 4276, 4474, 4277, 4475, 4278, 4246, 4279, 4311, 4280, 4310, 4281, 4309, 4282, 4308, 4283, 4307, 4284, 4306, 4285, 4305, 4286, 4304, 4287, 4303, 4288, 4302, 4289, 4301, 4290, 4300, 4291, 4299, 4292, 4298, 4293, 4297, 4294, 4296, 4295, 5636, 5635, 5634, 5633, 5632, 5631, 5630, 5629, 5628, 5627, 5626, 5625, 5624, 5623, 5622, 5621, 5620, 5619, 5618, 5617, 5616, 5615, 5614, 5613, 5612, 5611, 5610, 5609, 5608, 5607, 5606, 5605, 5604, 5603, 5602, 5601, 5600, 5599, 5598, 5597, 5596, 5595, 5594, 5593, 5592, 5591, 5590, 5555, 5556, 5554, 5557, 5553, 5558, 5552, 5559, 5551, 5560, 5550, 5561, 5549], [5026, 5126, 5025, 5125, 5024, 5124, 5023, 5123, 5022, 5122, 5020, 5121, 5018, 5120, 5017, 5119, 5015, 5118, 5013, 5117, 5012, 5116, 5010, 5115, 5008, 5114, 5007, 5113, 5005, 5112, 5003, 5111, 5002, 5110, 5000, 4958, 4998, 4959, 4997, 4960, 4995, 4961, 4993, 4962, 4992, 4963, 4990, 4965, 4988, 4967, 4987, 4968, 4985, 4970, 4983, 4972, 4982, 4973, 4980, 4975, 4978, 4977, 5453, 5454, 5455, 5456, 5457, 5458, 5459, 5460, 5461, 5462, 5463, 5464, 5465, 5466, 5467, 5468, 5469, 5470, 5471, 5472, 5473, 5474, 5475, 5476, 5477, 5478, 5479, 5480, 5481, 5482, 5483, 5484, 5485, 5486, 5487, 5488, 5489, 5490, 5491, 5492, 5493, 5494, 5495, 5496, 5497, 5498, 5499, 5500, 5501, 5502, 5503, 5504, 5505, 5506, 5507, 5508, 5509, 5510, 5511, 5512, 5513, 5514, 5515, 5516, 5517, 5518], [4312, 4313, 4314, 4315, 4316, 4317, 4318, 4319, 4320, 4321, 4322, 4323, 4324, 4325, 4326, 4327, 4328, 4329, 4330, 4331, 4332, 4333, 4334, 4335, 4336, 4337, 4338, 4339, 4340, 4341, 4342, 4343, 4344, 4345, 4346, 4347, 4348, 4349, 4350, 4351, 4352, 4353, 4354, 4355, 4356, 4357, 4358, 4359, 4360, 4361, 4362, 4363, 4364, 4365, 4366, 4367, 4368, 4369, 4370, 4371, 4372, 4373, 4374, 4375, 4376, 4377, 4378, 4379, 4380, 4381, 4382, 4383, 4384, 4385, 4386, 4387, 4388, 4389, 4390, 4391, 4392, 4393, 4394, 4395, 4396, 4397, 4398, 4399, 4400, 4401, 4402, 4403, 4404, 4405, 4406, 4407, 4408, 4409, 4410, 4411, 4412, 4413, 4414, 4415, 4416, 4417, 4418, 4419, 4420, 4421, 4422, 4423, 4424, 4425, 4426, 4427, 4428, 4429, 4430, 4431, 4432, 4433, 4434, 4435, 4436, 4437, 4438, 4439, 4440, 4441], [4892, 4891, 4890, 4889, 4888, 4887, 4886, 4832, 4629, 4628, 4627, 4626, 4625, 4624, 4623, 4622, 4621, 4620, 4619, 4618, 4617, 4616, 4615, 4614, 4613, 4612, 4611, 4610, 4609, 4608, 4607, 4606, 4605, 4604, 4603, 4602, 4601, 4600, 4599, 4598, 4597, 4596, 4595, 4594, 4593, 4592, 4591, 4590, 4589, 4588, 4587, 4586, 4585, 4584, 4583, 4582, 4581, 4580, 4579, 4578, 4577, 4576, 4575, 4574, 4573, 4572, 4571, 4570, 4569, 4568, 4567, 4566, 4565, 4564, 4563, 4562, 4561, 4560, 4559, 4558, 4557, 4556, 4555, 4554, 4553, 4552, 4551, 4550, 4549, 4548, 4547, 4546, 4545, 4544, 4543, 4542, 4541, 4540, 4539, 4538, 4537, 4536, 4535, 4534, 4533, 4532, 4531, 4530, 4529, 4528, 4527, 4526, 4525, 4524, 4523, 4522, 4521, 4520, 4519, 4518, 4517, 4516, 4515, 4514, 4513, 4512, 4511, 4510, 4509, 4258], [5031, 5032, 5096, 5033, 5095, 5034, 5094, 5035, 5093, 5036, 5092, 5037, 5091, 5038, 5090, 5039, 5089, 5040, 5088, 5041, 5087, 5042, 5086, 5043, 5085, 5044, 5084, 5045, 5083, 5046, 5082, 5047, 5081, 5048, 5080, 5049, 5079, 5050, 5078, 5051, 5077, 5052, 5076, 5053, 5075, 5054, 5074, 5055, 5073, 5056, 5072, 5057, 5071, 5058, 5070, 5059, 5069, 5060, 5068, 5061, 5067, 5062, 5066, 5063, 5065, 5064, 5452, 5451, 5450, 5449, 5448, 5447, 5446, 5445, 5444, 5443, 5442, 5441, 5440, 5439, 5438, 5437, 5436, 5435, 5434, 5433, 5432, 5431, 5430, 5429, 5428, 5427, 5426, 5425, 5424, 5423, 5422, 5421, 5420, 5419, 5418, 5417, 5416, 5415, 5414, 5413, 5412, 5411, 5410, 5409, 5408, 5407, 5406, 5405, 5404, 5403, 5402, 5399, 5143, 5142, 5141, 5140, 5139, 5138, 5137, 5136, 5135, 5134, 5133, 5132], [4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103], [4179, 4178, 4177, 4176, 4175, 4174, 4173, 4172, 4171, 4170, 4169, 4168, 4167, 4166, 4165, 4164, 4163, 4162, 4161, 4160, 4159, 4158, 4157, 4156, 4155, 4154, 4153, 4152, 4151, 4150, 4149, 4148, 4147, 4146, 4145, 4144, 4143, 4142, 4141, 4140, 4139, 4138, 4137, 4136, 4135, 4134, 4133, 4132, 4131, 4130, 4129, 4128, 4127, 4126, 4125, 4124, 4123, 4122, 4121, 4120, 4119, 4118, 4117, 4116, 4245, 4244, 4243, 4242, 4241, 4240, 4239, 4238, 4237, 4236, 4235, 4234, 4233, 4232, 4231, 4230, 4229, 4228, 4227, 4226, 4225, 4224, 4223, 4222, 4221, 4220, 4219, 4218, 4217, 4216, 4215, 4214, 4213, 4212, 4211, 4210, 4209, 4208, 4207, 4206, 4205, 4204, 4203, 4202, 4201, 4200, 4199, 4198, 4197, 4196, 4195, 4194, 4193, 4192, 4191, 4190, 4189, 4188, 4187, 4186, 4185, 4184]⟩
private def p38Fast : Pool := [5127, 4893, 5522, 5521, 5520, 5519, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 4255, 5548, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 4471, 4478, 5651, 5650, 5649, 5648, 5099, 5100, 5101, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5640, 5647, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5645, 5644, 5643, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5102, 5646, 5129]
private def cStFast : CascadeState := ⟨5127, [⟨0, 86, 5645⟩], [⟨0, 85, 5531⟩], [⟨0, 84, 5646⟩], [⟨0, 83, 5582⟩], [⟨0, 80, 5532⟩], 4255, 5548, [4255, 5548, 4179, 4178, 4177, 4176, 4175, 4174, 4173, 4172, 4171, 4170, 4169, 4168, 4167, 4166, 4165, 4164, 4163, 4162, 4161, 4160, 4159, 4158, 4157, 4156, 4155, 4154, 4153, 4152, 4151, 4150, 4149, 4148, 4147, 4146, 4145, 4144, 4143, 4142, 4141, 4140, 4139, 4138, 4137, 4136, 4135, 4134, 4133, 4132, 4131, 4130, 4129, 4128, 4127, 4126, 4125, 4124, 4123, 4122, 4121, 4120, 4119, 4118, 4117, 4116, 4245, 4244, 4243, 4242, 4241, 4240, 4239, 4238, 4237, 4236, 4235, 4234, 4233, 4232, 4231, 4230, 4229, 4228, 4227, 4226, 4225, 4224, 4223, 4222, 4221, 4220, 4219, 4218, 4217, 4216, 4215, 4214, 4213, 4212, 4211, 4210, 4209, 4208, 4207, 4206, 4205, 4204, 4203, 4202, 4201, 4200, 4199, 4198, 4197, 4196, 4195, 4194, 4193, 4192, 4191, 4190, 4189, 4188, 4187, 4186, 4185, 4184]⟩
private def p39Fast : Pool := [5650, 5651, 4478, 4471, 5530, 5573, 5580, 5537, 5129, 4251, 5575, 5578, 5535, 5533, 4253, 5563, 5519, 5520, 5521, 5522, 4893, 5644, 5643, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5102, 5542, 5540, 5528, 5571, 5649, 5648, 5099, 5100, 5101, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5640, 5647, 5538, 5581, 5572, 5529, 5539, 5574, 5579, 5536]
private def p42Fast : Pool := [5650, 5651, 4478, 4471, 5530, 5573, 5580, 5537, 5637, 4261, 5575, 5578, 5535, 5533, 4253, 5563, 5519, 5520, 5522, 5521, 4893, 4262, 5643, 5644, 4251, 5541, 5584, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5581, 5542, 5102, 5652, 5540, 5528, 5571, 5527, 5648, 5099, 5100, 5523, 5129, 5638, 5587, 5131, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5640, 5647, 5538, 5653, 5529, 5572, 5539, 5574, 5579, 5536]
private def p43Fast : Pool := [5127, 4893, 5521, 5522, 5520, 5519, 5563, 4253, 5533, 5535, 5578, 5575, 4261, 5548, 4255, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 4471, 4478, 5651, 5650, 5527, 5648, 5099, 5100, 5523, 5129, 5638, 5587, 5131, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5640, 5647, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5645, 4262, 5643, 5644, 4251, 5541, 5584, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5581, 5542, 5102, 5646, 5637]
private def lBackFast : LeafRegs := ⟨[4180, 4115, 4263, 4264, 4265, 4183, 4266, 4182, 4267, 4181, 4268, 4247, 4269, 4248, 4270, 4249, 4271, 4250, 4272, 4472, 4273, 4477, 4274, 4473, 4275, 4476, 4276, 4474, 4277, 4475, 4278, 4246, 4279, 4311, 4280, 4310, 4281, 4309, 4282, 4308, 4283, 4307, 4284, 4306, 4285, 4305, 4286, 4304, 4287, 4303, 4288, 4302, 4289, 4301, 4290, 4300, 4291, 4299, 4292, 4298, 4293, 4297, 4294, 4296, 4295, 5636, 5635, 5634, 5633, 5632, 5631, 5630, 5629, 5628, 5627, 5626, 5625, 5624, 5623, 5622, 5621, 5620, 5619, 5618, 5617, 5616, 5615, 5614, 5613, 5612, 5611, 5610, 5609, 5608, 5607, 5606, 5605, 5604, 5603, 5602, 5601, 5600, 5599, 5598, 5597, 5596, 5595, 5594, 5593, 5592, 5591, 5590, 5555, 5556, 5554, 5557, 5553, 5558, 5552, 5559, 5551, 5560, 5550, 5561, 5549], [4312, 4313, 4314, 4315, 4316, 4317, 4318, 4319, 4320, 4321, 4322, 4323, 4324, 4325, 4326, 4327, 4328, 4329, 4330, 4331, 4332, 4333, 4334, 4335, 4336, 4337, 4338, 4339, 4340, 4341, 4342, 4343, 4344, 4345, 4346, 4347, 4348, 4349, 4350, 4351, 4352, 4353, 4354, 4355, 4356, 4357, 4358, 4359, 4360, 4361, 4362, 4363, 4364, 4365, 4366, 4367, 4368, 4369, 4370, 4371, 4372, 4373, 4374, 4375, 4376, 4377, 4378, 4379, 4380, 4381, 4382, 4383, 4384, 4385, 4386, 4387, 4388, 4389, 4390, 4391, 4392, 4393, 4394, 4395, 4396, 4397, 4398, 4399, 4400, 4401, 4402, 4403, 4404, 4405, 4406, 4407, 4408, 4409, 4410, 4411, 4412, 4413, 4414, 4415, 4416, 4417, 4418, 4419, 4420, 4421, 4422, 4423, 4424, 4425, 4426, 4427, 4428, 4429, 4430, 4431, 4432, 4433, 4434, 4435, 4436, 4437, 4438, 4439, 4440, 4441, 5637, 4443], [5519, 4892, 4891, 4890, 4889, 4888, 4887, 4886, 4832, 4629, 4628, 4627, 4626, 4625, 4624, 4623, 4622, 4621, 4620, 4619, 4618, 4617, 4616, 4615, 4614, 4613, 4612, 4611, 4610, 4609, 4608, 4607, 4606, 4605, 4604, 4603, 4602, 4601, 4600, 4599, 4598, 4597, 4596, 4595, 4594, 4593, 4592, 4591, 4590, 4589, 4588, 4587, 4586, 4585, 4584, 4583, 4582, 4581, 4580, 4579, 4578, 4577, 4576, 4575, 4574, 4573, 4572, 4571, 4570, 4569, 4568, 4567, 4566, 4565, 4564, 4563, 4562, 4561, 4560, 4559, 4558, 4557, 4556, 4555, 4554, 4553, 4552, 4551, 4550, 4549, 4548, 4547, 4546, 4545, 4544, 4543, 4542, 4541, 4540, 4539, 4538, 4537, 4536, 4535, 4534, 4533, 4532, 4531, 4530, 4529, 4528, 4527, 4526, 4525, 4524, 4523, 4522, 4521, 4520, 4519, 4518, 4517, 4516, 4515, 4514, 4513, 4512, 4511, 4510, 4509], [5030, 4261, 5031, 5032, 5096, 5033, 5095, 5034, 5094, 5035, 5093, 5036, 5092, 5037, 5091, 5038, 5090, 5039, 5089, 5040, 5088, 5041, 5087, 5042, 5086, 5043, 5085, 5044, 5084, 5045, 5083, 5046, 5082, 5047, 5081, 5048, 5080, 5049, 5079, 5050, 5078, 5051, 5077, 5052, 5076, 5053, 5075, 5054, 5074, 5055, 5073, 5056, 5072, 5057, 5071, 5058, 5070, 5059, 5069, 5060, 5068, 5061, 5067, 5062, 5066, 5063, 5065, 5064, 5452, 5451, 5450, 5449, 5448, 5447, 5446, 5445, 5444, 5443, 5442, 5441, 5440, 5439, 5438, 5437, 5436, 5435, 5434, 5433, 5432, 5431, 5430, 5429, 5428, 5427, 5426, 5425, 5424, 5423, 5422, 5421, 5420, 5419, 5418, 5417, 5416, 5415, 5414, 5413, 5412, 5411, 5410, 5409, 5408, 5407, 5406, 5405, 5404, 5403, 5402, 5399, 5143, 5142, 5141, 5140, 5139, 5138, 5137, 5136, 5135, 5134, 5133, 5132, 5130, 5131, 5128, 5102], [5027, 5028, 5127, 5026, 5126, 5025, 5125, 5024, 5124, 5023, 5123, 5022, 5122, 5020, 5121, 5018, 5120, 5017, 5119, 5015, 5118, 5013, 5117, 5012, 5116, 5010, 5115, 5008, 5114, 5007, 5113, 5005, 5112, 5003, 5111, 5002, 5110, 5000, 4958, 4998, 4959, 4997, 4960, 4995, 4961, 4993, 4962, 4992, 4963, 4990, 4965, 4988, 4967, 4987, 4968, 4985, 4970, 4983, 4972, 4982, 4973, 4980, 4975, 4978, 4977, 5453, 5454, 5455, 5456, 5457, 5458, 5459, 5460, 5461, 5462, 5463, 5464, 5465, 5466, 5467, 5468, 5469, 5470, 5471, 5472, 5473, 5474, 5475, 5476, 5477, 5478, 5479, 5480, 5481, 5482, 5483, 5484, 5485, 5486, 5487, 5488, 5489, 5490, 5491, 5492, 5493, 5494, 5495, 5496, 5497, 5498, 5499, 5500, 5501, 5502, 5503, 5504, 5505, 5506, 5507, 5508, 5509, 5510, 5511, 5512, 5513, 5514, 5515, 5516, 5517, 5518, 4893, 5521, 5522, 5520], [4471, 4478, 4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103, 5524, 5098, 5099, 5100, 5523, 5097], [4179, 4178, 4177, 4176, 4175, 4174, 4173, 4172, 4171, 4170, 4169, 4168, 4167, 4166, 4165, 4164, 4163, 4162, 4161, 4160, 4159, 4158, 4157, 4156, 4155, 4154, 4153, 4152, 4151, 4150, 4149, 4148, 4147, 4146, 4145, 4144, 4143, 4142, 4141, 4140, 4139, 4138, 4137, 4136, 4135, 4134, 4133, 4132, 4131, 4130, 4129, 4128, 4127, 4126, 4125, 4124, 4123, 4122, 4121, 4120, 4119, 4118, 4117, 4116, 4245, 4244, 4243, 4242, 4241, 4240, 4239, 4238, 4237, 4236, 4235, 4234, 4233, 4232, 4231, 4230, 4229, 4228, 4227, 4226, 4225, 4224, 4223, 4222, 4221, 4220, 4219, 4218, 4217, 4216, 4215, 4214, 4213, 4212, 4211, 4210, 4209, 4208, 4207, 4206, 4205, 4204, 4203, 4202, 4201, 4200, 4199, 4198, 4197, 4196, 4195, 4194, 4193, 4192, 4191, 4190, 4189, 4188, 4187, 4186, 4185, 4184]⟩
private def p44Fast : Pool := [4257, 4258, 4256, 5562, 5548, 4255, 4254, 5563, 4253, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5544, 5646, 5567, 5586, 5543, 5525, 5568, 5585, 5652, 5526, 5569, 5577, 5576, 5649, 5570, 5583, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533, 5541, 5584, 5534, 4259, 4260, 4251, 5644, 5129, 5638, 5587, 5640, 5641, 5642, 5643, 4262, 5645, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5654, 5655]
private def kL2_1 : List BankEntry := [⟨0, 82, 5562⟩]
private def kL2_2 : List BankEntry := [⟨0, 81, 5583⟩]
private def kL2_3 : List BankEntry := [⟨0, 80, 4260⟩]
private def kL2_4 : List BankEntry := [⟨0, 81, 5028⟩]
private def kL2_5 : List BankEntry := [⟨0, 81, 4256⟩]
private def kL2_6 : List BankEntry := [⟨0, 80, 5654⟩]
private def kL2_7 : List BankEntry := [⟨0, 80, 4443⟩]
private def kL2_8 : List BankEntry := [⟨0, 78, 5526⟩]
private def kL2_9 : List BankEntry := [⟨0, 75, 4259⟩]
private def kL2_10 : List BankEntry := [⟨0, 79, 5030⟩]
private def kL2_11 : List BankEntry := [⟨0, 77, 5544⟩]
private def kL2_12 : List BankEntry := [⟨1, 79, 5128⟩]
private def kL2_13 : List BankEntry := [⟨0, 80, 5130⟩]
private def kL2_14 : List BankEntry := [⟨0, 79, 5569⟩]
private def kL2_15 : List BankEntry := [⟨0, 76, 5642⟩]
private def kL2_16 : List BankEntry := [⟨3, 81, 5097⟩]
private def kL2_17 : List BankEntry := [⟨0, 84, 5098⟩]
private def kL2_18 : List BankEntry := [⟨0, 84, 4257⟩]
private def kL2_19 : List BankEntry := [⟨0, 77, 5641⟩]
private def kL2_20 : List BankEntry := [⟨0, 79, 4442⟩]
private def kL2_21 : List BankEntry := [⟨0, 82, 5524⟩]
private def iKeptFast : InterpKeptL2 := ⟨kL2_1, kL2_2, kL2_3, kL2_4, kL2_5, kL2_6, kL2_7, kL2_8, kL2_9, kL2_10, kL2_11, kL2_12, kL2_13, kL2_14, kL2_15, kL2_16, kL2_17, kL2_18, kL2_19, kL2_20, kL2_21⟩
private def fp_1 : Pool := [4256, 5562, 4255, 5548, 4254, 5563, 4253, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5544, 5524, 5567, 5586, 5543, 5525, 5568, 5585, 5542, 5526, 5569, 5584, 5541, 5527, 5570, 5583, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533, 5576, 5577, 5534, 4259, 4260, 4261, 4262, 5637, 5638, 5639, 5640, 5641, 5642, 5643, 5644, 5645, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5654, 5655]
private def fp_2 : Pool := [4256, 5583, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533, 5576, 5577, 5534, 4259, 4260, 4261, 4262, 5637, 5638, 5639, 5640, 5641, 5642, 5643, 5644, 5645, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5654, 5655, 5570, 5527, 5541, 5584, 5569, 5526, 5542, 5585, 5568, 5525, 5543, 5586, 5567, 5524, 5544, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4253, 5563, 4254, 5548, 4255]
private def fp_3 : Pool := [4893, 4256, 5583, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533, 5576, 5577, 5534, 4259, 4260, 4261, 4262, 5637, 5638, 5639, 5640, 5641, 5642, 5643, 5644, 5645, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5654, 5655, 5570, 5527, 5541, 5584, 5569, 5526, 5542, 5585, 5568, 5525, 5543, 5586, 5567, 5524, 5544, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4253, 5563, 4254, 5548, 4255]
private def fp_4 : Pool := [4256, 5583, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533, 5576, 5577, 5534, 4259, 4260, 4261, 4262, 5637, 5638, 5639, 5640, 5641, 5642, 5643, 5644, 5645, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5654, 5655, 5570, 5527, 5541, 5584, 5569, 5526, 5542, 5585, 5568, 5525, 5543, 5586, 5567, 5524, 5544, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4253, 5563, 4254, 5548, 4255]
private def fp_5 : Pool := [4256, 4260, 4261, 4262, 5637, 5638, 5639, 5640, 5641, 5642, 5643, 5644, 5645, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5654, 5655, 5570, 5527, 5541, 5584, 5569, 5526, 5542, 5585, 5568, 5525, 5543, 5586, 5567, 5524, 5544, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4253, 5563, 4254, 5548, 4255, 4259, 5534, 5577, 5576, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540]
private def fp_6 : Pool := [5027, 5028, 4256, 4260, 4261, 4262, 5637, 5638, 5639, 5640, 5641, 5642, 5643, 5644, 5645, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5654, 5655, 5570, 5527, 5541, 5584, 5569, 5526, 5542, 5585, 5568, 5525, 5543, 5586, 5567, 5524, 5544, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4253, 5563, 4254, 5548, 4255, 4259, 5534, 5577, 5576, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540]
private def fp_7 : Pool := [4260, 4261, 4262, 5637, 5638, 5639, 5640, 5641, 5642, 5643, 5644, 5645, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5654, 5655, 5570, 5527, 5541, 5584, 5569, 5526, 5542, 5585, 5568, 5525, 5543, 5586, 5567, 5524, 5544, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4253, 5563, 4254, 5548, 4255, 4259, 5534, 5577, 5576, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540]
private def fp_8 : Pool := [5585, 5568, 5525, 5543, 5586, 5567, 5524, 5544, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4253, 5563, 4254, 5548, 4255, 4259, 5534, 5577, 5576, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5526, 5569, 5584, 5541, 5527, 5570, 5655, 5654, 5653, 5652, 5651, 5650, 5649, 5648, 5647, 5646, 5645, 5644, 5643, 5642, 5641, 5640, 5639, 5638, 5637, 4262, 4261]
private def fp_9 : Pool := [4256, 5028, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5524, 5544, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4253, 5563, 4254, 5548, 4255, 4259, 5534, 5577, 5576, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5526, 5569, 5584, 5541, 5527, 5570, 5655, 5654, 5653, 5652, 5651, 5650, 5649, 5648, 5647, 5646, 5645, 5644, 5643, 5642, 5641, 5640, 5639, 5638, 5637, 4262, 4261]
private def fp_10 : Pool := [5028, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5524, 5544, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4253, 5563, 4254, 5548, 4255, 4259, 5534, 5577, 5576, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5526, 5569, 5584, 5541, 5527, 5570, 5655, 5654, 5653, 5652, 5651, 5650, 5649, 5648, 5647, 5646, 5645, 5644, 5643, 5642, 5641, 5640, 5639, 5638, 5637, 4262, 4261]
private def fp_11 : Pool := [5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5526, 5569, 5584, 5541, 5527, 5570, 5655, 5654, 5653, 5652, 5651, 5650, 5649, 5648, 5647, 5646, 5645, 5644, 5643, 5642, 5641, 5640, 5639, 5638, 5637, 4262, 4261, 5576, 5577, 5534, 4259, 4255, 5548, 4254, 5563, 4253, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5544, 5524, 5567, 5586, 5543, 5525, 5568, 5585, 5027]
private def fp_12 : Pool := [4256, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5526, 5569, 5584, 5541, 5527, 5570, 5655, 5654, 5653, 5652, 5651, 5650, 5649, 5648, 5647, 5646, 5645, 5644, 5643, 5642, 5641, 5640, 5639, 5638, 5637, 4262, 4261, 5576, 5577, 5534, 4259, 4255, 5548, 4254, 5563, 4253, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5544, 5524, 5567, 5586, 5543, 5525, 5568, 5585, 5027]
private def fp_13 : Pool := [5654, 5653, 5652, 5651, 5650, 5649, 5648, 5647, 5646, 5645, 5644, 5643, 5642, 5641, 5640, 5639, 5638, 5637, 4262, 4261, 5576, 5577, 5534, 4259, 4255, 5548, 4254, 5563, 4253, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5544, 5524, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5569, 5526, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533]
private def fp_14 : Pool := [5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5544, 5524, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5569, 5526, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5548, 4255, 4259, 5534, 5577, 5576, 4261, 4262, 5637, 5638, 5639, 5640, 5641, 5642, 5643, 5644, 5645, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653]
private def fp_15 : Pool := [4443, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5544, 5524, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5569, 5526, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5548, 4255, 4259, 5534, 5577, 5576, 4261, 4262, 5637, 5638, 5639, 5640, 5641, 5642, 5643, 5644, 5645, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653]
private def fp_16 : Pool := [5569, 5526, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5548, 4255, 4259, 5534, 5577, 5576, 4261, 4262, 5637, 5638, 5639, 5640, 5641, 5642, 5643, 5644, 5645, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5524, 5544, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547]
private def fp_17 : Pool := [5526, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5548, 4255, 4259, 5534, 5577, 5576, 4261, 4262, 5637, 5638, 5639, 5640, 5641, 5642, 5643, 5644, 5645, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5524, 5544, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547]
private def fp_18 : Pool := [5548, 4255, 4259, 5534, 5577, 5576, 4261, 4262, 5637, 5638, 5639, 5640, 5641, 5642, 5643, 5644, 5645, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5524, 5544, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542]
private def fp_19 : Pool := [5569, 5548, 4255, 4259, 5534, 5577, 5576, 4261, 4262, 5637, 5638, 5639, 5640, 5641, 5642, 5643, 5644, 5645, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5524, 5544, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542]
private def fp_20 : Pool := [4259, 5534, 5577, 5576, 4261, 4262, 5637, 5638, 5639, 5640, 5641, 5642, 5643, 5644, 5645, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5524, 5544, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542]
private def fp_21 : Pool := [5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5524, 5544, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5645, 5644, 5643, 5642, 5641, 5640, 5639, 5638, 5637, 4262, 4261, 5576, 5577, 5534]
private def fp_22 : Pool := [4255, 5548, 5569, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5524, 5544, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5645, 5644, 5643, 5642, 5641, 5640, 5639, 5638, 5637, 4262, 4261, 5576, 5577, 5534]
private def fp_23 : Pool := [5030, 4251, 4255, 5548, 5569, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5524, 5544, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5645, 5644, 5643, 5642, 5641, 5640, 5639, 5638, 5637, 4262, 4261, 5576, 5577, 5534]
private def fp_24 : Pool := [5524, 5544, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5645, 5644, 5643, 5642, 5641, 5640, 5639, 5638, 5637, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5651, 5650, 5649, 5648, 5647, 5646, 5569, 5548, 4255, 4251]
private def fp_25 : Pool := [5544, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5645, 5644, 5643, 5642, 5641, 5640, 5639, 5638, 5637, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5651, 5650, 5649, 5648, 5647, 5646, 5569, 5548, 4255, 4251]
private def fp_26 : Pool := [5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5645, 5644, 5643, 5642, 5641, 5640, 5639, 5638, 5637, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5651, 5650, 5649, 5648, 5647, 5646, 5569, 5548, 4255, 4251, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587]
private def fp_27 : Pool := [5524, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5645, 5644, 5643, 5642, 5641, 5640, 5639, 5638, 5637, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5651, 5650, 5649, 5648, 5647, 5646, 5569, 5548, 4255, 4251, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587]
private def fp_28 : Pool := [5128, 5129, 5524, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5645, 5644, 5643, 5642, 5641, 5640, 5639, 5638, 5637, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5651, 5650, 5649, 5648, 5647, 5646, 5569, 5548, 4255, 4251, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587]
private def fp_29 : Pool := [5639, 5638, 5637, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5651, 5650, 5649, 5648, 5647, 5646, 5569, 5548, 4255, 4251, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5640, 5641, 5642, 5643, 5644, 5645, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5524, 5129]
private def fp_30 : Pool := [5130, 5131, 5639, 5638, 5637, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5651, 5650, 5649, 5648, 5647, 5646, 5569, 5548, 4255, 4251, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5640, 5641, 5642, 5643, 5644, 5645, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5524, 5129]
private def fp_31 : Pool := [5569, 5548, 4255, 4251, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5640, 5641, 5642, 5643, 5644, 5645, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5524, 5129, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5637, 5638, 5639, 5131]
private def fp_32 : Pool := [4442, 5569, 5548, 4255, 4251, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5640, 5641, 5642, 5643, 5644, 5645, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5524, 5129, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5637, 5638, 5639, 5131]
private def fp_33 : Pool := [5569, 5548, 4255, 4251, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5640, 5641, 5642, 5643, 5644, 5645, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5524, 5129, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5637, 5638, 5639, 5131]
private def fp_34 : Pool := [5640, 5641, 5642, 5643, 5644, 5645, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5524, 5129, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 4255, 5548]
private def fp_35 : Pool := [4442, 5640, 5641, 5642, 5643, 5644, 5645, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5524, 5129, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 4255, 5548]
private def fp_36 : Pool := [5642, 5643, 5644, 5645, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5524, 5129, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 4255, 5548]
private def fp_37 : Pool := [5524, 5129, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 4255, 5548, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5645, 5644, 5643]
private def fp_38 : Pool := [5641, 5640, 4442, 5524, 5129, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 4255, 5548, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5645, 5644, 5643]
private def fp_39 : Pool := [4471, 4478, 5641, 5640, 4442, 5524, 5129, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 4255, 5548, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5645, 5644, 5643]
private def fp_40 : Pool := [5097, 4471, 4478, 5641, 5640, 4442, 5524, 5129, 5646, 5647, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 4255, 5548, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5645, 5644, 5643]
private def fp_41 : Pool := [5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 4255, 5548, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5645, 5644, 5643, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5651, 5650, 5649, 5648, 5647, 5646, 5129, 5524, 4442, 5640, 5641, 4478, 4471]
private def fp_42 : Pool := [5098, 5099, 5100, 5101, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 4255, 5548, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5645, 5644, 5643, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5651, 5650, 5649, 5648, 5647, 5646, 5129, 5524, 4442, 5640, 5641, 4478, 4471]
private def fp_43 : Pool := [5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5645, 5644, 5643, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5651, 5650, 5649, 5648, 5647, 5646, 5129, 5524, 4442, 5640, 5641, 4478, 4471, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5548, 4255, 4251, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5131, 5639, 5638, 5637, 5101, 5100, 5099]
private def fp_44 : Pool := [4257, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5645, 5644, 5643, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5651, 5650, 5649, 5648, 5647, 5646, 5129, 5524, 4442, 5640, 5641, 4478, 4471, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5548, 4255, 4251, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5131, 5639, 5638, 5637, 5101, 5100, 5099]
private def fp_45 : Pool := [5647, 5646, 5129, 5524, 4442, 5640, 5641, 4478, 4471, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5548, 4255, 4251, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5131, 5639, 5638, 5637, 5101, 5100, 5099, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5643, 5644, 5645, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538]
private def fp_46 : Pool := [5646, 5129, 5524, 4442, 5640, 5641, 4478, 4471, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5548, 4255, 4251, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5131, 5639, 5638, 5637, 5101, 5100, 5099, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5643, 5644, 5645, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538]
private def fp_47 : Pool := [5640, 5641, 4478, 4471, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5548, 4255, 4251, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5131, 5639, 5638, 5637, 5101, 5100, 5099, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5643, 5644, 5645, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538]
private def fp_48 : Pool := [5640, 4254, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5131, 5639, 5638, 5637, 5101, 5100, 5099, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5643, 5644, 5645, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 4255, 5548, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 4471, 4478]
private def fp_49 : Pool := [5647, 5640, 4254, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5131, 5639, 5638, 5637, 5101, 5100, 5099, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5643, 5644, 5645, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 4255, 5548, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 4471, 4478]
private def fp_50 : Pool := [4442, 5647, 5640, 4254, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5131, 5639, 5638, 5637, 5101, 5100, 5099, 5648, 5649, 5650, 5651, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5643, 5644, 5645, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 4255, 5548, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 4471, 4478]
private def fp_51 : Pool := [5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5643, 5644, 5645, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 4255, 5548, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 4471, 4478, 5651, 5650, 5649, 5648, 5099, 5100, 5101, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5640, 5647]
private def fp_52 : Pool := [5524, 5129, 5646, 5102, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5643, 5644, 5645, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 4255, 5548, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 4471, 4478, 5651, 5650, 5649, 5648, 5099, 5100, 5101, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5640, 5647]
private def fp_53 : Pool := [5563, 4253, 5533, 5535, 5578, 5575, 4251, 4255, 5548, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 4471, 4478, 5651, 5650, 5649, 5648, 5099, 5100, 5101, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5640, 5647, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5645, 5644, 5643, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5102, 5646, 5129]
private def fr2_a : List Wire := [4893, 4892, 4891, 4890, 4889, 4888, 4887, 4886, 4832, 4629, 4628, 4627, 4626, 4625, 4624, 4623, 4622, 4621, 4620, 4619, 4618, 4617, 4616, 4615, 4614, 4613, 4612, 4611, 4610, 4609, 4608, 4607, 4606, 4605, 4604, 4603, 4602, 4601, 4600, 4599, 4598, 4597, 4596, 4595, 4594, 4593, 4592, 4591, 4590, 4589, 4588, 4587, 4586, 4585, 4584, 4583, 4582, 4581, 4580, 4579, 4578, 4577, 4576, 4575, 4574, 4573, 4572, 4571, 4570, 4569, 4568, 4567, 4566, 4565, 4564, 4563, 4562, 4561, 4560, 4559, 4558, 4557, 4556, 4555, 4554, 4553, 4552, 4551, 4550, 4549, 4548, 4547, 4546, 4545, 4544, 4543, 4542, 4541, 4540, 4539, 4538, 4537, 4536, 4535, 4534, 4533, 4532, 4531, 4530, 4529, 4528, 4527, 4526, 4525, 4524, 4523, 4522, 4521, 4520, 4519, 4518, 4517, 4516, 4515, 4514, 4513, 4512, 4511, 4510, 4509, 4258, 4257]
private def fr2_b : List Wire := [4892, 4891, 4890, 4889, 4888, 4887, 4886, 4832, 4629, 4628, 4627, 4626, 4625, 4624, 4623, 4622, 4621, 4620, 4619, 4618, 4617, 4616, 4615, 4614, 4613, 4612, 4611, 4610, 4609, 4608, 4607, 4606, 4605, 4604, 4603, 4602, 4601, 4600, 4599, 4598, 4597, 4596, 4595, 4594, 4593, 4592, 4591, 4590, 4589, 4588, 4587, 4586, 4585, 4584, 4583, 4582, 4581, 4580, 4579, 4578, 4577, 4576, 4575, 4574, 4573, 4572, 4571, 4570, 4569, 4568, 4567, 4566, 4565, 4564, 4563, 4562, 4561, 4560, 4559, 4558, 4557, 4556, 4555, 4554, 4553, 4552, 4551, 4550, 4549, 4548, 4547, 4546, 4545, 4544, 4543, 4542, 4541, 4540, 4539, 4538, 4537, 4536, 4535, 4534, 4533, 4532, 4531, 4530, 4529, 4528, 4527, 4526, 4525, 4524, 4523, 4522, 4521, 4520, 4519, 4518, 4517, 4516, 4515, 4514, 4513, 4512, 4511, 4510, 4509, 4258, 4257]
private def fr2_c : List Wire := [4892, 4891, 4890, 4889, 4888, 4887, 4886, 4832, 4629, 4628, 4627, 4626, 4625, 4624, 4623, 4622, 4621, 4620, 4619, 4618, 4617, 4616, 4615, 4614, 4613, 4612, 4611, 4610, 4609, 4608, 4607, 4606, 4605, 4604, 4603, 4602, 4601, 4600, 4599, 4598, 4597, 4596, 4595, 4594, 4593, 4592, 4591, 4590, 4589, 4588, 4587, 4586, 4585, 4584, 4583, 4582, 4581, 4580, 4579, 4578, 4577, 4576, 4575, 4574, 4573, 4572, 4571, 4570, 4569, 4568, 4567, 4566, 4565, 4564, 4563, 4562, 4561, 4560, 4559, 4558, 4557, 4556, 4555, 4554, 4553, 4552, 4551, 4550, 4549, 4548, 4547, 4546, 4545, 4544, 4543, 4542, 4541, 4540, 4539, 4538, 4537, 4536, 4535, 4534, 4533, 4532, 4531, 4530, 4529, 4528, 4527, 4526, 4525, 4524, 4523, 4522, 4521, 4520, 4519, 4518, 4517, 4516, 4515, 4514, 4513, 4512, 4511, 4510, 4509, 4258]
private def fr4_a : List Wire := [5028, 5027, 5127, 5026, 5126, 5025, 5125, 5024, 5124, 5023, 5123, 5022, 5122, 5020, 5121, 5018, 5120, 5017, 5119, 5015, 5118, 5013, 5117, 5012, 5116, 5010, 5115, 5008, 5114, 5007, 5113, 5005, 5112, 5003, 5111, 5002, 5110, 5000, 4958, 4998, 4959, 4997, 4960, 4995, 4961, 4993, 4962, 4992, 4963, 4990, 4965, 4988, 4967, 4987, 4968, 4985, 4970, 4983, 4972, 4982, 4973, 4980, 4975, 4978, 4977, 5453, 5454, 5455, 5456, 5457, 5458, 5459, 5460, 5461, 5462, 5463, 5464, 5465, 5466, 5467, 5468, 5469, 5470, 5471, 5472, 5473, 5474, 5475, 5476, 5477, 5478, 5479, 5480, 5481, 5482, 5483, 5484, 5485, 5486, 5487, 5488, 5489, 5490, 5491, 5492, 5493, 5494, 5495, 5496, 5497, 5498, 5499, 5500, 5501, 5502, 5503, 5504, 5505, 5506, 5507, 5508, 5509, 5510, 5511, 5512, 5513, 5514, 5515, 5516, 5517, 5518, 5519, 5520, 5521, 5522, 4893]
private def fr4_b : List Wire := [5127, 5026, 5126, 5025, 5125, 5024, 5124, 5023, 5123, 5022, 5122, 5020, 5121, 5018, 5120, 5017, 5119, 5015, 5118, 5013, 5117, 5012, 5116, 5010, 5115, 5008, 5114, 5007, 5113, 5005, 5112, 5003, 5111, 5002, 5110, 5000, 4958, 4998, 4959, 4997, 4960, 4995, 4961, 4993, 4962, 4992, 4963, 4990, 4965, 4988, 4967, 4987, 4968, 4985, 4970, 4983, 4972, 4982, 4973, 4980, 4975, 4978, 4977, 5453, 5454, 5455, 5456, 5457, 5458, 5459, 5460, 5461, 5462, 5463, 5464, 5465, 5466, 5467, 5468, 5469, 5470, 5471, 5472, 5473, 5474, 5475, 5476, 5477, 5478, 5479, 5480, 5481, 5482, 5483, 5484, 5485, 5486, 5487, 5488, 5489, 5490, 5491, 5492, 5493, 5494, 5495, 5496, 5497, 5498, 5499, 5500, 5501, 5502, 5503, 5504, 5505, 5506, 5507, 5508, 5509, 5510, 5511, 5512, 5513, 5514, 5515, 5516, 5517, 5518, 5519, 5520, 5521, 5522, 4893]
private def fr1_b : List Wire := [4312, 4313, 4314, 4315, 4316, 4317, 4318, 4319, 4320, 4321, 4322, 4323, 4324, 4325, 4326, 4327, 4328, 4329, 4330, 4331, 4332, 4333, 4334, 4335, 4336, 4337, 4338, 4339, 4340, 4341, 4342, 4343, 4344, 4345, 4346, 4347, 4348, 4349, 4350, 4351, 4352, 4353, 4354, 4355, 4356, 4357, 4358, 4359, 4360, 4361, 4362, 4363, 4364, 4365, 4366, 4367, 4368, 4369, 4370, 4371, 4372, 4373, 4374, 4375, 4376, 4377, 4378, 4379, 4380, 4381, 4382, 4383, 4384, 4385, 4386, 4387, 4388, 4389, 4390, 4391, 4392, 4393, 4394, 4395, 4396, 4397, 4398, 4399, 4400, 4401, 4402, 4403, 4404, 4405, 4406, 4407, 4408, 4409, 4410, 4411, 4412, 4413, 4414, 4415, 4416, 4417, 4418, 4419, 4420, 4421, 4422, 4423, 4424, 4425, 4426, 4427, 4428, 4429, 4430, 4431, 4432, 4433, 4434, 4435, 4436, 4437, 4438, 4439, 4440, 4441, 4442]
private def fr1_c : List Wire := [4312, 4313, 4314, 4315, 4316, 4317, 4318, 4319, 4320, 4321, 4322, 4323, 4324, 4325, 4326, 4327, 4328, 4329, 4330, 4331, 4332, 4333, 4334, 4335, 4336, 4337, 4338, 4339, 4340, 4341, 4342, 4343, 4344, 4345, 4346, 4347, 4348, 4349, 4350, 4351, 4352, 4353, 4354, 4355, 4356, 4357, 4358, 4359, 4360, 4361, 4362, 4363, 4364, 4365, 4366, 4367, 4368, 4369, 4370, 4371, 4372, 4373, 4374, 4375, 4376, 4377, 4378, 4379, 4380, 4381, 4382, 4383, 4384, 4385, 4386, 4387, 4388, 4389, 4390, 4391, 4392, 4393, 4394, 4395, 4396, 4397, 4398, 4399, 4400, 4401, 4402, 4403, 4404, 4405, 4406, 4407, 4408, 4409, 4410, 4411, 4412, 4413, 4414, 4415, 4416, 4417, 4418, 4419, 4420, 4421, 4422, 4423, 4424, 4425, 4426, 4427, 4428, 4429, 4430, 4431, 4432, 4433, 4434, 4435, 4436, 4437, 4438, 4439, 4440, 4441]
private def fr3_b : List Wire := [5031, 5032, 5096, 5033, 5095, 5034, 5094, 5035, 5093, 5036, 5092, 5037, 5091, 5038, 5090, 5039, 5089, 5040, 5088, 5041, 5087, 5042, 5086, 5043, 5085, 5044, 5084, 5045, 5083, 5046, 5082, 5047, 5081, 5048, 5080, 5049, 5079, 5050, 5078, 5051, 5077, 5052, 5076, 5053, 5075, 5054, 5074, 5055, 5073, 5056, 5072, 5057, 5071, 5058, 5070, 5059, 5069, 5060, 5068, 5061, 5067, 5062, 5066, 5063, 5065, 5064, 5452, 5451, 5450, 5449, 5448, 5447, 5446, 5445, 5444, 5443, 5442, 5441, 5440, 5439, 5438, 5437, 5436, 5435, 5434, 5433, 5432, 5431, 5430, 5429, 5428, 5427, 5426, 5425, 5424, 5423, 5422, 5421, 5420, 5419, 5418, 5417, 5416, 5415, 5414, 5413, 5412, 5411, 5410, 5409, 5408, 5407, 5406, 5405, 5404, 5403, 5402, 5399, 5143, 5142, 5141, 5140, 5139, 5138, 5137, 5136, 5135, 5134, 5133, 5132, 5131, 5130, 5129, 5128]
private def fr3_c : List Wire := [5524, 5031, 5032, 5096, 5033, 5095, 5034, 5094, 5035, 5093, 5036, 5092, 5037, 5091, 5038, 5090, 5039, 5089, 5040, 5088, 5041, 5087, 5042, 5086, 5043, 5085, 5044, 5084, 5045, 5083, 5046, 5082, 5047, 5081, 5048, 5080, 5049, 5079, 5050, 5078, 5051, 5077, 5052, 5076, 5053, 5075, 5054, 5074, 5055, 5073, 5056, 5072, 5057, 5071, 5058, 5070, 5059, 5069, 5060, 5068, 5061, 5067, 5062, 5066, 5063, 5065, 5064, 5452, 5451, 5450, 5449, 5448, 5447, 5446, 5445, 5444, 5443, 5442, 5441, 5440, 5439, 5438, 5437, 5436, 5435, 5434, 5433, 5432, 5431, 5430, 5429, 5428, 5427, 5426, 5425, 5424, 5423, 5422, 5421, 5420, 5419, 5418, 5417, 5416, 5415, 5414, 5413, 5412, 5411, 5410, 5409, 5408, 5407, 5406, 5405, 5404, 5403, 5402, 5399, 5143, 5142, 5141, 5140, 5139, 5138, 5137, 5136, 5135, 5134, 5133, 5132, 5131, 5130, 5129, 5128]
private def fr3_d : List Wire := [5031, 5032, 5096, 5033, 5095, 5034, 5094, 5035, 5093, 5036, 5092, 5037, 5091, 5038, 5090, 5039, 5089, 5040, 5088, 5041, 5087, 5042, 5086, 5043, 5085, 5044, 5084, 5045, 5083, 5046, 5082, 5047, 5081, 5048, 5080, 5049, 5079, 5050, 5078, 5051, 5077, 5052, 5076, 5053, 5075, 5054, 5074, 5055, 5073, 5056, 5072, 5057, 5071, 5058, 5070, 5059, 5069, 5060, 5068, 5061, 5067, 5062, 5066, 5063, 5065, 5064, 5452, 5451, 5450, 5449, 5448, 5447, 5446, 5445, 5444, 5443, 5442, 5441, 5440, 5439, 5438, 5437, 5436, 5435, 5434, 5433, 5432, 5431, 5430, 5429, 5428, 5427, 5426, 5425, 5424, 5423, 5422, 5421, 5420, 5419, 5418, 5417, 5416, 5415, 5414, 5413, 5412, 5411, 5410, 5409, 5408, 5407, 5406, 5405, 5404, 5403, 5402, 5399, 5143, 5142, 5141, 5140, 5139, 5138, 5137, 5136, 5135, 5134, 5133, 5132, 5131, 5130, 5129, 5128]
private def fr3_e : List Wire := [5031, 5032, 5096, 5033, 5095, 5034, 5094, 5035, 5093, 5036, 5092, 5037, 5091, 5038, 5090, 5039, 5089, 5040, 5088, 5041, 5087, 5042, 5086, 5043, 5085, 5044, 5084, 5045, 5083, 5046, 5082, 5047, 5081, 5048, 5080, 5049, 5079, 5050, 5078, 5051, 5077, 5052, 5076, 5053, 5075, 5054, 5074, 5055, 5073, 5056, 5072, 5057, 5071, 5058, 5070, 5059, 5069, 5060, 5068, 5061, 5067, 5062, 5066, 5063, 5065, 5064, 5452, 5451, 5450, 5449, 5448, 5447, 5446, 5445, 5444, 5443, 5442, 5441, 5440, 5439, 5438, 5437, 5436, 5435, 5434, 5433, 5432, 5431, 5430, 5429, 5428, 5427, 5426, 5425, 5424, 5423, 5422, 5421, 5420, 5419, 5418, 5417, 5416, 5415, 5414, 5413, 5412, 5411, 5410, 5409, 5408, 5407, 5406, 5405, 5404, 5403, 5402, 5399, 5143, 5142, 5141, 5140, 5139, 5138, 5137, 5136, 5135, 5134, 5133, 5132, 5131, 5130]
private def fr3_f : List Wire := [5031, 5032, 5096, 5033, 5095, 5034, 5094, 5035, 5093, 5036, 5092, 5037, 5091, 5038, 5090, 5039, 5089, 5040, 5088, 5041, 5087, 5042, 5086, 5043, 5085, 5044, 5084, 5045, 5083, 5046, 5082, 5047, 5081, 5048, 5080, 5049, 5079, 5050, 5078, 5051, 5077, 5052, 5076, 5053, 5075, 5054, 5074, 5055, 5073, 5056, 5072, 5057, 5071, 5058, 5070, 5059, 5069, 5060, 5068, 5061, 5067, 5062, 5066, 5063, 5065, 5064, 5452, 5451, 5450, 5449, 5448, 5447, 5446, 5445, 5444, 5443, 5442, 5441, 5440, 5439, 5438, 5437, 5436, 5435, 5434, 5433, 5432, 5431, 5430, 5429, 5428, 5427, 5426, 5425, 5424, 5423, 5422, 5421, 5420, 5419, 5418, 5417, 5416, 5415, 5414, 5413, 5412, 5411, 5410, 5409, 5408, 5407, 5406, 5405, 5404, 5403, 5402, 5399, 5143, 5142, 5141, 5140, 5139, 5138, 5137, 5136, 5135, 5134, 5133, 5132]
private def fr5_b : List Wire := [4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103, 5102, 5101, 5100, 5099, 5098, 5097]
private def fr5_c : List Wire := [4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103, 5102, 5101, 5100, 5099, 5098]
private def fr5_d : List Wire := [4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103, 5102]
private def fr5_e : List Wire := [5647, 4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103, 5102]
private def fr5_f : List Wire := [5647, 4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103, 5102, 5646, 5129, 5524, 4442]
private def fr5_g : List Wire := [4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103, 5102, 5646, 5129, 5524, 4442]
private def fr5_h : List Wire := [4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103, 5102, 5646, 5129, 5524]
private def fr5_i : List Wire := [4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103]
private def eF_0 : Env := [(4313, .const false), (4892, .const false), (4893, .var 4312 false), (4251, .const true), (5030, .const false), (5031, .const false), (5028, .const true), (5027, .const false), (5127, .const false), (4478, .var 450 false), (4471, .const false), (4256, .const false), (4255, .const false), (5548, .const false), (5569, .const false), (5540, .const false), (5528, .const false), (5577, .const false), (5534, .const false), (4261, .const false), (5640, .const false), (5641, .const false), (5652, .const false), (5655, .const false)]
private def eF_1 : Env := [(5655, .const false), (5652, .const false), (5641, .const false), (5640, .const false), (4261, .const false), (5534, .const false), (5577, .const false), (5528, .const false), (5540, .const false), (4893, .const false), (4255, .const false), (5548, .const false), (5569, .const false), (4313, .const false), (4892, .const false), (4251, .const true), (5030, .const false), (5031, .const false), (5028, .const true), (5027, .const false), (5127, .const false), (4478, .var 450 false), (4471, .const false), (4256, .const false)]
private def eF_2 : Env := [(4255, .const false), (5548, .const false), (5569, .const false), (5655, .const false), (5652, .const false), (5641, .const false), (5640, .const false), (4261, .const false), (5540, .const false), (5528, .const false), (5577, .const false), (5534, .const false), (4313, .const false), (4892, .const false), (4251, .const true), (5030, .const false), (5031, .const false), (5028, .const false), (5027, .const false), (5127, .const false), (4478, .var 450 false), (4471, .const false), (4256, .const false)]
private def eF_3 : Env := [(5540, .const false), (5528, .const false), (5577, .const false), (5534, .const false), (4255, .const false), (5548, .const false), (4261, .const false), (5640, .const false), (5641, .const false), (5652, .const false), (5655, .const false), (5569, .const false), (5028, .const false), (4313, .var 4312 false), (4892, .const false), (4251, .const true), (5030, .const false), (5031, .const false), (5027, .const false), (5127, .const false), (4478, .var 450 false), (4471, .const false)]
private def eF_4 : Env := [(4261, .const false), (5640, .const false), (5641, .const false), (5652, .const false), (5655, .const false), (5569, .const false), (5540, .const false), (5528, .const false), (5027, .const false), (5548, .const false), (4255, .const false), (5534, .const false), (5577, .const false), (4892, .const false), (4251, .const true), (5030, .const false), (5031, .const false), (5127, .const false), (4478, .var 450 false), (4471, .const false)]
private def eF_5 : Env := [(5027, .const false), (5548, .const false), (4255, .const false), (5534, .const false), (5577, .const false), (4261, .const false), (5640, .const false), (5641, .const false), (5652, .const false), (5528, .const false), (5540, .const false), (5569, .const false), (5655, .const false), (4892, .const false), (4251, .const true), (5030, .const false), (5031, .const false), (5127, .const false), (4478, .var 450 false), (4471, .const false)]
private def eF_6 : Env := [(5528, .const false), (5540, .const false), (5569, .const false), (5655, .const false), (5027, .const false), (5652, .const false), (5641, .const false), (5640, .const false), (4261, .const false), (5577, .const false), (5534, .const false), (4255, .const false), (5548, .const false), (4892, .const false), (4251, .const true), (5030, .const false), (5031, .const false), (5127, .const false), (4478, .var 450 false), (4471, .const false)]
private def eF_7 : Env := [(5652, .const false), (5641, .const false), (5640, .const false), (4261, .const false), (5577, .const false), (5534, .const false), (4255, .const false), (5548, .const false), (5528, .const false), (5540, .const false), (5569, .const false), (5031, .var 4312 false), (5027, .const false), (5655, .const false), (4892, .const false), (4251, .const true), (5030, .const false), (5127, .const false), (4478, .var 450 false), (4471, .const false)]
private def eF_8 : Env := [(5027, .const false), (5655, .const false), (5652, .const false), (5641, .const false), (5640, .const false), (4261, .const false), (5577, .const false), (5534, .const false), (4255, .const false), (5548, .const false), (5540, .const false), (5528, .const false), (5031, .var 4312 false), (4892, .const false), (4251, .const true), (5030, .const false), (5127, .const false), (4478, .var 450 false), (4471, .const false)]
private def eF_9 : Env := [(5540, .const false), (5528, .const false), (5027, .const false), (5655, .const false), (5652, .const false), (4251, .var 5569 false), (5534, .const false), (5577, .const false), (4261, .const false), (5640, .const false), (5641, .const false), (4255, .const false), (5548, .const false), (5031, .var 4312 false), (4892, .const false), (5030, .const false), (5127, .const false), (4478, .var 450 false), (4471, .const false)]
private def eF_10 : Env := [(5534, .const false), (5577, .const false), (4261, .const false), (5640, .const false), (5641, .const false), (5540, .const false), (5528, .const false), (4251, .const false), (4255, .const false), (5548, .const false), (5569, .const false), (5652, .const false), (5655, .const false), (5027, .const false), (5031, .var 4312 false), (4892, .const false), (5127, .const false), (4478, .var 450 false), (4471, .const false)]
private def eF_11 : Env := [(4251, .const false), (4255, .const false), (5548, .const false), (5569, .const false), (5652, .const false), (5655, .const false), (5027, .const false), (5534, .const false), (5577, .const false), (4261, .const false), (5640, .const false), (5641, .const false), (5540, .const false), (5528, .const false), (4892, .const false), (5127, .const false), (4478, .var 450 false), (4471, .const false)]
private def eF_12 : Env := [(4251, .const false), (4255, .const false), (5548, .const false), (5569, .const false), (5652, .const false), (5655, .const false), (5027, .const false), (5534, .const false), (5577, .const false), (4261, .const false), (5528, .const false), (5540, .const false), (5641, .const false), (5640, .const false), (4892, .const false), (5127, .const false), (4478, .var 450 false), (4471, .const false)]
private def eF_13 : Env := [(5528, .const false), (5540, .const false), (5641, .const false), (5640, .const false), (4251, .const false), (4255, .const false), (5548, .const false), (5569, .const false), (5131, .const false), (4261, .const false), (5577, .const false), (5534, .const false), (5027, .const false), (5655, .const false), (5652, .const false), (4892, .const false), (5127, .const false), (4478, .var 450 false), (4471, .const false)]
private def eF_14 : Env := [(5131, .const false), (4261, .const false), (5577, .const false), (5534, .const false), (5027, .const false), (5655, .const false), (5652, .const false), (5528, .const false), (5540, .const false), (5641, .const false), (5640, .const false), (4478, .const false), (5548, .const false), (4255, .const false), (4251, .const false), (4892, .const false), (5127, .const false)]
private def eF_15 : Env := [(5548, .const false), (4255, .const false), (4251, .const false), (5131, .const false), (4261, .const false), (5577, .const false), (5534, .const false), (5027, .const false), (5655, .const false), (5652, .const false), (5540, .const false), (5528, .const false), (4478, .const false), (4892, .const false), (5127, .const false)]
private def eF_16 : Env := [(5540, .const false), (5528, .const false), (5548, .const false), (4255, .const false), (4251, .const false), (5131, .const false), (4471, .const false), (4478, .const false), (5641, .const false), (5640, .const false), (5652, .const false), (5655, .const false), (5027, .const false), (5534, .const false), (5577, .const false), (4261, .const false), (4892, .const false), (5127, .const false)]
private def eF_17 : Env := [(4471, .const false), (4478, .const false), (5641, .const false), (5640, .const false), (5652, .const false), (5655, .const false), (5027, .const false), (5534, .const false), (5577, .const false), (4261, .const false), (5540, .const false), (5528, .const false), (5131, .const false), (4251, .const false), (4255, .const false), (5548, .const false), (4892, .const false), (5127, .const false)]
private def eF_18 : Env := [(5131, .const false), (4251, .const false), (4255, .const false), (5548, .const false), (4471, .const false), (4478, .const false), (5641, .const false), (5640, .const false), (5528, .const false), (5540, .const false), (4261, .const false), (5577, .const false), (5534, .const false), (5027, .const false), (5655, .const false), (5652, .const false), (4892, .const false), (5127, .const false)]
private def eF_19 : Env := [(5528, .const false), (5540, .const false), (4261, .const false), (5577, .const false), (5534, .const false), (5027, .const false), (5655, .const false), (5652, .const false), (5131, .const false), (4478, .const false), (4471, .const false), (5548, .const false), (4255, .const false), (4251, .const false), (5640, .const false), (4892, .const false), (5127, .const false)]
private def eF_20 : Env := [(4478, .const false), (4471, .const false), (5548, .const false), (4255, .const false), (4251, .const false), (5528, .const false), (5540, .const false), (4261, .const false), (5577, .const false), (5534, .const false), (5027, .const false), (5655, .const false), (5652, .const false), (5640, .const false), (5131, .const false), (4892, .const false), (5127, .const false)]
private def eF_21 : Env := [(5640, .const false), (5131, .const false), (4478, .const false), (4471, .const false), (5548, .const false), (4255, .const false), (4251, .const false), (5652, .const false), (5655, .const false), (5027, .const false), (5534, .const false), (5577, .const false), (4261, .const false), (5540, .const false), (5528, .const false), (4892, .const false), (5127, .const false)]
private def rp_1 : Pool := [4893, 5521, 5522, 5520, 5519, 5563, 4253, 5533, 5535, 5578, 5575, 4261, 5548, 4255, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 4471, 4478, 5651, 5650, 5527, 5648, 5099, 5100, 5523, 5129, 5638, 5587, 5131, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5640, 5647, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5645, 4262, 5643, 5644, 4251, 5541, 5584, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5581, 5542, 5102, 5646, 5637]
private def rp_2 : Pool := [5563, 4253, 5533, 5535, 5578, 5575, 4261, 5548, 4255, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 4471, 4478, 5651, 5650, 5527, 5648, 5099, 5100, 5523, 5129, 5638, 5587, 5131, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5640, 5647, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5645, 4262, 5643, 5644, 4251, 5541, 5584, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5581, 5542, 5102, 5646, 5637]
private def rp_3 : Pool := [5524, 5637, 5646, 5102, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5584, 5541, 4251, 5644, 5643, 4262, 5645, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5563, 4253, 5533, 5535, 5578, 5575, 4261, 5548, 4255, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 4471, 4478, 5651, 5650, 5527, 5648, 5099, 5100, 5523, 5129, 5638, 5587, 5131, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5640, 5647]
private def rp_4 : Pool := [5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5584, 5541, 4251, 5644, 5643, 4262, 5645, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5563, 4253, 5533, 5535, 5578, 5575, 4261, 5548, 4255, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 4471, 4478, 5651, 5650, 5527, 5648, 5099, 5100, 5523, 5129, 5638, 5587, 5131, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5640, 5647]
private def rp_5 : Pool := [4442, 5647, 5640, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5131, 5587, 5638, 5129, 5523, 5100, 5099, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5584, 5541, 4251, 5644, 5643, 4262, 5645, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5563, 4253, 5533, 5535, 5578, 5575, 4261, 5548, 4255, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 4471, 4478]
private def rp_6 : Pool := [5647, 5640, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5131, 5587, 5638, 5129, 5523, 5100, 5099, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5584, 5541, 4251, 5644, 5643, 4262, 5645, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5563, 4253, 5533, 5535, 5578, 5575, 4261, 5548, 4255, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 4471, 4478]
private def rp_7 : Pool := [5640, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5131, 5587, 5638, 5129, 5523, 5100, 5099, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5584, 5541, 4251, 5644, 5643, 4262, 5645, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5563, 4253, 5533, 5535, 5578, 5575, 4261, 5548, 4255, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 4471, 4478]
private def rp_8 : Pool := [5640, 5641, 4478, 4471, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 4255, 5548, 4261, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5131, 5587, 5638, 5129, 5523, 5100, 5099, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5584, 5541, 4251, 5644, 5643, 4262, 5645, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538]
private def rp_9 : Pool := [4442, 5102, 5646, 5637, 5640, 5641, 4478, 4471, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 4255, 5548, 4261, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5131, 5587, 5638, 5129, 5523, 5100, 5099, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5584, 5541, 4251, 5644, 5643, 4262, 5645, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538]
private def rp_10 : Pool := [5647, 4442, 5102, 5646, 5637, 5640, 5641, 4478, 4471, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 4255, 5548, 4261, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5131, 5587, 5638, 5129, 5523, 5100, 5099, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5584, 5541, 4251, 5644, 5643, 4262, 5645, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538]
private def rp_11 : Pool := [4257, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5645, 4262, 5643, 5644, 4251, 5541, 5584, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5581, 5542, 5651, 5650, 5527, 5648, 5647, 4442, 5102, 5646, 5637, 5640, 5641, 4478, 4471, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 4255, 5548, 4261, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5131, 5587, 5638, 5129, 5523, 5100, 5099]
private def rp_12 : Pool := [5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5645, 4262, 5643, 5644, 4251, 5541, 5584, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5581, 5542, 5651, 5650, 5527, 5648, 5647, 4442, 5102, 5646, 5637, 5640, 5641, 4478, 4471, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 4255, 5548, 4261, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5131, 5587, 5638, 5129, 5523, 5100, 5099]
private def rp_13 : Pool := [5098, 5099, 5100, 5523, 5129, 5638, 5587, 5131, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 4261, 5548, 4255, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5645, 4262, 5643, 5644, 4251, 5541, 5584, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5581, 5542, 5651, 5650, 5527, 5648, 5647, 4442, 5102, 5646, 5637, 5640, 5641, 4478, 4471]
private def rp_14 : Pool := [5129, 5638, 5587, 5131, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 4261, 5548, 4255, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5645, 4262, 5643, 5644, 4251, 5541, 5584, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5581, 5542, 5651, 5650, 5527, 5648, 5647, 4442, 5102, 5646, 5637, 5640, 5641, 4478, 4471]
private def rp_15 : Pool := [5097, 4471, 4478, 5641, 5640, 5637, 5646, 5102, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5584, 5541, 4251, 5644, 5129, 5638, 5587, 5131, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 4261, 5548, 4255, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5645, 4262, 5643]
private def rp_16 : Pool := [4471, 4478, 5641, 5640, 5637, 5646, 5102, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5584, 5541, 4251, 5644, 5129, 5638, 5587, 5131, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 4261, 5548, 4255, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5645, 4262, 5643]
private def rp_17 : Pool := [5641, 5640, 5637, 5646, 5102, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5584, 5541, 4251, 5644, 5129, 5638, 5587, 5131, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 4261, 5548, 4255, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5645, 4262, 5643]
private def rp_18 : Pool := [5646, 5102, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5584, 5541, 4251, 5644, 5129, 5638, 5587, 5131, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 4261, 5548, 4255, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5645, 4262, 5643]
private def rp_19 : Pool := [5642, 5643, 4262, 5645, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5646, 5102, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5584, 5541, 4251, 5644, 5129, 5638, 5587, 5131, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 4261, 5548, 4255]
private def rp_20 : Pool := [5637, 5640, 5641, 5642, 5643, 4262, 5645, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5646, 5102, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5584, 5541, 4251, 5644, 5129, 5638, 5587, 5131, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 4261, 5548, 4255]
private def rp_21 : Pool := [5640, 5641, 5642, 5643, 4262, 5645, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5646, 5102, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5584, 5541, 4251, 5644, 5129, 5638, 5587, 5131, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 4261, 5548, 4255]
private def rp_22 : Pool := [5569, 4255, 5548, 4261, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5640, 5641, 5642, 5643, 4262, 5645, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5646, 5102, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5584, 5541, 4251, 5644, 5129, 5638, 5587, 5131]
private def rp_23 : Pool := [5637, 5569, 4255, 5548, 4261, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5640, 5641, 5642, 5643, 4262, 5645, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5646, 5102, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5584, 5541, 4251, 5644, 5129, 5638, 5587, 5131]
private def rp_24 : Pool := [5569, 4255, 5548, 4261, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5640, 5641, 5642, 5643, 4262, 5645, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5646, 5102, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5584, 5541, 4251, 5644, 5129, 5638, 5587, 5131]
private def rp_25 : Pool := [5130, 5131, 5587, 5638, 5129, 5644, 4251, 5541, 5584, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5581, 5542, 5651, 5650, 5527, 5648, 5647, 4442, 5569, 4255, 5548, 4261, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5640, 5641, 5642, 5643, 4262, 5645, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5646, 5102]
private def rp_26 : Pool := [5587, 5638, 5129, 5644, 4251, 5541, 5584, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5581, 5542, 5651, 5650, 5527, 5648, 5647, 4442, 5569, 4255, 5548, 4261, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5640, 5641, 5642, 5643, 4262, 5645, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5646, 5102]
private def rp_27 : Pool := [5128, 5102, 5646, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5645, 4262, 5643, 5642, 5641, 5640, 5587, 5638, 5129, 5644, 4251, 5541, 5584, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5581, 5542, 5651, 5650, 5527, 5648, 5647, 4442, 5569, 4255, 5548, 4261, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639]
private def rp_28 : Pool := [5646, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5645, 4262, 5643, 5642, 5641, 5640, 5587, 5638, 5129, 5644, 4251, 5541, 5584, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5581, 5542, 5651, 5650, 5527, 5648, 5647, 4442, 5569, 4255, 5548, 4261, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639]
private def rp_29 : Pool := [5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5645, 4262, 5643, 5642, 5641, 5640, 5587, 5638, 5129, 5644, 4251, 5541, 5584, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5581, 5542, 5651, 5650, 5527, 5648, 5647, 4442, 5569, 4255, 5548, 4261, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639]
private def rp_30 : Pool := [5544, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5645, 4262, 5643, 5642, 5641, 5640, 5587, 5638, 5129, 5644, 4251, 5541, 5584, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5581, 5542, 5651, 5650, 5527, 5648, 5647, 4442, 5569, 4255, 5548, 4261]
private def rp_31 : Pool := [5646, 5544, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5645, 4262, 5643, 5642, 5641, 5640, 5587, 5638, 5129, 5644, 4251, 5541, 5584, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5581, 5542, 5651, 5650, 5527, 5648, 5647, 4442, 5569, 4255, 5548, 4261]
private def rp_32 : Pool := [5030, 4261, 5548, 4255, 5569, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5646, 5544, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5645, 4262, 5643, 5642, 5641, 5640, 5587, 5638, 5129, 5644, 4251, 5541, 5584, 5534]
private def rp_33 : Pool := [5548, 4255, 5569, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5646, 5544, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5645, 4262, 5643, 5642, 5641, 5640, 5587, 5638, 5129, 5644, 4251, 5541, 5584, 5534]
private def rp_34 : Pool := [4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5646, 5544, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5645, 4262, 5643, 5642, 5641, 5640, 5587, 5638, 5129, 5644, 4251, 5541, 5584, 5534]
private def rp_35 : Pool := [4259, 5534, 5584, 5541, 4251, 5644, 5129, 5638, 5587, 5640, 5641, 5642, 5643, 4262, 5645, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5646, 5544, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652]
private def rp_36 : Pool := [5569, 4255, 5548, 4259, 5534, 5584, 5541, 4251, 5644, 5129, 5638, 5587, 5640, 5641, 5642, 5643, 4262, 5645, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5646, 5544, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652]
private def rp_37 : Pool := [4255, 5548, 4259, 5534, 5584, 5541, 4251, 5644, 5129, 5638, 5587, 5640, 5641, 5642, 5643, 4262, 5645, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5646, 5544, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5563, 4253, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652]
private def rp_38 : Pool := [5526, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 4255, 5548, 4259, 5534, 5584, 5541, 4251, 5644, 5129, 5638, 5587, 5640, 5641, 5642, 5643, 4262, 5645, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5646, 5544, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547]
private def rp_39 : Pool := [5569, 5526, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 4255, 5548, 4259, 5534, 5584, 5541, 4251, 5644, 5129, 5638, 5587, 5640, 5641, 5642, 5643, 4262, 5645, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5646, 5544, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547]
private def rp_40 : Pool := [4443, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5544, 5646, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5569, 5526, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 4255, 5548, 4259, 5534, 5584, 5541, 4251, 5644, 5129, 5638, 5587, 5640, 5641, 5642, 5643, 4262, 5645, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581]
private def rp_41 : Pool := [5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5544, 5646, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5569, 5526, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533, 4253, 5563, 4254, 4255, 5548, 4259, 5534, 5584, 5541, 4251, 5644, 5129, 5638, 5587, 5640, 5641, 5642, 5643, 4262, 5645, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581]
private def rp_42 : Pool := [5654, 5581, 5542, 5651, 5650, 5527, 5648, 5647, 4442, 5645, 4262, 5643, 5642, 5641, 5640, 5587, 5638, 5129, 5644, 4251, 5541, 5584, 5534, 4259, 5548, 4255, 4254, 5563, 4253, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5544, 5646, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5569, 5526, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533]
private def rp_43 : Pool := [4256, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5526, 5569, 5577, 5576, 5649, 5570, 5655, 5654, 5581, 5542, 5651, 5650, 5527, 5648, 5647, 4442, 5645, 4262, 5643, 5642, 5641, 5640, 5587, 5638, 5129, 5644, 4251, 5541, 5584, 5534, 4259, 5548, 4255, 4254, 5563, 4253, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5544, 5646, 5567, 5586, 5543, 5525, 5568, 5585, 5027]
private def rp_44 : Pool := [5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5526, 5569, 5577, 5576, 5649, 5570, 5655, 5654, 5581, 5542, 5651, 5650, 5527, 5648, 5647, 4442, 5645, 4262, 5643, 5642, 5641, 5640, 5587, 5638, 5129, 5644, 4251, 5541, 5584, 5534, 4259, 5548, 4255, 4254, 5563, 4253, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5544, 5646, 5567, 5586, 5543, 5525, 5568, 5585, 5027]
private def rp_45 : Pool := [5028, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5646, 5544, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4253, 5563, 4254, 4255, 5548, 4259, 5534, 5584, 5541, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5526, 5569, 5577, 5576, 5649, 5570, 5655, 5654, 5581, 5542, 5651, 5650, 5527, 5648, 5647, 4442, 5645, 4262, 5643, 5642, 5641, 5640, 5587, 5638, 5129, 5644, 4251]
private def rp_46 : Pool := [4256, 5028, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5646, 5544, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4253, 5563, 4254, 4255, 5548, 4259, 5534, 5584, 5541, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5526, 5569, 5577, 5576, 5649, 5570, 5655, 5654, 5581, 5542, 5651, 5650, 5527, 5648, 5647, 4442, 5645, 4262, 5643, 5642, 5641, 5640, 5587, 5638, 5129, 5644, 4251]
private def rp_47 : Pool := [5585, 5568, 5525, 5543, 5586, 5567, 5646, 5544, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4253, 5563, 4254, 4255, 5548, 4259, 5534, 5584, 5541, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5526, 5569, 5577, 5576, 5649, 5570, 5655, 5654, 5581, 5542, 5651, 5650, 5527, 5648, 5647, 4442, 5645, 4262, 5643, 5642, 5641, 5640, 5587, 5638, 5129, 5644, 4251]
private def rp_48 : Pool := [4260, 4251, 5644, 5129, 5638, 5587, 5640, 5641, 5642, 5643, 4262, 5645, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5654, 5655, 5570, 5649, 5576, 5577, 5569, 5526, 5652, 5585, 5568, 5525, 5543, 5586, 5567, 5646, 5544, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4253, 5563, 4254, 4255, 5548, 4259, 5534, 5584, 5541, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540]
private def rp_49 : Pool := [5027, 5028, 4256, 4260, 4251, 5644, 5129, 5638, 5587, 5640, 5641, 5642, 5643, 4262, 5645, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5654, 5655, 5570, 5649, 5576, 5577, 5569, 5526, 5652, 5585, 5568, 5525, 5543, 5586, 5567, 5646, 5544, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4253, 5563, 4254, 4255, 5548, 4259, 5534, 5584, 5541, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540]
private def rp_50 : Pool := [4256, 4260, 4251, 5644, 5129, 5638, 5587, 5640, 5641, 5642, 5643, 4262, 5645, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5654, 5655, 5570, 5649, 5576, 5577, 5569, 5526, 5652, 5585, 5568, 5525, 5543, 5586, 5567, 5646, 5544, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4253, 5563, 4254, 4255, 5548, 4259, 5534, 5584, 5541, 5533, 5535, 5578, 5575, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540]
private def rp_51 : Pool := [4256, 5583, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533, 5541, 5584, 5534, 4259, 4260, 4251, 5644, 5129, 5638, 5587, 5640, 5641, 5642, 5643, 4262, 5645, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5654, 5655, 5570, 5649, 5576, 5577, 5569, 5526, 5652, 5585, 5568, 5525, 5543, 5586, 5567, 5646, 5544, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4253, 5563, 4254, 4255, 5548]
private def rp_52 : Pool := [5519, 4256, 5583, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533, 5541, 5584, 5534, 4259, 4260, 4251, 5644, 5129, 5638, 5587, 5640, 5641, 5642, 5643, 4262, 5645, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5654, 5655, 5570, 5649, 5576, 5577, 5569, 5526, 5652, 5585, 5568, 5525, 5543, 5586, 5567, 5646, 5544, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4253, 5563, 4254, 4255, 5548]
private def rp_53 : Pool := [4256, 5583, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533, 5541, 5584, 5534, 4259, 4260, 4251, 5644, 5129, 5638, 5587, 5640, 5641, 5642, 5643, 4262, 5645, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5654, 5655, 5570, 5649, 5576, 5577, 5569, 5526, 5652, 5585, 5568, 5525, 5543, 5586, 5567, 5646, 5544, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4253, 5563, 4254, 4255, 5548]
private def rp_54 : Pool := [4256, 5562, 5548, 4255, 4254, 5563, 4253, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5544, 5646, 5567, 5586, 5543, 5525, 5568, 5585, 5652, 5526, 5569, 5577, 5576, 5649, 5570, 5583, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5575, 5578, 5535, 5533, 5541, 5584, 5534, 4259, 4260, 4251, 5644, 5129, 5638, 5587, 5640, 5641, 5642, 5643, 4262, 5645, 4442, 5647, 5648, 5527, 5650, 5651, 5542, 5581, 5654, 5655]
private def rr4_1 : List Wire := [5127, 5026, 5126, 5025, 5125, 5024, 5124, 5023, 5123, 5022, 5122, 5020, 5121, 5018, 5120, 5017, 5119, 5015, 5118, 5013, 5117, 5012, 5116, 5010, 5115, 5008, 5114, 5007, 5113, 5005, 5112, 5003, 5111, 5002, 5110, 5000, 4958, 4998, 4959, 4997, 4960, 4995, 4961, 4993, 4962, 4992, 4963, 4990, 4965, 4988, 4967, 4987, 4968, 4985, 4970, 4983, 4972, 4982, 4973, 4980, 4975, 4978, 4977, 5453, 5454, 5455, 5456, 5457, 5458, 5459, 5460, 5461, 5462, 5463, 5464, 5465, 5466, 5467, 5468, 5469, 5470, 5471, 5472, 5473, 5474, 5475, 5476, 5477, 5478, 5479, 5480, 5481, 5482, 5483, 5484, 5485, 5486, 5487, 5488, 5489, 5490, 5491, 5492, 5493, 5494, 5495, 5496, 5497, 5498, 5499, 5500, 5501, 5502, 5503, 5504, 5505, 5506, 5507, 5508, 5509, 5510, 5511, 5512, 5513, 5514, 5515, 5516, 5517, 5518]
private def rr4_2 : List Wire := [5127, 5026, 5126, 5025, 5125, 5024, 5124, 5023, 5123, 5022, 5122, 5020, 5121, 5018, 5120, 5017, 5119, 5015, 5118, 5013, 5117, 5012, 5116, 5010, 5115, 5008, 5114, 5007, 5113, 5005, 5112, 5003, 5111, 5002, 5110, 5000, 4958, 4998, 4959, 4997, 4960, 4995, 4961, 4993, 4962, 4992, 4963, 4990, 4965, 4988, 4967, 4987, 4968, 4985, 4970, 4983, 4972, 4982, 4973, 4980, 4975, 4978, 4977, 5453, 5454, 5455, 5456, 5457, 5458, 5459, 5460, 5461, 5462, 5463, 5464, 5465, 5466, 5467, 5468, 5469, 5470, 5471, 5472, 5473, 5474, 5475, 5476, 5477, 5478, 5479, 5480, 5481, 5482, 5483, 5484, 5485, 5486, 5487, 5488, 5489, 5490, 5491, 5492, 5493, 5494, 5495, 5496, 5497, 5498, 5499, 5500, 5501, 5502, 5503, 5504, 5505, 5506, 5507, 5508, 5509, 5510, 5511, 5512, 5513, 5514, 5515, 5516, 5517, 5518, 4893, 5521, 5522, 5520, 5519]
private def rr4_3 : List Wire := [5027, 5028, 5127, 5026, 5126, 5025, 5125, 5024, 5124, 5023, 5123, 5022, 5122, 5020, 5121, 5018, 5120, 5017, 5119, 5015, 5118, 5013, 5117, 5012, 5116, 5010, 5115, 5008, 5114, 5007, 5113, 5005, 5112, 5003, 5111, 5002, 5110, 5000, 4958, 4998, 4959, 4997, 4960, 4995, 4961, 4993, 4962, 4992, 4963, 4990, 4965, 4988, 4967, 4987, 4968, 4985, 4970, 4983, 4972, 4982, 4973, 4980, 4975, 4978, 4977, 5453, 5454, 5455, 5456, 5457, 5458, 5459, 5460, 5461, 5462, 5463, 5464, 5465, 5466, 5467, 5468, 5469, 5470, 5471, 5472, 5473, 5474, 5475, 5476, 5477, 5478, 5479, 5480, 5481, 5482, 5483, 5484, 5485, 5486, 5487, 5488, 5489, 5490, 5491, 5492, 5493, 5494, 5495, 5496, 5497, 5498, 5499, 5500, 5501, 5502, 5503, 5504, 5505, 5506, 5507, 5508, 5509, 5510, 5511, 5512, 5513, 5514, 5515, 5516, 5517, 5518, 4893, 5521, 5522, 5520, 5519]
private def rr4_4 : List Wire := [5027, 5028, 5127, 5026, 5126, 5025, 5125, 5024, 5124, 5023, 5123, 5022, 5122, 5020, 5121, 5018, 5120, 5017, 5119, 5015, 5118, 5013, 5117, 5012, 5116, 5010, 5115, 5008, 5114, 5007, 5113, 5005, 5112, 5003, 5111, 5002, 5110, 5000, 4958, 4998, 4959, 4997, 4960, 4995, 4961, 4993, 4962, 4992, 4963, 4990, 4965, 4988, 4967, 4987, 4968, 4985, 4970, 4983, 4972, 4982, 4973, 4980, 4975, 4978, 4977, 5453, 5454, 5455, 5456, 5457, 5458, 5459, 5460, 5461, 5462, 5463, 5464, 5465, 5466, 5467, 5468, 5469, 5470, 5471, 5472, 5473, 5474, 5475, 5476, 5477, 5478, 5479, 5480, 5481, 5482, 5483, 5484, 5485, 5486, 5487, 5488, 5489, 5490, 5491, 5492, 5493, 5494, 5495, 5496, 5497, 5498, 5499, 5500, 5501, 5502, 5503, 5504, 5505, 5506, 5507, 5508, 5509, 5510, 5511, 5512, 5513, 5514, 5515, 5516, 5517, 5518, 4893, 5521, 5522, 5520]
private def rr5_1 : List Wire := [4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103, 5524, 5637, 5646, 5102]
private def rr5_2 : List Wire := [4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103, 5524, 5637, 5646, 5102, 4442]
private def rr5_3 : List Wire := [5647, 4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103, 5524, 5637, 5646, 5102, 4442]
private def rr5_4 : List Wire := [5647, 4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103, 5524]
private def rr5_5 : List Wire := [4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103, 5524]
private def rr5_6 : List Wire := [4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103, 5524, 5098, 5099, 5100, 5523]
private def rr5_7 : List Wire := [4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103, 5524, 5098, 5099, 5100, 5523, 5097]
private def rr5_8 : List Wire := [4471, 4478, 4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4953, 4896, 4952, 4897, 4951, 4898, 4950, 4899, 4949, 4900, 4948, 4901, 4947, 4902, 4946, 4903, 4945, 4904, 4944, 4905, 4943, 4906, 4942, 4907, 4941, 4908, 4940, 4909, 4939, 4910, 4938, 4911, 4937, 4912, 4936, 4913, 4935, 4914, 4934, 4915, 4933, 4916, 4932, 4917, 4931, 4918, 4930, 4919, 4929, 4920, 4928, 4921, 4927, 4922, 4926, 4923, 4925, 4924, 5109, 5108, 5107, 5106, 5105, 5104, 5103, 5524, 5098, 5099, 5100, 5523, 5097]
private def rr2_1 : List Wire := [4892, 4891, 4890, 4889, 4888, 4887, 4886, 4832, 4629, 4628, 4627, 4626, 4625, 4624, 4623, 4622, 4621, 4620, 4619, 4618, 4617, 4616, 4615, 4614, 4613, 4612, 4611, 4610, 4609, 4608, 4607, 4606, 4605, 4604, 4603, 4602, 4601, 4600, 4599, 4598, 4597, 4596, 4595, 4594, 4593, 4592, 4591, 4590, 4589, 4588, 4587, 4586, 4585, 4584, 4583, 4582, 4581, 4580, 4579, 4578, 4577, 4576, 4575, 4574, 4573, 4572, 4571, 4570, 4569, 4568, 4567, 4566, 4565, 4564, 4563, 4562, 4561, 4560, 4559, 4558, 4557, 4556, 4555, 4554, 4553, 4552, 4551, 4550, 4549, 4548, 4547, 4546, 4545, 4544, 4543, 4542, 4541, 4540, 4539, 4538, 4537, 4536, 4535, 4534, 4533, 4532, 4531, 4530, 4529, 4528, 4527, 4526, 4525, 4524, 4523, 4522, 4521, 4520, 4519, 4518, 4517, 4516, 4515, 4514, 4513, 4512, 4511, 4510, 4509, 4258, 4257]
private def rr2_2 : List Wire := [5519, 4892, 4891, 4890, 4889, 4888, 4887, 4886, 4832, 4629, 4628, 4627, 4626, 4625, 4624, 4623, 4622, 4621, 4620, 4619, 4618, 4617, 4616, 4615, 4614, 4613, 4612, 4611, 4610, 4609, 4608, 4607, 4606, 4605, 4604, 4603, 4602, 4601, 4600, 4599, 4598, 4597, 4596, 4595, 4594, 4593, 4592, 4591, 4590, 4589, 4588, 4587, 4586, 4585, 4584, 4583, 4582, 4581, 4580, 4579, 4578, 4577, 4576, 4575, 4574, 4573, 4572, 4571, 4570, 4569, 4568, 4567, 4566, 4565, 4564, 4563, 4562, 4561, 4560, 4559, 4558, 4557, 4556, 4555, 4554, 4553, 4552, 4551, 4550, 4549, 4548, 4547, 4546, 4545, 4544, 4543, 4542, 4541, 4540, 4539, 4538, 4537, 4536, 4535, 4534, 4533, 4532, 4531, 4530, 4529, 4528, 4527, 4526, 4525, 4524, 4523, 4522, 4521, 4520, 4519, 4518, 4517, 4516, 4515, 4514, 4513, 4512, 4511, 4510, 4509, 4258, 4257]
private def rr1_1 : List Wire := [4312, 4313, 4314, 4315, 4316, 4317, 4318, 4319, 4320, 4321, 4322, 4323, 4324, 4325, 4326, 4327, 4328, 4329, 4330, 4331, 4332, 4333, 4334, 4335, 4336, 4337, 4338, 4339, 4340, 4341, 4342, 4343, 4344, 4345, 4346, 4347, 4348, 4349, 4350, 4351, 4352, 4353, 4354, 4355, 4356, 4357, 4358, 4359, 4360, 4361, 4362, 4363, 4364, 4365, 4366, 4367, 4368, 4369, 4370, 4371, 4372, 4373, 4374, 4375, 4376, 4377, 4378, 4379, 4380, 4381, 4382, 4383, 4384, 4385, 4386, 4387, 4388, 4389, 4390, 4391, 4392, 4393, 4394, 4395, 4396, 4397, 4398, 4399, 4400, 4401, 4402, 4403, 4404, 4405, 4406, 4407, 4408, 4409, 4410, 4411, 4412, 4413, 4414, 4415, 4416, 4417, 4418, 4419, 4420, 4421, 4422, 4423, 4424, 4425, 4426, 4427, 4428, 4429, 4430, 4431, 4432, 4433, 4434, 4435, 4436, 4437, 4438, 4439, 4440, 4441, 5637]
private def rr1_2 : List Wire := [4312, 4313, 4314, 4315, 4316, 4317, 4318, 4319, 4320, 4321, 4322, 4323, 4324, 4325, 4326, 4327, 4328, 4329, 4330, 4331, 4332, 4333, 4334, 4335, 4336, 4337, 4338, 4339, 4340, 4341, 4342, 4343, 4344, 4345, 4346, 4347, 4348, 4349, 4350, 4351, 4352, 4353, 4354, 4355, 4356, 4357, 4358, 4359, 4360, 4361, 4362, 4363, 4364, 4365, 4366, 4367, 4368, 4369, 4370, 4371, 4372, 4373, 4374, 4375, 4376, 4377, 4378, 4379, 4380, 4381, 4382, 4383, 4384, 4385, 4386, 4387, 4388, 4389, 4390, 4391, 4392, 4393, 4394, 4395, 4396, 4397, 4398, 4399, 4400, 4401, 4402, 4403, 4404, 4405, 4406, 4407, 4408, 4409, 4410, 4411, 4412, 4413, 4414, 4415, 4416, 4417, 4418, 4419, 4420, 4421, 4422, 4423, 4424, 4425, 4426, 4427, 4428, 4429, 4430, 4431, 4432, 4433, 4434, 4435, 4436, 4437, 4438, 4439, 4440, 4441, 5637, 4443]
private def rr3_1 : List Wire := [5031, 5032, 5096, 5033, 5095, 5034, 5094, 5035, 5093, 5036, 5092, 5037, 5091, 5038, 5090, 5039, 5089, 5040, 5088, 5041, 5087, 5042, 5086, 5043, 5085, 5044, 5084, 5045, 5083, 5046, 5082, 5047, 5081, 5048, 5080, 5049, 5079, 5050, 5078, 5051, 5077, 5052, 5076, 5053, 5075, 5054, 5074, 5055, 5073, 5056, 5072, 5057, 5071, 5058, 5070, 5059, 5069, 5060, 5068, 5061, 5067, 5062, 5066, 5063, 5065, 5064, 5452, 5451, 5450, 5449, 5448, 5447, 5446, 5445, 5444, 5443, 5442, 5441, 5440, 5439, 5438, 5437, 5436, 5435, 5434, 5433, 5432, 5431, 5430, 5429, 5428, 5427, 5426, 5425, 5424, 5423, 5422, 5421, 5420, 5419, 5418, 5417, 5416, 5415, 5414, 5413, 5412, 5411, 5410, 5409, 5408, 5407, 5406, 5405, 5404, 5403, 5402, 5399, 5143, 5142, 5141, 5140, 5139, 5138, 5137, 5136, 5135, 5134, 5133, 5132, 5130, 5131]
private def rr3_2 : List Wire := [5031, 5032, 5096, 5033, 5095, 5034, 5094, 5035, 5093, 5036, 5092, 5037, 5091, 5038, 5090, 5039, 5089, 5040, 5088, 5041, 5087, 5042, 5086, 5043, 5085, 5044, 5084, 5045, 5083, 5046, 5082, 5047, 5081, 5048, 5080, 5049, 5079, 5050, 5078, 5051, 5077, 5052, 5076, 5053, 5075, 5054, 5074, 5055, 5073, 5056, 5072, 5057, 5071, 5058, 5070, 5059, 5069, 5060, 5068, 5061, 5067, 5062, 5066, 5063, 5065, 5064, 5452, 5451, 5450, 5449, 5448, 5447, 5446, 5445, 5444, 5443, 5442, 5441, 5440, 5439, 5438, 5437, 5436, 5435, 5434, 5433, 5432, 5431, 5430, 5429, 5428, 5427, 5426, 5425, 5424, 5423, 5422, 5421, 5420, 5419, 5418, 5417, 5416, 5415, 5414, 5413, 5412, 5411, 5410, 5409, 5408, 5407, 5406, 5405, 5404, 5403, 5402, 5399, 5143, 5142, 5141, 5140, 5139, 5138, 5137, 5136, 5135, 5134, 5133, 5132, 5130, 5131, 5128, 5102]
private def rr3_3 : List Wire := [5646, 5031, 5032, 5096, 5033, 5095, 5034, 5094, 5035, 5093, 5036, 5092, 5037, 5091, 5038, 5090, 5039, 5089, 5040, 5088, 5041, 5087, 5042, 5086, 5043, 5085, 5044, 5084, 5045, 5083, 5046, 5082, 5047, 5081, 5048, 5080, 5049, 5079, 5050, 5078, 5051, 5077, 5052, 5076, 5053, 5075, 5054, 5074, 5055, 5073, 5056, 5072, 5057, 5071, 5058, 5070, 5059, 5069, 5060, 5068, 5061, 5067, 5062, 5066, 5063, 5065, 5064, 5452, 5451, 5450, 5449, 5448, 5447, 5446, 5445, 5444, 5443, 5442, 5441, 5440, 5439, 5438, 5437, 5436, 5435, 5434, 5433, 5432, 5431, 5430, 5429, 5428, 5427, 5426, 5425, 5424, 5423, 5422, 5421, 5420, 5419, 5418, 5417, 5416, 5415, 5414, 5413, 5412, 5411, 5410, 5409, 5408, 5407, 5406, 5405, 5404, 5403, 5402, 5399, 5143, 5142, 5141, 5140, 5139, 5138, 5137, 5136, 5135, 5134, 5133, 5132, 5130, 5131, 5128, 5102]
private def rr3_4 : List Wire := [5031, 5032, 5096, 5033, 5095, 5034, 5094, 5035, 5093, 5036, 5092, 5037, 5091, 5038, 5090, 5039, 5089, 5040, 5088, 5041, 5087, 5042, 5086, 5043, 5085, 5044, 5084, 5045, 5083, 5046, 5082, 5047, 5081, 5048, 5080, 5049, 5079, 5050, 5078, 5051, 5077, 5052, 5076, 5053, 5075, 5054, 5074, 5055, 5073, 5056, 5072, 5057, 5071, 5058, 5070, 5059, 5069, 5060, 5068, 5061, 5067, 5062, 5066, 5063, 5065, 5064, 5452, 5451, 5450, 5449, 5448, 5447, 5446, 5445, 5444, 5443, 5442, 5441, 5440, 5439, 5438, 5437, 5436, 5435, 5434, 5433, 5432, 5431, 5430, 5429, 5428, 5427, 5426, 5425, 5424, 5423, 5422, 5421, 5420, 5419, 5418, 5417, 5416, 5415, 5414, 5413, 5412, 5411, 5410, 5409, 5408, 5407, 5406, 5405, 5404, 5403, 5402, 5399, 5143, 5142, 5141, 5140, 5139, 5138, 5137, 5136, 5135, 5134, 5133, 5132, 5130, 5131, 5128, 5102]
private def rr3_5 : List Wire := [5030, 4261, 5031, 5032, 5096, 5033, 5095, 5034, 5094, 5035, 5093, 5036, 5092, 5037, 5091, 5038, 5090, 5039, 5089, 5040, 5088, 5041, 5087, 5042, 5086, 5043, 5085, 5044, 5084, 5045, 5083, 5046, 5082, 5047, 5081, 5048, 5080, 5049, 5079, 5050, 5078, 5051, 5077, 5052, 5076, 5053, 5075, 5054, 5074, 5055, 5073, 5056, 5072, 5057, 5071, 5058, 5070, 5059, 5069, 5060, 5068, 5061, 5067, 5062, 5066, 5063, 5065, 5064, 5452, 5451, 5450, 5449, 5448, 5447, 5446, 5445, 5444, 5443, 5442, 5441, 5440, 5439, 5438, 5437, 5436, 5435, 5434, 5433, 5432, 5431, 5430, 5429, 5428, 5427, 5426, 5425, 5424, 5423, 5422, 5421, 5420, 5419, 5418, 5417, 5416, 5415, 5414, 5413, 5412, 5411, 5410, 5409, 5408, 5407, 5406, 5405, 5404, 5403, 5402, 5399, 5143, 5142, 5141, 5140, 5139, 5138, 5137, 5136, 5135, 5134, 5133, 5132, 5130, 5131, 5128, 5102]
private def eRF_0 : Env := [(5127, .const false), (4893, .const false), (5519, .const false), (4261, .const false), (5548, .const false), (4255, .const false), (4471, .const false), (4478, .const false), (5131, .const false), (5640, .const false), (5528, .const false), (5540, .const false), (5652, .const false), (4251, .const false), (5534, .const false), (5027, .const false), (5655, .const false), (5577, .const false)]
private def eRF_1 : Env := [(5640, .const false), (5131, .const false), (4478, .const false), (4471, .const false), (4255, .const false), (5548, .const false), (4261, .const false), (5528, .const false), (5540, .const false), (5652, .const false), (4251, .const false), (5534, .const false), (5027, .const false), (5655, .const false), (5577, .const false), (5127, .const false)]
private def eRF_2 : Env := [(4478, .const false), (4471, .const false), (4255, .const false), (5548, .const false), (4261, .const false), (5528, .const false), (5540, .const false), (5652, .const false), (4251, .const false), (5534, .const false), (5027, .const false), (5655, .const false), (5577, .const false), (5131, .const false), (5640, .const false), (5127, .const false)]
private def eRF_3 : Env := [(5528, .const false), (5540, .const false), (5652, .const false), (4251, .const false), (5534, .const false), (5027, .const false), (5655, .const false), (5577, .const false), (5131, .const false), (4261, .const false), (5548, .const false), (4255, .const false), (4471, .const false), (4478, .const false), (5641, .const false), (5640, .const false), (5127, .const false)]
private def eRF_4 : Env := [(5131, .const false), (4261, .const false), (5548, .const false), (4255, .const false), (4471, .const false), (4478, .const false), (5641, .const false), (5640, .const false), (5577, .const false), (5655, .const false), (5027, .const false), (5534, .const false), (4251, .const false), (5652, .const false), (5540, .const false), (5528, .const false), (5127, .const false)]
private def eRF_5 : Env := [(4471, .const false), (4478, .const false), (5641, .const false), (5640, .const false), (5577, .const false), (5655, .const false), (5027, .const false), (5534, .const false), (4251, .const false), (5652, .const false), (5540, .const false), (5528, .const false), (4255, .const false), (5548, .const false), (4261, .const false), (5131, .const false), (5127, .const false)]
private def eRF_6 : Env := [(5652, .const false), (5540, .const false), (5528, .const false), (4255, .const false), (5548, .const false), (4261, .const false), (5131, .const false), (4251, .const false), (5534, .const false), (5027, .const false), (5655, .const false), (5577, .const false), (5640, .const false), (5641, .const false), (4478, .const false), (4471, .const false), (5127, .const false)]
private def eRF_7 : Env := [(4255, .const false), (5548, .const false), (4261, .const false), (5131, .const false), (4251, .const false), (5534, .const false), (5027, .const false), (5655, .const false), (5577, .const false), (5528, .const false), (5540, .const false), (5652, .const false), (5640, .const false), (5641, .const false), (4478, .const false), (4471, .const false), (5127, .const false)]
private def eRF_8 : Env := [(4471, .var 450 false), (5131, .const false), (4251, .const false), (5534, .const false), (5027, .const false), (5655, .const false), (5577, .const false), (5528, .const false), (5540, .const false), (5652, .const false), (5641, .const false), (5640, .const false), (4261, .const false), (5548, .const false), (4255, .const false), (5569, .const false), (5127, .const false)]
private def eRF_9 : Env := [(5528, .const false), (5540, .const false), (5652, .const false), (5641, .const false), (5640, .const false), (4261, .const false), (5548, .const false), (4255, .const false), (5569, .const false), (5577, .const false), (5655, .const false), (5027, .const false), (5534, .const false), (4251, .const false), (5131, .const false), (4471, .var 450 false), (5127, .const false)]
private def eRF_10 : Env := [(4261, .const false), (5548, .const false), (4255, .const false), (5569, .const false), (5577, .const false), (5655, .const false), (5027, .const false), (5534, .const false), (4251, .const false), (5640, .const false), (5641, .const false), (5652, .const false), (5540, .const false), (5528, .const false), (4471, .var 450 false), (5127, .const false)]
private def eRF_11 : Env := [(4261, .const false), (5548, .const false), (4255, .const false), (5569, .const false), (5577, .const false), (5655, .const false), (5027, .const false), (5534, .const false), (4251, .const false), (5640, .const false), (5641, .const false), (5652, .const false), (5540, .const false), (5528, .const false), (4471, .var 450 false), (5127, .const false)]
private def eRF_12 : Env := [(5534, .const false), (4251, .const false), (5640, .const false), (5641, .const false), (5652, .const false), (5540, .const false), (5528, .const false), (5027, .const false), (5655, .const false), (5577, .const false), (5569, .const false), (4255, .const false), (5548, .const false), (4261, .const false), (5030, .const false), (4471, .var 450 false), (5127, .const false)]
private def eRF_13 : Env := [(5652, .const false), (5540, .const false), (5528, .const false), (5027, .const false), (5655, .const false), (5577, .const false), (5641, .const false), (5640, .const false), (4251, .const false), (5534, .const false), (5569, .const false), (4255, .const false), (5548, .const false), (4261, .const false), (5030, .const true), (4471, .var 450 false), (5127, .const false)]
private def eRB_21 : Env := [(4313, .const false), (4892, .const false), (5519, .var 4312 false), (5030, .const true), (4261, .const false), (5031, .const false), (5027, .const true), (5028, .const false), (5127, .const false), (4471, .var 450 false), (4478, .const false), (4256, .const false), (5548, .const false), (4255, .const false), (5652, .const false), (5569, .const false), (5577, .const false), (5540, .const false), (5528, .const false), (5534, .const false), (4251, .const false), (5640, .const false), (5641, .const false), (5655, .const false)]
private def eRB_20 : Env := [(4313, .const false), (4892, .const false), (5519, .const false), (5030, .const true), (4261, .const false), (5031, .const false), (5027, .const true), (5028, .const false), (5127, .const false), (4471, .var 450 false), (4478, .const false), (4256, .const false)]
private def eRB_19 : Env := [(4261, .const false), (5028, .const false), (5031, .const false), (4313, .const false), (4892, .const false), (5030, .const true), (5027, .const false), (4471, .var 450 false), (4478, .const false), (4256, .const false)]
private def eRB_18 : Env := [(5028, .const false), (5027, .const false), (4261, .const false), (5031, .const false), (4892, .const false), (5030, .const true), (4471, .var 450 false), (4478, .const false), (4256, .const false)]
private def eRB_17 : Env := [(4256, .const false), (4261, .const false), (5031, .const false), (4892, .const false), (5030, .const true), (4471, .var 450 false), (4478, .const false)]
private def eRB_16 : Env := [(4261, .const false), (5031, .const false), (4892, .const false), (5030, .const true), (4471, .var 450 false), (4478, .const false)]
private def eRB_15 : Env := [(4261, .const false), (5031, .const false), (4892, .const false), (5030, .const true), (4471, .var 450 false), (4478, .const false)]
private def eRB_14 : Env := [(5031, .var 4312 false), (4261, .const false), (4892, .const false), (5030, .const true), (4471, .var 450 false), (4478, .const false)]
private def cf_k1 : Wire := 5127
private def cf_cs62 : List Wire := [4893, 5522, 5521, 5520, 5519, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 4255, 5548, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 4471, 4478, 5651, 5650, 5649, 5648, 5099, 5100, 5101, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5640, 5647, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5645]
private def cf_p0 : Pool := [4893, 5522, 5521, 5520, 5519, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 4255, 5548, 5532, 5536, 5579, 5574, 5531, 5537, 5580, 5573, 5530, 4471, 4478, 5651, 5650, 5649, 5648, 5099, 5100, 5101, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5640, 5647, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5645, 5644, 5643, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5102, 5646, 5129]
private def cf_p0a : Pool := [5644, 5643, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5102, 5646, 5129]
private def cf_pool1 : Pool := [5645, 5542, 5540, 5528, 5571, 5582, 5539, 5529, 5572, 5581, 5538, 5647, 5640, 4254, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5131, 5639, 5638, 5637, 5101, 5100, 5099, 5648, 5649, 5650, 5651, 4478, 4471, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 5548, 4255, 4251, 5575, 5578, 5535, 5533, 4253, 5563, 5519, 5520, 5521, 5522, 4893, 5644, 5643, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5102, 5646, 5129]
private def cf_pool2 : Pool := [5531, 5574, 5579, 5536, 5532, 5548, 4255, 4251, 5575, 5578, 5535, 5533, 4253, 5563, 5519, 5520, 5521, 5522, 4893, 5644, 5643, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5102, 5646, 5129, 5537, 5580, 5573, 5530, 4471, 4478, 5651, 5650, 5649, 5648, 5099, 5100, 5101, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5640, 5647, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542]
private def cf_pool3 : Pool := [5646, 5129, 5537, 5580, 5573, 5530, 4471, 4478, 5651, 5650, 5649, 5648, 5099, 5100, 5101, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5640, 5647, 5538, 5581, 5572, 5529, 5539, 5582, 5571, 5528, 5540, 5542, 5102, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5643, 5644, 4893, 5522, 5521, 5520, 5519, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 4255, 5548, 5532, 5536, 5579, 5574]
private def ff_Whi : List Wire := [4180, 4115, 4263, 4264, 4265, 4183, 4266, 4182, 4267, 4181, 4268, 4247, 4269, 4248, 4270, 4249, 4271, 4250, 4272, 4472, 4273, 4477, 4274, 4473, 4275, 4476, 4276, 4474, 4277, 4475, 4278, 4246, 4279, 4311, 4280, 4310, 4281, 4309, 4282, 4308, 4283, 4307, 4284, 4306, 4285, 4305, 4286, 4304, 4287, 4303, 4288, 4302, 4289, 4301, 4290, 4300, 4291, 4299, 4292, 4298, 4293, 4297, 5026, 5126, 5025, 5125, 5024, 5124, 5023, 5123, 5022, 5122, 5020, 5121, 5018, 5120, 5017, 5119, 5015, 5118, 5013, 5117, 5012, 5116, 5010, 5115, 5008, 5114, 5007, 5113, 5005, 5112, 5003, 5111, 5002, 5110, 5000, 4958, 4998, 4959, 4997, 4960, 4995, 4961, 4993, 4962, 4992, 4963, 4990, 4965, 4988, 4967, 4987, 4968, 4985, 4970, 4983, 4972, 4982, 4973, 4980, 4975, 4978, 4977, 5453, 4312, 4313, 4314, 4315, 4316, 4317, 4318, 4319, 4320, 4321, 4322, 4323, 4324, 4325, 4326, 4327, 4328, 4329, 4330, 4331, 4332, 4333, 4334, 4335, 4336, 4337, 4338, 4339, 4340, 4341, 4342, 4343, 4344, 4345, 4346, 4347, 4348, 4349, 4350, 4351, 4352, 4353, 4354, 4355, 4356, 4357, 4358, 4359, 4360, 4361, 4362, 4363, 4364, 4365, 4366, 4367, 4368, 4369, 4370, 4371, 4372, 4373, 4374, 4375, 4892, 4891, 4890, 4889, 4888, 4887, 4886, 4832, 4629, 4628, 4627, 4626, 4625, 4624, 4623, 4622, 4621, 4620, 4619, 4618, 4617, 4616, 4615, 4614, 4613, 4612, 4611, 4610, 4609, 4608, 4607, 4606, 4605, 4604, 4603, 4602, 4601, 4600, 4599, 4598, 4597, 4596, 4595, 4594, 4593, 4592, 4591, 4590, 4589, 4588, 4587, 4586, 4585, 4584, 4583, 4582, 4581, 4580, 4579, 4578, 4577, 4576, 4575, 4574]
private def ff_H : List Wire := [5031, 5032, 5096, 5033, 5095, 5034, 5094, 5035, 5093, 5036, 5092, 5037, 5091, 5038, 5090, 5039, 5089, 5040, 5088, 5041, 5087, 5042, 5086, 5043, 5085, 5044, 5084, 5045, 5083, 5046, 5082, 5047, 5081, 5048, 5080, 5049, 5079, 5050, 5078, 5051, 5077, 5052, 5076, 5053, 5075, 5054, 5074, 5055, 5073, 5056, 5072, 5057, 5071, 5058, 5070, 5059, 5069, 5060, 5068, 5061, 5067, 5062, 5066, 5063, 5065, 4479, 4470, 4480, 4469, 4481, 4468, 4482, 4467, 4483, 4466, 4484, 4465, 4485, 4464, 4486, 4463, 4487, 4462, 4488, 4461, 4489, 4460, 4490, 4459, 4491, 4458, 4492, 4457, 4493, 4456, 4494, 4455, 4495, 4454, 4496, 4453, 4497, 4452, 4498, 4451, 4499, 4450, 4500, 4449, 4501, 4448, 4502, 4447, 4503, 4446, 4504, 4445, 4505, 4444, 4506, 4507, 4508, 4957, 4956, 4955, 4894, 4954, 4895, 4255, 5548, 4179, 4178, 4177, 4176, 4175, 4174, 4173, 4172, 4171, 4170, 4169, 4168, 4167, 4166, 4165, 4164, 4163, 4162, 4161, 4160, 4159, 4158, 4157, 4156, 4155, 4154, 4153, 4152, 4151, 4150, 4149, 4148, 4147, 4146, 4145, 4144, 4143, 4142, 4141, 4140, 4139, 4138, 4137, 4136, 4135, 4134, 4133, 4132, 4131, 4130, 4129, 4128, 4127, 4126, 4125, 4124, 4123, 4122, 4121, 4120, 4119, 4118, 4117, 4116, 4245, 4244, 4243, 4242, 4241, 4240, 4239, 4238, 4237, 4236, 4235, 4234, 4233, 4232, 4231, 4230, 4229, 4228, 4227, 4226, 4225, 4224, 4223, 4222, 4221, 4220, 4219, 4218, 4217, 4216, 4215, 4214, 4213, 4212, 4211, 4210, 4209, 4208, 4207, 4206, 4205, 4204, 4203, 4202, 4201, 4200, 4199, 4198, 4197, 4196, 4195, 4194, 4193, 4192, 4191, 4190, 4189, 4188, 4187, 4186, 4185, 4184]
private def ff_b1 : Wire := 5650
private def ff_b2 : Wire := 5640
private def ff_b3 : Wire := 5520
private def ff_b4 : Wire := 5534
private def ff_w0 : Wire := 5652
private def ff_w1l : Wire := 5102
private def ff_w2l : Wire := 5542
private def ff_b5 : Wire := 5540
private def ff_q1 : Pool := [5651, 4478, 4471, 5530, 5573, 5580, 5537, 5129, 4251, 5575, 5578, 5535, 5533, 4253, 5563, 5519, 5520, 5521, 5522, 4893, 5644, 5643, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5102, 5542, 5540, 5528, 5571, 5649, 5648, 5099, 5100, 5101, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252, 5547, 4254, 5640, 5647, 5538, 5581, 5572, 5529, 5539, 5574, 5579, 5536]
private def ff_q2 : Pool := [5640, 4254, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5131, 5639, 5638, 5637, 5101, 5100, 5099, 5648, 5649, 5571, 5528, 5540, 5542, 5102, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5643, 5644, 4893, 5522, 5521, 5520, 5519, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 5129, 5537, 5580, 5573, 5530, 4471, 4478, 5647, 5538, 5581, 5572, 5529, 5539, 5574, 5579]
private def ff_q3 : Pool := [4254, 5547, 4252, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5131, 5639, 5638, 5637, 5101, 5100, 5099, 5648, 5649, 5571, 5528, 5540, 5542, 5102, 5652, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5577, 5576, 4261, 4262, 5643, 5644, 4893, 5522, 5521, 5520, 5519, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 5129, 5537, 5580, 5573, 5530, 4471, 4478, 5647, 5538, 5581, 5572, 5529, 5539, 5574, 5579]
private def ff_q4 : Pool := [5520, 5519, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 5129, 5537, 5580, 5573, 5530, 4471, 4478, 5647, 5538, 5581, 5572, 5529, 5539, 5574, 5521, 5522, 4893, 5644, 5643, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5102, 5542, 5540, 5528, 5571, 5649, 5648, 5099, 5100, 5101, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252]
private def ff_q5 : Pool := [5519, 5563, 4253, 5533, 5535, 5578, 5575, 4251, 5129, 5537, 5580, 5573, 5530, 4471, 4478, 5647, 5538, 5581, 5572, 5529, 5539, 5574, 5521, 5522, 4893, 5644, 5643, 4262, 4261, 5576, 5577, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5102, 5542, 5540, 5528, 5571, 5649, 5648, 5099, 5100, 5101, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 4252]
private def ff_q6 : Pool := [5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5102, 5542, 5540, 5528, 5571, 5649, 5648, 5099, 5100, 5101, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 5577, 5576, 4261, 4262, 5643, 5644, 4893, 5522, 5521, 5574, 5539, 5529, 5572, 5581, 5538, 5647, 4478, 4471, 5530, 5573, 5580, 5537, 5129, 4251, 5575, 5578, 5535, 5533, 4253]
private def ff_q7 : Pool := [5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5527, 5541, 5584, 5653, 5652, 5102, 5542, 5540, 5528, 5571, 5649, 5648, 5099, 5100, 5101, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 5577, 5576, 4261, 4262, 5643, 5644, 4893, 5522, 5521, 5574, 5539, 5529, 5572, 5581, 5538, 5647, 4478, 4471, 5530, 5573, 5580, 5537, 5129, 4251, 5575, 5578, 5535, 5533, 4253]
private def ff_q8 : Pool := [5652, 5102, 5542, 5540, 5528, 5571, 5649, 5648, 5099, 5100, 5101, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 5577, 5576, 4261, 4262, 5643, 5644, 4893, 5522, 5521, 5574, 5539, 5529, 5572, 5581, 5538, 5647, 4478, 4471, 5530, 5573, 5580, 5537, 5129, 4251, 5575, 5578, 5535, 5533, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543]
private def ff_q9 : Pool := [5540, 5528, 5571, 5649, 5648, 5099, 5100, 5101, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 5577, 5576, 4261, 4262, 5643, 5644, 4893, 5522, 5521, 5574, 5539, 5529, 5572, 5581, 5538, 5647, 4478, 4471, 5530, 5573, 5580, 5537, 5129, 4251, 5575, 5578, 5535, 5533, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543]
private def ff_q10 : Pool := [5528, 5571, 5649, 5648, 5099, 5100, 5101, 5637, 5638, 5639, 5131, 5587, 5566, 5588, 5545, 5589, 5565, 5523, 5546, 5029, 5564, 5577, 5576, 4261, 4262, 5643, 5644, 4893, 5522, 5521, 5574, 5539, 5529, 5572, 5581, 5538, 5647, 4478, 4471, 5530, 5573, 5580, 5537, 5129, 4251, 5575, 5578, 5535, 5533, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568, 5525, 5543]
private def ff_q11 : Pool := [5576, 5577, 5564, 5029, 5546, 5523, 5565, 5589, 5545, 5588, 5566, 5587, 5131, 5639, 5638, 5637, 5101, 5100, 5099, 5648, 5649, 4261, 4262, 5643, 5644, 4893, 5522, 5521, 5574, 5539, 5529, 5572, 5581, 5538, 5647, 4478, 4471, 5530, 5573, 5580, 5537, 5129, 4251, 5575, 5578, 5535, 5533, 5653, 5584, 5541, 5527, 5570, 5655, 5027, 5585, 5568]
private def ff_kf1 : List BankEntry := [⟨0, 78, 5651⟩, ⟨78, 77, 5536⟩]
private def ff_kf2 : List BankEntry := [⟨0, 75, 4254⟩, ⟨75, 74, 5579⟩, ⟨149, 73, 5547⟩]
private def ff_kf3 : List BankEntry := [⟨0, 71, 5519⟩, ⟨71, 70, 4252⟩, ⟨141, 69, 5563⟩]
private def ff_kf4 : List BankEntry := [⟨0, 67, 5567⟩, ⟨67, 66, 4253⟩, ⟨133, 65, 5586⟩]
private def ff_kf5 : List BankEntry := [⟨0, 60, 5528⟩, ⟨60, 59, 5543⟩, ⟨119, 58, 5571⟩, ⟨177, 57, 5525⟩]
private def cr_rpool1 : Pool := [5532, 5536, 5579, 5574, 5539, 5572, 5529, 5653, 5538, 5647, 5640, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5131, 5587, 5638, 5129, 5523, 5100, 5099, 5648, 5527, 5650, 5651, 4478, 4471, 5530, 5573, 5580, 5537, 5637, 4261, 5575, 5578, 5535, 5533, 4253, 5563, 5519, 5520, 5522, 5521, 4893, 4262, 5643, 5644, 4251, 5541, 5584, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5581, 5542, 5102, 5652, 5540, 5528, 5571]
private def cr_rpool2 : Pool := [5548, 4255, 5532, 5536, 5579, 5574, 5539, 5572, 5529, 5653, 5538, 5647, 5640, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5131, 5587, 5638, 5129, 5523, 5100, 5099, 5648, 5527, 5650, 5651, 4478, 4471, 5530, 5573, 5580, 5537, 5637, 4261, 5575, 5578, 5535, 5533, 4253, 5563, 5519, 5520, 5522, 5521, 4893, 4262, 5643, 5644, 4251, 5541, 5584, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5581, 5542, 5102, 5652, 5540, 5528, 5571]
private def cr_rpool3 : Pool := [5582, 5571, 5528, 5540, 5652, 5102, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5584, 5541, 4251, 5644, 5643, 4262, 4893, 5521, 5522, 5520, 5519, 5563, 4253, 5533, 5535, 5578, 5575, 4261, 5548, 4255, 5532, 5536, 5579, 5574, 5539, 5572, 5529, 5653, 5538, 5647, 5640, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5131, 5587, 5638, 5129, 5523, 5100, 5099, 5648, 5527, 5650, 5651, 4478, 4471, 5530, 5573, 5580, 5537, 5637]
private def cr_rpool4 : Pool := [5646, 5637, 5537, 5580, 5573, 5530, 4471, 4478, 5651, 5650, 5527, 5648, 5099, 5100, 5523, 5129, 5638, 5587, 5131, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5640, 5647, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652, 5102, 5542, 5581, 5577, 5576, 5649, 5570, 5655, 5027, 5585, 5568, 5525, 5543, 5586, 5567, 5534, 5584, 5541, 4251, 5644, 5643, 4262, 4893, 5521, 5522, 5520, 5519, 5563, 4253, 5533, 5535, 5578, 5575, 4261, 5548, 4255, 5532, 5536, 5579, 5574]
private def cr_rpool5 : Pool := [5531, 5574, 5579, 5536, 5532, 4255, 5548, 4261, 5575, 5578, 5535, 5533, 4253, 5563, 5519, 5520, 5522, 5521, 4893, 4262, 5643, 5644, 4251, 5541, 5584, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5581, 5542, 5102, 5646, 5637, 5537, 5580, 5573, 5530, 4471, 4478, 5651, 5650, 5527, 5648, 5099, 5100, 5523, 5129, 5638, 5587, 5131, 5639, 5545, 5588, 5566, 5029, 5546, 5101, 5565, 5589, 5564, 4252, 5547, 4254, 5640, 5647, 5538, 5653, 5529, 5572, 5539, 5582, 5571, 5528, 5540, 5652]
private def cr_rpool6 : Pool := [5645, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5647, 5640, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5131, 5587, 5638, 5129, 5523, 5100, 5099, 5648, 5527, 5650, 5651, 4478, 4471, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 4255, 5548, 4261, 5575, 5578, 5535, 5533, 4253, 5563, 5519, 5520, 5522, 5521, 4893, 4262, 5643, 5644, 4251, 5541, 5584, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5581, 5542, 5102, 5646, 5637]
private def cr_cs62 : List Wire := [5645, 5652, 5540, 5528, 5571, 5582, 5539, 5572, 5529, 5653, 5538, 5647, 5640, 4254, 5547, 4252, 5564, 5589, 5565, 5101, 5546, 5029, 5566, 5588, 5545, 5639, 5131, 5587, 5638, 5129, 5523, 5100, 5099, 5648, 5527, 5650, 5651, 4478, 4471, 5530, 5573, 5580, 5537, 5531, 5574, 5579, 5536, 5532, 4255, 5548, 4261, 5575, 5578, 5535, 5533, 4253, 5563, 5519, 5520, 5522, 5521, 4893]
private def cr_rpool6a : Pool := [4262, 5643, 5644, 4251, 5541, 5584, 5534, 5567, 5586, 5543, 5525, 5568, 5585, 5027, 5655, 5570, 5649, 5576, 5577, 5581, 5542, 5102, 5646, 5637]


-- ===== 21 Forward L2 Ops (Strict match checker: 1 eval per op!) =====
private def rawF_01 := rsubKBC lFast.r1 fr2_a fp_1
private def opF_01 : Program := rawF_01.1
private theorem combF_01 : rawF_01.2 = (kL2_1, fp_2) ∧ optFwdMetaFast trk29 eF_0 0 opF_01 = (eF_1, 2) := by unfold opF_01; apply of_checkFwdOp; decide +kernel
private def rawF_02 := rsubKBC lFast.r3 fr4_a fp_4
private def opF_02 : Program := rawF_02.1
private theorem combF_02 : rawF_02.2 = (kL2_2, fp_5) ∧ optFwdMetaFast trk29 eF_1 0 opF_02 = (eF_2, 3) := by unfold opF_02; apply of_checkFwdOp; decide +kernel
private def rawF_03 := subKBC (5027 :: 5028 :: 4256 :: lFast.r0Hi) lFast.r1 none none fp_7
private def opF_03 : Program := [.X 5027] ++ rawF_03.1 ++ [.X 5027]
private theorem combF_03 : rawF_03.2 = (kL2_3, fp_8) ∧ optFwdMetaFast trk29 eF_2 0 opF_03 = (eF_3, 2) := by unfold opF_03; apply of_checkFwdOpX; decide +kernel
private def rawF_04 := subKBC (450 :: 4256 :: lFast.r6Hi) lFast.r1 none none fp_10
private def opF_04 : Program := rawF_04.1
private theorem combF_04 : rawF_04.2 = (kL2_4, fp_11) ∧ optFwdMetaFast trk29 eF_3 0 opF_04 = (eF_4, 0) := by unfold opF_04; apply of_checkFwdOp; decide +kernel
private def rawF_05 := subKBC lFast.r1 (lFast.r5.drop 4) none none fp_12
private def opF_05 : Program := rawF_05.1
private theorem combF_05 : rawF_05.2 = (kL2_5, fp_13) ∧ optFwdMetaFast trk29 eF_4 0 opF_05 = (eF_5, 0) := by unfold opF_05; apply of_checkFwdOp; decide +kernel
private def rawF_06 := subKBC fr2_b lFast.r1 none none fp_13
private def opF_06 : Program := rawF_06.1
private theorem combF_06 : rawF_06.2 = (kL2_6, fp_14) ∧ optFwdMetaFast trk29 eF_5 0 opF_06 = (eF_6, 1) := by unfold opF_06; apply of_checkFwdOp; decide +kernel
private def rawF_07 := subKBC fr1_b (lFast.r3.drop 2) none none fp_15
private def opF_07 : Program := rawF_07.1
private theorem combF_07 : rawF_07.2 = (kL2_7, fp_16) ∧ optFwdMetaFast trk29 eF_6 0 opF_07 = (eF_7, 1) := by unfold opF_07; apply of_checkFwdOp; decide +kernel
private def rawF_08 := subKBC (450 :: 5569 :: lFast.r6Hi) (lFast.r3.drop 6) none none fp_17
private def opF_08 : Program := rawF_08.1
private theorem combF_08 : rawF_08.2 = (kL2_8, fp_18) ∧ optFwdMetaFast trk29 eF_7 0 opF_08 = (eF_8, 0) := by unfold opF_08; apply of_checkFwdOp; decide +kernel
private def rawF_09 := subKBC (5569 :: 5548 :: 4255 :: lFast.r0Hi) lFast.r3 none none fp_20
private def opF_09 : Program := [.X 5569] ++ rawF_09.1 ++ [.X 5569]
private theorem combF_09 : rawF_09.2 = (kL2_9, fp_21) ∧ optFwdMetaFast trk29 eF_8 0 opF_09 = (eF_9, 3) := by unfold opF_09; apply of_checkFwdOpX; decide +kernel
private def rawF_10 := addKBC fr3_b (lFast.r5.drop 2) none none fp_23
private def opF_10 : Program := rawF_10.1
private theorem combF_10 : rawF_10.2 = (kL2_10, fp_24) ∧ optFwdMetaFast trk29 eF_9 0 opF_10 = (eF_10, 0) := by unfold opF_10; apply of_checkFwdOp; decide +kernel
private def rawF_11 := subKBC fr4_b fr3_c none none fp_25
private def opF_11 : Program := rawF_11.1
private theorem combF_11 : rawF_11.2 = (kL2_11, fp_26) ∧ optFwdMetaFast trk29 eF_10 0 opF_11 = (eF_11, 1) := by unfold opF_11; apply of_checkFwdOp; decide +kernel
private def rawF_12 := exactDiv3KBC fr3_e fp_28
private def opF_12 : Program := rawF_12.1
private theorem combF_12 : rawF_12.2 = (kL2_12, fp_29) ∧ optFwdMetaFast trk29 eF_11 0 opF_12 = (eF_12, 0) := by unfold opF_12; apply of_checkFwdOp; decide +kernel
private def rawF_13 := subKBC fr3_f fr1_b none none fp_30
private def opF_13 : Program := rawF_13.1
private theorem combF_13 : rawF_13.2 = (kL2_13, fp_31) ∧ optFwdMetaFast trk29 eF_12 0 opF_13 = (eF_13, 0) := by unfold opF_13; apply of_checkFwdOp; decide +kernel
private def rawF_14 := subKBC (450 :: 4442 :: lFast.r6Hi) lFast.r5 none none fp_33
private def opF_14 : Program := rawF_14.1
private theorem combF_14 : rawF_14.2 = (kL2_14, fp_34) ∧ optFwdMetaFast trk29 eF_13 0 opF_14 = (eF_14, 2) := by unfold opF_14; apply of_checkFwdOp; decide +kernel
private def rawF_15 := subKBC (4442 :: 5640 :: 5641 :: lFast.r0Hi) (lFast.r5.drop 6) none none fp_36
private def opF_15 : Program := [.X 4442] ++ rawF_15.1 ++ [.X 4442]
private theorem combF_15 : rawF_15.2 = (kL2_15, fp_37) ∧ optFwdMetaFast trk29 eF_14 0 opF_15 = (eF_15, 0) := by unfold opF_15; apply of_checkFwdOpX; decide +kernel
private def rawF_16 := exactDiv9KBC fr5_c fp_40
private def opF_16 : Program := rawF_16.1
private theorem combF_16 : rawF_16.2 = (kL2_16, fp_41) ∧ optFwdMetaFast trk29 eF_15 0 opF_16 = (eF_16, 0) := by unfold opF_16; apply of_checkFwdOp; decide +kernel
private def rawF_17 := subKBC fr5_d (fr2_b.drop 1) none none fp_42
private def opF_17 : Program := rawF_17.1
private theorem combF_17 : rawF_17.2 = (kL2_17, fp_43) ∧ optFwdMetaFast trk29 eF_16 0 opF_17 = (eF_17, 0) := by unfold opF_17; apply of_checkFwdOp; decide +kernel
private def rawF_18 := subKBC fr2_c (fr4_b.drop 2) none none fp_44
private def opF_18 : Program := rawF_18.1
private theorem combF_18 : rawF_18.2 = (kL2_18, fp_45) ∧ optFwdMetaFast trk29 eF_17 0 opF_18 = (eF_18, 1) := by unfold opF_18; apply of_checkFwdOp; decide +kernel
private def rawF_19 := rsubKBC fr4_b fr5_f fp_47
private def opF_19 : Program := rawF_19.1
private theorem combF_19 : rawF_19.2 = (kL2_19, fp_48) ∧ optFwdMetaFast trk29 eF_18 0 opF_19 = (eF_19, 1) := by unfold opF_19; apply of_checkFwdOp; decide +kernel
private def rawF_20 := exactDiv15KBC fr5_h fp_50
private def opF_20 : Program := rawF_20.1
private theorem combF_20 : rawF_20.2 = (kL2_20, fp_51) ∧ optFwdMetaFast trk29 eF_19 0 opF_20 = (eF_20, 0) := by unfold opF_20; apply of_checkFwdOp; decide +kernel
private def rawF_21 := subKBC fr5_i (fr4_b.drop 5) none none fp_52
private def opF_21 : Program := rawF_21.1
private theorem combF_21 : rawF_21.2 = (kL2_21, fp_53) ∧ optFwdMetaFast trk29 eF_20 0 opF_21 = (eF_21, 0) := by unfold opF_21; apply of_checkFwdOp; decide +kernel

-- Tiny pool step checks (< 1ms each)
private theorem hf_g1 : grow lFast.r2 2 p37Fast = (fr2_a, fp_1) := by decide +kernel
private theorem hf_s1 : rshiftRelease fr2_a 1 fp_2 = (fr2_b, fp_3) := by decide +kernel
private theorem hf_g2 : grow lFast.r4 1 fp_3 = (fr4_a, fp_4) := by decide +kernel
private theorem hf_s2 : rshiftRelease fr4_a 2 fp_5 = (fr4_b, fp_6) := by decide +kernel
private theorem hf_a3 : alloc3 fp_6 = (5027, 5028, 4256, fp_7) := by decide +kernel
private theorem hf_r3 : release [5027, 5028, 4256] fp_8 = fp_9 := by decide +kernel
private theorem hf_a4 : alloc1 fp_9 = (4256, fp_10) := by decide +kernel
private theorem hf_r4 : release1 4256 fp_11 = fp_12 := by decide +kernel
private theorem hf_s6 : shrinkTop lFast.r1 1 fp_14 = (fr1_b, fp_15) := by decide +kernel
private theorem hf_a8 : alloc1 fp_16 = (5569, fp_17) := by decide +kernel
private theorem hf_r8 : release1 5569 fp_18 = fp_19 := by decide +kernel
private theorem hf_a9 : alloc3 fp_19 = (5569, 5548, 4255, fp_20) := by decide +kernel
private theorem hf_r9 : release [5569, 5548, 4255] fp_21 = fp_22 := by decide +kernel
private theorem hf_s9 : rshiftRelease lFast.r3 2 fp_22 = (fr3_b, fp_23) := by decide +kernel
private theorem hf_l11 : lshiftAlloc fr3_b 1 fp_24 = (fr3_c, fp_25) := by decide +kernel
private theorem hf_s11a : rshiftRelease fr3_c 1 fp_26 = (fr3_d, fp_27) := by decide +kernel
private theorem hf_s11b : shrinkTop fr3_d 2 fp_27 = (fr3_e, fp_28) := by decide +kernel
private theorem hf_s12 : shrinkTop fr3_e 2 fp_29 = (fr3_f, fp_30) := by decide +kernel
private theorem hf_s13 : shrinkTop fr1_b 1 fp_31 = (fr1_c, fp_32) := by decide +kernel
private theorem hf_a14 : alloc1 fp_32 = (4442, fp_33) := by decide +kernel
private theorem hf_r14 : release1 4442 fp_34 = fp_35 := by decide +kernel
private theorem hf_a15 : alloc3 fp_35 = (4442, 5640, 5641, fp_36) := by decide +kernel
private theorem hf_r15 : release [4442, 5640, 5641] fp_37 = fp_38 := by decide +kernel
private theorem hf_s15a : rshiftRelease lFast.r5 2 fp_38 = (fr5_b, fp_39) := by decide +kernel
private theorem hf_s15b : shrinkTop fr5_b 1 fp_39 = (fr5_c, fp_40) := by decide +kernel
private theorem hf_s16 : shrinkTop fr5_c 4 fp_41 = (fr5_d, fp_42) := by decide +kernel
private theorem hf_s17 : shrinkTop fr2_b 1 fp_43 = (fr2_c, fp_44) := by decide +kernel
private theorem hf_l19 : lshiftAlloc fr5_d 1 fp_45 = (fr5_e, fp_46) := by decide +kernel
private theorem hf_g19 : grow fr5_e 4 fp_46 = (fr5_f, fp_47) := by decide +kernel
private theorem hf_s19a : rshiftRelease fr5_f 1 fp_48 = (fr5_g, fp_49) := by decide +kernel
private theorem hf_s19b : shrinkTop fr5_g 1 fp_49 = (fr5_h, fp_50) := by decide +kernel
private theorem hf_s20 : shrinkTop fr5_h 4 fp_51 = (fr5_i, fp_52) := by decide +kernel
private theorem hf_end :
    let (r4a, p54) := shrinkTop fr4_b 5 fp_53
    let (r4b, p55) := rshiftRelease r4a 1 p54
    r4b = iRegsFast.c1Hi ∧ fr1_c = iRegsFast.c2 ∧ fr2_c = iRegsFast.c3 ∧ fr3_f = iRegsFast.c4 ∧
    fr5_i = iRegsFast.c5Hi ∧ lFast.r0Hi = iRegsFast.r0Hi ∧ lFast.r6Hi = iRegsFast.r6Hi ∧ p55 = p38Fast := by
  decide +kernel

private theorem match2_eq {α β γ : Type} {e : α × β} {a : α} {b : β} {f : α → β → γ} :
    e = (a, b) → (match e with | (x, y) => f x y) = f a b := by rintro rfl; rfl

private theorem match2_snd_eq {α β γ : Type} {e : α × β} {b : β} {f : α → β → γ} :
    e.2 = b → (match e with | (x, y) => f x y) = f e.1 b := by
  rcases e with ⟨x, y⟩; rintro rfl; rfl

private theorem match3_snd_eq {α β γ δ : Type} {e : α × β × γ} {b : β} {c : γ} {f : α → β → γ → δ} :
    e.2 = (b, c) → (match e with | (x, y, z) => f x y z) = f e.1 b c := by
  rcases e with ⟨x, y, z⟩; intro h; cases h; rfl

private theorem match4_eq {α β γ δ ε : Type} {e : α × β × γ × δ} {a : α} {b : β} {c : γ} {d : δ}
    {f : α → β → γ → δ → ε} :
    e = (a, b, c, d) → (match e with | (w, x, y, z) => f w x y z) = f a b c d := by rintro rfl; rfl

private theorem match2_fst_eq {α β γ δ : Type} {e : α × β} {a : α} {b : β} {f : α → β → γ × δ} :
    e = (a, b) → (match e with | (x, y) => f x y).1 = (f a b).1 := by rintro rfl; rfl

private theorem match2_snd_fst_eq {α β γ δ : Type} {e : α × β} {b : β} {f : α → β → γ × δ} :
    e.2 = b → (match e with | (x, y) => f x y).1 = (f e.1 b).1 := by
  rcases e with ⟨x, y⟩; rintro rfl; rfl

private theorem match3_snd_fst_eq {α β γ δ ε : Type} {e : α × β × γ} {b : β} {c : γ} {f : α → β → γ → δ × ε} :
    e.2 = (b, c) → (match e with | (x, y, z) => f x y z).1 = (f e.1 b c).1 := by
  rcases e with ⟨x, y, z⟩; intro h; cases h; rfl

private theorem match4_fst_eq {α β γ δ ε ζ : Type} {e : α × β × γ × δ} {a : α} {b : β} {c : γ} {d : δ}
    {f : α → β → γ → δ → ε × ζ} :
    e = (a, b, c, d) → (match e with | (w, x, y, z) => f w x y z).1 = (f a b c d).1 := by rintro rfl; rfl

private theorem have_eq {α β : Type} {e a : α} {f : α → β} :
    e = a → (have x := e; f x) = f a := by rintro rfl; rfl

private theorem have_fst_eq {α β γ : Type} {e a : α} {f : α → β × γ} :
    e = a → (have x := e; f x).1 = (f a).1 := by rintro rfl; rfl

private theorem prod_eq_of_snd {α β : Type} {x : α × β} {b : β} (h : x.2 = b) : x = (x.1, b) := by
  cases x; simp_all

private theorem prod3_eq_of_snd {α β γ : Type} {x : α × β × γ} {b : β} {c : γ} (h : x.2 = (b, c)) :
    x = (x.1, b, c) := by
  cases x with | mk a bc => cases bc; simp_all

private theorem interpRegs_eq {a b : InterpRegs}
    (h0 : a.r0Hi = b.r0Hi) (h1 : a.c1Hi = b.c1Hi) (h2 : a.c2 = b.c2)
    (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4) (h5 : a.c5Hi = b.c5Hi) (h6 : a.r6Hi = b.r6Hi) : a = b := by
  cases a; cases b; simp_all

private theorem leafRegs_eq {a b : LeafRegs}
    (h0 : a.r0Hi = b.r0Hi) (h1 : a.r1 = b.r1) (h2 : a.r2 = b.r2)
    (h3 : a.r3 = b.r3) (h4 : a.r4 = b.r4) (h5 : a.r5 = b.r5) (h6 : a.r6Hi = b.r6Hi) : a = b := by
  cases a; cases b; simp_all

private def pIF_orig : Program :=
  opF_01 ++ opF_02 ++ opF_03 ++ opF_04 ++ opF_05 ++ opF_06 ++ opF_07 ++ opF_08 ++ opF_09 ++ opF_10 ++ opF_11 ++
  opF_12 ++ opF_13 ++ opF_14 ++ opF_15 ++ opF_16 ++ opF_17 ++ opF_18 ++ opF_19 ++ opF_20 ++ opF_21

attribute [local irreducible] addKBC subKBC rsubKBC exactDiv3KBC exactDiv9KBC exactDiv15KBC
  grow rshiftRelease lshiftAlloc shrinkTop alloc1 alloc2 alloc3 alloc release release1
  lFast p37Fast iRegsFast iKeptFast p38Fast pIF_orig in
theorem toom4InterpFwdL2_fast_eq :
    toom4InterpFwdL2 450 lFast p37Fast = (pIF_orig, iRegsFast, iKeptFast, p38Fast) := by
  generalize hRHS : (pIF_orig, iRegsFast, iKeptFast, p38Fast) = rhs
  unfold toom4InterpFwdL2
  try dsimp (config := { etaStruct := .none }) only
  rw [hf_g1]; try dsimp (config := { etaStruct := .none }) only
  have h01 := combF_01.1; dsimp only [rawF_01] at h01; rw [prod3_eq_of_snd h01]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_s1]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_g2]; try dsimp (config := { etaStruct := .none }) only
  have h02 := combF_02.1; dsimp only [rawF_02] at h02; rw [prod3_eq_of_snd h02]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_s2]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_a3]; try dsimp (config := { etaStruct := .none }) only
  have h03 := combF_03.1; dsimp only [rawF_03] at h03; rw [prod3_eq_of_snd h03]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_r3]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_a4]; try dsimp (config := { etaStruct := .none }) only
  have h04 := combF_04.1; dsimp only [rawF_04] at h04; rw [prod3_eq_of_snd h04]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_r4]; try dsimp (config := { etaStruct := .none }) only
  have h05 := combF_05.1; dsimp only [rawF_05] at h05; rw [prod3_eq_of_snd h05]; try dsimp (config := { etaStruct := .none }) only
  have h06 := combF_06.1; dsimp only [rawF_06] at h06; rw [prod3_eq_of_snd h06]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_s6]; try dsimp (config := { etaStruct := .none }) only
  have h07 := combF_07.1; dsimp only [rawF_07] at h07; rw [prod3_eq_of_snd h07]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_a8]; try dsimp (config := { etaStruct := .none }) only
  have h08 := combF_08.1; dsimp only [rawF_08] at h08; rw [prod3_eq_of_snd h08]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_r8]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_a9]; try dsimp (config := { etaStruct := .none }) only
  have h09 := combF_09.1; dsimp only [rawF_09] at h09; rw [prod3_eq_of_snd h09]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_r9]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_s9]; try dsimp (config := { etaStruct := .none }) only
  have h10 := combF_10.1; dsimp only [rawF_10] at h10; rw [prod3_eq_of_snd h10]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_l11]; try dsimp (config := { etaStruct := .none }) only
  have h11 := combF_11.1; dsimp only [rawF_11] at h11; rw [prod3_eq_of_snd h11]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_s11a]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_s11b]; try dsimp (config := { etaStruct := .none }) only
  have h12 := combF_12.1; dsimp only [rawF_12] at h12; rw [prod3_eq_of_snd h12]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_s12]; try dsimp (config := { etaStruct := .none }) only
  have h13 := combF_13.1; dsimp only [rawF_13] at h13; rw [prod3_eq_of_snd h13]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_s13]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_a14]; try dsimp (config := { etaStruct := .none }) only
  have h14 := combF_14.1; dsimp only [rawF_14] at h14; rw [prod3_eq_of_snd h14]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_r14]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_a15]; try dsimp (config := { etaStruct := .none }) only
  have h15 := combF_15.1; dsimp only [rawF_15] at h15; rw [prod3_eq_of_snd h15]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_r15]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_s15a]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_s15b]; try dsimp (config := { etaStruct := .none }) only
  have h16 := combF_16.1; dsimp only [rawF_16] at h16; rw [prod3_eq_of_snd h16]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_s16]; try dsimp (config := { etaStruct := .none }) only
  have h17 := combF_17.1; dsimp only [rawF_17] at h17; rw [prod3_eq_of_snd h17]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_s17]; try dsimp (config := { etaStruct := .none }) only
  have h18 := combF_18.1; dsimp only [rawF_18] at h18; rw [prod3_eq_of_snd h18]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_l19]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_g19]; try dsimp (config := { etaStruct := .none }) only
  have h19 := combF_19.1; dsimp only [rawF_19] at h19; rw [prod3_eq_of_snd h19]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_s19a]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_s19b]; try dsimp (config := { etaStruct := .none }) only
  have h20 := combF_20.1; dsimp only [rawF_20] at h20; rw [prod3_eq_of_snd h20]; try dsimp (config := { etaStruct := .none }) only
  rw [hf_s20]; try dsimp (config := { etaStruct := .none }) only
  have h21 := combF_21.1; dsimp only [rawF_21] at h21; rw [prod3_eq_of_snd h21]; try dsimp (config := { etaStruct := .none }) only
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hr0, hr6, hp⟩ := hf_end
  rcases hsh : shrinkTop fr4_b 5 fp_53 with ⟨r4a, p54⟩
  rw [hsh] at hc1 hp; dsimp only at hc1 hp ⊢
  rcases hrs : rshiftRelease r4a 1 p54 with ⟨r4b, p55⟩
  rw [hrs] at hc1 hp; dsimp only at hc1 hp ⊢
  have hIR : (⟨lFast.r0Hi, r4b, fr1_c, fr2_c, fr3_f, fr5_i, lFast.r6Hi⟩ : InterpRegs) = iRegsFast :=
    interpRegs_eq hr0 hc1 hc2 hc3 hc4 hc5 hr6
  rw [hIR, hp, ← hRHS]
  simp only [pIF_orig, opF_01, opF_02, opF_03, opF_04, opF_05, opF_06, opF_07, opF_08, opF_09, opF_10,
    opF_11, opF_12, opF_13, opF_14, opF_15, opF_16, opF_17, opF_18, opF_19, opF_20, opF_21,
    rawF_01, rawF_02, rawF_03, rawF_04, rawF_05, rawF_06, rawF_07, rawF_08, rawF_09, rawF_10,
    rawF_11, rawF_12, rawF_13, rawF_14, rawF_15, rawF_16, rawF_17, rawF_18, rawF_19, rawF_20, rawF_21,
    iKeptFast]

-- ===== Targeted CF.p3 (1 T), FF.pf4+pf5 (1 T), CR.p3 (1 T) =====
private def cf_p1 : Program := addGidney (slice iRegsFast.r0Hi 62 125) (slice iRegsFast.c1Hi 0 63) cf_cs62 none (some cf_k1)
private def cf_p2_raw := addKBC (slice iRegsFast.c1Hi 63 128) iRegsFast.c2 (some cf_k1) none cf_pool1
private def cf_p3_raw := addKBC (slice iRegsFast.c2 64 130) iRegsFast.c3 none none cf_pool2
private def cf_tail : Program :=
  let (p4, _, pool4) := addKBC (slice iRegsFast.c3 64 130) iRegsFast.c4 none none cf_pool3
  let (p5, _, pool5) := addKBC (slice iRegsFast.c4 65 130) iRegsFast.c5Hi none none pool4
  let (c6_0, c6_1, pool6) := alloc2 pool5
  let (p6, _, _) := addKBC (slice iRegsFast.c5Hi 63 128) (c6_0 :: c6_1 :: iRegsFast.r6Hi) none none pool6
  p4 ++ p5 ++ [.CX 450 c6_0] ++ p6

private theorem hcf_a1 : alloc1 p38Fast = (cf_k1, cf_p0) := by decide +kernel
private theorem hcf_a2 : alloc 62 cf_p0 = (cf_cs62, cf_p0a) := by decide +kernel
private theorem hcf_r1 : release cf_cs62 cf_p0a = cf_pool1 := by decide +kernel
private theorem hcf_p1_k : cf_p1.all keep4892Tgt = true := by decide +kernel
private theorem hcf_p2_comb :
    cf_p2_raw.2 = (cStFast.kc2, cf_pool2) ∧ cf_p2_raw.1.all keep4892Tgt = true := by
  apply of_checkFwdOpK4892; decide +kernel
private theorem hcf_p3_comb :
    cf_p3_raw.2 = (cStFast.kc3, cf_pool3) ∧ (optFwdMetaFast trk4892 [(4892, .const false)] 0 cf_p3_raw.1).2 = 1 := by
  apply of_checkFwdOpSnd; decide +kernel

attribute [local irreducible] addKBC addGidney alloc1 alloc2 alloc release
  iRegsFast p38Fast cStFast cf_p1 cf_tail in
private theorem cf_split_eq :
    (toom4CascadeFwd 450 iRegsFast p38Fast).1 = (cf_p1 ++ cf_p2_raw.1) ++ cf_p3_raw.1 ++ cf_tail := by
  generalize hRHS : (cf_p1 ++ cf_p2_raw.1) ++ cf_p3_raw.1 ++ cf_tail = rhs
  unfold toom4CascadeFwd
  try dsimp (config := { etaStruct := .none }) only
  rw [hcf_a1]; try dsimp (config := { etaStruct := .none }) only
  rw [hcf_a2]; try dsimp (config := { etaStruct := .none }) only
  rw [hcf_r1]; try dsimp (config := { etaStruct := .none }) only
  have hp2 := hcf_p2_comb.1; dsimp only [cf_p2_raw] at hp2; rw [prod3_eq_of_snd hp2]; try dsimp (config := { etaStruct := .none }) only
  have hp3 := hcf_p3_comb.1; dsimp only [cf_p3_raw] at hp3; rw [prod3_eq_of_snd hp3]; try dsimp (config := { etaStruct := .none }) only
  rw [← hRHS]; unfold cf_tail; try dsimp (config := { etaStruct := .none }) only
  rcases addKBC (slice iRegsFast.c3 64 130) iRegsFast.c4 none none cf_pool3 with ⟨p4, _, pool4⟩
  try dsimp (config := { etaStruct := .none }) only
  rcases addKBC (slice iRegsFast.c4 65 130) iRegsFast.c5Hi none none pool4 with ⟨p5, _, pool5⟩
  try dsimp (config := { etaStruct := .none }) only
  rcases alloc2 pool5 with ⟨c6_0, c6_1, pool6⟩
  try dsimp (config := { etaStruct := .none }) only
  rcases addKBC (slice iRegsFast.c5Hi 63 128) (c6_0 :: c6_1 :: iRegsFast.r6Hi) none none pool6 with ⟨p6, _, _⟩
  try dsimp (config := { etaStruct := .none }) only
  simp only [cf_p1, cf_p2_raw, cf_p3_raw, List.append_assoc]

-- FF split at pf4 ++ [.X ff_w0] ++ pf5!
private def ff_pf1_raw := addKBC (slice ff_H 0 224) (slice ff_Whi 29 253) none (some ff_b1) ff_q1
private def ff_pf2_raw := addKBC (slice ff_H 0 246) (slice ff_Whi 7 253) none (some ff_b2) ff_q3
private def ff_pf3_raw := subKBC (slice ff_H 0 250) (slice ff_Whi 3 253) none (some ff_b3) ff_q5
private def ff_pf4_raw := addKBC (slice ff_H 0 252) (slice ff_Whi 1 253) none (some ff_b4) ff_q7
private def ff_pf5_raw := addKBC (slice ff_H 0 256) (slice (ff_w0 :: ff_w1l :: ff_w2l :: ff_Whi) 0 256) none (some ff_b5) ff_q10
private def ff_tail : Program :=
  let Wlo := ff_w0 :: ff_w1l :: ff_w2l :: ff_Whi
  let (pSpB, stSp, p12) := buildSPosV2 ff_H ff_b1 ff_b2 ff_b3 ff_b4 ff_b5 ff_q11
  let (c22p, p13) := alloc1 p12
  let (kF2, p13a) := alloc1 p13
  let (cs9a, p13b) := alloc 9 p13a
  let pAddSpLo := addGidney stSp.sp (slice ff_H 224 234) cs9a none (some kF2)
  let p13c := release cs9a p13b
  let (cs11a, p14) := alloc 11 p13c
  let pAddSpHi := addGidney [] (slice ff_H 234 246) cs11a (some kF2) (some c22p)
  let pAddSp := pAddSpLo ++ pAddSpHi
  let p15 := release cs11a p14
  let (pSpU, p16) := unbuildSPosV2_0T ff_H ff_b1 ff_b2 ff_b3 ff_b4 ff_b5 stSp p15
  let (q32, p17) := alloc1 p16
  let Q := slice ff_H 224 256 ++ [q32]
  let (cs10, p18) := alloc 10 p17
  let pQhi := addGidney [c22p] (slice Q 22 33) cs10 none none
  let p21 := release cs10 p18
  let (u1, u2, u3, u4, u5, p23) := alloc5 p21
  let (bHi, u66, p24) := alloc2 p23
  let (cs33, p25) := alloc 33 p24
  let cs32a := cs33.take 32
  let (neg, p26) := alloc1 p25
  let pu1 := addGidney Q (slice Wlo 32 66) cs33 none (some u1)
  let pu2 := addGidney Q (slice Wlo 10 43) cs32a none (some u2)
  let pu3 := subGidney Q (slice Wlo 6 39) cs32a none (some u3)
  let pu4 := addGidney Q (slice Wlo 4 37) cs32a none (some u4)
  let pu5 := addGidney Q (slice Wlo 0 33) cs32a none (some u5)
  let pPre := [.CX u1 u66, .X u2, .CCX u2 u3 neg, .X u2, .CX neg u66, .CX u3 u2]
  let pAddV := addGidneyOpt (v33OptWires u2 u3 u4 u5 neg) (slice Wlo 33 66) cs32a none (some u66)
  let pPost := [.CX u3 u2, .measureX neg [] [.Z u3, .CZ u2 u3]]
  let p27 := release cs33 (release1 neg p26)
  let (pProp1, _, propPos, curPropC, p34) := propKbcLoop 4 Wlo 66 u66 bHi p27
  let (pProp2, p35) :=
    if propPos < 256 then
      let (pd, p34a) := dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p34
      (notReg (slice Wlo propPos 256) ++ pd ++ notReg (slice Wlo propPos 256), p34a)
    else ([], p34)
  let (pNorm, _, _) := fusedBhiNormFwd Wlo bHi p35
  pSpB ++ pAddSp ++ pSpU ++ pQhi ++ pu1 ++ pu2 ++ pu3 ++ pu4 ++ pu5 ++ pPre ++ pAddV ++ pPost ++ pProp1 ++ pProp2 ++ pNorm

private theorem hff_wh :
    (slice iRegsFast.r0Hi 0 61 ++ [((iRegsFast.r0Hi.drop 61).headD 0)] ++
      slice iRegsFast.c1Hi 0 63 ++ slice iRegsFast.c2 0 64 ++ slice iRegsFast.c3 0 64) = ff_Whi ∧
    (slice iRegsFast.c4 0 64 ++ [((iRegsFast.c4.drop 64).headD 0)] ++
      slice iRegsFast.c5Hi 0 63 ++ slice cStFast.c6 0 128) = ff_H := by decide +kernel
private theorem hff_a1 : alloc1 p39Fast = (ff_b1, ff_q1) := by decide +kernel
private theorem hff_p1 : ff_pf1_raw.2 = (ff_kf1, ff_q2) := by decide +kernel
private theorem hff_a2 : alloc1 ff_q2 = (ff_b2, ff_q3) := by decide +kernel
private theorem hff_p2 : ff_pf2_raw.2 = (ff_kf2, ff_q4) := by decide +kernel
private theorem hff_a3 : alloc1 ff_q4 = (ff_b3, ff_q5) := by decide +kernel
private theorem hff_p3 : ff_pf3_raw.2 = (ff_kf3, ff_q6) := by decide +kernel
private theorem hff_a4 : alloc1 ff_q6 = (ff_b4, ff_q7) := by decide +kernel
private theorem hff_p4_comb :
    ff_pf4_raw.2 = (ff_kf4, ff_q8) ∧ optFwdMetaFast trkFF1 [] 0 ff_pf4_raw.1 = ([(5652, .const false)], 0) := by
  apply of_checkFwdOp; decide +kernel
private theorem hff_a5 : alloc3 ff_q8 = (ff_w0, ff_w1l, ff_w2l, ff_q9) := by decide +kernel
private theorem hff_a6 : alloc1 ff_q9 = (ff_b5, ff_q10) := by decide +kernel
private theorem hff_p5_comb :
    ff_pf5_raw.2 = (ff_kf5, ff_q11) ∧ (optFwdMetaFast trkFF1 [(5652, .const false)] 0 ([.X ff_w0] ++ ff_pf5_raw.1)).2 = 1 := by
  apply of_checkFwdOpXSnd; decide +kernel

attribute [local irreducible] addKBC subKBC addGidney subGidney addGidneyOpt
  buildSPosV2 unbuildSPosV2_0T propKbcLoop dec1Kbank fusedBhiNormFwd notReg
  alloc1 alloc2 alloc3 alloc5 alloc release release1
  iRegsFast cStFast p39Fast ff_tail in
private theorem ff_split_eq :
    (toom4FoldFwd iRegsFast cStFast 4 true p39Fast).1 =
      (ff_pf1_raw.1 ++ ff_pf2_raw.1 ++ ff_pf3_raw.1) ++ ff_pf4_raw.1 ++ ([.X ff_w0] ++ ff_pf5_raw.1) ++ ff_tail := by
  generalize hRHS : (ff_pf1_raw.1 ++ ff_pf2_raw.1 ++ ff_pf3_raw.1) ++ ff_pf4_raw.1 ++ ([.X ff_w0] ++ ff_pf5_raw.1) ++ ff_tail = rhs
  unfold toom4FoldFwd
  try dsimp (config := { etaStruct := .none }) only
  rw [hff_wh.1, hff_wh.2]; try dsimp (config := { etaStruct := .none }) only
  rw [hff_a1]; try dsimp (config := { etaStruct := .none }) only
  have hp1 := hff_p1; dsimp only [ff_pf1_raw] at hp1; rw [prod3_eq_of_snd hp1]; try dsimp (config := { etaStruct := .none }) only
  rw [hff_a2]; try dsimp (config := { etaStruct := .none }) only
  have hp2 := hff_p2; dsimp only [ff_pf2_raw] at hp2; rw [prod3_eq_of_snd hp2]; try dsimp (config := { etaStruct := .none }) only
  rw [hff_a3]; try dsimp (config := { etaStruct := .none }) only
  have hp3 := hff_p3; dsimp only [ff_pf3_raw] at hp3; rw [prod3_eq_of_snd hp3]; try dsimp (config := { etaStruct := .none }) only
  rw [hff_a4]; try dsimp (config := { etaStruct := .none }) only
  have hp4 := hff_p4_comb.1; dsimp only [ff_pf4_raw] at hp4; rw [prod3_eq_of_snd hp4]; try dsimp (config := { etaStruct := .none }) only
  rw [hff_a5]; try dsimp (config := { etaStruct := .none }) only
  rw [hff_a6]; try dsimp (config := { etaStruct := .none }) only
  have hp5 := hff_p5_comb.1; dsimp only [ff_pf5_raw] at hp5; rw [prod3_eq_of_snd hp5]; try dsimp (config := { etaStruct := .none }) only
  rw [← hRHS]; unfold ff_tail; try dsimp (config := { etaStruct := .none }) only
  rcases buildSPosV2 ff_H ff_b1 ff_b2 ff_b3 ff_b4 ff_b5 ff_q11 with ⟨pSpB, stSp, p12⟩
  try dsimp (config := { etaStruct := .none }) only
  rcases alloc1 p12 with ⟨c22p, p13⟩; try dsimp (config := { etaStruct := .none }) only
  rcases alloc1 p13 with ⟨kF2, p13a⟩; try dsimp (config := { etaStruct := .none }) only
  rcases alloc 9 p13a with ⟨cs9a, p13b⟩; try dsimp (config := { etaStruct := .none }) only
  rcases alloc 11 (release cs9a p13b) with ⟨cs11a, p14⟩; try dsimp (config := { etaStruct := .none }) only
  rcases unbuildSPosV2_0T ff_H ff_b1 ff_b2 ff_b3 ff_b4 ff_b5 stSp (release cs11a p14) with ⟨pSpU, p16⟩
  try dsimp (config := { etaStruct := .none }) only
  rcases alloc1 p16 with ⟨q32, p17⟩; try dsimp (config := { etaStruct := .none }) only
  rcases alloc 10 p17 with ⟨cs10, p18⟩; try dsimp (config := { etaStruct := .none }) only
  rcases alloc5 (release cs10 p18) with ⟨u1, u2, u3, u4, u5, p23⟩; try dsimp (config := { etaStruct := .none }) only
  rcases alloc2 p23 with ⟨bHi, u66, p24⟩; try dsimp (config := { etaStruct := .none }) only
  rcases alloc 33 p24 with ⟨cs33, p25⟩; try dsimp (config := { etaStruct := .none }) only
  rcases alloc1 p25 with ⟨neg, p26⟩; try dsimp (config := { etaStruct := .none }) only
  rcases propKbcLoop 4 (ff_w0 :: ff_w1l :: ff_w2l :: ff_Whi) 66 u66 bHi (release cs33 (release1 neg p26)) with ⟨pProp1, _, propPos, curPropC, p34⟩
  try dsimp (config := { etaStruct := .none }) only
  by_cases hlt : propPos < 256
  · simp only [hlt, ↓reduceIte]
    rcases dec1Kbank (slice (ff_w0 :: ff_w1l :: ff_w2l :: ff_Whi) propPos 256) curPropC (some bHi) p34 with ⟨pd, p34a⟩
    try dsimp (config := { etaStruct := .none }) only
    rcases fusedBhiNormFwd (ff_w0 :: ff_w1l :: ff_w2l :: ff_Whi) bHi p34a with ⟨pNorm, _, _⟩
    try dsimp (config := { etaStruct := .none }) only
    simp only [ff_pf1_raw, ff_pf2_raw, ff_pf3_raw, ff_pf4_raw, ff_pf5_raw, List.append_assoc]
  · simp only [hlt, ↓reduceIte]
    rcases fusedBhiNormFwd (ff_w0 :: ff_w1l :: ff_w2l :: ff_Whi) bHi p34 with ⟨pNorm, _, _⟩
    try dsimp (config := { etaStruct := .none }) only
    simp only [ff_pf1_raw, ff_pf2_raw, ff_pf3_raw, ff_pf4_raw, ff_pf5_raw, List.append_assoc]

-- CR split at p3!
private def cr_head : Program :=
  let (p6, r1) := addKBCRev (slice iRegsFast.c5Hi 63 128) cStFast.c6 cStFast.kc6 none none p42Fast
  let r2 := release [cStFast.c6_0, cStFast.c6_1] r1
  let (p5, r3) := addKBCRev (slice iRegsFast.c4 65 130) iRegsFast.c5Hi cStFast.kc5 none none r2
  let (p4, _) := addKBCRev (slice iRegsFast.c3 64 130) iRegsFast.c4 cStFast.kc4 none none r3
  p6 ++ [.CX 450 cStFast.c6_0] ++ p5 ++ p4
private def cr_p3_raw := addKBCRev (slice iRegsFast.c2 64 130) iRegsFast.c3 cStFast.kc3 none none cr_rpool4
private def cr_p2_raw := addKBCRev (slice iRegsFast.c1Hi 63 128) iRegsFast.c2 cStFast.kc2 (some cStFast.k1) none cr_rpool5
private def cr_p1 : Program := subGidneyCout0T (slice iRegsFast.r0Hi 62 125) (slice iRegsFast.c1Hi 0 63) cr_cs62 none cStFast.k1

private theorem hcr_r1 : (addKBCRev (slice iRegsFast.c5Hi 63 128) cStFast.c6 cStFast.kc6 none none p42Fast).2 = cr_rpool1 := by decide +kernel
private theorem hcr_r2 : release [cStFast.c6_0, cStFast.c6_1] cr_rpool1 = cr_rpool2 := by decide +kernel
private theorem hcr_r3 : (addKBCRev (slice iRegsFast.c4 65 130) iRegsFast.c5Hi cStFast.kc5 none none cr_rpool2).2 = cr_rpool3 := by decide +kernel
private theorem hcr_r4 : (addKBCRev (slice iRegsFast.c3 64 130) iRegsFast.c4 cStFast.kc4 none none cr_rpool3).2 = cr_rpool4 := by decide +kernel
private theorem hcr_p3_comb :
    cr_p3_raw.2 = cr_rpool5 ∧ (optBwdMetaRevFast trk29 [(4892, .const false)] 0 cr_p3_raw.1.reverse).2 = 1 := by
  apply of_checkRevOpBwdSnd; decide +kernel
private theorem hcr_p2_comb :
    cr_p2_raw.2 = cr_rpool6 ∧ cr_p2_raw.1.all keep4892Tgt = true := by
  apply of_checkRevOpK4892; decide +kernel
private theorem hcr_a1 : alloc 62 cr_rpool6 = (cr_cs62, cr_rpool6a) := by decide +kernel
private theorem hcr_p1_k : cr_p1.all keep4892Tgt = true := by decide +kernel

attribute [local irreducible] addKBCRev subGidney subGidneyCout0T alloc release release1
  iRegsFast cStFast p42Fast cr_head cr_p1 in
private theorem cr_split_eq :
    (toom4CascadeRev 450 iRegsFast cStFast p42Fast).1 = cr_head ++ cr_p3_raw.1 ++ (cr_p2_raw.1 ++ cr_p1) := by
  generalize hRHS : cr_head ++ cr_p3_raw.1 ++ (cr_p2_raw.1 ++ cr_p1) = rhs
  unfold toom4CascadeRev
  try dsimp (config := { etaStruct := .none }) only
  rw [prod_eq_of_snd hcr_r1]; try dsimp (config := { etaStruct := .none }) only
  rw [hcr_r2]; try dsimp (config := { etaStruct := .none }) only
  rw [prod_eq_of_snd hcr_r3]; try dsimp (config := { etaStruct := .none }) only
  rw [prod_eq_of_snd hcr_r4]; try dsimp (config := { etaStruct := .none }) only
  have hp3 := hcr_p3_comb.1; dsimp only [cr_p3_raw] at hp3; rw [prod_eq_of_snd hp3]; try dsimp (config := { etaStruct := .none }) only
  have hp2 := hcr_p2_comb.1; dsimp only [cr_p2_raw] at hp2; rw [prod_eq_of_snd hp2]; try dsimp (config := { etaStruct := .none }) only
  rw [hcr_a1]; try dsimp (config := { etaStruct := .none }) only
  rw [← hRHS]; unfold cr_head; try dsimp (config := { etaStruct := .none }) only
  rw [prod_eq_of_snd hcr_r1]; try dsimp (config := { etaStruct := .none }) only
  rw [hcr_r2]; try dsimp (config := { etaStruct := .none }) only
  rw [prod_eq_of_snd hcr_r3]; try dsimp (config := { etaStruct := .none }) only
  rw [prod_eq_of_snd hcr_r4]; try dsimp (config := { etaStruct := .none }) only
  simp only [cr_p3_raw, cr_p2_raw, cr_p1, List.append_assoc]

-- ===== 21 Reverse L2 Ops (Combined wire+opt check: 1 eval per op!) =====
private def rawR_01 := subKBCRev iRegsFast.c5Hi (rr4_2.drop 5) kL2_21 none none rp_2
private def opR_01 : Program := rawR_01.1
private theorem combR_01 : rawR_01.2 = rp_3 ∧ optFwdMetaFast trk29 eRF_0 0 opR_01 = (eRF_1, 0) ∧ opR_01.all keep4892Tgt = true := by unfold opR_01; apply of_checkRevOp13K; decide +kernel
private def rawR_02 := exactMul15KBC rr5_1 kL2_20 rp_4
private def opR_02 : Program := rawR_02.1
private theorem combR_02 : rawR_02.2 = rp_5 ∧ optFwdMetaFast trk29 eRF_1 0 opR_02 = (eRF_2, 0) ∧ opR_02.all keep4892Tgt = true := by unfold opR_02; apply of_checkRevOp13K; decide +kernel
private def rawR_03 := rsubKBCRev rr4_2 rr5_3 kL2_19 rp_7
private def opR_03 : Program := rawR_03.1
private theorem combR_03 : rawR_03.2 = rp_8 ∧ optFwdMetaFast trk29 eRF_2 0 opR_03 = (eRF_3, 1) ∧ opR_03.all keep4892Tgt = true := by unfold opR_03; apply of_checkRevOp13K; decide +kernel
private def rawR_04 := subKBCRev iRegsFast.c3 (rr4_2.drop 2) kL2_18 none none rp_10
private def opR_04 : Program := rawR_04.1
private theorem combR_04 : rawR_04.2 = rp_11 ∧ optFwdMetaFast trk29 eRF_3 0 opR_04 = (eRF_4, 0) ∧ optBwdMetaRevFast trk4892 [(4892, .const false)] 0 opR_04.reverse = ([(4892, .const false)], 1) := by unfold opR_04; apply of_checkRevOp13; decide +kernel
private def rawR_05 := subKBCRev rr5_5 (rr2_1.drop 1) kL2_17 none none rp_12
private def opR_05 : Program := rawR_05.1
private theorem combR_05 : rawR_05.2 = rp_13 ∧ optFwdMetaFast trk29 eRF_4 0 opR_05 = (eRF_5, 0) ∧ opR_05.all keep4892Tgt = true := by unfold opR_05; apply of_checkRevOp13K; decide +kernel
private def rawR_06 := exactMul9KBC rr5_6 kL2_16 rp_14
private def opR_06 : Program := rawR_06.1
private theorem combR_06 : rawR_06.2 = rp_15 ∧ optFwdMetaFast trk29 eRF_5 0 opR_06 = (eRF_6, 0) ∧ opR_06.all keep4892Tgt = true := by unfold opR_06; apply of_checkRevOp13K; decide +kernel
private def rawR_07 := subKBCRev (5641 :: 5640 :: 5637 :: iRegsFast.r0Hi) (rr5_8.drop 6) kL2_15 none none rp_18
private def opR_07 : Program := [.X 5641] ++ rawR_07.1 ++ [.X 5641]
private theorem combR_07 : rawR_07.2 = rp_19 ∧ optFwdMetaFast trk29 eRF_6 0 opR_07 = (eRF_7, 1) ∧ opR_07.all keep4892Tgt = true := by unfold opR_07; apply of_checkRevOp13KX; decide +kernel
private def rawR_08 := subKBCRev (450 :: 5637 :: iRegsFast.r6Hi) rr5_8 kL2_14 none none rp_21
private def opR_08 : Program := rawR_08.1
private theorem combR_08 : rawR_08.2 = rp_22 ∧ optFwdMetaFast trk29 eRF_7 0 opR_08 = (eRF_8, 2) ∧ opR_08.all keep4892Tgt = true := by unfold opR_08; apply of_checkRevOp13K; decide +kernel
private def rawR_09 := subKBCRev iRegsFast.c4 rr1_1 kL2_13 none none rp_24
private def opR_09 : Program := rawR_09.1
private theorem combR_09 : rawR_09.2 = rp_25 ∧ optFwdMetaFast trk29 eRF_8 0 opR_09 = (eRF_9, 0) ∧ opR_09.all keep4892Tgt = true := by unfold opR_09; apply of_checkRevOp13K; decide +kernel
private def rawR_10 := exactMul3KBC rr3_1 kL2_12 rp_26
private def opR_10 : Program := rawR_10.1
private theorem combR_10 : rawR_10.2 = rp_27 ∧ optFwdMetaFast trk29 eRF_9 0 opR_10 = (eRF_10, 0) ∧ opR_10.all keep4892Tgt = true := by unfold opR_10; apply of_checkRevOp13K; decide +kernel
private def rawR_11 := subKBCRev rr4_2 rr3_3 kL2_11 none none rp_29
private def opR_11 : Program := rawR_11.1
private theorem combR_11 : rawR_11.2 = rp_30 ∧ optFwdMetaFast trk29 eRF_10 0 opR_11 = (eRF_11, 1) ∧ opR_11.all keep4892Tgt = true := by unfold opR_11; apply of_checkRevOp13K; decide +kernel
private def rawR_12 := addKBCRev rr3_4 (rr5_8.drop 2) kL2_10 none none rp_31
private def opR_12 : Program := rawR_12.1
private theorem combR_12 : rawR_12.2 = rp_32 ∧ optFwdMetaFast trk29 eRF_11 0 opR_12 = (eRF_12, 0) ∧ opR_12.all keep4892Tgt = true := by unfold opR_12; apply of_checkRevOp13K; decide +kernel
private def rawR_13 := subKBCRev (5548 :: 4255 :: 5569 :: iRegsFast.r0Hi) rr3_5 kL2_9 none none rp_34
private def opR_13 : Program := [.X 5548] ++ rawR_13.1 ++ [.X 5548]
private theorem combR_13 : rawR_13.2 = rp_35 ∧ optFwdMetaFast trk29 eRF_12 0 opR_13 = (eRF_13, 3) ∧ opR_13.all keep4892Tgt = true := by unfold opR_13; apply of_checkRevOp13KX; decide +kernel
private def rawR_14 := subKBCRev (450 :: 5569 :: iRegsFast.r6Hi) (rr3_5.drop 6) kL2_8 none none rp_37
private def opR_14 : Program := rawR_14.1
private theorem combR_14 : rawR_14.2 = rp_38 ∧ opR_14.all keep4892Tgt = true := by unfold opR_14; apply of_checkRevOpK4892; decide +kernel
private def rawR_15 := subKBCRev rr1_1 (rr3_5.drop 2) kL2_7 none none rp_39
private def opR_15 : Program := rawR_15.1
private theorem combR_15 : rawR_15.2 = rp_40 ∧ optBwdMetaRevFast trk29 eRB_15 0 opR_15.reverse = (eRB_14, 1) := by unfold opR_15; apply of_checkRevOpBwd; decide +kernel
private def rawR_16 := subKBCRev rr2_1 rr1_2 kL2_6 none none rp_41
private def opR_16 : Program := rawR_16.1
private theorem combR_16 : rawR_16.2 = rp_42 ∧ optBwdMetaRevFast trk29 eRB_16 0 opR_16.reverse = (eRB_15, 1) := by unfold opR_16; apply of_checkRevOpBwd; decide +kernel
private def rawR_17 := subKBCRev rr1_2 (rr5_8.drop 4) kL2_5 none none rp_42
private def opR_17 : Program := rawR_17.1
private theorem combR_17 : rawR_17.2 = rp_43 ∧ optBwdMetaRevFast trk29 eRB_17 0 opR_17.reverse = (eRB_16, 0) := by unfold opR_17; apply of_checkRevOpBwd; decide +kernel
private def rawR_18 := subKBCRev (450 :: 4256 :: iRegsFast.r6Hi) rr1_2 kL2_4 none none rp_44
private def opR_18 : Program := rawR_18.1
private theorem combR_18 : rawR_18.2 = rp_45 ∧ optBwdMetaRevFast trk29 eRB_18 0 opR_18.reverse = (eRB_17, 0) := by unfold opR_18; apply of_checkRevOpBwd; decide +kernel
private def rawR_19 := subKBCRev (4256 :: 5028 :: 5027 :: iRegsFast.r0Hi) rr1_2 kL2_3 none none rp_47
private def opR_19 : Program := [.X 4256] ++ rawR_19.1 ++ [.X 4256]
private theorem combR_19 : rawR_19.2 = rp_48 ∧ optBwdMetaRevFast trk29 eRB_19 0 opR_19.reverse = (eRB_18, 2) := by unfold opR_19; apply of_checkRevOpBwdX; decide +kernel
private def rawR_20 := rsubKBCRev rr3_5 rr4_3 kL2_2 rp_50
private def opR_20 : Program := rawR_20.1
private theorem combR_20 : rawR_20.2 = rp_51 ∧ optBwdMetaRevFast trk29 eRB_20 0 opR_20.reverse = (eRB_19, 3) := by unfold opR_20; apply of_checkRevOpBwd; decide +kernel
private def rawR_21 := rsubKBCRev rr1_2 rr2_2 kL2_1 rp_53
private def opR_21 : Program := rawR_21.1
private theorem combR_21 : rawR_21.2 = rp_54 ∧ optBwdMetaRevFast trk29 eRB_21 0 opR_21.reverse = (eRB_20, 2) := by unfold opR_21; apply of_checkRevOpBwd; decide +kernel

private theorem hr_l1 : lshiftAlloc iRegsFast.c1Hi 1 p43Fast = (rr4_1, rp_1) := by decide +kernel
private theorem hr_g1 : grow rr4_1 5 rp_1 = (rr4_2, rp_2) := by decide +kernel
private theorem hr_g2 : grow iRegsFast.c5Hi 4 rp_3 = (rr5_1, rp_4) := by decide +kernel
private theorem hr_g3 : grow rr5_1 1 rp_5 = (rr5_2, rp_6) := by decide +kernel
private theorem hr_l3 : lshiftAlloc rr5_2 1 rp_6 = (rr5_3, rp_7) := by decide +kernel
private theorem hr_s3a : shrinkTop rr5_3 4 rp_8 = (rr5_4, rp_9) := by decide +kernel
private theorem hr_s3b : rshiftRelease rr5_4 1 rp_9 = (rr5_5, rp_10) := by decide +kernel
private theorem hr_g5 : grow iRegsFast.c3 1 rp_11 = (rr2_1, rp_12) := by decide +kernel
private theorem hr_g6 : grow rr5_5 4 rp_13 = (rr5_6, rp_14) := by decide +kernel
private theorem hr_g7 : grow rr5_6 1 rp_15 = (rr5_7, rp_16) := by decide +kernel
private theorem hr_l7 : lshiftAlloc rr5_7 2 rp_16 = (rr5_8, rp_17) := by decide +kernel
private theorem hr_a7 : alloc3 rp_17 = (5641, 5640, 5637, rp_18) := by decide +kernel
private theorem hr_r7 : release [5641, 5640, 5637] rp_19 = rp_20 := by decide +kernel
private theorem hr_a8 : alloc1 rp_20 = (5637, rp_21) := by decide +kernel
private theorem hr_r8 : release1 5637 rp_22 = rp_23 := by decide +kernel
private theorem hr_g9 : grow iRegsFast.c2 1 rp_23 = (rr1_1, rp_24) := by decide +kernel
private theorem hr_g10 : grow iRegsFast.c4 2 rp_25 = (rr3_1, rp_26) := by decide +kernel
private theorem hr_g11 : grow rr3_1 2 rp_27 = (rr3_2, rp_28) := by decide +kernel
private theorem hr_l11 : lshiftAlloc rr3_2 1 rp_28 = (rr3_3, rp_29) := by decide +kernel
private theorem hr_s11 : rshiftRelease rr3_3 1 rp_30 = (rr3_4, rp_31) := by decide +kernel
private theorem hr_l13 : lshiftAlloc rr3_4 2 rp_32 = (rr3_5, rp_33) := by decide +kernel
private theorem hr_a13 : alloc3 rp_33 = (5548, 4255, 5569, rp_34) := by decide +kernel
private theorem hr_r13 : release [5548, 4255, 5569] rp_35 = rp_36 := by decide +kernel
private theorem hr_a14 : alloc1 rp_36 = (5569, rp_37) := by decide +kernel
private theorem hr_r14 : release1 5569 rp_38 = rp_39 := by decide +kernel
private theorem hr_g16 : grow rr1_1 1 rp_40 = (rr1_2, rp_41) := by decide +kernel
private theorem hr_a18 : alloc1 rp_43 = (4256, rp_44) := by decide +kernel
private theorem hr_r18 : release1 4256 rp_45 = rp_46 := by decide +kernel
private theorem hr_a19 : alloc3 rp_46 = (4256, 5028, 5027, rp_47) := by decide +kernel
private theorem hr_r19 : release [4256, 5028, 5027] rp_48 = rp_49 := by decide +kernel
private theorem hr_l20 : lshiftAlloc rr4_2 2 rp_49 = (rr4_3, rp_50) := by decide +kernel
private theorem hr_s20 : shrinkTop rr4_3 1 rp_51 = (rr4_4, rp_52) := by decide +kernel
private theorem hr_l21 : lshiftAlloc rr2_1 1 rp_52 = (rr2_2, rp_53) := by decide +kernel
private theorem hr_end :
    let (r2b, p55) := shrinkTop rr2_2 2 rp_54
    iRegsFast.r0Hi = lBackFast.r0Hi ∧ rr1_2 = lBackFast.r1 ∧ r2b = lBackFast.r2 ∧ rr3_5 = lBackFast.r3 ∧
    rr4_4 = lBackFast.r4 ∧ rr5_8 = lBackFast.r5 ∧ iRegsFast.r6Hi = lBackFast.r6Hi ∧ p55 = p44Fast := by
  decide +kernel

private def pIR_orig : Program :=
  opR_01 ++ opR_02 ++ opR_03 ++ opR_04 ++ opR_05 ++ opR_06 ++ opR_07 ++ opR_08 ++ opR_09 ++ opR_10 ++ opR_11 ++
  opR_12 ++ opR_13 ++ opR_14 ++ opR_15 ++ opR_16 ++ opR_17 ++ opR_18 ++ opR_19 ++ opR_20 ++ opR_21

attribute [local irreducible] addKBCRev subKBCRev rsubKBCRev exactMul3KBC exactMul9KBC exactMul15KBC
  grow rshiftRelease lshiftAlloc shrinkTop alloc1 alloc2 alloc3 alloc release release1
  iRegsFast p43Fast lBackFast p44Fast pIR_orig in
theorem toom4InterpRevL2_fast_eq :
    toom4InterpRevL2 450 iRegsFast iKeptFast p43Fast = (pIR_orig, lBackFast, p44Fast) := by
  generalize hRHS : (pIR_orig, lBackFast, p44Fast) = rhs
  unfold toom4InterpRevL2
  try dsimp (config := { etaStruct := .none }) only [iKeptFast]
  rw [hr_l1]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_g1]; try dsimp (config := { etaStruct := .none }) only
  have h01 := combR_01.1; dsimp only [rawR_01] at h01; rw [prod_eq_of_snd h01]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_g2]; try dsimp (config := { etaStruct := .none }) only
  have h02 := combR_02.1; dsimp only [rawR_02] at h02; rw [prod_eq_of_snd h02]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_g3]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_l3]; try dsimp (config := { etaStruct := .none }) only
  have h03 := combR_03.1; dsimp only [rawR_03] at h03; rw [prod_eq_of_snd h03]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_s3a]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_s3b]; try dsimp (config := { etaStruct := .none }) only
  have h04 := combR_04.1; dsimp only [rawR_04] at h04; rw [prod_eq_of_snd h04]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_g5]; try dsimp (config := { etaStruct := .none }) only
  have h05 := combR_05.1; dsimp only [rawR_05] at h05; rw [prod_eq_of_snd h05]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_g6]; try dsimp (config := { etaStruct := .none }) only
  have h06 := combR_06.1; dsimp only [rawR_06] at h06; rw [prod_eq_of_snd h06]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_g7]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_l7]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_a7]; try dsimp (config := { etaStruct := .none }) only
  have h07 := combR_07.1; dsimp only [rawR_07] at h07; rw [prod_eq_of_snd h07]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_r7]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_a8]; try dsimp (config := { etaStruct := .none }) only
  have h08 := combR_08.1; dsimp only [rawR_08] at h08; rw [prod_eq_of_snd h08]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_r8]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_g9]; try dsimp (config := { etaStruct := .none }) only
  have h09 := combR_09.1; dsimp only [rawR_09] at h09; rw [prod_eq_of_snd h09]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_g10]; try dsimp (config := { etaStruct := .none }) only
  have h10 := combR_10.1; dsimp only [rawR_10] at h10; rw [prod_eq_of_snd h10]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_g11]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_l11]; try dsimp (config := { etaStruct := .none }) only
  have h11 := combR_11.1; dsimp only [rawR_11] at h11; rw [prod_eq_of_snd h11]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_s11]; try dsimp (config := { etaStruct := .none }) only
  have h12 := combR_12.1; dsimp only [rawR_12] at h12; rw [prod_eq_of_snd h12]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_l13]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_a13]; try dsimp (config := { etaStruct := .none }) only
  have h13 := combR_13.1; dsimp only [rawR_13] at h13; rw [prod_eq_of_snd h13]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_r13]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_a14]; try dsimp (config := { etaStruct := .none }) only
  have h14 := combR_14.1; dsimp only [rawR_14] at h14; rw [prod_eq_of_snd h14]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_r14]; try dsimp (config := { etaStruct := .none }) only
  have h15 := combR_15.1; dsimp only [rawR_15] at h15; rw [prod_eq_of_snd h15]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_g16]; try dsimp (config := { etaStruct := .none }) only
  have h16 := combR_16.1; dsimp only [rawR_16] at h16; rw [prod_eq_of_snd h16]; try dsimp (config := { etaStruct := .none }) only
  have h17 := combR_17.1; dsimp only [rawR_17] at h17; rw [prod_eq_of_snd h17]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_a18]; try dsimp (config := { etaStruct := .none }) only
  have h18 := combR_18.1; dsimp only [rawR_18] at h18; rw [prod_eq_of_snd h18]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_r18]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_a19]; try dsimp (config := { etaStruct := .none }) only
  have h19 := combR_19.1; dsimp only [rawR_19] at h19; rw [prod_eq_of_snd h19]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_r19]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_l20]; try dsimp (config := { etaStruct := .none }) only
  have h20 := combR_20.1; dsimp only [rawR_20] at h20; rw [prod_eq_of_snd h20]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_s20]; try dsimp (config := { etaStruct := .none }) only
  rw [hr_l21]; try dsimp (config := { etaStruct := .none }) only
  have h21 := combR_21.1; dsimp only [rawR_21] at h21; rw [prod_eq_of_snd h21]; try dsimp (config := { etaStruct := .none }) only
  obtain ⟨hr0, hr1, hr2, hr3, hr4, hr5, hr6, hp⟩ := hr_end
  rcases hsh : shrinkTop rr2_2 2 rp_54 with ⟨r2b, p55⟩
  rw [hsh] at hr2 hp; dsimp only at hr2 hp ⊢
  have hLB : (⟨iRegsFast.r0Hi, rr1_2, r2b, rr3_5, rr4_4, rr5_8, iRegsFast.r6Hi⟩ : LeafRegs) = lBackFast :=
    leafRegs_eq hr0 hr1 hr2 hr3 hr4 hr5 hr6
  rw [hLB, hp, ← hRHS]
  simp only [pIR_orig, opR_01, opR_02, opR_03, opR_04, opR_05, opR_06, opR_07, opR_08, opR_09, opR_10,
    opR_11, opR_12, opR_13, opR_14, opR_15, opR_16, opR_17, opR_18, opR_19, opR_20, opR_21,
    rawR_01, rawR_02, rawR_03, rawR_04, rawR_05, rawR_06, rawR_07, rawR_08, rawR_09, rawR_10,
    rawR_11, rawR_12, rawR_13, rawR_14, rawR_15, rawR_16, rawR_17, rawR_18, rawR_19, rawR_20, rawR_21]

-- ===== Trackedness Checks (0.001s each) =====
private theorem htr_4892 : AllTracked trk4892 [(4892, .const false)] := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_4892_29 : AllTracked trk29 [(4892, .const false)] := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_5652 : AllTracked trkFF1 [(5652, .const false)] := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_nil_ff : AllTracked trkFF1 [] := fun _ h => nomatch h
private theorem heF0_eq : filtEnv trk29 (leafEnv 450 lFast p37Fast) = eF_0 := by decide +kernel
private theorem heRF0_eq : filtEnv trk29 (zEnv p43Fast) = eRF_0 := by decide +kernel
private theorem heRB21_eq : filtEnv trk29 (leafEnv 450 lBackFast p44Fast) = eRB_21 := by decide +kernel
private theorem h4892_in_eF21 : (4892, .const false) ∈ eF_21 := by decide +kernel
private theorem h4892_in_eRB14 : (4892, .const false) ∈ eRB_14 := by decide +kernel
private theorem htr_eF0 : AllTracked trk29 eF_0 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eF1 : AllTracked trk29 eF_1 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eF2 : AllTracked trk29 eF_2 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eF3 : AllTracked trk29 eF_3 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eF4 : AllTracked trk29 eF_4 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eF5 : AllTracked trk29 eF_5 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eF6 : AllTracked trk29 eF_6 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eF7 : AllTracked trk29 eF_7 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eF8 : AllTracked trk29 eF_8 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eF9 : AllTracked trk29 eF_9 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eF10 : AllTracked trk29 eF_10 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eF11 : AllTracked trk29 eF_11 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eF12 : AllTracked trk29 eF_12 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eF13 : AllTracked trk29 eF_13 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eF14 : AllTracked trk29 eF_14 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eF15 : AllTracked trk29 eF_15 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eF16 : AllTracked trk29 eF_16 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eF17 : AllTracked trk29 eF_17 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eF18 : AllTracked trk29 eF_18 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eF19 : AllTracked trk29 eF_19 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eF20 : AllTracked trk29 eF_20 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eRF0 : AllTracked trk29 eRF_0 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eRF1 : AllTracked trk29 eRF_1 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eRF2 : AllTracked trk29 eRF_2 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eRF3 : AllTracked trk29 eRF_3 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eRF4 : AllTracked trk29 eRF_4 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eRF5 : AllTracked trk29 eRF_5 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eRF6 : AllTracked trk29 eRF_6 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eRF7 : AllTracked trk29 eRF_7 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eRF8 : AllTracked trk29 eRF_8 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eRF9 : AllTracked trk29 eRF_9 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eRF10 : AllTracked trk29 eRF_10 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eRF11 : AllTracked trk29 eRF_11 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eRF12 : AllTracked trk29 eRF_12 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eRB15 : AllTracked trk29 eRB_15 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eRB16 : AllTracked trk29 eRB_16 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eRB17 : AllTracked trk29 eRB_17 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eRB18 : AllTracked trk29 eRB_18 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eRB19 : AllTracked trk29 eRB_19 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eRB20 : AllTracked trk29 eRB_20 := allTracked_of_all _ _ (by decide +kernel)
private theorem htr_eRB21 : AllTracked trk29 eRB_21 := allTracked_of_all _ _ (by decide +kernel)

-- ===== Assemble Per-Stage MidRefPP Proofs =====
private theorem stepFwd_pair {trk : Wire → Bool} {e1 e2 : Env} {p : Program} {n : Nat}
    (ht : AllTracked trk e1) (h : optFwdMetaFast trk e1 0 p = (e2, n)) :
    MidRefPP (EnvHolds e1) (fun _ => True) p (optFwd trk e1 p).1 n ∧
    (∀ m s, EnvHolds e1 s.basis → EnvHolds e2 (run p m s).basis) := by
  rw [optFwdMetaFast_eq] at h
  refine ⟨MidRefPP.of_optFwd trk e1 p ht (fun _ hb => hb) (congrArg Prod.snd h), ?_⟩
  intro m s hb
  have he := (optFwd_endEnv trk e1 p m s ht hb).2
  rwa [congrArg Prod.fst h] at he

private theorem stepFwd_keep {trk : Wire → Bool} {e1 e2 : Env} {p : Program} {n : Nat}
    (ht : AllTracked trk e1) (h : optFwdMetaFast trk e1 0 p = (e2, n)) :
    MidRefPP (EnvHolds e1) (fun _ => True) p p 0 ∧
    (∀ m s, EnvHolds e1 s.basis → EnvHolds e2 (run p m s).basis) := by
  rw [optFwdMetaFast_eq] at h
  refine ⟨MidRefPP.refl _ _ p, ?_⟩
  intro m s hb
  have he := (optFwd_endEnv trk e1 p m s ht hb).2
  rwa [congrArg Prod.fst h] at he

private theorem chainFwd {e0 e1 e2 : Env} {p1 q1 p2 q2 : Program} {n1 n2 : Nat}
    (h1 : MidRefPP (EnvHolds e0) (fun _ => True) p1 q1 n1 ∧
          (∀ m s, EnvHolds e0 s.basis → EnvHolds e1 (run p1 m s).basis))
    (h2 : MidRefPP (EnvHolds e1) (fun _ => True) p2 q2 n2 ∧
          (∀ m s, EnvHolds e1 s.basis → EnvHolds e2 (run p2 m s).basis)) :
    MidRefPP (EnvHolds e0) (fun _ => True) (p1 ++ p2) (q1 ++ q2) (n1 + n2) ∧
    (∀ m s, EnvHolds e0 s.basis → EnvHolds e2 (run (p1 ++ p2) m s).basis) := by
  refine ⟨MidRefPP.seq h1.2 h1.1 h2.1, ?_⟩
  intro m s hb
  rw [run_append]
  exact h2.2 _ _ (h1.2 _ _ hb)

private theorem stepBwd_pair {trk : Wire → Bool} {ePost ePre : Env} {p : Program} {n : Nat}
    (ht : AllTracked trk ePost) (h : optBwdMetaRevFast trk ePost 0 p.reverse = (ePre, n)) :
    MidRefPP (fun _ => True) (EnvHolds ePost) p (optBwd trk ePost p).1 n ∧
    (∀ m s, EnvHolds ePost (run p m s).basis → EnvHolds ePre s.basis) := by
  rw [optBwdMetaRevFast_eq] at h
  refine ⟨MidRefPP.of_optBwd trk ePost p ht (fun _ hb => hb) (congrArg Prod.snd h), ?_⟩
  intro m s hb
  have he := (optBwd_startEnv trk ePost p m s ht hb).2
  rwa [congrArg Prod.fst h] at he

private theorem stepBwd_keep {trk : Wire → Bool} {ePost ePre : Env} {p : Program} {n : Nat}
    (ht : AllTracked trk ePost) (h : optBwdMetaRevFast trk ePost 0 p.reverse = (ePre, n)) :
    MidRefPP (fun _ => True) (EnvHolds ePost) p p 0 ∧
    (∀ m s, EnvHolds ePost (run p m s).basis → EnvHolds ePre s.basis) := by
  rw [optBwdMetaRevFast_eq] at h
  refine ⟨MidRefPP.refl _ _ p, ?_⟩
  intro m s hb
  have he := (optBwd_startEnv trk ePost p m s ht hb).2
  rwa [congrArg Prod.fst h] at he

private theorem chainBwd {e0 e1 e2 : Env} {p1 q1 p2 q2 : Program} {n1 n2 : Nat}
    (h1 : MidRefPP (fun _ => True) (EnvHolds e1) p1 q1 n1 ∧
          (∀ m s, EnvHolds e1 (run p1 m s).basis → EnvHolds e0 s.basis))
    (h2 : MidRefPP (fun _ => True) (EnvHolds e2) p2 q2 n2 ∧
          (∀ m s, EnvHolds e2 (run p2 m s).basis → EnvHolds e1 s.basis)) :
    MidRefPP (fun _ => True) (EnvHolds e2) (p1 ++ p2) (q1 ++ q2) (n1 + n2) ∧
    (∀ m s, EnvHolds e2 (run (p1 ++ p2) m s).basis → EnvHolds e0 s.basis) := by
  refine ⟨MidRefPP.seq_bwd h2.2 h1.1 h2.1, ?_⟩
  intro m s hb
  rw [run_append] at hb
  exact h1.2 _ _ (h2.2 _ _ hb)

-- Stage 1: IF (17 T)
def pIF_opt : Program :=
  (optFwd trk29 eF_0 opF_01).1 ++ (optFwd trk29 eF_1 opF_02).1 ++ (optFwd trk29 eF_2 opF_03).1 ++ opF_04 ++ opF_05 ++ (optFwd trk29 eF_5 opF_06).1 ++ (optFwd trk29 eF_6 opF_07).1 ++ opF_08 ++ (optFwd trk29 eF_8 opF_09).1 ++ opF_10 ++ (optFwd trk29 eF_10 opF_11).1 ++ opF_12 ++ opF_13 ++ (optFwd trk29 eF_13 opF_14).1 ++ opF_15 ++ opF_16 ++ opF_17 ++ (optFwd trk29 eF_17 opF_18).1 ++ (optFwd trk29 eF_18 opF_19).1 ++ opF_20 ++ opF_21

attribute [local irreducible] optFwd optBwd
  opF_01 opF_02 opF_03 opF_04 opF_05 opF_06 opF_07 opF_08 opF_09 opF_10
  opF_11 opF_12 opF_13 opF_14 opF_15 opF_16 opF_17 opF_18 opF_19 opF_20 opF_21
  opR_01 opR_02 opR_03 opR_04 opR_05 opR_06 opR_07 opR_08 opR_09 opR_10
  opR_11 opR_12 opR_13 opR_14 opR_15 opR_16 opR_17 opR_18 opR_19 opR_20 opR_21
  cf_p1 cf_p2_raw cf_p3_raw cf_tail
  ff_pf1_raw ff_pf2_raw ff_pf3_raw ff_pf4_raw ff_pf5_raw ff_tail
  cr_head cr_p3_raw cr_p2_raw cr_p1 in
theorem refIF_and_end :
    MidRefPP (EnvHolds eF_0) (fun _ => True) pIF_orig pIF_opt 17 ∧
    (∀ m s, EnvHolds eF_0 s.basis → EnvHolds [(4892, .const false)] (run pIF_orig m s).basis) := by
  have c01 := stepFwd_pair htr_eF0 combF_01.2
  have c02 := chainFwd c01 (stepFwd_pair htr_eF1 combF_02.2)
  have c03 := chainFwd c02 (stepFwd_pair htr_eF2 combF_03.2)
  have c04 := chainFwd c03 (stepFwd_keep htr_eF3 combF_04.2)
  have c05 := chainFwd c04 (stepFwd_keep htr_eF4 combF_05.2)
  have c06 := chainFwd c05 (stepFwd_pair htr_eF5 combF_06.2)
  have c07 := chainFwd c06 (stepFwd_pair htr_eF6 combF_07.2)
  have c08 := chainFwd c07 (stepFwd_keep htr_eF7 combF_08.2)
  have c09 := chainFwd c08 (stepFwd_pair htr_eF8 combF_09.2)
  have c10 := chainFwd c09 (stepFwd_keep htr_eF9 combF_10.2)
  have c11 := chainFwd c10 (stepFwd_pair htr_eF10 combF_11.2)
  have c12 := chainFwd c11 (stepFwd_keep htr_eF11 combF_12.2)
  have c13 := chainFwd c12 (stepFwd_keep htr_eF12 combF_13.2)
  have c14 := chainFwd c13 (stepFwd_pair htr_eF13 combF_14.2)
  have c15 := chainFwd c14 (stepFwd_keep htr_eF14 combF_15.2)
  have c16 := chainFwd c15 (stepFwd_keep htr_eF15 combF_16.2)
  have c17 := chainFwd c16 (stepFwd_keep htr_eF16 combF_17.2)
  have c18 := chainFwd c17 (stepFwd_pair htr_eF17 combF_18.2)
  have c19 := chainFwd c18 (stepFwd_pair htr_eF18 combF_19.2)
  have c20 := chainFwd c19 (stepFwd_keep htr_eF19 combF_20.2)
  have c21 := chainFwd c20 (stepFwd_keep htr_eF20 combF_21.2)
  refine ⟨c21.1.cast (by decide), fun m s hb q hq => ?_⟩
  simp only [List.mem_singleton] at hq; subst hq
  exact c21.2 m s hb _ h4892_in_eF21

-- Stage 2: CF (1 T on p3)
def pCF_opt : Program := (cf_p1 ++ cf_p2_raw.1) ++ (optFwd trk4892 [(4892, .const false)] cf_p3_raw.1).1 ++ cf_tail

attribute [local irreducible] optFwd optBwd cf_p1 cf_p2_raw cf_p3_raw cf_tail in
theorem refCF : MidRefPP (EnvHolds [(4892, .const false)]) (fun _ => True)
    (toom4CascadeFwd 450 iRegsFast p38Fast).1 pCF_opt 1 := by
  rw [cf_split_eq]
  have h12 : MidRefPP (EnvHolds [(4892, .const false)]) (fun _ => True) (cf_p1 ++ cf_p2_raw.1) (cf_p1 ++ cf_p2_raw.1) 0 :=
    MidRefPP.refl (EnvHolds [(4892, .const false)]) (fun _ => True) _
  have h12_f : ∀ m s, EnvHolds [(4892, .const false)] s.basis →
      EnvHolds [(4892, .const false)] (run (cf_p1 ++ cf_p2_raw.1) m s).basis := fun m s hb => by
    rw [run_append]
    exact keep4892Tgt_fwd cf_p2_raw.1 hcf_p2_comb.2 _ _ (keep4892Tgt_fwd cf_p1 hcf_p1_k _ s hb)
  have h3 : MidRefPP (EnvHolds [(4892, .const false)]) (fun _ => True) cf_p3_raw.1
      (optFwd trk4892 [(4892, .const false)] cf_p3_raw.1).1 1 :=
    MidRefPP.of_optFwd trk4892 [(4892, .const false)] cf_p3_raw.1 htr_4892 (fun _ h => h)
      (by simpa [optFwdMetaFast_eq] using hcf_p3_comb.2)
  have h123 : MidRefPP (EnvHolds [(4892, .const false)]) (fun _ => True) ((cf_p1 ++ cf_p2_raw.1) ++ cf_p3_raw.1)
      ((cf_p1 ++ cf_p2_raw.1) ++ (optFwd trk4892 [(4892, .const false)] cf_p3_raw.1).1) 1 :=
    (MidRefPP.seq h12_f h12 h3).cast (by omega)
  exact (MidRefPP.seq (fun _ _ _ => trivial) h123 (MidRefPP.refl (fun _ => True) (fun _ => True) cf_tail)).cast (by omega)

-- Stage 3: FF (1 T on [.X ff_w0] ++ pf5, UNCONDITIONAL via pf4!)
def pFF_opt : Program :=
  (ff_pf1_raw.1 ++ ff_pf2_raw.1 ++ ff_pf3_raw.1) ++ ff_pf4_raw.1 ++
  (optFwd trkFF1 [(5652, .const false)] ([.X ff_w0] ++ ff_pf5_raw.1)).1 ++ ff_tail

attribute [local irreducible] optFwd optBwd ff_pf1_raw ff_pf2_raw ff_pf3_raw ff_pf4_raw ff_pf5_raw ff_tail in
theorem refFF : MidRefPP (fun _ => True) (fun _ => True)
    (toom4FoldFwd iRegsFast cStFast 4 true p39Fast).1 pFF_opt 1 := by
  rw [ff_split_eq]
  have h4 := stepFwd_keep htr_nil_ff hff_p4_comb.2
  have h5 : MidRefPP (EnvHolds [(5652, .const false)]) (fun _ => True) ([.X ff_w0] ++ ff_pf5_raw.1)
      (optFwd trkFF1 [(5652, .const false)] ([.X ff_w0] ++ ff_pf5_raw.1)).1 1 :=
    MidRefPP.of_optFwd trkFF1 [(5652, .const false)] ([.X ff_w0] ++ ff_pf5_raw.1) htr_5652 (fun _ h => h)
      (by simpa [optFwdMetaFast_eq] using hff_p5_comb.2)
  have h45 : MidRefPP (fun _ => True) (fun _ => True) (ff_pf4_raw.1 ++ ([.X ff_w0] ++ ff_pf5_raw.1))
      (ff_pf4_raw.1 ++ (optFwd trkFF1 [(5652, .const false)] ([.X ff_w0] ++ ff_pf5_raw.1)).1) 1 :=
    ((MidRefPP.seq h4.2 h4.1 h5).weaken (fun _ _ _ h => nomatch h) (fun _ h => h)).cast (by decide : 0 + 1 = 1)
  have h12345 : MidRefPP (fun _ => True) (fun _ => True)
      ((ff_pf1_raw.1 ++ ff_pf2_raw.1 ++ ff_pf3_raw.1) ++ ff_pf4_raw.1 ++ ([.X ff_w0] ++ ff_pf5_raw.1))
      ((ff_pf1_raw.1 ++ ff_pf2_raw.1 ++ ff_pf3_raw.1) ++ ff_pf4_raw.1 ++ (optFwd trkFF1 [(5652, .const false)] ([.X ff_w0] ++ ff_pf5_raw.1)).1) 1 := by
    have h := (MidRefPP.seq (fun _ _ _ => trivial) (MidRefPP.refl (fun _ => True) (fun _ => True) (ff_pf1_raw.1 ++ ff_pf2_raw.1 ++ ff_pf3_raw.1)) h45).cast (by decide : 0 + 1 = 1)
    simpa only [List.append_assoc] using h
  exact (MidRefPP.seq (fun _ _ _ => trivial) h12345 (MidRefPP.refl (fun _ => True) (fun _ => True) ff_tail)).cast (by decide : 1 + 0 = 1)

-- Stage 6: CR (1 T on p3)
def pCR_opt : Program := cr_head ++ (optBwd trk29 [(4892, .const false)] cr_p3_raw.1).1 ++ (cr_p2_raw.1 ++ cr_p1)

attribute [local irreducible] optFwd optBwd cr_head cr_p3_raw cr_p2_raw cr_p1 in
theorem refCR : MidRefPP (fun _ => True) (EnvHolds [(4892, .const false)])
    (toom4CascadeRev 450 iRegsFast cStFast p42Fast).1 pCR_opt 1 := by
  rw [cr_split_eq]
  have h21 : MidRefPP (fun _ => True) (EnvHolds [(4892, .const false)]) (cr_p2_raw.1 ++ cr_p1) (cr_p2_raw.1 ++ cr_p1) 0 :=
    MidRefPP.refl (fun _ => True) (EnvHolds [(4892, .const false)]) _
  have h21_b : ∀ m s, EnvHolds [(4892, .const false)] (run (cr_p2_raw.1 ++ cr_p1) m s).basis →
      EnvHolds [(4892, .const false)] s.basis := fun m s hb => by
    rw [run_append] at hb
    exact keep4892Tgt_bwd cr_p2_raw.1 hcr_p2_comb.2 _ s (keep4892Tgt_bwd cr_p1 hcr_p1_k _ _ hb)
  have h3 : MidRefPP (fun _ => True) (EnvHolds [(4892, .const false)]) cr_p3_raw.1
      (optBwd trk29 [(4892, .const false)] cr_p3_raw.1).1 1 :=
    MidRefPP.of_optBwd trk29 [(4892, .const false)] cr_p3_raw.1 htr_4892_29 (fun _ h => h)
      (by simpa [optBwdMetaRevFast_eq] using hcr_p3_comb.2)
  have h321 : MidRefPP (fun _ => True) (EnvHolds [(4892, .const false)])
      (cr_p3_raw.1 ++ (cr_p2_raw.1 ++ cr_p1))
      ((optBwd trk29 [(4892, .const false)] cr_p3_raw.1).1 ++ (cr_p2_raw.1 ++ cr_p1)) 1 :=
    (MidRefPP.seq_bwd h21_b h3 h21).cast (by decide : 1 + 0 = 1)
  have hall := (MidRefPP.seq_bwd (fun _ _ _ => trivial) (MidRefPP.refl (fun _ => True) (fun _ => True) cr_head) h321).cast (by decide : 0 + 1 = 1)
  unfold pCR_opt
  simpa only [List.append_assoc] using hall

-- Stage 7: IR (8 T fwd on ops 1..13, 1 T bwd on op 4, 9 T bwd on ops 15..21 = 18 T total!)
def pIR_opt : Program :=
  opR_01 ++ opR_02 ++ (optFwd trk29 eRF_2 opR_03).1 ++ (optBwd trk4892 [(4892, .const false)] opR_04).1 ++ opR_05 ++ opR_06 ++ (optFwd trk29 eRF_6 opR_07).1 ++ (optFwd trk29 eRF_7 opR_08).1 ++ opR_09 ++ opR_10 ++ (optFwd trk29 eRF_10 opR_11).1 ++ opR_12 ++ (optFwd trk29 eRF_12 opR_13).1 ++ opR_14 ++ (optBwd trk29 eRB_15 opR_15).1 ++ (optBwd trk29 eRB_16 opR_16).1 ++ opR_17 ++ opR_18 ++ (optBwd trk29 eRB_19 opR_19).1 ++ (optBwd trk29 eRB_20 opR_20).1 ++ (optBwd trk29 eRB_21 opR_21).1


private theorem chainPP {P1 P2 Q1 Q2 : BasisState → Prop} {p1 q1 p2 q2 : Program} {n1 n2 : Nat}
    (hF : ∀ m s, P1 s.basis → P2 (run p1 m s).basis)
    (hB : ∀ m s, Q2 (run p2 m s).basis → Q1 s.basis)
    (h1 : MidRefPP P1 Q1 p1 q1 n1)
    (h2 : MidRefPP P2 Q2 p2 q2 n2) :
    MidRefPP P1 Q2 (p1 ++ p2) (q1 ++ q2) (n1 + n2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m s hP hQ
    rw [run_append] at hQ ⊢
    have hP2 := hF (m.take (measurementCount p1)) s hP
    have hQ1 := hB (m.drop (measurementCount p1)) (run p1 (m.take (measurementCount p1)) s) hQ
    rw [run_append, h1.mc, h1.sameRun (m.take (measurementCount p1)) s hP hQ1]
    exact h2.sameRun (m.drop (measurementCount p1)) (run p1 (m.take (measurementCount p1)) s) hP2 hQ
  · have := h1.tc; have := h2.tc; simp only [toffoliCount_append]; omega
  · simp only [measurementCount_append, h1.mc, h2.mc]
  · simp only [Challenge.gateSlots_append]; exact Nat.add_le_add h1.sl h2.sl
  · rw [wires_append, wires_append]; exact Finset.union_subset_union h1.sub h2.sub
  · intro hp; rw [gatePhysical_append] at hp ⊢; exact ⟨h1.gp hp.1, h2.gp hp.2⟩

attribute [local irreducible] optFwd optBwd
  opR_01 opR_02 opR_03 opR_04 opR_05 opR_06 opR_07 opR_08 opR_09 opR_10
  opR_11 opR_12 opR_13 opR_14 opR_15 opR_16 opR_17 opR_18 opR_19 opR_20 opR_21 in
theorem refIR_and_start :
    MidRefPP (EnvHolds eRF_0) (EnvHolds eRB_21) pIR_orig pIR_opt 18 ∧
    (∀ m s, EnvHolds eRB_21 (run pIR_orig m s).basis → EnvHolds [(4892, .const false)] s.basis) := by
  -- 1. Chain ops 1..13 (with BOTH fwd eRF and bwd 4892!)
  have rF01 := stepFwd_keep htr_eRF0 combR_01.2.1
  have rB01 := keep4892Tgt_bwd opR_01 combR_01.2.2
  have p01 : MidRefPP (EnvHolds eRF_0) (EnvHolds [(4892, .const false)]) opR_01 opR_01 0 := MidRefPP.refl _ _ opR_01
  have rF02 := stepFwd_keep htr_eRF1 combR_02.2.1
  have rB02 := keep4892Tgt_bwd opR_02 combR_02.2.2
  have p02 : MidRefPP (EnvHolds eRF_1) (EnvHolds [(4892, .const false)]) opR_02 opR_02 0 := MidRefPP.refl _ _ opR_02
  have rF03 := stepFwd_pair htr_eRF2 combR_03.2.1
  have rB03 := keep4892Tgt_bwd opR_03 combR_03.2.2
  have p03 : MidRefPP (EnvHolds eRF_2) (EnvHolds [(4892, .const false)]) opR_03 (optFwd trk29 eRF_2 opR_03).1 1 := rF03.1.weaken (fun _ h => h) (fun _ _ => trivial)
  have rF04 := stepFwd_keep htr_eRF3 combR_04.2.1
  have rB04_p := stepBwd_pair htr_4892 combR_04.2.2
  have rB04 := rB04_p.2
  have p04 : MidRefPP (EnvHolds eRF_3) (EnvHolds [(4892, .const false)]) opR_04 (optBwd trk4892 [(4892, .const false)] opR_04).1 1 := rB04_p.1.weaken (fun _ _ => trivial) (fun _ h => h)
  have rF05 := stepFwd_keep htr_eRF4 combR_05.2.1
  have rB05 := keep4892Tgt_bwd opR_05 combR_05.2.2
  have p05 : MidRefPP (EnvHolds eRF_4) (EnvHolds [(4892, .const false)]) opR_05 opR_05 0 := MidRefPP.refl _ _ opR_05
  have rF06 := stepFwd_keep htr_eRF5 combR_06.2.1
  have rB06 := keep4892Tgt_bwd opR_06 combR_06.2.2
  have p06 : MidRefPP (EnvHolds eRF_5) (EnvHolds [(4892, .const false)]) opR_06 opR_06 0 := MidRefPP.refl _ _ opR_06
  have rF07 := stepFwd_pair htr_eRF6 combR_07.2.1
  have rB07 := keep4892Tgt_bwd opR_07 combR_07.2.2
  have p07 : MidRefPP (EnvHolds eRF_6) (EnvHolds [(4892, .const false)]) opR_07 (optFwd trk29 eRF_6 opR_07).1 1 := rF07.1.weaken (fun _ h => h) (fun _ _ => trivial)
  have rF08 := stepFwd_pair htr_eRF7 combR_08.2.1
  have rB08 := keep4892Tgt_bwd opR_08 combR_08.2.2
  have p08 : MidRefPP (EnvHolds eRF_7) (EnvHolds [(4892, .const false)]) opR_08 (optFwd trk29 eRF_7 opR_08).1 2 := rF08.1.weaken (fun _ h => h) (fun _ _ => trivial)
  have rF09 := stepFwd_keep htr_eRF8 combR_09.2.1
  have rB09 := keep4892Tgt_bwd opR_09 combR_09.2.2
  have p09 : MidRefPP (EnvHolds eRF_8) (EnvHolds [(4892, .const false)]) opR_09 opR_09 0 := MidRefPP.refl _ _ opR_09
  have rF10 := stepFwd_keep htr_eRF9 combR_10.2.1
  have rB10 := keep4892Tgt_bwd opR_10 combR_10.2.2
  have p10 : MidRefPP (EnvHolds eRF_9) (EnvHolds [(4892, .const false)]) opR_10 opR_10 0 := MidRefPP.refl _ _ opR_10
  have rF11 := stepFwd_pair htr_eRF10 combR_11.2.1
  have rB11 := keep4892Tgt_bwd opR_11 combR_11.2.2
  have p11 : MidRefPP (EnvHolds eRF_10) (EnvHolds [(4892, .const false)]) opR_11 (optFwd trk29 eRF_10 opR_11).1 1 := rF11.1.weaken (fun _ h => h) (fun _ _ => trivial)
  have rF12 := stepFwd_keep htr_eRF11 combR_12.2.1
  have rB12 := keep4892Tgt_bwd opR_12 combR_12.2.2
  have p12 : MidRefPP (EnvHolds eRF_11) (EnvHolds [(4892, .const false)]) opR_12 opR_12 0 := MidRefPP.refl _ _ opR_12
  have rF13 := stepFwd_pair htr_eRF12 combR_13.2.1
  have rB13 := keep4892Tgt_bwd opR_13 combR_13.2.2
  have p13 : MidRefPP (EnvHolds eRF_12) (EnvHolds [(4892, .const false)]) opR_13 (optFwd trk29 eRF_12 opR_13).1 3 := rF13.1.weaken (fun _ h => h) (fun _ _ => trivial)
  have c01 := p01; have f01 := rF01.2; have b01 := rB01
  have c02 := chainPP f01 rB02 c01 p02
  have f02 : ∀ m s, EnvHolds eRF_0 s.basis → EnvHolds eRF_2 (run _ m s).basis := fun m s h => by rw [run_append]; exact rF02.2 _ _ (f01 _ s h)
  have b02 : ∀ m s, EnvHolds [(4892, .const false)] (run _ m s).basis → EnvHolds [(4892, .const false)] s.basis := fun m s h => by rw [run_append] at h; exact b01 _ s (rB02 _ _ h)
  have c03 := chainPP f02 rB03 c02 p03
  have f03 : ∀ m s, EnvHolds eRF_0 s.basis → EnvHolds eRF_3 (run _ m s).basis := fun m s h => by rw [run_append]; exact rF03.2 _ _ (f02 _ s h)
  have b03 : ∀ m s, EnvHolds [(4892, .const false)] (run _ m s).basis → EnvHolds [(4892, .const false)] s.basis := fun m s h => by rw [run_append] at h; exact b02 _ s (rB03 _ _ h)
  have c04 := chainPP f03 rB04 c03 p04
  have f04 : ∀ m s, EnvHolds eRF_0 s.basis → EnvHolds eRF_4 (run _ m s).basis := fun m s h => by rw [run_append]; exact rF04.2 _ _ (f03 _ s h)
  have b04 : ∀ m s, EnvHolds [(4892, .const false)] (run _ m s).basis → EnvHolds [(4892, .const false)] s.basis := fun m s h => by rw [run_append] at h; exact b03 _ s (rB04 _ _ h)
  have c05 := chainPP f04 rB05 c04 p05
  have f05 : ∀ m s, EnvHolds eRF_0 s.basis → EnvHolds eRF_5 (run _ m s).basis := fun m s h => by rw [run_append]; exact rF05.2 _ _ (f04 _ s h)
  have b05 : ∀ m s, EnvHolds [(4892, .const false)] (run _ m s).basis → EnvHolds [(4892, .const false)] s.basis := fun m s h => by rw [run_append] at h; exact b04 _ s (rB05 _ _ h)
  have c06 := chainPP f05 rB06 c05 p06
  have f06 : ∀ m s, EnvHolds eRF_0 s.basis → EnvHolds eRF_6 (run _ m s).basis := fun m s h => by rw [run_append]; exact rF06.2 _ _ (f05 _ s h)
  have b06 : ∀ m s, EnvHolds [(4892, .const false)] (run _ m s).basis → EnvHolds [(4892, .const false)] s.basis := fun m s h => by rw [run_append] at h; exact b05 _ s (rB06 _ _ h)
  have c07 := chainPP f06 rB07 c06 p07
  have f07 : ∀ m s, EnvHolds eRF_0 s.basis → EnvHolds eRF_7 (run _ m s).basis := fun m s h => by rw [run_append]; exact rF07.2 _ _ (f06 _ s h)
  have b07 : ∀ m s, EnvHolds [(4892, .const false)] (run _ m s).basis → EnvHolds [(4892, .const false)] s.basis := fun m s h => by rw [run_append] at h; exact b06 _ s (rB07 _ _ h)
  have c08 := chainPP f07 rB08 c07 p08
  have f08 : ∀ m s, EnvHolds eRF_0 s.basis → EnvHolds eRF_8 (run _ m s).basis := fun m s h => by rw [run_append]; exact rF08.2 _ _ (f07 _ s h)
  have b08 : ∀ m s, EnvHolds [(4892, .const false)] (run _ m s).basis → EnvHolds [(4892, .const false)] s.basis := fun m s h => by rw [run_append] at h; exact b07 _ s (rB08 _ _ h)
  have c09 := chainPP f08 rB09 c08 p09
  have f09 : ∀ m s, EnvHolds eRF_0 s.basis → EnvHolds eRF_9 (run _ m s).basis := fun m s h => by rw [run_append]; exact rF09.2 _ _ (f08 _ s h)
  have b09 : ∀ m s, EnvHolds [(4892, .const false)] (run _ m s).basis → EnvHolds [(4892, .const false)] s.basis := fun m s h => by rw [run_append] at h; exact b08 _ s (rB09 _ _ h)
  have c10 := chainPP f09 rB10 c09 p10
  have f10 : ∀ m s, EnvHolds eRF_0 s.basis → EnvHolds eRF_10 (run _ m s).basis := fun m s h => by rw [run_append]; exact rF10.2 _ _ (f09 _ s h)
  have b10 : ∀ m s, EnvHolds [(4892, .const false)] (run _ m s).basis → EnvHolds [(4892, .const false)] s.basis := fun m s h => by rw [run_append] at h; exact b09 _ s (rB10 _ _ h)
  have c11 := chainPP f10 rB11 c10 p11
  have f11 : ∀ m s, EnvHolds eRF_0 s.basis → EnvHolds eRF_11 (run _ m s).basis := fun m s h => by rw [run_append]; exact rF11.2 _ _ (f10 _ s h)
  have b11 : ∀ m s, EnvHolds [(4892, .const false)] (run _ m s).basis → EnvHolds [(4892, .const false)] s.basis := fun m s h => by rw [run_append] at h; exact b10 _ s (rB11 _ _ h)
  have c12 := chainPP f11 rB12 c11 p12
  have f12 : ∀ m s, EnvHolds eRF_0 s.basis → EnvHolds eRF_12 (run _ m s).basis := fun m s h => by rw [run_append]; exact rF12.2 _ _ (f11 _ s h)
  have b12 : ∀ m s, EnvHolds [(4892, .const false)] (run _ m s).basis → EnvHolds [(4892, .const false)] s.basis := fun m s h => by rw [run_append] at h; exact b11 _ s (rB12 _ _ h)
  have c13 := chainPP f12 rB13 c12 p13
  have f13 : ∀ m s, EnvHolds eRF_0 s.basis → EnvHolds eRF_13 (run _ m s).basis := fun m s h => by rw [run_append]; exact rF13.2 _ _ (f12 _ s h)
  have b13 : ∀ m s, EnvHolds [(4892, .const false)] (run _ m s).basis → EnvHolds [(4892, .const false)] s.basis := fun m s h => by rw [run_append] at h; exact b12 _ s (rB13 _ _ h)
  -- 2. Chain op 14 (keep, preserves 4892)
  have rB14 := keep4892Tgt_bwd opR_14 combR_14.2
  have c14 := chainPP (fun _ _ _ => trivial) rB14 c13 (MidRefPP.refl (fun _ => True) (EnvHolds [(4892, .const false)]) opR_14)
  have b14 : ∀ m s, EnvHolds [(4892, .const false)] (run _ m s).basis → EnvHolds [(4892, .const false)] s.basis := fun m s h => by rw [run_append] at h; exact b13 _ s (rB14 _ _ h)
  -- 3. Chain ops 15..21 (pure bwd, 9 T, starts with eRB_14 containing 4892!)
  have d15 := stepBwd_pair htr_eRB15 combR_15.2
  have d16 := chainBwd d15 (stepBwd_pair htr_eRB16 combR_16.2)
  have d17 := chainBwd d16 (stepBwd_keep htr_eRB17 combR_17.2)
  have d18 := chainBwd d17 (stepBwd_keep htr_eRB18 combR_18.2)
  have d19 := chainBwd d18 (stepBwd_pair htr_eRB19 combR_19.2)
  have d20 := chainBwd d19 (stepBwd_pair htr_eRB20 combR_20.2)
  have d21 := chainBwd d20 (stepBwd_pair htr_eRB21 combR_21.2)
  have h15_4892 : ∀ m s, EnvHolds eRB_21 (run _ m s).basis → EnvHolds [(4892, .const false)] s.basis :=
    fun m s h q hq => by simp only [List.mem_singleton] at hq; subst hq; exact d21.2 m s h _ h4892_in_eRB14
  have cAll := chainPP (fun _ _ _ => trivial) h15_4892 c14 d21.1
  have bAll : ∀ m s, EnvHolds eRB_21 (run pIR_orig m s).basis → EnvHolds [(4892, .const false)] s.basis := fun m s h => by
    have hsp : pIR_orig = (opR_01 ++ opR_02 ++ opR_03 ++ opR_04 ++ opR_05 ++ opR_06 ++ opR_07 ++ opR_08 ++ opR_09 ++ opR_10 ++ opR_11 ++ opR_12 ++ opR_13 ++ opR_14) ++ (opR_15 ++ opR_16 ++ opR_17 ++ opR_18 ++ opR_19 ++ opR_20 ++ opR_21) := by
      simp only [pIR_orig, List.append_assoc]
    rw [hsp, run_append] at h
    exact b14 _ s (h15_4892 _ _ h)
  have heqO : pIR_orig = (opR_01 ++ opR_02 ++ opR_03 ++ opR_04 ++ opR_05 ++ opR_06 ++ opR_07 ++ opR_08 ++ opR_09 ++ opR_10 ++ opR_11 ++ opR_12 ++ opR_13 ++ opR_14) ++ (opR_15 ++ opR_16 ++ opR_17 ++ opR_18 ++ opR_19 ++ opR_20 ++ opR_21) := by
    simp only [pIR_orig, List.append_assoc]
  have heqN : pIR_opt = (opR_01 ++ opR_02 ++ (optFwd trk29 eRF_2 opR_03).1 ++ (optBwd trk4892 [(4892, .const false)] opR_04).1 ++ opR_05 ++ opR_06 ++ (optFwd trk29 eRF_6 opR_07).1 ++ (optFwd trk29 eRF_7 opR_08).1 ++ opR_09 ++ opR_10 ++ (optFwd trk29 eRF_10 opR_11).1 ++ opR_12 ++ (optFwd trk29 eRF_12 opR_13).1 ++ opR_14) ++ ((optBwd trk29 eRB_15 opR_15).1 ++ (optBwd trk29 eRB_16 opR_16).1 ++ opR_17 ++ opR_18 ++ (optBwd trk29 eRB_19 opR_19).1 ++ (optBwd trk29 eRB_20 opR_20).1 ++ (optBwd trk29 eRB_21 opR_21).1) := by
    simp only [pIR_opt, List.append_assoc]
  refine ⟨?_, bAll⟩
  rw [heqO, heqN]
  exact cAll.cast (by decide)

-- ===== Wire-Connector Equalities to `toom4MidOriginal` (1 eval each via strict match!) =====
private theorem h_y3_eq : (toom4M.drop 191).headD 0 = 450 := by decide +kernel

private def checkMk (r : Program × Toom4LeafProgs × LeafRegs × Pool) : Bool :=
  match r with
  | (_, _, ⟨r0, r1, r2, r3, r4, r5, r6⟩, p37) =>
    r0 == lFast.r0Hi && r1 == lFast.r1 && r2 == lFast.r2 &&
    r3 == lFast.r3 && r4 == lFast.r4 && r5 == lFast.r5 &&
    r6 == lFast.r6Hi && p37 == p37Fast

private theorem cascadeState_eq {a b : CascadeState}
    (h1 : a.k1 = b.k1) (h2 : a.kc2 = b.kc2) (h3 : a.kc3 = b.kc3) (h4 : a.kc4 = b.kc4)
    (h5 : a.kc5 = b.kc5) (h6 : a.kc6 = b.kc6) (h7 : a.c6_0 = b.c6_0) (h8 : a.c6_1 = b.c6_1)
    (h9 : a.c6 = b.c6) : a = b := by
  cases a; cases b; simp_all

private theorem h_mk_eq :
    (toom4LeavesMake toom4M cleanPool1005).2.2 = (lFast, p37Fast) := by
  have hb : checkMk (toom4LeavesMake toom4M cleanPool1005) = true := by decide +kernel
  rcases h : toom4LeavesMake toom4M cleanPool1005 with ⟨_, _, ⟨r0, r1, r2, r3, r4, r5, r6⟩, p37⟩
  rw [h] at hb
  simp only [checkMk, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hp⟩ := hb
  exact Prod.ext (leafRegs_eq h0 h1 h2 h3 h4 h5 h6) hp

private def checkCf (r : Program × CascadeState × Pool) : Bool :=
  match r with
  | (_, ⟨k1, kc2, kc3, kc4, kc5, kc6, c60, c61, c6⟩, p39) =>
    k1 == cStFast.k1 && decide (kc2 = cStFast.kc2) && decide (kc3 = cStFast.kc3) &&
    decide (kc4 = cStFast.kc4) && decide (kc5 = cStFast.kc5) && decide (kc6 = cStFast.kc6) &&
    c60 == cStFast.c6_0 && c61 == cStFast.c6_1 && c6 == cStFast.c6 && p39 == p39Fast

private theorem h_cf_eq :
    (toom4CascadeFwd 450 iRegsFast p38Fast).2 = (cStFast, p39Fast) := by
  have hb : checkCf (toom4CascadeFwd 450 iRegsFast p38Fast) = true := by decide +kernel
  rcases h : toom4CascadeFwd 450 iRegsFast p38Fast with ⟨_, ⟨k1, kc2, kc3, kc4, kc5, kc6, c60, c61, c6⟩, p39⟩
  rw [h] at hb
  simp only [checkCf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, hp⟩ := hb
  exact Prod.ext (cascadeState_eq h1 h2 h3 h4 h5 h6 h7 h8 h9) hp

private theorem h_fold_p42 :
    (let (_, fSt, p40) := toom4FoldFwd iRegsFast cStFast 4 true p39Fast
     let (_, p41) := qprogTqCtrl toom4G fSt.W_lo toom4Out p40
     (toom4FoldRev fSt p41).2) = p42Fast := by decide +kernel

private theorem h_cr_p43 :
    (toom4CascadeRev 450 iRegsFast cStFast p42Fast).2 = p43Fast := by decide +kernel

-- ===== Complete Optimized Mid Program (`-38 T` below `0e6ac99`) =====
def pQP_orig : Program :=
  let (_, fSt, p40) := toom4FoldFwd iRegsFast cStFast 4 true p39Fast
  (qprogTqCtrl toom4G fSt.W_lo toom4Out p40).1

def pFR_orig : Program :=
  let (_, fSt, p40) := toom4FoldFwd iRegsFast cStFast 4 true p39Fast
  let (_, p41) := qprogTqCtrl toom4G fSt.W_lo toom4Out p40
  (toom4FoldRev fSt p41).1

def toom4MidOpt38 : Program :=
  pIF_opt ++ pCF_opt ++ pFF_opt ++ pQP_orig ++ pFR_orig ++ pCR_opt ++ pIR_opt

private theorem prod4_eq_of_snd {α β γ δ : Type} {x : α × β × γ × δ} {c : γ} {d : δ}
    (h : x.2.2 = (c, d)) : x = (x.1, x.2.1, c, d) := by
  rcases x with ⟨a, b, c', d'⟩; simp_all

attribute [local irreducible] toom4Out toom4M toom4G cleanPool1005
  toom4LeavesMake toom4LeavesClear toom4InterpFwdL2 toom4CascadeFwd
  toom4FoldFwd qprogTqCtrl toom4FoldRev toom4CascadeRev toom4InterpRevL2
  pIF_orig pIR_orig lFast p37Fast iRegsFast iKeptFast p38Fast cStFast p39Fast p42Fast p43Fast lBackFast p44Fast in
private theorem buildToom4CorePartsL2_fast_eq :
    ∃ a b c d e, buildToom4CorePartsL2 toom4Out toom4M toom4G cleanPool1005 4 true =
      ⟨a, b, pIF_orig, (toom4CascadeFwd 450 iRegsFast p38Fast).1,
        (toom4FoldFwd iRegsFast cStFast 4 true p39Fast).1, pQP_orig, pFR_orig,
        (toom4CascadeRev 450 iRegsFast cStFast p42Fast).1, pIR_orig, c, d, e⟩ := by
  unfold buildToom4CorePartsL2; try dsimp (config := { etaStruct := .none }) only
  rw [h_y3_eq]
  rw [prod4_eq_of_snd h_mk_eq]; try dsimp (config := { etaStruct := .none }) only
  rw [toom4InterpFwdL2_fast_eq]; try dsimp (config := { etaStruct := .none }) only
  rw [prod3_eq_of_snd h_cf_eq]; try dsimp (config := { etaStruct := .none }) only
  have hfp := h_fold_p42; try dsimp (config := { etaStruct := .none }) only at hfp
  rcases hff : toom4FoldFwd iRegsFast cStFast 4 true p39Fast with ⟨pff, fst, p40⟩
  try dsimp (config := { etaStruct := .none }) only
  rcases hqp : qprogTqCtrl toom4G fst.W_lo toom4Out p40 with ⟨pqp, p41⟩
  try dsimp (config := { etaStruct := .none }) only
  rcases hfr : toom4FoldRev fst p41 with ⟨pfr, p42⟩
  try dsimp (config := { etaStruct := .none }) only
  rw [hff] at hfp; try dsimp (config := { etaStruct := .none }) only at hfp
  rw [hqp] at hfp; try dsimp (config := { etaStruct := .none }) only at hfp
  rw [hfr] at hfp; try dsimp (config := { etaStruct := .none }) only at hfp
  subst hfp
  rw [prod_eq_of_snd h_cr_p43]; try dsimp (config := { etaStruct := .none }) only
  rw [toom4InterpRevL2_fast_eq]; try dsimp (config := { etaStruct := .none }) only
  rcases toom4LeavesClear toom4M lBackFast p44Fast with ⟨lc, cp, p45⟩
  try dsimp (config := { etaStruct := .none }) only
  refine ⟨(toom4LeavesMake toom4M cleanPool1005).2.1, (toom4LeavesMake toom4M cleanPool1005).1, cp, lc, p45, ?_⟩
  unfold pQP_orig pFR_orig; rw [hff]; dsimp only; rw [hqp]; dsimp only; rw [hfr]

theorem toom4MidOriginal_fast_eq :
    (let pts := buildToom4CorePartsL2 toom4Out toom4M toom4G cleanPool1005 4 true
     pts.interpFwd ++ pts.cascadeFwd ++ pts.foldFwd ++ pts.qprogTq ++
       pts.foldRev ++ pts.cascadeRev ++ pts.interpRev) =
    pIF_orig ++ (toom4CascadeFwd 450 iRegsFast p38Fast).1 ++
      (toom4FoldFwd iRegsFast cStFast 4 true p39Fast).1 ++ pQP_orig ++ pFR_orig ++
      (toom4CascadeRev 450 iRegsFast cStFast p42Fast).1 ++ pIR_orig := by
  obtain ⟨a, b, c, d, e, h⟩ := buildToom4CorePartsL2_fast_eq
  dsimp only
  rw [h]

-- Combine static properties (`toffoliCount + 38`, `measurementCount =`, `gateSlots ≤`, `wires ⊆`, `GatePhysical`)!
attribute [local irreducible] pIF_orig pIF_opt pCF_opt pFF_opt pQP_orig pFR_orig pCR_opt pIR_orig pIR_opt
  toom4CascadeFwd toom4FoldFwd toom4CascadeRev in
theorem toom4Mid_opt38_static :
    let orig :=
      let pts := buildToom4CorePartsL2 toom4Out toom4M toom4G cleanPool1005 4 true
      pts.interpFwd ++ pts.cascadeFwd ++ pts.foldFwd ++ pts.qprogTq ++
        pts.foldRev ++ pts.cascadeRev ++ pts.interpRev
    toffoliCount toom4MidOpt38 + 38 = toffoliCount orig ∧
    measurementCount toom4MidOpt38 = measurementCount orig ∧
    Challenge.gateSlots toom4MidOpt38 ≤ Challenge.gateSlots orig ∧
    wires toom4MidOpt38 ⊆ wires orig ∧
    (GatePhysical orig → GatePhysical toom4MidOpt38) := by
  dsimp only
  rw [toom4MidOriginal_fast_eq]
  have h1 := refIF_and_end.1
  have h2 := refCF
  have h3 := refFF
  have h6 := refCR
  have h7 := refIR_and_start.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := h1.tc; have := h2.tc; have := h3.tc; have := h6.tc; have := h7.tc
    simp only [toom4MidOpt38, toffoliCount_append]; omega
  · simp only [toom4MidOpt38, measurementCount_append, h1.mc, h2.mc, h3.mc, h6.mc, h7.mc]
  · have := h1.sl; have := h2.sl; have := h3.sl; have := h6.sl; have := h7.sl
    simp only [toom4MidOpt38, Challenge.gateSlots_append]; omega
  · simp only [toom4MidOpt38, wires_append]
    exact Finset.union_subset_union
      (Finset.union_subset_union
        (Finset.union_subset_union
          (Finset.union_subset_union
            (Finset.union_subset_union
              (Finset.union_subset_union h1.sub h2.sub) h3.sub)
            (Finset.Subset.refl _))
          (Finset.Subset.refl _))
        h6.sub)
      h7.sub
  · intro hp
    simp only [toom4MidOpt38, gatePhysical_append] at hp ⊢
    exact ⟨⟨⟨⟨⟨⟨h1.gp hp.1.1.1.1.1.1, h2.gp hp.1.1.1.1.1.2⟩, h3.gp hp.1.1.1.1.2⟩,
      hp.1.1.1.2⟩, hp.1.1.2⟩, h6.gp hp.1.2⟩, h7.gp hp.2⟩

-- Dynamic run equality given `s1` (entry) and `s6`/`s7` (reverse entry/exit) invariants!
attribute [local irreducible] pIF_orig pIF_opt pCF_opt pFF_opt pQP_orig pFR_orig pCR_opt pIR_orig pIR_opt
  toom4CascadeFwd toom4FoldFwd toom4CascadeRev in
theorem toom4Mid_opt38_sameRun (tape : List Bool) (s1 : State)
    (y0r y1 y2 y3 : Nat)
    (hLen : W4_Toom4_Sem7a.LeafRegsLen lFast)
    (hLv1 : LeafValues y0r y1 y2 y3 lFast s1.basis)
    (hP37 : AllZero p37Fast s1.basis)
    (hY1  : (s1.basis 450).toNat = y3 % 2)
    (hP43 : AllZero p43Fast (run (pIF_orig ++ (toom4CascadeFwd 450 iRegsFast p38Fast).1 ++
      (toom4FoldFwd iRegsFast cStFast 4 true p39Fast).1 ++ pQP_orig ++ pFR_orig ++
      (toom4CascadeRev 450 iRegsFast cStFast p42Fast).1)
      (tape.take (measurementCount (pIF_orig ++ (toom4CascadeFwd 450 iRegsFast p38Fast).1 ++
        (toom4FoldFwd iRegsFast cStFast 4 true p39Fast).1 ++ pQP_orig ++ pFR_orig ++
        (toom4CascadeRev 450 iRegsFast cStFast p42Fast).1))) s1).basis)
    (hLenB : W4_Toom4_Sem7a.LeafRegsLen lBackFast)
    (hLv7 : LeafValues y0r y1 y2 y3 lBackFast (run (pIF_orig ++ (toom4CascadeFwd 450 iRegsFast p38Fast).1 ++
      (toom4FoldFwd iRegsFast cStFast 4 true p39Fast).1 ++ pQP_orig ++ pFR_orig ++
      (toom4CascadeRev 450 iRegsFast cStFast p42Fast).1 ++ pIR_orig) tape s1).basis)
    (hP44 : AllZero p44Fast (run (pIF_orig ++ (toom4CascadeFwd 450 iRegsFast p38Fast).1 ++
      (toom4FoldFwd iRegsFast cStFast 4 true p39Fast).1 ++ pQP_orig ++ pFR_orig ++
      (toom4CascadeRev 450 iRegsFast cStFast p42Fast).1 ++ pIR_orig) tape s1).basis)
    (hY7  : ((run (pIF_orig ++ (toom4CascadeFwd 450 iRegsFast p38Fast).1 ++
      (toom4FoldFwd iRegsFast cStFast 4 true p39Fast).1 ++ pQP_orig ++ pFR_orig ++
      (toom4CascadeRev 450 iRegsFast cStFast p42Fast).1 ++ pIR_orig) tape s1).basis 450).toNat = y3 % 2) :
    run toom4MidOpt38 tape s1 =
      run (let pts := buildToom4CorePartsL2 toom4Out toom4M toom4G cleanPool1005 4 true
           pts.interpFwd ++ pts.cascadeFwd ++ pts.foldFwd ++ pts.qprogTq ++
             pts.foldRev ++ pts.cascadeRev ++ pts.interpRev) tape s1 := by
  rw [toom4MidOriginal_fast_eq]
  have hIF := refIF_and_end.1
  have hCF := refCF
  have hFF := refFF
  have hCR := refCR
  have hIR := refIR_and_start.1
  -- Precondition eF_0 on s1
  have heF0 : EnvHolds eF_0 s1.basis := by
    rw [← heF0_eq]
    exact filtEnv_holds trk29 _ s1.basis (leafEnv_holds 450 lFast p37Fast y0r y1 y2 y3 s1.basis hLen hY1 hLv1 hP37)
  -- Split tape cleanly at each of the 7 stages (both sides have identical measurementCount at every stage!)
  set origCF := (toom4CascadeFwd 450 iRegsFast p38Fast).1
  set origFF := (toom4FoldFwd iRegsFast cStFast 4 true p39Fast).1
  set origCR := (toom4CascadeRev 450 iRegsFast cStFast p42Fast).1
  simp only [toom4MidOpt38]
  rw [run_append _ pIR_opt, run_append _ pIR_orig]
  have hmc16 : measurementCount (pIF_opt ++ pCF_opt ++ pFF_opt ++ pQP_orig ++ pFR_orig ++ pCR_opt) =
      measurementCount (pIF_orig ++ origCF ++ origFF ++ pQP_orig ++ pFR_orig ++ origCR) := by
    simp only [measurementCount_append, hIF.mc, hCF.mc, hFF.mc, hCR.mc]
  rw [hmc16]
  set m16 := tape.take (measurementCount (pIF_orig ++ origCF ++ origFF ++ pQP_orig ++ pFR_orig ++ origCR))
  set m7  := tape.drop (measurementCount (pIF_orig ++ origCF ++ origFF ++ pQP_orig ++ pFR_orig ++ origCR))
  set s6 := run (pIF_orig ++ origCF ++ origFF ++ pQP_orig ++ pFR_orig ++ origCR) m16 s1
  have heRF0 : EnvHolds eRF_0 s6.basis := by
    rw [← heRF0_eq]
    exact filtEnv_holds trk29 _ s6.basis (zEnv_holds p43Fast s6.basis hP43)
  have hs7_eq : run (pIF_orig ++ origCF ++ origFF ++ pQP_orig ++ pFR_orig ++ origCR ++ pIR_orig) tape s1 =
      run pIR_orig m7 s6 := by
    rw [run_append _ pIR_orig]
  rw [hs7_eq] at hLv7 hP44 hY7
  have heRB21 : EnvHolds eRB_21 (run pIR_orig m7 s6).basis := by
    rw [← heRB21_eq]
    exact filtEnv_holds trk29 _ _ (leafEnv_holds 450 lBackFast p44Fast y0r y1 y2 y3 _ hLenB hY7 hLv7 hP44)
  have hs6_4892 : EnvHolds [(4892, .const false)] s6.basis := refIR_and_start.2 m7 s6 heRB21
  -- Show stages 1..6 give identical state s6!
  have hs16_eq : run (pIF_opt ++ pCF_opt ++ pFF_opt ++ pQP_orig ++ pFR_orig ++ pCR_opt) m16 s1 = s6 := by
    change run (pIF_opt ++ pCF_opt ++ pFF_opt ++ pQP_orig ++ pFR_orig ++ pCR_opt) m16 s1 =
      run (pIF_orig ++ origCF ++ origFF ++ pQP_orig ++ pFR_orig ++ origCR) m16 s1
    rw [run_append _ pCR_opt, run_append _ origCR]
    have hmc15 : measurementCount (pIF_opt ++ pCF_opt ++ pFF_opt ++ pQP_orig ++ pFR_orig) =
        measurementCount (pIF_orig ++ origCF ++ origFF ++ pQP_orig ++ pFR_orig) := by
      simp only [measurementCount_append, hIF.mc, hCF.mc, hFF.mc]
    rw [hmc15]
    have hs15_eq : run (pIF_opt ++ pCF_opt ++ pFF_opt ++ pQP_orig ++ pFR_orig)
        (m16.take (measurementCount (pIF_orig ++ origCF ++ origFF ++ pQP_orig ++ pFR_orig))) s1 =
        run (pIF_orig ++ origCF ++ origFF ++ pQP_orig ++ pFR_orig)
        (m16.take (measurementCount (pIF_orig ++ origCF ++ origFF ++ pQP_orig ++ pFR_orig))) s1 := by
      set m15 := m16.take (measurementCount (pIF_orig ++ origCF ++ origFF ++ pQP_orig ++ pFR_orig))
      rw [run_append _ pFR_orig, run_append _ pFR_orig]
      have hmc14 : measurementCount (pIF_opt ++ pCF_opt ++ pFF_opt ++ pQP_orig) =
          measurementCount (pIF_orig ++ origCF ++ origFF ++ pQP_orig) := by
        simp only [measurementCount_append, hIF.mc, hCF.mc, hFF.mc]
      rw [hmc14]; congr 1
      rw [run_append _ pQP_orig, run_append _ pQP_orig]
      have hmc13 : measurementCount (pIF_opt ++ pCF_opt ++ pFF_opt) =
          measurementCount (pIF_orig ++ origCF ++ origFF) := by
        simp only [measurementCount_append, hIF.mc, hCF.mc, hFF.mc]
      rw [hmc13]; congr 1
      rw [run_append _ pFF_opt, run_append _ origFF]
      have hmc12 : measurementCount (pIF_opt ++ pCF_opt) = measurementCount (pIF_orig ++ origCF) := by
        simp only [measurementCount_append, hIF.mc, hCF.mc]
      rw [hmc12]
      have h12 : ∀ m', run (pIF_opt ++ pCF_opt) m' s1 = run (pIF_orig ++ origCF) m' s1 := fun m' => by
        rw [run_append pIF_opt pCF_opt, run_append pIF_orig origCF, hIF.mc, hIF.sameRun _ s1 heF0 trivial]
        exact hCF.sameRun _ _ (refIF_and_end.2 _ s1 heF0) trivial
      rw [h12]
      exact hFF.sameRun _ _ trivial trivial
    rw [hs15_eq]
    have h6_eq : run origCR (m16.drop (measurementCount (pIF_orig ++ origCF ++ origFF ++ pQP_orig ++ pFR_orig)))
        (run (pIF_orig ++ origCF ++ origFF ++ pQP_orig ++ pFR_orig)
          (m16.take (measurementCount (pIF_orig ++ origCF ++ origFF ++ pQP_orig ++ pFR_orig))) s1) = s6 := by
      exact (run_append (pIF_orig ++ origCF ++ origFF ++ pQP_orig ++ pFR_orig) origCR m16 s1).symm
    exact hCR.sameRun _ _ trivial (h6_eq.symm ▸ hs6_4892)
  rw [hs16_eq]
  exact hIR.sameRun m7 s6 heRF0 heRB21


attribute [local irreducible] toom4Out toom4M toom4G cleanPool1005
  toom4LeavesMake toom4InterpFwdL2 toom4CascadeFwd
  toom4FoldFwd qprogTqCtrl toom4FoldRev toom4CascadeRev toom4InterpRevL2
  pIF_orig pIR_orig lFast p37Fast iRegsFast iKeptFast p38Fast cStFast p39Fast p42Fast p43Fast lBackFast p44Fast in
theorem toom4MidPreIR_fast_eq :
    toom4MidPreIROf toom4Out toom4M toom4G cleanPool1005 =
      (pIF_orig ++ (toom4CascadeFwd 450 iRegsFast p38Fast).1 ++
        (toom4FoldFwd iRegsFast cStFast 4 true p39Fast).1 ++ pQP_orig ++ pFR_orig ++
        (toom4CascadeRev 450 iRegsFast cStFast p42Fast).1, p43Fast) := by
  generalize hRHS : (pIF_orig ++ (toom4CascadeFwd 450 iRegsFast p38Fast).1 ++
        (toom4FoldFwd iRegsFast cStFast 4 true p39Fast).1 ++ pQP_orig ++ pFR_orig ++
        (toom4CascadeRev 450 iRegsFast cStFast p42Fast).1, p43Fast) = rhs
  unfold toom4MidPreIROf; try dsimp (config := { etaStruct := .none }) only
  rw [h_y3_eq]
  rw [prod4_eq_of_snd h_mk_eq]; try dsimp (config := { etaStruct := .none }) only
  rw [toom4InterpFwdL2_fast_eq]; try dsimp (config := { etaStruct := .none }) only
  rw [prod3_eq_of_snd h_cf_eq]; try dsimp (config := { etaStruct := .none }) only
  have hfp := h_fold_p42; try dsimp (config := { etaStruct := .none }) only at hfp
  rcases hff : toom4FoldFwd iRegsFast cStFast 4 true p39Fast with ⟨pff, fst, p40⟩
  try dsimp (config := { etaStruct := .none }) only
  rcases hqp : qprogTqCtrl toom4G fst.W_lo toom4Out p40 with ⟨pqp, p41⟩
  try dsimp (config := { etaStruct := .none }) only
  rcases hfr : toom4FoldRev fst p41 with ⟨pfr, p42⟩
  try dsimp (config := { etaStruct := .none }) only
  rw [hff] at hfp; try dsimp (config := { etaStruct := .none }) only at hfp
  rw [hqp] at hfp; try dsimp (config := { etaStruct := .none }) only at hfp
  rw [hfr] at hfp; try dsimp (config := { etaStruct := .none }) only at hfp
  subst hfp
  rw [prod_eq_of_snd h_cr_p43]; try dsimp (config := { etaStruct := .none }) only
  rw [← hRHS]; unfold pQP_orig pFR_orig; rw [hff]; dsimp only; rw [hqp]; dsimp only; rw [hfr]

attribute [local irreducible] toom4Out toom4M toom4G cleanPool1005
  toom4LeavesMake toom4InterpFwdL2 toom4CascadeFwd
  toom4FoldFwd qprogTqCtrl toom4FoldRev toom4CascadeRev toom4InterpRevL2
  pIF_orig pIR_orig pQP_orig pFR_orig lFast p37Fast iRegsFast iKeptFast p38Fast cStFast p39Fast p42Fast p43Fast lBackFast p44Fast in
theorem toom4BackTuple_fast_eq :
    (let y3_0 := (toom4M.drop 191).headD 0
     let (_, _, leafRegs, p37) := toom4LeavesMake toom4M cleanPool1005
     let (_, iRegs, iKept, p38) := toom4InterpFwdL2 y3_0 leafRegs p37
     let (_, cSt, p39) := toom4CascadeFwd y3_0 iRegs p38
     let (_, fSt, p40) := toom4FoldFwd iRegs cSt 4 true p39
     let (_, p41) := qprogTqCtrl toom4G fSt.W_lo toom4Out p40
     let (_, p42) := toom4FoldRev fSt p41
     let (_, p43) := toom4CascadeRev y3_0 iRegs cSt p42
     let (_, leafRegsBack, p44) := toom4InterpRevL2 y3_0 iRegs iKept p43
     (leafRegsBack, p44)) = (lBackFast, p44Fast) := by
  try dsimp (config := { etaStruct := .none }) only
  rw [h_y3_eq]
  rw [prod4_eq_of_snd h_mk_eq]; try dsimp (config := { etaStruct := .none }) only
  rw [toom4InterpFwdL2_fast_eq]; try dsimp (config := { etaStruct := .none }) only
  rw [prod3_eq_of_snd h_cf_eq]; try dsimp (config := { etaStruct := .none }) only
  have hfp := h_fold_p42; try dsimp (config := { etaStruct := .none }) only at hfp
  rcases hff : toom4FoldFwd iRegsFast cStFast 4 true p39Fast with ⟨pff, fst, p40⟩
  try dsimp (config := { etaStruct := .none }) only
  rcases hqp : qprogTqCtrl toom4G fst.W_lo toom4Out p40 with ⟨pqp, p41⟩
  try dsimp (config := { etaStruct := .none }) only
  rcases hfr : toom4FoldRev fst p41 with ⟨pfr, p42⟩
  try dsimp (config := { etaStruct := .none }) only
  rw [hff] at hfp; try dsimp (config := { etaStruct := .none }) only at hfp
  rw [hqp] at hfp; try dsimp (config := { etaStruct := .none }) only at hfp
  rw [hfr] at hfp; try dsimp (config := { etaStruct := .none }) only at hfp
  subst hfp
  rw [prod_eq_of_snd h_cr_p43]; try dsimp (config := { etaStruct := .none }) only
  rw [toom4InterpRevL2_fast_eq]

attribute [local irreducible] toom4Out toom4M toom4G cleanPool1005
  toom4LeavesMake toom4InterpFwdL2 toom4CascadeFwd
  toom4FoldFwd qprogTqCtrl toom4FoldRev toom4CascadeRev toom4InterpRevL2
  toom4MidOpt38 toom4MidPreIROf buildToom4CorePartsL2
  pIF_orig pIR_orig pQP_orig pFR_orig lFast p37Fast iRegsFast iKeptFast p38Fast cStFast p39Fast p42Fast p43Fast lBackFast p44Fast in
theorem toom4Mid_opt38_sameRun_gen (tape : List Bool) (s1 : State) (y0r y1 y2 y3 : Nat)
    (hLen : W4_Toom4_Sem7a.LeafRegsLen (toom4LeavesMake toom4M cleanPool1005).2.2.1)
    (hLv1 : LeafValues y0r y1 y2 y3 (toom4LeavesMake toom4M cleanPool1005).2.2.1 s1.basis)
    (hP37 : AllZero (toom4LeavesMake toom4M cleanPool1005).2.2.2 s1.basis)
    (hY1  : (s1.basis ((toom4M.drop 191).headD 0)).toNat = y3 % 2)
    (hP43 : AllZero (toom4MidPreIROf toom4Out toom4M toom4G cleanPool1005).2
      (run (toom4MidPreIROf toom4Out toom4M toom4G cleanPool1005).1
        (tape.take (measurementCount (toom4MidPreIROf toom4Out toom4M toom4G cleanPool1005).1)) s1).basis)
    (hLenB : W4_Toom4_Sem7a.LeafRegsLen
      (let y3_0 := (toom4M.drop 191).headD 0
       let (_, _, leafRegs, p37) := toom4LeavesMake toom4M cleanPool1005
       let (_, iRegs, iKept, p38) := toom4InterpFwdL2 y3_0 leafRegs p37
       let (_, cSt, p39) := toom4CascadeFwd y3_0 iRegs p38
       let (_, fSt, p40) := toom4FoldFwd iRegs cSt 4 true p39
       let (_, p41) := qprogTqCtrl toom4G fSt.W_lo toom4Out p40
       let (_, p42) := toom4FoldRev fSt p41
       let (_, p43) := toom4CascadeRev y3_0 iRegs cSt p42
       let (_, leafRegsBack, p44) := toom4InterpRevL2 y3_0 iRegs iKept p43
       (leafRegsBack, p44)).1)
    (hLv7 : LeafValues y0r y1 y2 y3
      (let y3_0 := (toom4M.drop 191).headD 0
       let (_, _, leafRegs, p37) := toom4LeavesMake toom4M cleanPool1005
       let (_, iRegs, iKept, p38) := toom4InterpFwdL2 y3_0 leafRegs p37
       let (_, cSt, p39) := toom4CascadeFwd y3_0 iRegs p38
       let (_, fSt, p40) := toom4FoldFwd iRegs cSt 4 true p39
       let (_, p41) := qprogTqCtrl toom4G fSt.W_lo toom4Out p40
       let (_, p42) := toom4FoldRev fSt p41
       let (_, p43) := toom4CascadeRev y3_0 iRegs cSt p42
       let (_, leafRegsBack, p44) := toom4InterpRevL2 y3_0 iRegs iKept p43
       (leafRegsBack, p44)).1
      (run (let pts := buildToom4CorePartsL2 toom4Out toom4M toom4G cleanPool1005 4 true
            pts.interpFwd ++ pts.cascadeFwd ++ pts.foldFwd ++ pts.qprogTq ++
              pts.foldRev ++ pts.cascadeRev ++ pts.interpRev) tape s1).basis)
    (hP44 : AllZero
      (let y3_0 := (toom4M.drop 191).headD 0
       let (_, _, leafRegs, p37) := toom4LeavesMake toom4M cleanPool1005
       let (_, iRegs, iKept, p38) := toom4InterpFwdL2 y3_0 leafRegs p37
       let (_, cSt, p39) := toom4CascadeFwd y3_0 iRegs p38
       let (_, fSt, p40) := toom4FoldFwd iRegs cSt 4 true p39
       let (_, p41) := qprogTqCtrl toom4G fSt.W_lo toom4Out p40
       let (_, p42) := toom4FoldRev fSt p41
       let (_, p43) := toom4CascadeRev y3_0 iRegs cSt p42
       let (_, leafRegsBack, p44) := toom4InterpRevL2 y3_0 iRegs iKept p43
       (leafRegsBack, p44)).2
      (run (let pts := buildToom4CorePartsL2 toom4Out toom4M toom4G cleanPool1005 4 true
            pts.interpFwd ++ pts.cascadeFwd ++ pts.foldFwd ++ pts.qprogTq ++
              pts.foldRev ++ pts.cascadeRev ++ pts.interpRev) tape s1).basis)
    (hY7  : ((run (let pts := buildToom4CorePartsL2 toom4Out toom4M toom4G cleanPool1005 4 true
                   pts.interpFwd ++ pts.cascadeFwd ++ pts.foldFwd ++ pts.qprogTq ++
                     pts.foldRev ++ pts.cascadeRev ++ pts.interpRev) tape s1).basis
              ((toom4M.drop 191).headD 0)).toNat = y3 % 2) :
    run toom4MidOpt38 tape s1 =
      run (let pts := buildToom4CorePartsL2 toom4Out toom4M toom4G cleanPool1005 4 true
           pts.interpFwd ++ pts.cascadeFwd ++ pts.foldFwd ++ pts.qprogTq ++
             pts.foldRev ++ pts.cascadeRev ++ pts.interpRev) tape s1 := by
  have hmk1 : (toom4LeavesMake toom4M cleanPool1005).2.2.1 = lFast := congrArg Prod.fst h_mk_eq
  have hmk2 : (toom4LeavesMake toom4M cleanPool1005).2.2.2 = p37Fast := congrArg Prod.snd h_mk_eq
  rw [hmk1] at hLen hLv1
  rw [hmk2] at hP37
  rw [h_y3_eq] at hY1 hY7
  rw [toom4MidPreIR_fast_eq] at hP43
  rw [toom4BackTuple_fast_eq] at hLenB hLv7 hP44
  rw [toom4MidOriginal_fast_eq] at hLv7 hP44 hY7
  exact toom4Mid_opt38_sameRun tape s1 y0r y1 y2 y3 hLen hLv1 hP37 hY1 hP43 hLenB hLv7 hP44 hY7

end ECDSAAdd.Entrant.OptSquareMidCutV2
end

section
set_option maxRecDepth 200000
namespace ECDSAAdd.Entrant.OptSquareMidCutV2

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic ECDSAAdd.Entrant
open W4_Toom4_Square W4_Toom4_Sem W4_Toom4_Arith7

/-- The optimized core with the pruned middle stages. -/
def coreO24_Opt38 : Program := OptSquare.leavesMakeOpt ++ toom4MidOpt38 ++ OptSquare.leavesClearOpt

attribute [local irreducible] toom4Out toom4M cleanPool1005 W4_Toom4_L2.buildToom4CorePartsL2 toom4LeavesMake
  W4_Toom4_L2.toom4InterpFwdL2 toom4CascadeFwd toom4FoldFwd qprogTqCtrl toom4FoldRev toom4CascadeRev
  W4_Toom4_L2.toom4InterpRevL2 OptSquare.toom4LeavesMakeOpt OptSquare.toom4LeavesClearOpt toom4MidOpt38
  toom4MidPreIROf in
/-- Exact Hoare specification `CoreToom4Spec coreO24_Opt38`. -/
theorem coreO24_Opt38_spec : W4_Toom4_Outer.CoreToom4Spec coreO24_Opt38 :=
  OptSquare.coreO24_Opt_spec_gen toom4Out toom4M toom4G cleanPool1005 toom4MidOpt38
    (fun tape s y0r y1 y2 y3 hL hLv1 hP37 hY1 hP43 hLb hLv7 hP44 hY7 =>
      toom4Mid_opt38_sameRun_gen tape s y0r y1 y2 y3 hL hLv1 hP37 hY1 hP43 hLb hLv7 hP44 hY7)
    toom4AllWires_nodup toom4Out_length toom4M_length cleanPool1005_length

/-- Static facts after replacing the middle `M` of `L ++ M ++ R` by `M'`. -/
theorem mid_replace (L M M' R : Program) (U : List Wire) (k nT nM nS : Nat)
    (hT : toffoliCount M' + k = toffoliCount M) (hM : measurementCount M' = measurementCount M)
    (hS : Challenge.gateSlots M' ≤ Challenge.gateSlots M) (hW : wires M' ⊆ wires M)
    (hP : GatePhysical M → GatePhysical M')
    (hOld : (∀ w ∈ wires (L ++ M ++ R), w ∈ U) ∧ GatePhysical (L ++ M ++ R) ∧
      toffoliCount (L ++ M ++ R) = nT + k ∧ measurementCount (L ++ M ++ R) ≤ nM ∧
      Challenge.gateSlots (L ++ M ++ R) ≤ nS) :
    (∀ w ∈ wires (L ++ M' ++ R), w ∈ U) ∧ GatePhysical (L ++ M' ++ R) ∧
      toffoliCount (L ++ M' ++ R) = nT ∧ measurementCount (L ++ M' ++ R) ≤ nM ∧
      Challenge.gateSlots (L ++ M' ++ R) ≤ nS := by
  obtain ⟨hWo, hPo, hTo, hMo, hSo⟩ := hOld
  simp only [gatePhysical_append] at hPo
  simp only [toffoliCount_append] at hTo
  simp only [measurementCount_append] at hMo
  simp only [Challenge.gateSlots_append] at hSo
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    apply hWo w
    simp only [wires_append, Finset.mem_union] at hw ⊢
    rcases hw with (h1 | h2) | h3
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr (hW h2))
    · exact Or.inr h3
  · simp only [gatePhysical_append]
    exact ⟨⟨hPo.1.1, hP hPo.1.2⟩, hPo.2⟩
  · simp only [toffoliCount_append]; omega
  · simp only [measurementCount_append]; omega
  · simp only [Challenge.gateSlots_append]; omega

attribute [local irreducible] W4_Toom4_L2.buildToom4CorePartsL2 toom4MidOpt38 OptSquare.toom4LeavesMakeOpt
  OptSquare.toom4LeavesClearOpt OptSquare.toom4BackTupleOf OptSquare.leavesMakeOpt OptSquare.leavesClearOpt in
/-- Complete static certificate for `coreO24_Opt38` (`42,667 T`, `≤ 44,300 M`, `≤ 712,000` slots). -/
theorem coreO24_Opt38_static :
    (∀ w ∈ wires coreO24_Opt38, w ∈ toom4U) ∧
    GatePhysical coreO24_Opt38 ∧
    toffoliCount coreO24_Opt38 = 42667 ∧
    measurementCount coreO24_Opt38 ≤ 44300 ∧
    Challenge.gateSlots coreO24_Opt38 ≤ 712000 := by
  have hOld := OptSquare.coreO24_Opt_static
  obtain ⟨hT_ref, hM_ref, hS_ref, hSub_ref, hGp_ref⟩ := toom4Mid_opt38_static
  change toffoliCount toom4MidOpt38 + 38 = toffoliCount toom4MidOriginal at hT_ref
  change measurementCount toom4MidOpt38 = measurementCount toom4MidOriginal at hM_ref
  change Challenge.gateSlots toom4MidOpt38 ≤ Challenge.gateSlots toom4MidOriginal at hS_ref
  change wires toom4MidOpt38 ⊆ wires toom4MidOriginal at hSub_ref
  change GatePhysical toom4MidOriginal → GatePhysical toom4MidOpt38 at hGp_ref
  change (∀ w ∈ wires (OptSquare.leavesMakeOpt ++ toom4MidOriginal ++ OptSquare.leavesClearOpt), w ∈ toom4U) ∧
    GatePhysical (OptSquare.leavesMakeOpt ++ toom4MidOriginal ++ OptSquare.leavesClearOpt) ∧
    toffoliCount (OptSquare.leavesMakeOpt ++ toom4MidOriginal ++ OptSquare.leavesClearOpt) = 42667 + 38 ∧
    measurementCount (OptSquare.leavesMakeOpt ++ toom4MidOriginal ++ OptSquare.leavesClearOpt) ≤ 44300 ∧
    Challenge.gateSlots (OptSquare.leavesMakeOpt ++ toom4MidOriginal ++ OptSquare.leavesClearOpt) ≤ 712000 at hOld
  exact mid_replace _ _ _ _ _ 38 42667 44300 712000 hT_ref hM_ref hS_ref hSub_ref hGp_ref hOld

/-- `OptSquare.squareOpt` over the pruned core `coreO24_Opt38`. -/
def squareOpt38 (k : Fp) : Program :=
  SquareOdd.fanY ++
    renameProgram SquareOdd.rotY coreO24_Opt38 ++
    SquareOdd.fanY ++
    W4_Q1518_SquareB.routed24 (k + ((ControlLoan1589BFFold.K : Fp) + (W4_Toom4_Square.foldDelta : Fp)))

theorem squareOpt38_oddNC (k : Fp) : SqOddContract.SquareOddNC (squareOpt38 k) k :=
  W4_Toom4_Outer.squareToom4_oddNC_gen coreO24_Opt38 coreO24_Opt38_spec k

end ECDSAAdd.Entrant.OptSquareMidCutV2
end
