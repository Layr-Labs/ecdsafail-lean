import ECDSAAdd.Submission.Entrant.OptSquareR34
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
import ECDSAAdd.Submission.Entrant.MainCoreA
import ECDSAAdd.Submission.Entrant.MainCoreB

set_option linter.constructorNameAsVariable false
set_option linter.constructorNameAsVariable false
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000

section UEC_Engine_Inlined

/-!
# UnifiedEraseChain (`Tech #6`) — Pure Phase-Const Leaf Refinement (`RefP`)

Proves `-1,086 T` (`-1.649M Q×T`) at the leaf with ZERO upstream `.olean` rebuilds:
  1. `fix2_super_fwd(k)`         (`-668 T` across 24 blocks × 2)
  2. `lowStore_seq2_super_rev(m)`(`-358 T` across 24 blocks × 2)
  3. `portalP_super_fwd(w)`      (`-46 T` across 3 live portal calls)
  4. `linkNew` + `newMidE5` Rev  (`-14 T` across 6 late-end blocks × 2 + 10E)
-/

namespace ECDSAAdd.Entrant.UnifiedEraseChain

open ECDSAAdd ECDSAAdd.Challenge ECDSAAdd.Baselines ECDSAAdd.Arithmetic

set_option maxRecDepth 60000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

/-! ## Section 1: Tape-Independent Basis, `PhaseConst`, and `RefP` -/

/-- Phase offset produced by a single `correct` list (depends only on `s.basis`). -/
def corrParity : List Correction → BasisState → Bool
  | [], _ => false
  | .Z t :: cs, b => b t ^^ corrParity cs b
  | .CZ x y :: cs, b => (b x && b y) ^^ corrParity cs b

theorem correct_eq (cs : List Correction) (s : State) :
    correct cs s = ⟨s.phase ^^ corrParity cs s.basis, s.basis⟩ := by
  induction cs generalizing s with
  | nil => cases s; simp [correct, corrParity]
  | cons c cs ih =>
    cases c with
    | Z t => simp only [correct, corrParity, ih]; cases s; simp
    | CZ x y => simp only [correct, corrParity, ih]; cases s; simp

theorem run_phase_shift (P : Program) (m : List Bool) (ph : Bool) (b : BasisState) :
    run P m ⟨ph, b⟩ = ⟨ph ^^ (run P m ⟨false, b⟩).phase, (run P m ⟨false, b⟩).basis⟩ := by
  induction P generalizing m ph b with
  | nil => simp [run]
  | cons i p ih =>
    cases i with
    | X t => exact ih m ph _
    | CX c t => exact ih m ph _
    | CCX a b' t => exact ih m ph _
    | measureX t c0 c1 =>
      simp only [run, measureAndCorrect, correct_eq, Bool.false_xor]
      rw [Bool.xor_assoc]
      set d := (m.headD false && b t) ^^ corrParity (if m.headD false then c1 else c0) (writeBit b t false)
      rw [ih m.tail (ph ^^ d), ih m.tail d]
      simp

theorem run_basis_indep_phase (P : Program) (m : List Bool) (p1 p2 : Bool) (b : BasisState) :
    (run P m ⟨p1, b⟩).basis = (run P m ⟨p2, b⟩).basis := by
  rw [run_phase_shift P m p1 b, run_phase_shift P m p2 b]

theorem run_phase_xor (P : Program) (m : List Bool) (ph : Bool) (b : BasisState) :
    (run P m ⟨ph, b⟩).phase = (ph ^^ (run P m ⟨false, b⟩).phase) := by
  rw [run_phase_shift P m ph b]

theorem run_basis_eq_nil (P : Program) (m : List Bool) (s : State) :
    (run P m s).basis = (run P [] s).basis := by
  induction P generalizing m s with
  | nil => rfl
  | cons i p ih =>
    cases i with
    | X t => exact ih m _
    | CX c t => exact ih m _
    | CCX a b t => exact ih m _
    | measureX t c0 c1 =>
      simp only [run, measureAndCorrect, correct_eq]
      rw [ih m.tail]
      exact run_basis_indep_phase p [] _ _ (writeBit s.basis t false)

theorem run_pad_false (P : Program) (m : List Bool) (k : Nat) (s : State) :
    run P (m ++ List.replicate k false) s = run P m s := by
  induction P generalizing m k s with
  | nil => rfl
  | cons i p ih =>
    cases i with
    | X t => exact ih m k _
    | CX c t => exact ih m k _
    | CCX a b t => exact ih m k _
    | measureX t c0 c1 =>
      cases m with
      | nil =>
        cases k with
        | zero => rfl
        | succ k' =>
          simp only [List.nil_append, List.replicate_succ, run, List.headD_cons, List.tail_cons,
            List.headD_nil, List.tail_nil]
          have h := ih [] k' (measureAndCorrect t c0 c1 false s)
          simpa using h
      | cons b bs =>
        simp only [List.cons_append, run, List.headD_cons, List.tail_cons]
        exact ih bs k _

/-- `PhaseConst P s`: every measurement tape yields the exact same final phase on `s`.
    Strictly weaker than `PhaseSafe`, yet splits unconditionally across `A ++ B`! -/
def PhaseConst (P : Program) (s : State) : Prop :=
  ∀ m₁ m₂ : List Bool, (run P m₁ s).phase = (run P m₂ s).phase

theorem phaseConst_of_phaseSafe {P : Program} {s : State}
    (h : ∀ m, (run P m s).phase = s.phase) : PhaseConst P s :=
  fun m₁ m₂ => (h m₁).trans (h m₂).symm

theorem phaseConst_append_left {A B : Program} {s : State}
    (h : PhaseConst (A ++ B) s) : PhaseConst A s := by
  intro m₁ m₂
  let x1 := m₁.take (measurementCount A) ++ List.replicate (measurementCount A - m₁.length) false
  let x2 := m₂.take (measurementCount A) ++ List.replicate (measurementCount A - m₂.length) false
  have hx1 : x1.length = measurementCount A := by
    simp only [x1, List.length_append, List.length_take, List.length_replicate]; omega
  have hx2 : x2.length = measurementCount A := by
    simp only [x2, List.length_append, List.length_take, List.length_replicate]; omega
  have h12 := h x1 x2
  rw [run_append, run_append] at h12
  rw [List.take_of_length_le (Nat.le_of_eq hx1), List.drop_of_length_le (Nat.le_of_eq hx1),
      List.take_of_length_le (Nat.le_of_eq hx2), List.drop_of_length_le (Nat.le_of_eq hx2)] at h12
  have rx1 : run A x1 s = run A m₁ s := by simp only [x1, run_pad_false, run_take]
  have rx2 : run A x2 s = run A m₂ s := by simp only [x2, run_pad_false, run_take]
  rw [rx1, rx2] at h12
  have hb : (run A m₁ s).basis = (run A m₂ s).basis := by
    rw [run_basis_eq_nil A m₁ s, run_basis_eq_nil A m₂ s]
  cases s1 : run A m₁ s with | mk p1 b1 =>
  cases s2 : run A m₂ s with | mk p2 b2 =>
  rw [s1, s2] at h12 hb
  dsimp only at hb ⊢
  subst hb
  rw [run_phase_xor B [] p1 b1, run_phase_xor B [] p2 b1] at h12
  cases p1 <;> cases p2 <;> simp_all

theorem phaseConst_append_right {A B : Program} {s : State}
    (h : PhaseConst (A ++ B) s) (mA : List Bool) : PhaseConst B (run A mA s) := by
  intro m₁ m₂
  let x := mA.take (measurementCount A) ++ List.replicate (measurementCount A - mA.length) false
  have hx : x.length = measurementCount A := by
    simp only [x, List.length_append, List.length_take, List.length_replicate]; omega
  have h12 := h (x ++ m₁) (x ++ m₂)
  rw [run_append, run_append, List.take_left' hx, List.drop_left' hx,
      List.take_left' hx, List.drop_left' hx] at h12
  have rx : run A x s = run A mA s := by simp only [x, run_pad_false, run_take]
  rw [rx] at h12
  exact h12

/-- Key extraction lemma: if `PhaseConst (.measureX t [] c1 :: rest) s`, then
    `s.basis t = corrParity c1 (writeBit s.basis t false)`! -/
theorem phaseConst_mx_head {t : Wire} {c1 : List Correction} {rest : Program} {s : State}
    (h : PhaseConst (.measureX t [] c1 :: rest) s) :
    s.basis t = corrParity c1 (writeBit s.basis t false) := by
  have h01 := h [false] [true]
  simp only [run, List.headD_cons, List.tail_cons, measureAndCorrect, Bool.false_and,
    Bool.true_and, Bool.false_eq_true, ↓reduceIte, correct_eq, corrParity, Bool.xor_false] at h01
  rw [run_phase_xor rest [] s.phase (writeBit s.basis t false),
      run_phase_xor rest [] ((s.phase ^^ s.basis t) ^^ corrParity c1 (writeBit s.basis t false)) (writeBit s.basis t false)] at h01
  cases hs : s.phase <;> cases hbt : s.basis t <;> cases hcp : corrParity c1 (writeBit s.basis t false) <;>
    cases hr : (run rest [] ⟨false, writeBit s.basis t false⟩).phase <;> simp_all

/-- Phase-const guarded program refinement `RefP P Q dT`. -/
structure RefP (P Q : Program) (dT : Nat) : Prop where
  sim   : ∀ s, PhaseConst Q s → ∀ m, ∃ m', run P m s = run Q m' s
  phys  : GatePhysical Q → GatePhysical P
  wsub  : wires P ⊆ wires Q
  tof   : toffoliCount P + dT = toffoliCount Q
  mle   : measurementCount P ≤ measurementCount Q
  slots : gateSlots P ≤ gateSlots Q

theorem RefP.refl (P : Program) : RefP P P 0 where
  sim _ _ m := ⟨m, rfl⟩
  phys := id
  wsub := Finset.Subset.refl _
  tof := by omega
  mle := le_refl _
  slots := le_refl _

theorem RefP.cast {P Q : Program} {n m : Nat} (h : RefP P Q n) (e : n = m) : RefP P Q m := e ▸ h

theorem RefP.trans {P Q R : Program} {n1 n2 : Nat}
    (h1 : RefP P Q n1) (h2 : RefP Q R n2) : RefP P R (n1 + n2) where
  sim s hR m := by
    have hQ : PhaseConst Q s := fun m₁ m₂ => by
      obtain ⟨r₁, e₁⟩ := h2.sim s hR m₁
      obtain ⟨r₂, e₂⟩ := h2.sim s hR m₂
      rw [e₁, e₂]; exact hR r₁ r₂
    obtain ⟨mQ, eQ⟩ := h1.sim s hQ m
    obtain ⟨mR, eR⟩ := h2.sim s hR mQ
    exact ⟨mR, eQ.trans eR⟩
  phys hr := h1.phys (h2.phys hr)
  wsub := Finset.Subset.trans h1.wsub h2.wsub
  tof := by have := h1.tof; have := h2.tof; omega
  mle := le_trans h1.mle h2.mle
  slots := le_trans h1.slots h2.slots

theorem RefP.app {A A' B B' : Program} {n1 n2 : Nat}
    (h1 : RefP A A' n1) (h2 : RefP B B' n2) : RefP (A ++ B) (A' ++ B') (n1 + n2) where
  sim s hAB m := by
    have hA' : PhaseConst A' s := phaseConst_append_left hAB
    obtain ⟨mA', eA⟩ := h1.sim s hA' (m.take (measurementCount A))
    have hB' : PhaseConst B' (run A' mA' s) := phaseConst_append_right hAB mA'
    obtain ⟨mB', eB⟩ := h2.sim (run A' mA' s) hB' (m.drop (measurementCount A))
    let X := mA'.take (measurementCount A') ++ List.replicate (measurementCount A' - mA'.length) false
    have hlen : X.length = measurementCount A' := by
      simp only [X, List.length_append, List.length_take, List.length_replicate]; omega
    refine ⟨X ++ mB', ?_⟩
    rw [run_append, run_append, List.take_left' hlen, List.drop_left' hlen]
    have hX : run A' X s = run A' mA' s := by simp only [X, run_pad_false, run_take]
    rw [hX, eA, eB]
  phys hq := by
    rw [gatePhysical_append] at hq ⊢
    exact ⟨h1.phys hq.1, h2.phys hq.2⟩
  wsub := by rw [wires_append, wires_append]; exact Finset.union_subset_union h1.wsub h2.wsub
  tof := by have := h1.tof; have := h2.tof; simp only [toffoliCount_append]; omega
  mle := by have := h1.mle; have := h2.mle; simp only [measurementCount_append]; omega
  slots := by have := h1.slots; have := h2.slots; simp only [gateSlots_append]; omega

theorem RefP.appL (A : Program) {B B' : Program} {n : Nat} (h : RefP B B' n) :
    RefP (A ++ B) (A ++ B') n := ((RefP.refl A).app h).cast (by omega)

theorem RefP.appR {A A' : Program} (B : Program) {n : Nat} (h : RefP A A' n) :
    RefP (A ++ B) (A' ++ B) n := (h.app (RefP.refl B)).cast (by omega)

theorem RefP.triple {P Q : Program} {n : Nat} (h : RefP P Q n)
    {Pre Post : BasisState → Prop} (ht : Triple Pre Q Post) : Triple Pre P Post := by
  intro s m hpre
  have hQ : PhaseConst Q s := phaseConst_of_phaseSafe (fun m' => (ht s m' hpre).1)
  obtain ⟨m', e⟩ := h.sim s hQ m
  rw [e]
  exact ht s m' hpre

/-! ## Section 2: Wire Avoidance, Non-Writing, and Clean-Ancilla Extraction -/

def corrHas (w : Wire) : List Correction → Bool
  | [] => false
  | .Z t :: cs => t == w || corrHas w cs
  | .CZ a b :: cs => a == w || b == w || corrHas w cs

def instrHas (w : Wire) : Instr → Bool
  | .X t => t == w
  | .CX c t => c == w || t == w
  | .CCX a b t => a == w || b == w || t == w
  | .measureX t c0 c1 => t == w || corrHas w c0 || corrHas w c1

def avoids (w : Wire) (P : Program) : Bool := P.all (fun i => !instrHas w i)

def instrWrites (w : Wire) : Instr → Bool
  | .X t => t == w
  | .CX _ t => t == w
  | .CCX _ _ t => t == w
  | .measureX t _ _ => t == w

def noWrite (w : Wire) (P : Program) : Bool := P.all (fun i => !instrWrites w i)

theorem run_preserves_of_noWrite {w : Wire} {P : Program} (h : noWrite w P = true)
    (m : List Bool) (s : State) : (run P m s).basis w = s.basis w := by
  induction P generalizing m s with
  | nil => rfl
  | cons i p ih =>
    simp only [noWrite, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    cases i with
    | X t =>
      have hne : t ≠ w := by simpa [instrWrites] using h.1
      simp only [run]; rw [ih h.2]; simp [writeBit, Function.update_of_ne (Ne.symm hne)]
    | CX c t =>
      have hne : t ≠ w := by simpa [instrWrites] using h.1
      simp only [run]; rw [ih h.2]; simp [writeBit, Function.update_of_ne (Ne.symm hne)]
    | CCX a b t =>
      have hne : t ≠ w := by simpa [instrWrites] using h.1
      simp only [run]; rw [ih h.2]; simp [writeBit, Function.update_of_ne (Ne.symm hne)]
    | measureX t c0 c1 =>
      have hne : t ≠ w := by simpa [instrWrites] using h.1
      simp only [run, measureAndCorrect, correct_eq]
      rw [ih h.2]; simp [writeBit, Function.update_of_ne (Ne.symm hne)]

theorem noWrite_of_avoids {w : Wire} {P : Program} (h : avoids w P = true) :
    noWrite w P = true := by
  induction P with
  | nil => rfl
  | cons i p ih =>
    simp only [avoids, noWrite, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
    refine ⟨?_, ih h.2⟩
    cases i <;> simp_all [instrHas, instrWrites]

theorem corrParity_congr {cs : List Correction} {b1 b2 : BasisState}
    (h : ∀ w, corrHas w cs = true → b1 w = b2 w) : corrParity cs b1 = corrParity cs b2 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | Z t =>
      simp only [corrParity]
      rw [h t (by simp [corrHas]), ih (fun w hw => h w (by simp [corrHas, hw]))]
    | CZ x y =>
      simp only [corrParity]
      rw [h x (by simp [corrHas]), h y (by simp [corrHas]),
          ih (fun w hw => h w (by simp [corrHas, hw]))]

/-- Frame invariance: if `P` avoids every wire in `S`, and `s1, s2` agree outside `S` and on `phase`,
    then `run P m s1` and `run P m s2` agree outside `S`, on `phase`, AND preserve `s1, s2` inside `S`! -/
theorem run_frame_avoids {S : Wire → Prop} {P : Program}
    (hav : ∀ w, S w → avoids w P = true) (m : List Bool) {s1 s2 : State}
    (hph : s1.phase = s2.phase) (hag : ∀ w, ¬ S w → s1.basis w = s2.basis w) :
    (run P m s1).phase = (run P m s2).phase ∧
    (∀ w, ¬ S w → (run P m s1).basis w = (run P m s2).basis w) ∧
    (∀ w, S w → (run P m s1).basis w = s1.basis w ∧ (run P m s2).basis w = s2.basis w) := by
  induction P generalizing m s1 s2 with
  | nil => exact ⟨hph, hag, fun _ _ => ⟨rfl, rfl⟩⟩
  | cons i p ih =>
    have h1 : ∀ w, S w → instrHas w i = false := fun w hw => by
      have := hav w hw; simp only [avoids, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at this
      exact this.1
    have hp : ∀ w, S w → avoids w p = true := fun w hw => by
      have := hav w hw; simp only [avoids, List.all_cons, Bool.and_eq_true] at this
      exact this.2
    cases i with
    | X t =>
      have ht : ¬ S t := fun hs => by have := h1 t hs; simp [instrHas] at this
      have ih' := ih hp m (s1 := ⟨s1.phase, writeBit s1.basis t (!s1.basis t)⟩)
        (s2 := ⟨s2.phase, writeBit s2.basis t (!s2.basis t)⟩) hph (fun w hw => by
          by_cases hwt : w = t
          · subst hwt; simp [writeBit, hag w hw]
          · simp [writeBit, Function.update_of_ne hwt, hag w hw])
      simp only [run]
      refine ⟨ih'.1, ih'.2.1, fun w hw => ?_⟩
      have hne : w ≠ t := fun e => ht (e ▸ hw)
      simpa [writeBit, Function.update_of_ne hne] using ih'.2.2 w hw
    | CX c t =>
      have hc : ¬ S c := fun hs => by have := h1 c hs; simp [instrHas] at this
      have ht : ¬ S t := fun hs => by have := h1 t hs; simp [instrHas] at this
      have ih' := ih hp m (s1 := ⟨s1.phase, writeBit s1.basis t (s1.basis t ^^ s1.basis c)⟩)
        (s2 := ⟨s2.phase, writeBit s2.basis t (s2.basis t ^^ s2.basis c)⟩) hph (fun w hw => by
          by_cases hwt : w = t
          · subst hwt; simp [writeBit, hag w hw, hag c hc]
          · simp [writeBit, Function.update_of_ne hwt, hag w hw])
      simp only [run]
      refine ⟨ih'.1, ih'.2.1, fun w hw => ?_⟩
      have hne : w ≠ t := fun e => ht (e ▸ hw)
      simpa [writeBit, Function.update_of_ne hne] using ih'.2.2 w hw
    | CCX a b t =>
      have ha : ¬ S a := fun hs => by have := h1 a hs; simp [instrHas] at this
      have hb : ¬ S b := fun hs => by have := h1 b hs; simp [instrHas] at this
      have ht : ¬ S t := fun hs => by have := h1 t hs; simp [instrHas] at this
      have ih' := ih hp m
        (s1 := ⟨s1.phase, writeBit s1.basis t (s1.basis t ^^ (s1.basis a && s1.basis b))⟩)
        (s2 := ⟨s2.phase, writeBit s2.basis t (s2.basis t ^^ (s2.basis a && s2.basis b))⟩)
        hph (fun w hw => by
          by_cases hwt : w = t
          · subst hwt; simp [writeBit, hag w hw, hag a ha, hag b hb]
          · simp [writeBit, Function.update_of_ne hwt, hag w hw])
      simp only [run]
      refine ⟨ih'.1, ih'.2.1, fun w hw => ?_⟩
      have hne : w ≠ t := fun e => ht (e ▸ hw)
      simpa [writeBit, Function.update_of_ne hne] using ih'.2.2 w hw
    | measureX t c0 c1 =>
      have ht : ¬ S t := fun hs => by have := h1 t hs; simp [instrHas] at this
      have hc0 : ∀ w, corrHas w c0 = true → ¬ S w := fun w hcw hs => by
        have := h1 w hs; simp [instrHas, hcw] at this
      have hc1 : ∀ w, corrHas w c1 = true → ¬ S w := fun w hcw hs => by
        have := h1 w hs; simp [instrHas, hcw] at this
      have hwb : ∀ w, ¬ S w → writeBit s1.basis t false w = writeBit s2.basis t false w := by
        intro w hw; by_cases hwt : w = t
        · subst hwt; simp [writeBit]
        · simp [writeBit, Function.update_of_ne hwt, hag w hw]
      have hcp : corrParity (if m.headD false then c1 else c0) (writeBit s1.basis t false) =
                 corrParity (if m.headD false then c1 else c0) (writeBit s2.basis t false) := by
        cases m.headD false
        · exact corrParity_congr (fun w hcw => hwb w (hc0 w hcw))
        · exact corrParity_congr (fun w hcw => hwb w (hc1 w hcw))
      have hph' : (measureAndCorrect t c0 c1 (m.headD false) s1).phase =
                  (measureAndCorrect t c0 c1 (m.headD false) s2).phase := by
        simp only [measureAndCorrect, correct_eq, hph, hag t ht, hcp]
      have ih' := ih hp m.tail hph' (fun w hw => by
        simp only [measureAndCorrect, correct_eq]; exact hwb w hw)
      simp only [run]
      refine ⟨ih'.1, ih'.2.1, fun w hw => ?_⟩
      have hne : w ≠ t := fun e => ht (e ▸ hw)
      have hres := ih'.2.2 w hw
      simpa only [measureAndCorrect, correct_eq, writeBit, Function.update_of_ne hne] using hres

/-- Clean-ancilla extraction from a subsequent `CCX a b w; body; MX w [] [CZ a b]` witness! -/
theorem zero_of_cleanPair_after {mid body tail : Program} {a b w : Wire} {s : State}
    (hpc : PhaseConst (mid ++ [.CCX a b w] ++ body ++ [.measureX w [] [.CZ a b]] ++ tail) s)
    (hmid : noWrite w mid = true)
    (hba : noWrite a body = true) (hbb : noWrite b body = true) (hbw : noWrite w body = true)
    (haw : a ≠ w) (hbw_ne : b ≠ w) :
    s.basis w = false := by
  have h1 : PhaseConst ([.CCX a b w] ++ (body ++ (.measureX w [] [.CZ a b] :: tail)))
      (run mid [] s) := by
    have hpc' : PhaseConst (mid ++ ([.CCX a b w] ++ (body ++ (.measureX w [] [.CZ a b] :: tail)))) s := by
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using hpc
    exact phaseConst_append_right hpc' []
  have h2 : PhaseConst (body ++ (.measureX w [] [.CZ a b] :: tail))
      (run [.CCX a b w] [] (run mid [] s)) := phaseConst_append_right h1 []
  have h3 : PhaseConst (.measureX w [] [.CZ a b] :: tail)
      (run body [] (run [.CCX a b w] [] (run mid [] s))) := phaseConst_append_right h2 []
  have hmx := phaseConst_mx_head h3
  set t0 := run mid [] s
  have ht0w : t0.basis w = s.basis w := run_preserves_of_noWrite hmid [] s
  set t1 := run [.CCX a b w] [] t0
  set t2 := run body [] t1
  have ht2a : t2.basis a = t0.basis a := by
    rw [run_preserves_of_noWrite hba]; simp [t1, run, writeBit, Function.update_of_ne haw]
  have ht2b : t2.basis b = t0.basis b := by
    rw [run_preserves_of_noWrite hbb]; simp [t1, run, writeBit, Function.update_of_ne hbw_ne]
  have ht2w : t2.basis w = (t0.basis w ^^ (t0.basis a && t0.basis b)) := by
    rw [run_preserves_of_noWrite hbw]; simp [t1, run, writeBit]
  simp only [corrParity, Bool.xor_false, writeBit, Function.update_of_ne haw,
    Function.update_of_ne hbw_ne] at hmx
  rw [ht2w, ht2a, ht2b, ht0w] at hmx
  cases hsw : s.basis w <;> cases hta : t0.basis a <;> cases htb : t0.basis b <;>
    simp_all

def uChainMake (uPrev : Wire) : List (Wire × Wire) → Program
  | [] => []
  | (b, uNext) :: rest => .CCX uPrev b uNext :: uChainMake uNext rest

/-- Unwind + two-CZ erasure (with `sel` already flipped to `!s_sel`!).
    Each step: `pop(uPrev, b, uNext); CX sel b; MX b [] [Z uPrev, CZ L a, CZ sel uPrev]`. -/
def uChainUnwind (sel L : Wire) (uPrev : Wire) : List (Wire × Wire × Wire) → Program
  | [] => []
  | (a, b, uNext) :: rest =>
      uChainUnwind sel L uNext rest ++
      [.measureX uNext [] [.CZ uPrev b],
       .CX sel b,
       .measureX b [] [.Z uPrev, .CZ L a, .CZ sel uPrev]]

/-- Expected chain values along `triples`: given current `uVal` and original `s_sel`,
    each `b_orig` is `(L_out && a_val) ^^ (s_sel && uVal)` and `b_curr = b_orig ^^ !s_sel`. -/
def uChainInv (s_sel L_out : Bool) (uVal : Bool) (st : BasisState) :
    List (Wire × Wire × Wire) → Prop
  | [] => True
  | (a, b, uNext) :: rest =>
      st uNext = false ∧
      st b = (((L_out && st a) ^^ (s_sel && uVal)) ^^ !s_sel) ∧
      uChainInv s_sel L_out (uVal && st b) st rest

/-- Top value at the end of `uChainMake`. -/
def uChainTop (uVal : Bool) (st : BasisState) : List (Wire × Wire × Wire) → Bool
  | [] => uVal
  | (_, b, _) :: rest => uChainTop (uVal && st b) st rest

/-- Last wire of `uChainMake`. -/
def uChainLast (uPrev : Wire) : List (Wire × Wire × Wire) → Wire
  | [] => uPrev
  | (_, _, uNext) :: rest => uChainLast uNext rest

def tripleWires : List (Wire × Wire × Wire) → List Wire
  | [] => []
  | (a, b, u) :: rest => a :: b :: u :: tripleWires rest

def bWires : List (Wire × Wire × Wire) → List Wire
  | [] => []
  | (_, b, _) :: rest => b :: bWires rest

def uWires : List (Wire × Wire × Wire) → List Wire
  | [] => []
  | (_, _, u) :: rest => u :: uWires rest

theorem uChainMake_counts (uPrev : Wire) (ps : List (Wire × Wire)) :
    toffoliCount (uChainMake uPrev ps) = ps.length ∧
    measurementCount (uChainMake uPrev ps) = 0 ∧
    gateSlots (uChainMake uPrev ps) = ps.length := by
  induction ps generalizing uPrev with
  | nil => simp [uChainMake, toffoliCount, measurementCount, gateSlots]
  | cons p ps ih =>
    rcases p with ⟨b, u⟩
    obtain ⟨h1, h2, h3⟩ := ih u
    simp only [uChainMake, toffoliCount, measurementCount, gateSlots, List.map_cons, List.sum_cons,
      instructionSlots, List.length_cons] at h3 ⊢
    omega

theorem uChainUnwind_counts (sel L uPrev : Wire) (ts : List (Wire × Wire × Wire)) :
    toffoliCount (uChainUnwind sel L uPrev ts) = 0 ∧
    measurementCount (uChainUnwind sel L uPrev ts) = 2 * ts.length ∧
    gateSlots (uChainUnwind sel L uPrev ts) = 7 * ts.length := by
  induction ts generalizing uPrev with
  | nil => simp [uChainUnwind, toffoliCount, measurementCount, gateSlots]
  | cons t ts ih =>
    rcases t with ⟨a, b, u⟩
    obtain ⟨h1, h2, h3⟩ := ih u
    simp only [uChainUnwind, toffoliCount_append, measurementCount_append, gateSlots_append,
      List.length_cons, h1, h2, h3]
    have ht : toffoliCount [.measureX u [] [.CZ uPrev b], .CX sel b,
        .measureX b [] [.Z uPrev, .CZ L a, .CZ sel uPrev]] = 0 := rfl
    have hm : measurementCount [.measureX u [] [.CZ uPrev b], .CX sel b,
        .measureX b [] [.Z uPrev, .CZ L a, .CZ sel uPrev]] = 2 := rfl
    have hs : gateSlots [.measureX u [] [.CZ uPrev b], .CX sel b,
        .measureX b [] [.Z uPrev, .CZ L a, .CZ sel uPrev]] = 7 := rfl
    omega

theorem uChainTop_congr {v : Bool} {b1 b2 : BasisState} {ts : List (Wire × Wire × Wire)}
    (h : ∀ w ∈ bWires ts, b1 w = b2 w) : uChainTop v b1 ts = uChainTop v b2 ts := by
  induction ts generalizing v with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨_, b, _⟩
    simp only [uChainTop]
    rw [h b (by simp [bWires])]
    exact ih (fun w hw => h w (by simp [bWires, hw]))

theorem mem_tripleWires_of_bWires {w : Wire} {ts : List (Wire × Wire × Wire)}
    (h : w ∈ bWires ts) : w ∈ tripleWires ts := by
  induction ts with
  | nil => simp [bWires] at h
  | cons x xs ih =>
    rcases x with ⟨a, b, u⟩
    simp only [bWires, List.mem_cons] at h
    rcases h with rfl | h
    · simp [tripleWires]
    · simp [tripleWires, ih h]

theorem mem_tripleWires_of_uWires {w : Wire} {ts : List (Wire × Wire × Wire)}
    (h : w ∈ uWires ts) : w ∈ tripleWires ts := by
  induction ts with
  | nil => simp [uWires] at h
  | cons x xs ih =>
    rcases x with ⟨a, b, u⟩
    simp only [uWires, List.mem_cons] at h
    rcases h with rfl | h
    · simp [tripleWires]
    · simp [tripleWires, ih h]

def postMid (L : Wire) (L_out : Bool) (exZero : Option Wire) (b : BasisState) : BasisState :=
  match exZero with
  | none => writeBit b L L_out
  | some z => writeBit (writeBit b L L_out) z false

/-- THE CORE UNIFIED ERASE CHAIN THEOREM (pure induction, complete proof!). -/
theorem uChain_spec (sel L uPrev : Wire) (ts : List (Wire × Wire × Wire))
    (mid : Program) (s_sel L_out : Bool) (exZero : Option Wire)
    (hnd : (sel :: L :: uPrev :: tripleWires ts).Nodup)
    (hex : ∀ z, exZero = some z → z ∉ sel :: L :: uPrev :: tripleWires ts) :
    ∀ (s : State) (m : List Bool),
      s.basis sel = !s_sel →
      uChainInv s_sel L_out (s.basis uPrev) s.basis ts →
      (∀ st : State, ∀ mm : List Bool,
        st.basis (uChainLast uPrev ts) = uChainTop (s.basis uPrev) s.basis ts →
        (∀ w, w ∉ uWires ts → st.basis w = s.basis w) →
        run mid mm st = ⟨st.phase, postMid L L_out exZero st.basis⟩) →
      let out := run (uChainMake uPrev (ts.map fun (_, b, u) => (b, u)) ++ mid ++
                      uChainUnwind sel L uPrev ts) m s
      out.phase = s.phase ∧
      out.basis L = L_out ∧
      (∀ z, exZero = some z → out.basis z = false) ∧
      (∀ w ∈ bWires ts, out.basis w = false) ∧
      (∀ w ∈ uWires ts, out.basis w = false) ∧
      (∀ w, w ≠ L → exZero ≠ some w → w ∉ bWires ts → w ∉ uWires ts → out.basis w = s.basis w) := by
  induction ts generalizing uPrev with
  | nil =>
    intro s m _ _ hmid
    simp only [uChainMake, uChainUnwind, List.map_nil, List.nil_append, List.append_nil,
      bWires, uWires, List.not_mem_nil, false_implies, implies_true]
    simp only [uChainLast, uChainTop] at hmid
    rw [hmid s m rfl (fun _ _ => rfl)]
    cases exZero with
    | none =>
      refine ⟨rfl, by simp [postMid, writeBit], by simp, trivial, trivial, fun w hw _ _ _ => by simp [postMid, writeBit, Function.update_of_ne hw]⟩
    | some z =>
      have hzL : L ≠ z := fun e => hex z rfl (by simp [e])
      refine ⟨rfl, by simp [postMid, writeBit, Function.update_of_ne hzL],
        fun z' hz' => by cases hz'; simp [postMid, writeBit], trivial, trivial,
        fun w hwL hwz _ _ => by
          have hne : w ≠ z := fun e => hwz (by simp [e])
          simp [postMid, writeBit, Function.update_of_ne hne, Function.update_of_ne hwL]⟩
  | cons t rest ih =>
    rcases t with ⟨a, b, u⟩
    intro s m hsel hinv hmid
    rcases hinv with ⟨hu0, hb_eq, hrest⟩
    have hex_copy := hex
    simp only [tripleWires, List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases hnd with ⟨⟨hselL, hselP, hselA, hselB, hselU, hselR⟩,
                     ⟨hLP, hLA, hLB, hLU, hLR⟩,
                     ⟨hPA, hPB, hPU, hPR⟩,
                     ⟨hAB, hAU, hAR⟩,
                     ⟨hBU, hBR⟩,
                     ⟨hUR, hndR⟩⟩
    have hnd_rest : (sel :: L :: u :: tripleWires rest).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hselL, hselU, hselR⟩, ⟨hLU, hLR⟩, ⟨hUR, hndR⟩⟩
    have hex_rest : ∀ z, exZero = some z → z ∉ sel :: L :: u :: tripleWires rest := fun z hz hm => by
      have h := hex_copy z hz
      simp only [tripleWires, List.mem_cons, not_or] at h hm
      tauto
    set uVal := s.basis uPrev && s.basis b
    set s1 : State := ⟨s.phase, writeBit s.basis u uVal⟩
    have hs1_u : s1.basis u = uVal := by simp [s1, writeBit]
    have hs1_sel : s1.basis sel = !s_sel := by
      simp [s1, writeBit, Function.update_of_ne hselU, hsel]
    have hrest_s1 : uChainInv s_sel L_out (s1.basis u) s1.basis rest := by
      rw [hs1_u]
      suffices ∀ (v : Bool) (l : List (Wire × Wire × Wire)),
          u ∉ tripleWires l → uChainInv s_sel L_out v s.basis l →
          uChainInv s_sel L_out v s1.basis l from this uVal rest hUR hrest
      intro v l hu_nl hl
      induction l generalizing v with
      | nil => trivial
      | cons x xs ihx =>
        rcases x with ⟨a', b', u'⟩
        simp only [tripleWires, List.mem_cons, not_or] at hu_nl
        rcases hl with ⟨h1, h2, h3⟩
        have eA : s1.basis a' = s.basis a' := by simp [s1, writeBit, Function.update_of_ne (Ne.symm hu_nl.1)]
        have eB : s1.basis b' = s.basis b' := by simp [s1, writeBit, Function.update_of_ne (Ne.symm hu_nl.2.1)]
        have eU : s1.basis u' = s.basis u' := by simp [s1, writeBit, Function.update_of_ne (Ne.symm hu_nl.2.2.1)]
        exact ⟨eU.trans h1, by rw [eB, eA]; exact h2, by rw [eB]; exact ihx _ hu_nl.2.2.2 h3⟩
    have htop_eq : uChainTop (s1.basis u) s1.basis rest = uChainTop (s.basis uPrev) s.basis ((a, b, u) :: rest) := by
      simp only [uChainTop, hs1_u, uVal]
      exact uChainTop_congr (fun w hw => by
        have hwu : w ≠ u := fun e => hUR (e ▸ mem_tripleWires_of_bWires hw)
        simp [s1, writeBit, Function.update_of_ne hwu])
    have hmid_rest : ∀ st : State, ∀ mm : List Bool,
        st.basis (uChainLast u rest) = uChainTop (s1.basis u) s1.basis rest →
        (∀ w, w ∉ uWires rest → st.basis w = s1.basis w) →
        run mid mm st = ⟨st.phase, postMid L L_out exZero st.basis⟩ := by
      intro st mm ht hst
      refine hmid st mm (ht.trans htop_eq) (fun w hw => ?_)
      simp only [uWires, List.mem_cons, not_or] at hw
      rw [hst w hw.2]; simp [s1, writeBit, Function.update_of_ne hw.1]
    set inner := uChainMake u (rest.map fun (_, b', u') => (b', u')) ++ mid ++ uChainUnwind sel L u rest
    set tail3 : Program := [.measureX u [] [.CZ uPrev b], .CX sel b,
                            .measureX b [] [.Z uPrev, .CZ L a, .CZ sel uPrev]]
    have hprog : uChainMake uPrev (((a, b, u) :: rest).map fun (_, b', u') => (b', u')) ++ mid ++
                 uChainUnwind sel L uPrev ((a, b, u) :: rest) =
                 .CCX uPrev b u :: (inner ++ tail3) := by
      simp only [List.map_cons, uChainMake, uChainUnwind, inner, tail3, List.cons_append, List.append_assoc]
    dsimp only
    rw [hprog, run]
    have hs1_eq : (⟨s.phase, writeBit s.basis u (s.basis u ^^ (s.basis uPrev && s.basis b))⟩ : State) = s1 := by
      simp [s1, uVal, hu0]
    rw [hs1_eq, run_append]
    set s2 := run inner (m.take (measurementCount inner)) s1
    have ihRes := ih u hnd_rest hex_rest s1 (m.take (measurementCount inner)) hs1_sel hrest_s1 hmid_rest
    change s2.phase = s1.phase ∧ s2.basis L = L_out ∧
      (∀ z, exZero = some z → s2.basis z = false) ∧
      (∀ w ∈ bWires rest, s2.basis w = false) ∧ (∀ w ∈ uWires rest, s2.basis w = false) ∧
      (∀ w, w ≠ L → exZero ≠ some w → w ∉ bWires rest → w ∉ uWires rest → s2.basis w = s1.basis w) at ihRes
    obtain ⟨hph2, hL2, hex2, hb2, hu2, hot2⟩ := ihRes
    have hnotb (w : Wire) (hw : w ∉ tripleWires rest) : w ∉ bWires rest := fun h => hw (mem_tripleWires_of_bWires h)
    have hnotu (w : Wire) (hw : w ∉ tripleWires rest) : w ∉ uWires rest := fun h => hw (mem_tripleWires_of_uWires h)
    have hnex (w : Wire) (hw : w ∈ sel :: L :: uPrev :: tripleWires ((a, b, u) :: rest)) : exZero ≠ some w :=
      fun e => hex_copy w e hw
    have hs2_u : s2.basis u = uVal :=
      (hot2 u (Ne.symm hLU) (hnex u (by simp [tripleWires])) (hnotb u hUR) (hnotu u hUR)).trans hs1_u
    have hs2_P : s2.basis uPrev = s.basis uPrev :=
      (hot2 uPrev (Ne.symm hLP) (hnex uPrev (by simp [tripleWires])) (hnotb uPrev hPR) (hnotu uPrev hPR)).trans
        (by simp [s1, writeBit, Function.update_of_ne hPU])
    have hs2_b : s2.basis b = s.basis b :=
      (hot2 b (Ne.symm hLB) (hnex b (by simp [tripleWires])) (hnotb b hBR) (hnotu b hBR)).trans
        (by simp [s1, writeBit, Function.update_of_ne hBU])
    have hs2_sel : s2.basis sel = !s_sel :=
      (hot2 sel hselL (hnex sel (by simp [tripleWires])) (hnotb sel hselR) (hnotu sel hselR)).trans hs1_sel
    have hs2_a : s2.basis a = s.basis a :=
      (hot2 a (Ne.symm hLA) (hnex a (by simp [tripleWires])) (hnotb a hAR) (hnotu a hAR)).trans
        (by simp [s1, writeBit, Function.update_of_ne hAU])
    set m2 := m.drop (measurementCount inner)
    have hchk1 : s2.basis u = (s2.basis uPrev && s2.basis b) := by rw [hs2_u, hs2_P, hs2_b]
    set s3 : State := ⟨s2.phase, writeBit s2.basis u false⟩
    have hstep1 : measureAndCorrect u [] [.CZ uPrev b] (m2.headD false) s2 = s3 := by
      simp only [measureAndCorrect, correct_eq, s3]
      cases m2.headD false
      · simp [corrParity]
      · simp only [Bool.true_and, ↓reduceIte, corrParity, Bool.xor_false, writeBit,
          Function.update_of_ne hPU, Function.update_of_ne hBU, hchk1]
        congr 1; cases (s2.basis uPrev && s2.basis b) <;> cases s2.phase <;> rfl
    set b_orig := s.basis b ^^ !s_sel
    set s4 : State := ⟨s2.phase, writeBit s3.basis b b_orig⟩
    have hs3_b : s3.basis b = s.basis b := by simp [s3, writeBit, Function.update_of_ne hBU, hs2_b]
    have hs3_sel : s3.basis sel = !s_sel := by simp [s3, writeBit, Function.update_of_ne hselU, hs2_sel]
    have hchk2 : b_orig = (s.basis uPrev ^^ ((L_out && s.basis a) ^^ (!s_sel && s.basis uPrev))) := by
      simp only [b_orig, hb_eq]
      cases s_sel <;> cases L_out <;> cases s.basis a <;> cases s.basis uPrev <;> rfl
    set s5 : State := ⟨s2.phase, writeBit s4.basis b false⟩
    have htail : run tail3 m2 s2 = s5 := by
      simp only [tail3, run, hstep1, hs3_b, hs3_sel]
      have hst4 : (⟨s3.phase, writeBit s3.basis b (s.basis b ^^ !s_sel)⟩ : State) = s4 := rfl
      rw [hst4]
      simp only [measureAndCorrect, correct_eq, s5]
      cases m2.tail.headD false
      · simp [corrParity, s4]
      · simp only [Bool.true_and, ↓reduceIte, corrParity, Bool.xor_false, s4, s3, writeBit,
          Function.update_self, Function.update_of_ne hPB, Function.update_of_ne hPU,
          Function.update_of_ne hLB, Function.update_of_ne hLU,
          Function.update_of_ne hAB, Function.update_of_ne hAU,
          Function.update_of_ne hselB, Function.update_of_ne hselU,
          hs2_P, hL2, hs2_a, hs2_sel, hchk2]
        congr 1
        cases s2.phase <;> cases (s.basis uPrev ^^ ((L_out && s.basis a) ^^ (!s_sel && s.basis uPrev))) <;> rfl
    rw [htail]
    refine ⟨hph2, ?_, ?_, ?_, ?_, ?_⟩
    · simp [s5, s4, s3, writeBit, Function.update_of_ne hLB, Function.update_of_ne hLU, hL2]
    · intro z hz
      have hzb : z ≠ b := fun e => hex_copy z hz (by simp [tripleWires, e])
      have hzu : z ≠ u := fun e => hex_copy z hz (by simp [tripleWires, e])
      simp [s5, s4, s3, writeBit, Function.update_of_ne hzb, Function.update_of_ne hzu, hex2 z hz]
    · intro w hw
      simp only [bWires, List.mem_cons] at hw
      rcases hw with rfl | hw
      · simp [s5, writeBit]
      · have hwb : w ≠ b := fun e => hBR (e ▸ mem_tripleWires_of_bWires hw)
        have hwu : w ≠ u := fun e => hUR (e ▸ mem_tripleWires_of_bWires hw)
        simp [s5, s4, s3, writeBit, Function.update_of_ne hwb, Function.update_of_ne hwu, hb2 w hw]
    · intro w hw
      simp only [uWires, List.mem_cons] at hw
      rcases hw with rfl | hw
      · simp [s5, s4, s3, writeBit, Function.update_of_ne (Ne.symm hBU)]
      · have hwb : w ≠ b := fun e => hBR (e ▸ mem_tripleWires_of_uWires hw)
        have hwu : w ≠ u := fun e => hUR (e ▸ mem_tripleWires_of_uWires hw)
        simp [s5, s4, s3, writeBit, Function.update_of_ne hwb, Function.update_of_ne hwu, hu2 w hw]
    · intro w hwL hwz hwb hwu
      simp only [bWires, uWires, List.mem_cons, not_or] at hwb hwu
      simp only [s5, s4, s3, writeBit, Function.update_of_ne hwb.1, Function.update_of_ne hwu.1]
      rw [hot2 w hwL hwz hwb.2 hwu.2]
      simp [s1, writeBit, Function.update_of_ne hwu.1]

/-! ## Section 4: `orig` Chain PhaseConst Extractors (`makePopChain`, `origAddErase`, `origLowErase`) -/

def xsProg : List Wire → Program
  | [] => []
  | w :: ws => .X w :: xsProg ws

def cxFromProg (c : Wire) : List Wire → Program
  | [] => []
  | w :: ws => .CX c w :: cxFromProg c ws

theorem run_xsProg (ws : List Wire) (hnd : ws.Nodup) (m : List Bool) (s : State) :
    (run (xsProg ws) m s).phase = s.phase ∧
    (∀ w ∈ ws, (run (xsProg ws) m s).basis w = !s.basis w) ∧
    (∀ w, w ∉ ws → (run (xsProg ws) m s).basis w = s.basis w) := by
  induction ws generalizing s with
  | nil => exact ⟨rfl, fun _ h => absurd h (List.not_mem_nil), fun _ _ => rfl⟩
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    simp only [xsProg, run]
    obtain ⟨hph, hin, hout⟩ := ih hnd.2 ⟨s.phase, writeBit s.basis x (!s.basis x)⟩
    refine ⟨hph, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · rw [hout w hnd.1]; simp [writeBit]
      · rw [hin w hw]; have hwx : w ≠ x := fun e => hnd.1 (e ▸ hw)
        simp [writeBit, Function.update_of_ne hwx]
    · intro w hw
      simp only [List.mem_cons, not_or] at hw
      rw [hout w hw.2]; simp [writeBit, Function.update_of_ne hw.1]

theorem run_cxFromProg (c : Wire) (ws : List Wire) (hc : c ∉ ws) (hnd : ws.Nodup)
    (m : List Bool) (s : State) :
    (run (cxFromProg c ws) m s).phase = s.phase ∧
    (∀ w ∈ ws, (run (cxFromProg c ws) m s).basis w = (s.basis w ^^ s.basis c)) ∧
    (∀ w, w ∉ ws → (run (cxFromProg c ws) m s).basis w = s.basis w) := by
  induction ws generalizing s with
  | nil => exact ⟨rfl, fun _ h => absurd h (List.not_mem_nil), fun _ _ => rfl⟩
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at hc
    simp only [List.nodup_cons] at hnd
    simp only [cxFromProg, run]
    obtain ⟨hph, hin, hout⟩ := ih hc.2 hnd.2 ⟨s.phase, writeBit s.basis x (s.basis x ^^ s.basis c)⟩
    refine ⟨hph, ?_, ?_⟩
    · intro w hw
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw
      · rw [hout w hnd.1]; simp [writeBit]
      · rw [hin w hw]; have hwx : w ≠ x := fun e => hnd.1 (e ▸ hw)
        simp [writeBit, Function.update_of_ne hwx, Function.update_of_ne hc.1]
    · intro w hw
      simp only [List.mem_cons, not_or] at hw
      rw [hout w hw.2]; simp [writeBit, Function.update_of_ne hw.1]

/-- Reverse pop chain mirroring `uChainMake`. -/
def uChainPop (uPrev : Wire) : List (Wire × Wire) → Program
  | [] => []
  | (b, uNext) :: rest => uChainPop uNext rest ++ [.measureX uNext [] [.CZ uPrev b]]

def pairWires : List (Wire × Wire) → List Wire
  | [] => []
  | (b, u) :: rest => b :: u :: pairWires rest

def foldAnd (v : Bool) (st : BasisState) : List (Wire × Wire) → Bool
  | [] => v
  | (b, _) :: rest => foldAnd (v && st b) st rest

def pairLast (uPrev : Wire) : List (Wire × Wire) → Wire
  | [] => uPrev
  | (_, u) :: rest => pairLast u rest

theorem mem_pairWires_fst {b u : Wire} {ps : List (Wire × Wire)} (h : (b, u) ∈ ps) : b ∈ pairWires ps := by
  induction ps with
  | nil => simp at h
  | cons x xs ih =>
    rcases x with ⟨b', u'⟩; simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [pairWires]
    · simp [pairWires, ih h]

theorem mem_pairWires_snd {w : Wire} {ps : List (Wire × Wire)} (h : w ∈ ps.map Prod.snd) : w ∈ pairWires ps := by
  induction ps with
  | nil => simp at h
  | cons x xs ih =>
    rcases x with ⟨b', u'⟩; simp only [List.map_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp [pairWires]
    · simp [pairWires, ih h]

theorem foldAnd_congr {v : Bool} {b1 b2 : BasisState} {ps : List (Wire × Wire)}
    (h : ∀ w ∈ pairWires ps, b1 w = b2 w) : foldAnd v b1 ps = foldAnd v b2 ps := by
  induction ps generalizing v with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨b, u⟩
    simp only [foldAnd]
    rw [h b (by simp [pairWires])]
    exact ih (fun w hw => h w (by simp [pairWires, hw]))

/-- Parametric extractor for `uChainMake uPrev ps ++ mid ++ uChainPop uPrev ps`:
    from `PhaseConst` alone, EVERY ancilla `u` in `ps` starts at `false`, `mid` sees
    `pairLast uPrev ps = foldAnd (s.basis uPrev) s.basis ps`, and the final state matches
    `mid`'s effect on all wires outside `ps.map Prod.snd`! -/
theorem makePopChain_phaseConst (uPrev : Wire) (ps : List (Wire × Wire)) (mid : Program)
    (hnd : (uPrev :: pairWires ps).Nodup)
    (hmid_nw : ∀ w ∈ uPrev :: pairWires ps, noWrite w mid = true) :
    ∀ s : State,
      PhaseConst (uChainMake uPrev ps ++ mid ++ uChainPop uPrev ps) s →
      (∀ u ∈ ps.map Prod.snd, s.basis u = false) ∧
      (∃ sMid : State,
        sMid.phase = s.phase ∧
        sMid.basis (pairLast uPrev ps) = foldAnd (s.basis uPrev) s.basis ps ∧
        (∀ w, w ∉ ps.map Prod.snd → sMid.basis w = s.basis w) ∧
        PhaseConst mid sMid ∧
        (∀ w, w ∉ ps.map Prod.snd →
          (run (uChainMake uPrev ps ++ mid ++ uChainPop uPrev ps) [] s).basis w =
          (run mid [] sMid).basis w) ∧
        (∀ u ∈ ps.map Prod.snd,
          (run (uChainMake uPrev ps ++ mid ++ uChainPop uPrev ps) [] s).basis u = false)) := by
  induction ps generalizing uPrev with
  | nil =>
    intro s hpc
    simp only [uChainMake, uChainPop, List.nil_append, List.append_nil, List.map_nil,
      List.not_mem_nil, false_implies, implies_true, pairLast, foldAnd, true_and] at hpc ⊢
    exact ⟨s, rfl, rfl, fun _ _ => rfl, hpc, fun _ _ => rfl, trivial⟩
  | cons p rest ih =>
    rcases p with ⟨b, u⟩
    intro s hpc
    simp only [pairWires, List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases hnd with ⟨⟨hPb, hPu, hPR⟩, ⟨hbu, hbR⟩, ⟨huR, hndR⟩⟩
    have hnd_rest : (u :: pairWires rest).Nodup := List.nodup_cons.mpr ⟨huR, hndR⟩
    have hnw_rest : ∀ w ∈ u :: pairWires rest, noWrite w mid = true := fun w hw => by
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact hmid_nw w (by simp [pairWires])
      · exact hmid_nw w (by simp [pairWires, hw'])
    set inner := uChainMake u rest ++ mid ++ uChainPop u rest
    have hprog : uChainMake uPrev ((b, u) :: rest) ++ mid ++ uChainPop uPrev ((b, u) :: rest) =
        .CCX uPrev b u :: (inner ++ [.measureX u [] [.CZ uPrev b]]) := by
      simp only [uChainMake, uChainPop, inner, List.cons_append, List.append_assoc]
    rw [hprog] at hpc ⊢
    set s1 : State := ⟨s.phase, writeBit s.basis u (s.basis u ^^ (s.basis uPrev && s.basis b))⟩
    have hpc_s1 : PhaseConst (inner ++ [.measureX u [] [.CZ uPrev b]]) s1 := hpc
    have hpc_inner : PhaseConst inner s1 := phaseConst_append_left hpc_s1
    have hpc_mx : PhaseConst [.measureX u [] [.CZ uPrev b]] (run inner [] s1) :=
      phaseConst_append_right hpc_s1 []
    have hmx := phaseConst_mx_head hpc_mx
    obtain ⟨hrest0, sMid, hphMid, hlastMid, hagMid, hpcMid, houtMid, huMid⟩ := ih u hnd_rest hnw_rest s1 hpc_inner
    have hnotu : u ∉ rest.map Prod.snd := fun h => huR (mem_pairWires_snd h)
    have hnotP : uPrev ∉ rest.map Prod.snd := fun h => hPR (mem_pairWires_snd h)
    have hnotb : b ∉ rest.map Prod.snd := fun h => hbR (mem_pairWires_snd h)
    have hr_u : (run inner [] s1).basis u = s1.basis u := by
      rw [houtMid u hnotu, run_preserves_of_noWrite (hmid_nw u (by simp [pairWires])), hagMid u hnotu]
    have hr_P : (run inner [] s1).basis uPrev = s.basis uPrev := by
      rw [houtMid uPrev hnotP, run_preserves_of_noWrite (hmid_nw uPrev (by simp [pairWires])), hagMid uPrev hnotP]
      simp [s1, writeBit, Function.update_of_ne hPu]
    have hr_b : (run inner [] s1).basis b = s.basis b := by
      rw [houtMid b hnotb, run_preserves_of_noWrite (hmid_nw b (by simp [pairWires])), hagMid b hnotb]
      simp [s1, writeBit, Function.update_of_ne hbu]
    simp only [corrParity, Bool.xor_false, writeBit, Function.update_of_ne hPu, Function.update_of_ne hbu] at hmx
    rw [hr_u, hr_P, hr_b] at hmx
    have hu_zero : s.basis u = false := by
      simp only [s1, writeBit, Function.update_self] at hmx
      cases hsu : s.basis u <;> cases h1 : (s.basis uPrev && s.basis b) <;>
        simp only [hsu, h1, Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false] at hmx ⊢ <;>
        first | rfl | exact Bool.noConfusion hmx
    have hs1_u : s1.basis u = (s.basis uPrev && s.basis b) := by
      simp [s1, writeBit, hu_zero]
    have hall0 : ∀ q ∈ ((b, u) :: rest).map Prod.snd, s.basis q = false := by
      intro q hq; simp only [List.map_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact hu_zero
      · have hqu : q ≠ u := fun e => hnotu (e ▸ hq)
        have h1 := hrest0 q hq; simp only [s1, writeBit, Function.update_of_ne hqu] at h1; exact h1
    have hlast_eq : foldAnd (s1.basis u) s1.basis rest = foldAnd (s.basis uPrev) s.basis ((b, u) :: rest) := by
      simp only [foldAnd, hs1_u]
      exact foldAnd_congr (fun w hw => by
        have hwu : w ≠ u := fun e => huR (e ▸ hw)
        simp [s1, writeBit, Function.update_of_ne hwu])
    have hag_full : ∀ w, w ∉ ((b, u) :: rest).map Prod.snd → sMid.basis w = s.basis w := by
      intro w hw; simp only [List.map_cons, List.mem_cons, not_or] at hw
      rw [hagMid w hw.2]; simp [s1, writeBit, Function.update_of_ne hw.1]
    have hout_full : ∀ w, w ∉ ((b, u) :: rest).map Prod.snd →
        (run (.CCX uPrev b u :: (inner ++ [.measureX u [] [.CZ uPrev b]])) [] s).basis w =
        (run mid [] sMid).basis w := by
      intro w hw; simp only [List.map_cons, List.mem_cons, not_or] at hw
      simp only [run, run_append, List.take_nil, List.drop_nil, measureAndCorrect, correct_eq]
      change (writeBit (run inner [] s1).basis u false) w = _
      rw [writeBit, Function.update_of_ne hw.1, houtMid w hw.2]
    have hu_full : ∀ q ∈ ((b, u) :: rest).map Prod.snd,
        (run (.CCX uPrev b u :: (inner ++ [.measureX u [] [.CZ uPrev b]])) [] s).basis q = false := by
      intro q hq; simp only [List.map_cons, List.mem_cons] at hq
      simp only [run, run_append, List.take_nil, List.drop_nil, measureAndCorrect, correct_eq]
      change (writeBit (run inner [] s1).basis u false) q = false
      rcases hq with rfl | hq
      · simp [writeBit]
      · have hqu : q ≠ u := fun e => hnotu (e ▸ hq)
        rw [writeBit, Function.update_of_ne hqu]; exact huMid q hq
    exact ⟨hall0, ⟨sMid, hphMid, hlastMid.trans hlast_eq, hag_full, hpcMid, hout_full, hu_full⟩⟩

/-! ### `origAddErase` (exact post-`readoutSwapAt` model of BOTH `fix2` mask+erase AND `portal` addG+erase!) -/

def origAddCore (L cPrev aP bP aL bL cL : Wire) : List (Wire × Wire × Wire) → Program
  | [] => [.CX cL bL, .measureX cL [] [],
           .measureX bL [] [.CZ bP cPrev, .CZ L aL],
           .CX cPrev bP]
  | (_, b, cNext) :: rest =>
      .CCX b cPrev cNext ::
      (origAddCore L cNext aP bP aL bL cL rest ++
       [.measureX cNext [] [.CZ b cPrev], .CX cPrev b])

def origAddErase (L c0 aP bP aL bL cL : Wire) (ts : List (Wire × Wire × Wire)) : Program :=
  origAddCore L c0 aP bP aL bL cL ts ++
  ((ts.map fun (a, b, _) => .measureX b [] [.CZ L a]) ++ [.measureX bP [] [.CZ L aP]])

def addOutRel (cVal : Bool) (st out : BasisState) (bP : Wire) : List (Wire × Wire × Wire) → Prop
  | [] => out bP = (st bP ^^ cVal)
  | (_, b, _) :: rest =>
      out b = (st b ^^ cVal) ∧ addOutRel (cVal && st b) st out bP rest

def addEraseInv (L_val : Bool) (cVal : Bool) (st : BasisState) (aP bP aL bL : Wire) :
    List (Wire × Wire × Wire) → Prop
  | [] =>
      st bP = ((L_val && st aP) ^^ cVal) ∧
      st bL = ((L_val && st aL) ^^ (cVal && st bP))
  | (a, b, cNext) :: rest =>
      st cNext = false ∧
      st b = ((L_val && st a) ^^ cVal) ∧
      addEraseInv L_val (cVal && st b) st aP bP aL bL rest

theorem origAddCore_phaseConst (L cPrev aP bP aL bL cL : Wire)
    (ts : List (Wire × Wire × Wire))
    (hnd : (L :: cPrev :: aP :: bP :: aL :: bL :: cL :: tripleWires ts).Nodup) :
    ∀ s : State,
      PhaseConst (origAddCore L cPrev aP bP aL bL cL ts) s →
      s.basis cL = false ∧
      (∀ w ∈ uWires ts, s.basis w = false) ∧
      (let out := run (origAddCore L cPrev aP bP aL bL cL ts) [] s
       let cTop := uChainTop (s.basis cPrev) s.basis ts
       s.basis bL = ((s.basis L && s.basis aL) ^^ (cTop && s.basis bP)) ∧
       addOutRel (s.basis cPrev) s.basis out.basis bP ts ∧
       out.basis cL = false ∧
       out.basis bL = false ∧
       (∀ w ∈ uWires ts, out.basis w = false) ∧
       (∀ w, w ≠ bL → w ≠ bP → w ≠ cL → w ∉ bWires ts → w ∉ uWires ts → out.basis w = s.basis w)) := by
  induction ts generalizing cPrev with
  | nil =>
    intro s hpc
    simp only [tripleWires, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases hnd with ⟨⟨hLP, hLaP, hLbP, hLaL, hLbL, hLcL⟩,
                     ⟨hPaP, hPbP, hPaL, hPbL, hPcL⟩,
                     ⟨haPbP, haPaL, haPbL, haPcL⟩,
                     ⟨hbPaL, hbPbL, hbPcL⟩,
                     ⟨haLbL, haLcL⟩,
                     ⟨hbLcL, _⟩⟩
    simp only [origAddCore] at hpc ⊢
    -- Step 1: CX cL bL; MX cL [] []
    set s1 : State := ⟨s.phase, writeBit s.basis bL (s.basis bL ^^ s.basis cL)⟩
    have hpc1 : PhaseConst [.measureX cL [] [], .measureX bL [] [.CZ bP cPrev, .CZ L aL], .CX cPrev bP] s1 := hpc
    have hmx1 := phaseConst_mx_head hpc1
    have hcL0 : s.basis cL = false := by
      simp only [corrParity, s1, writeBit, Function.update_of_ne (Ne.symm hbLcL)] at hmx1
      exact hmx1
    -- Step 2: MX bL [] [CZ bP cPrev, CZ L aL]
    have hpc2 : PhaseConst [.measureX bL [] [.CZ bP cPrev, .CZ L aL], .CX cPrev bP]
        (run [.measureX cL [] []] [] s1) := phaseConst_append_right (A := [.measureX cL [] []]) hpc1 []
    have hmx2 := phaseConst_mx_head hpc2
    simp only [run, measureAndCorrect, correct_eq, corrParity, Bool.xor_false, s1, writeBit,
      Function.update_self, Function.update_of_ne (Ne.symm hbLcL), Function.update_of_ne hbLcL,
      Function.update_of_ne hbPbL, Function.update_of_ne hbPcL, Function.update_of_ne hPbL,
      Function.update_of_ne hPcL, Function.update_of_ne hLbL, Function.update_of_ne hLcL,
      Function.update_of_ne haLbL, Function.update_of_ne haLcL, hcL0] at hmx2
    have hbL_eq : s.basis bL = ((s.basis L && s.basis aL) ^^ (s.basis cPrev && s.basis bP)) := by
      rw [hmx2]; cases s.basis L <;> cases s.basis aL <;> cases s.basis cPrev <;> cases s.basis bP <;> rfl
    refine ⟨hcL0, fun _ h => absurd h (List.not_mem_nil), ?_⟩
    dsimp only [uChainTop, addOutRel, bWires, uWires]
    have hout : (run [.CX cL bL, .measureX cL [] [], .measureX bL [] [.CZ bP cPrev, .CZ L aL], .CX cPrev bP] [] s).basis =
        writeBit (writeBit (writeBit (writeBit s.basis bL (s.basis bL ^^ s.basis cL)) cL false) bL false) bP
          (s.basis bP ^^ s.basis cPrev) := by
      simp [run, measureAndCorrect, correct_eq, writeBit, Function.update_of_ne hbPbL,
        Function.update_of_ne hbPcL, Function.update_of_ne hPbL, Function.update_of_ne hPcL]
    rw [hout]
    refine ⟨hbL_eq, by simp [writeBit],
      by simp [writeBit, Function.update_of_ne (Ne.symm hbPcL), Function.update_of_ne (Ne.symm hbLcL)],
      by simp [writeBit, Function.update_of_ne (Ne.symm hbPbL)],
      fun _ h => absurd h (List.not_mem_nil), ?_⟩
    intro w h1 h2 h3 _ _
    simp [writeBit, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  | cons t rest ih =>
    rcases t with ⟨a, b, cNext⟩
    intro s hpc
    simp only [tripleWires, List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases hnd with ⟨⟨hLP, hLaP, hLbP, hLaL, hLbL, hLcL, hLa, hLb, hLcN, hLR⟩,
                     ⟨hPaP, hPbP, hPaL, hPbL, hPcL, hPa, hPb, hPcN, hPR⟩,
                     ⟨haPbP, haPaL, haPbL, haPcL, haPa, haPb, haPcN, haPR⟩,
                     ⟨hbPaL, hbPbL, hbPcL, hbPa, hbPb, hbPcN, hbPR⟩,
                     ⟨haLbL, haLcL, haLa, haLb, haLcN, haLR⟩,
                     ⟨hbLcL, hbLa, hbLb, hbLcN, hbLR⟩,
                     ⟨hcLa, hcLb, hcLcN, hcLR⟩,
                     ⟨hab, hacN, haR⟩,
                     ⟨hbcN, hbR⟩,
                     ⟨hcNR, hndR⟩⟩
    have hnd_rest : (L :: cNext :: aP :: bP :: aL :: bL :: cL :: tripleWires rest).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hLcN, hLaP, hLbP, hLaL, hLbL, hLcL, hLR⟩,
             ⟨Ne.symm haPcN, Ne.symm hbPcN, Ne.symm haLcN, Ne.symm hbLcN, Ne.symm hcLcN, hcNR⟩,
             ⟨haPbP, haPaL, haPbL, haPcL, haPR⟩,
             ⟨hbPaL, hbPbL, hbPcL, hbPR⟩,
             ⟨haLbL, haLcL, haLR⟩,
             ⟨hbLcL, hbLR⟩,
             ⟨hcLR, hndR⟩⟩
    set inner := origAddCore L cNext aP bP aL bL cL rest
    have hprog : origAddCore L cPrev aP bP aL bL cL ((a, b, cNext) :: rest) =
        .CCX b cPrev cNext :: (inner ++ [.measureX cNext [] [.CZ b cPrev], .CX cPrev b]) := rfl
    rw [hprog] at hpc ⊢
    set s1 : State := ⟨s.phase, writeBit s.basis cNext (s.basis cNext ^^ (s.basis b && s.basis cPrev))⟩
    have hpc_s1 : PhaseConst (inner ++ [.measureX cNext [] [.CZ b cPrev], .CX cPrev b]) s1 := hpc
    have hpc_inner : PhaseConst inner s1 := phaseConst_append_left hpc_s1
    have hpc_tail : PhaseConst [.measureX cNext [] [.CZ b cPrev], .CX cPrev b] (run inner [] s1) :=
      phaseConst_append_right hpc_s1 []
    have hmx := phaseConst_mx_head hpc_tail
    obtain ⟨hcL0_s1, hu0_s1, hbL_s1, hrel_s1, hcLo, hbLo, huo, hoto⟩ := ih cNext hnd_rest s1 hpc_inner
    have hnotb (w : Wire) (hw : w ∉ tripleWires rest) : w ∉ bWires rest := fun h => hw (mem_tripleWires_of_bWires h)
    have hnotu (w : Wire) (hw : w ∉ tripleWires rest) : w ∉ uWires rest := fun h => hw (mem_tripleWires_of_uWires h)
    set s2 := run inner [] s1
    have hs2_cN : s2.basis cNext = s1.basis cNext :=
      hoto cNext (Ne.symm hbLcN) (Ne.symm hbPcN) (Ne.symm hcLcN) (hnotb cNext hcNR) (hnotu cNext hcNR)
    have hs2_b : s2.basis b = s.basis b :=
      (hoto b (Ne.symm hbLb) (Ne.symm hbPb) (Ne.symm hcLb) (hnotb b hbR) (hnotu b hbR)).trans
        (by simp [s1, writeBit, Function.update_of_ne hbcN])
    have hs2_P : s2.basis cPrev = s.basis cPrev :=
      (hoto cPrev hPbL hPbP hPcL (hnotb cPrev hPR) (hnotu cPrev hPR)).trans
        (by simp [s1, writeBit, Function.update_of_ne hPcN])
    simp only [corrParity, Bool.xor_false, writeBit, Function.update_of_ne hbcN, Function.update_of_ne hPcN] at hmx
    change s2.basis cNext = (s2.basis b && s2.basis cPrev) at hmx
    rw [hs2_cN, hs2_b, hs2_P] at hmx
    have hcN0 : s.basis cNext = false := by
      simp only [s1, writeBit, Function.update_self] at hmx
      cases hc : s.basis cNext <;> cases h1 : (s.basis b && s.basis cPrev) <;>
        simp only [hc, h1, Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false] at hmx ⊢ <;>
        first | rfl | exact Bool.noConfusion hmx
    have hs1_cN : s1.basis cNext = (s.basis cPrev && s.basis b) := by
      simp only [s1, writeBit, Function.update_self, hcN0, Bool.false_xor, Bool.and_comm]
    have hcL0 : s.basis cL = false := by
      simpa [s1, writeBit, Function.update_of_ne hcLcN] using hcL0_s1
    have hallu0 : ∀ w ∈ uWires ((a, b, cNext) :: rest), s.basis w = false := by
      intro w hw; simp only [uWires, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hcN0
      · have hwcN : w ≠ cNext := fun e => hcNR (e ▸ mem_tripleWires_of_uWires hw)
        simpa [s1, writeBit, Function.update_of_ne hwcN] using hu0_s1 w hw
    have htop_eq : uChainTop (s1.basis cNext) s1.basis rest = uChainTop (s.basis cPrev) s.basis ((a, b, cNext) :: rest) := by
      simp only [uChainTop, hs1_cN]
      exact uChainTop_congr (fun w hw => by
        have hwcN : w ≠ cNext := fun e => hcNR (e ▸ mem_tripleWires_of_bWires hw)
        simp [s1, writeBit, Function.update_of_ne hwcN])
    have hbL_eq : s.basis bL = ((s.basis L && s.basis aL) ^^ (uChainTop (s.basis cPrev) s.basis ((a, b, cNext) :: rest) && s.basis bP)) := by
      rw [← htop_eq]
      simpa [s1, writeBit, Function.update_of_ne hbLcN, Function.update_of_ne hLcN,
        Function.update_of_ne haLcN, Function.update_of_ne hbPcN] using hbL_s1
    refine ⟨hcL0, hallu0, ?_⟩
    dsimp only
    have hout_eq : (run (.CCX b cPrev cNext :: (inner ++ [.measureX cNext [] [.CZ b cPrev], .CX cPrev b])) [] s).basis =
        writeBit (writeBit s2.basis cNext false) b (s.basis b ^^ s.basis cPrev) := by
      simp only [run, run_append, List.take_nil, List.drop_nil, measureAndCorrect, correct_eq]
      change writeBit (writeBit s2.basis cNext false) b
        (writeBit s2.basis cNext false b ^^ writeBit s2.basis cNext false cPrev) = _
      simp only [writeBit, Function.update_of_ne hbcN, Function.update_of_ne hPcN, hs2_b, hs2_P]
    rw [hout_eq]
    refine ⟨hbL_eq, ?_, ?_, ?_, ?_, ?_⟩
    · -- addOutRel
      simp only [addOutRel, writeBit, Function.update_self, true_and]
      have hrel' : addOutRel (s1.basis cNext) s1.basis s2.basis bP rest := hrel_s1
      rw [hs1_cN] at hrel'
      suffices ∀ (v : Bool) (l : List (Wire × Wire × Wire)),
          b ∉ tripleWires l → cNext ∉ tripleWires l →
          addOutRel v s1.basis s2.basis bP l →
          addOutRel v s.basis (writeBit (writeBit s2.basis cNext false) b (s.basis b ^^ s.basis cPrev)) bP l
        from this (s.basis cPrev && s.basis b) rest hbR hcNR hrel'
      intro v l hbl hcNl hl
      induction l generalizing v with
      | nil =>
        simp only [addOutRel] at hl ⊢
        simp only [s1, writeBit, Function.update_of_ne hbPb, Function.update_of_ne hbPcN] at hl ⊢
        exact hl
      | cons x xs ihx =>
        rcases x with ⟨a', b', u'⟩
        simp only [tripleWires, List.mem_cons, not_or] at hbl hcNl
        simp only [addOutRel] at hl ⊢
        have eb1 : s1.basis b' = s.basis b' := by simp [s1, writeBit, Function.update_of_ne (Ne.symm hcNl.2.1)]
        have eb2 : writeBit (writeBit s2.basis cNext false) b (s.basis b ^^ s.basis cPrev) b' = s2.basis b' := by
          simp [writeBit, Function.update_of_ne (Ne.symm hbl.2.1), Function.update_of_ne (Ne.symm hcNl.2.1)]
        rw [eb2, ← eb1]
        exact ⟨hl.1, ihx _ hbl.2.2.2 hcNl.2.2.2 hl.2⟩
    · simp [writeBit, Function.update_of_ne hcLb, Function.update_of_ne hcLcN, hcLo]
    · simp [writeBit, Function.update_of_ne hbLb, Function.update_of_ne hbLcN, hbLo]
    · intro w hw; simp only [uWires, List.mem_cons] at hw
      rcases hw with rfl | hw
      · simp [writeBit, Function.update_of_ne (Ne.symm hbcN)]
      · have hwb : w ≠ b := fun e => hbR (e ▸ mem_tripleWires_of_uWires hw)
        have hwcN : w ≠ cNext := fun e => hcNR (e ▸ mem_tripleWires_of_uWires hw)
        simp [writeBit, Function.update_of_ne hwb, Function.update_of_ne hwcN, huo w hw]
    · intro w h1 h2 h3 h4 h5
      simp only [bWires, uWires, List.mem_cons, not_or] at h4 h5
      simp only [writeBit, Function.update_of_ne h4.1, Function.update_of_ne h5.1]
      rw [hoto w h1 h2 h3 h4.2 h5.2]
      simp [s1, writeBit, Function.update_of_ne h5.1]

/-- Trailing `MX b [] [CZ L a]` list extractor! -/
def eraseList (L : Wire) : List (Wire × Wire) → Program
  | [] => []
  | (a, b) :: rest => .measureX b [] [.CZ L a] :: eraseList L rest

theorem eraseList_eq_map (L : Wire) (ab : List (Wire × Wire)) :
    eraseList L ab = ab.map (fun (a, b) => .measureX b [] [.CZ L a]) := by
  induction ab with
  | nil => rfl
  | cons p rest ih => rcases p with ⟨a, b⟩; simp [eraseList, ih]

theorem eraseList_phaseConst (L : Wire) (ab : List (Wire × Wire))
    (hnd : (L :: pairWires ab).Nodup) :
    ∀ s : State, PhaseConst (eraseList L ab) s →
      (∀ p ∈ ab, s.basis p.2 = (s.basis L && s.basis p.1)) ∧
      (∀ p ∈ ab, (run (eraseList L ab) [] s).basis p.2 = false) ∧
      (∀ w, w ∉ ab.map Prod.snd → (run (eraseList L ab) [] s).basis w = s.basis w) := by
  induction ab with
  | nil =>
    intro s _; exact ⟨fun _ h => absurd h (List.not_mem_nil), fun _ h => absurd h (List.not_mem_nil), fun _ _ => rfl⟩
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    intro s hpc
    simp only [pairWires, List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases hnd with ⟨⟨hLa, hLb, hLR⟩, ⟨hab, haR⟩, ⟨hbR, hndR⟩⟩
    have hnd_rest : (L :: pairWires rest).Nodup := List.nodup_cons.mpr ⟨hLR, hndR⟩
    simp only [eraseList] at hpc ⊢
    have hmx := phaseConst_mx_head hpc
    have hb_eq : s.basis b = (s.basis L && s.basis a) := by
      simpa [corrParity, writeBit, Function.update_of_ne hLb, Function.update_of_ne hab] using hmx
    set s1 : State := ⟨s.phase, writeBit s.basis b false⟩
    have hpc_rest : PhaseConst (eraseList L rest) s1 := by
      have h := phaseConst_append_right (A := [.measureX b [] [.CZ L a]]) (B := eraseList L rest) hpc []
      simpa [run, measureAndCorrect, correct_eq, corrParity, s1] using h
    obtain ⟨h1, h2, h3⟩ := ih hnd_rest s1 hpc_rest
    refine ⟨?_, ?_, ?_⟩
    · intro q hq; simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact hb_eq
      · have hq1 : q.1 ≠ b := fun e => hbR (e ▸ mem_pairWires_fst hq)
        have hq2 : q.2 ≠ b := fun e => hbR (e ▸ mem_pairWires_snd (List.mem_map_of_mem hq))
        simpa [s1, writeBit, Function.update_of_ne hq1, Function.update_of_ne hq2, Function.update_of_ne hLb] using h1 q hq
    · intro q hq; simp only [List.mem_cons] at hq
      simp only [run, measureAndCorrect, correct_eq, corrParity, Bool.false_and, Bool.xor_false,
        List.headD_nil, List.tail_nil, Bool.false_eq_true, ↓reduceIte]
      change (run (eraseList L rest) [] s1).basis q.2 = false
      rcases hq with rfl | hq
      · have hnb : b ∉ rest.map Prod.snd := fun h => hbR (mem_pairWires_snd h)
        rw [h3 b hnb]; simp [s1, writeBit]
      · exact h2 q hq
    · intro w hw; simp only [List.map_cons, List.mem_cons, not_or] at hw
      simp only [run, measureAndCorrect, correct_eq, corrParity, Bool.false_and, Bool.xor_false,
        List.headD_nil, List.tail_nil, Bool.false_eq_true, ↓reduceIte]
      change (run (eraseList L rest) [] s1).basis w = s.basis w
      rw [h3 w hw.2]; simp [s1, writeBit, Function.update_of_ne hw.1]

private theorem mem_tripleWires_of_a {a b u : Wire} {l : List (Wire × Wire × Wire)}
    (h : (a, b, u) ∈ l) : a ∈ tripleWires l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rcases x with ⟨a', b', u'⟩; simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · simp [tripleWires]
    · simp only [tripleWires, List.mem_cons]; right; right; right; exact ih h

private theorem not_mem_bWires_of_a {a b u : Wire} {l : List (Wire × Wire × Wire)}
    (hnd : (tripleWires l).Nodup) (h : (a, b, u) ∈ l) : a ∉ bWires l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rcases x with ⟨a', b', u'⟩
    simp only [tripleWires, List.nodup_cons, List.mem_cons, not_or] at hnd
    simp only [List.mem_cons, Prod.mk.injEq] at h
    simp only [bWires, List.mem_cons, not_or]
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact ⟨hnd.1.1, fun hm => hnd.1.2.2 (mem_tripleWires_of_bWires hm)⟩
    · exact ⟨fun e => hnd.2.1.2 (e ▸ mem_tripleWires_of_a h), ih hnd.2.2.2 h⟩

private theorem not_mem_uWires_of_a {a b u : Wire} {l : List (Wire × Wire × Wire)}
    (hnd : (tripleWires l).Nodup) (h : (a, b, u) ∈ l) : a ∉ uWires l := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
    rcases x with ⟨a', b', u'⟩
    simp only [tripleWires, List.nodup_cons, List.mem_cons, not_or] at hnd
    simp only [List.mem_cons, Prod.mk.injEq] at h
    simp only [uWires, List.mem_cons, not_or]
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · exact ⟨hnd.1.2.1, fun hm => hnd.1.2.2 (mem_tripleWires_of_uWires hm)⟩
    · exact ⟨fun e => hnd.2.2.1 (e ▸ mem_tripleWires_of_a h), ih hnd.2.2.2 h⟩

private theorem not_mem_bWires_of_u {w : Wire} {l : List (Wire × Wire × Wire)}
    (hnd : (tripleWires l).Nodup) (h : w ∈ uWires l) : w ∉ bWires l := by
  induction l with
  | nil => simp [uWires] at h
  | cons x xs ih =>
    rcases x with ⟨a', b', u'⟩
    simp only [tripleWires, List.nodup_cons, List.mem_cons, not_or] at hnd
    simp only [uWires, bWires, List.mem_cons, not_or] at h ⊢
    rcases h with rfl | h
    · exact ⟨Ne.symm hnd.2.1.1, fun hm => hnd.2.2.1 (mem_tripleWires_of_bWires hm)⟩
    · exact ⟨fun e => hnd.2.1.2 (e ▸ mem_tripleWires_of_uWires h), ih hnd.2.2.2 h⟩

private theorem exists_of_mem_bWires {w : Wire} {l : List (Wire × Wire × Wire)}
    (h : w ∈ bWires l) : ∃ a u, (a, w, u) ∈ l := by
  induction l with
  | nil => simp [bWires] at h
  | cons x xs ih =>
    rcases x with ⟨a', b', u'⟩; simp only [bWires, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a', u', by simp⟩
    · obtain ⟨a, u, hm⟩ := ih h; exact ⟨a, u, by simp [hm]⟩

private theorem map_snd_ab (l : List (Wire × Wire × Wire)) (aP bP : Wire) :
    ((l.map fun (t : Wire × Wire × Wire) => (t.1, t.2.1)) ++ [(aP, bP)]).map Prod.snd = bWires l ++ [bP] := by
  induction l with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨a, b, u⟩; simp [bWires, ih]

private theorem nodup_ab (l : List (Wire × Wire × Wire)) (aP bP : Wire)
    (haPbP : aP ≠ bP) (hl : (tripleWires l).Nodup)
    (haPl : aP ∉ tripleWires l) (hbPl : bP ∉ tripleWires l) :
    (pairWires ((l.map fun (a, b, _) => (a, b)) ++ [(aP, bP)])).Nodup ∧
    (∀ w ∈ pairWires ((l.map fun (a, b, _) => (a, b)) ++ [(aP, bP)]),
      w = aP ∨ w = bP ∨ w ∈ tripleWires l) := by
  induction l with
  | nil =>
    refine ⟨by simp [pairWires, haPbP], ?_⟩
    intro w hw; simp only [List.map_nil, List.nil_append, pairWires, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | cons x xs ih =>
    rcases x with ⟨a, b, u⟩
    simp only [tripleWires, List.nodup_cons, List.mem_cons, not_or] at hl haPl hbPl
    obtain ⟨hnd_xs, hmem_xs⟩ := ih hl.2.2.2 haPl.2.2.2 hbPl.2.2.2
    simp only [List.map_cons, List.cons_append, pairWires, List.nodup_cons, List.mem_cons, not_or]
    refine ⟨⟨⟨hl.1.1, fun h => by
        rcases hmem_xs a h with rfl | rfl | h
        · exact haPl.1 rfl
        · exact hbPl.1 rfl
        · exact hl.1.2.2 h⟩,
      fun h => by
        rcases hmem_xs b h with rfl | rfl | h
        · exact haPl.2.1 rfl
        · exact hbPl.2.1 rfl
        · exact hl.2.1.2 h, hnd_xs⟩, ?_⟩
    intro w hw
    rcases hw with rfl | rfl | hw
    · exact Or.inr (Or.inr (by simp [tripleWires]))
    · exact Or.inr (Or.inr (by simp [tripleWires]))
    · rcases hmem_xs w hw with rfl | rfl | hw'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (by simp only [tripleWires, List.mem_cons]; right; right; right; exact hw'))

private theorem mem_bWires_of_mem {a b u : Wire} {l : List (Wire × Wire × Wire)}
    (h : (a, b, u) ∈ l) : b ∈ bWires l := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    rcases y with ⟨a', b', u'⟩; simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · simp [bWires]
    · simp only [bWires, List.mem_cons]; right; exact ih h

private theorem mem_uWires_of_mem {a b u : Wire} {l : List (Wire × Wire × Wire)}
    (h : (a, b, u) ∈ l) : u ∈ uWires l := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    rcases y with ⟨a', b', u'⟩; simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | h
    · simp [uWires]
    · simp only [uWires, List.mem_cons]; right; exact ih h

private theorem nodup_bWires {l : List (Wire × Wire × Wire)}
    (hnd : (tripleWires l).Nodup) : (bWires l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rcases x with ⟨a, b, u⟩
    simp only [tripleWires, List.nodup_cons, List.mem_cons, not_or] at hnd
    exact List.nodup_cons.mpr ⟨fun h => hnd.2.1.2 (mem_tripleWires_of_bWires h), ih hnd.2.2.2⟩

/-- Complete `origAddErase` extractor: combines `origAddCore_phaseConst` + `eraseList_phaseConst`! -/
theorem origAddErase_phaseConst (L c0 aP bP aL bL cL : Wire)
    (ts : List (Wire × Wire × Wire))
    (hnd : (L :: c0 :: aP :: bP :: aL :: bL :: cL :: tripleWires ts).Nodup) :
    ∀ s : State,
      PhaseConst (origAddErase L c0 aP bP aL bL cL ts) s →
      s.basis cL = false ∧
      addEraseInv (s.basis L) (s.basis c0) s.basis aP bP aL bL ts ∧
      (let out := run (origAddErase L c0 aP bP aL bL cL ts) [] s
       out.basis cL = false ∧
       out.basis bL = false ∧
       out.basis bP = false ∧
       (∀ w ∈ bWires ts, out.basis w = false) ∧
       (∀ w ∈ uWires ts, out.basis w = false) ∧
       (∀ w, w ≠ bL → w ≠ bP → w ≠ cL → w ∉ bWires ts → w ∉ uWires ts → out.basis w = s.basis w)) := by
  intro s hpc
  have hpc_core : PhaseConst (origAddCore L c0 aP bP aL bL cL ts) s := phaseConst_append_left hpc
  set ab := (ts.map fun (a, b, _) => (a, b)) ++ [(aP, bP)]
  have hpc_er : PhaseConst (eraseList L ab) (run (origAddCore L c0 aP bP aL bL cL ts) [] s) := by
    have hr := phaseConst_append_right hpc []
    rw [eraseList_eq_map]
    simpa only [origAddErase, ab, List.map_append, List.map_map, List.map_cons, List.map_nil] using hr
  obtain ⟨hcL0, hu0, hbL_eq, hrel, hcLo, hbLo, huo, hoto⟩ := origAddCore_phaseConst L c0 aP bP aL bL cL ts hnd s hpc_core
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  rcases hnd with ⟨⟨hLP, hLaP, hLbP, hLaL, hLbL, hLcL, hLR⟩,
                   ⟨hc0aP, hc0bP, hc0aL, hc0bL, hc0cL, hc0R⟩,
                   ⟨haPbP, haPaL, haPbL, haPcL, haPR⟩,
                   ⟨hbPaL, hbPbL, hbPcL, hbPR⟩,
                   ⟨haLbL, haLcL, haLR⟩,
                   ⟨hbLcL, hbLR⟩,
                   ⟨hcLR, hndR⟩⟩
  obtain ⟨hnd_pw, hmem_pw⟩ := nodup_ab ts aP bP haPbP hndR haPR hbPR
  have hnd_ab : (L :: pairWires ab).Nodup := List.nodup_cons.mpr ⟨fun h => by
    rcases hmem_pw L h with rfl | rfl | h
    · exact hLaP rfl
    · exact hLbP rfl
    · exact hLR h, hnd_pw⟩
  obtain ⟨her_eq, her_zero, her_keep⟩ := eraseList_phaseConst L ab hnd_ab _ hpc_er
  set s1 := run (origAddCore L c0 aP bP aL bL cL ts) [] s
  have hs1_L : s1.basis L = s.basis L :=
    hoto L hLbL hLbP hLcL (fun h => hLR (mem_tripleWires_of_bWires h)) (fun h => hLR (mem_tripleWires_of_uWires h))
  have haP_eq : s1.basis aP = s.basis aP :=
    hoto aP haPbL haPbP haPcL (fun h => haPR (mem_tripleWires_of_bWires h)) (fun h => haPR (mem_tripleWires_of_uWires h))
  have hbP_er : s1.basis bP = (s.basis L && s.basis aP) := by
    have h := her_eq (aP, bP) (by simp [ab])
    simpa [hs1_L, haP_eq] using h
  have hinv : addEraseInv (s.basis L) (s.basis c0) s.basis aP bP aL bL ts := by
    suffices ∀ (cVal : Bool) (l : List (Wire × Wire × Wire)),
        (∀ w ∈ uWires l, s.basis w = false) →
        addOutRel cVal s.basis s1.basis bP l →
        s.basis bL = ((s.basis L && s.basis aL) ^^ (uChainTop cVal s.basis l && s.basis bP)) →
        (∀ a b u, (a, b, u) ∈ l → s1.basis b = (s.basis L && s.basis a)) →
        addEraseInv (s.basis L) cVal s.basis aP bP aL bL l by
      refine this (s.basis c0) ts hu0 hrel hbL_eq (fun a b u hmem => ?_)
      have he := her_eq (a, b) (by simp [ab]; exact Or.inl ⟨u, hmem⟩)
      have ha_mem := mem_tripleWires_of_a hmem
      have ha_eq : s1.basis a = s.basis a :=
        hoto a (fun e => hbLR (e ▸ ha_mem)) (fun e => hbPR (e ▸ ha_mem)) (fun e => hcLR (e ▸ ha_mem))
          (not_mem_bWires_of_a hndR hmem) (not_mem_uWires_of_a hndR hmem)
      simpa [hs1_L, ha_eq] using he
    intro cVal l hu_l hrel_l hbL_l her_l
    induction l generalizing cVal with
    | nil =>
      simp only [addOutRel, uChainTop, addEraseInv] at hrel_l hbL_l ⊢
      refine ⟨?_, hbL_l⟩
      rw [hbP_er] at hrel_l
      cases h1 : s.basis bP <;> cases h2 : (s.basis L && s.basis aP) <;> cases h3 : cVal <;>
        simp only [h1, h2, h3, Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false] at hrel_l ⊢ <;>
        first | rfl | exact Bool.noConfusion hrel_l
    | cons x xs ihx =>
      rcases x with ⟨a, b, u⟩
      simp only [addOutRel, uChainTop, addEraseInv] at hrel_l hbL_l ⊢
      have hb_e := her_l a b u (by simp)
      refine ⟨hu_l u (by simp [uWires]), ?_, ihx (cVal && s.basis b)
        (fun w hw => hu_l w (by simp [uWires, hw])) hrel_l.2 hbL_l
        (fun a' b' u' hm => her_l a' b' u' (by simp [hm]))⟩
      have hr1 := hrel_l.1
      rw [hb_e] at hr1
      cases h1 : s.basis b <;> cases h2 : (s.basis L && s.basis a) <;> cases h3 : cVal <;>
        simp only [h1, h2, h3, Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false] at hr1 ⊢ <;>
        first | rfl | exact Bool.noConfusion hr1
  refine ⟨hcL0, hinv, ?_⟩
  dsimp only
  have hout_eq : (run (origAddErase L c0 aP bP aL bL cL ts) [] s).basis =
      (run (eraseList L ab) [] s1).basis := by
    rw [origAddErase, run_append, List.take_nil, List.drop_nil, eraseList_eq_map]
    simp only [ab, List.map_append, List.map_map, List.map_cons, List.map_nil]
    rfl
  rw [hout_eq]
  have hab_snd : ab.map Prod.snd = bWires ts ++ [bP] := map_snd_ab ts aP bP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcL_nb : cL ∉ bWires ts := fun h => hcLR (mem_tripleWires_of_bWires h)
    rw [her_keep cL (by rw [hab_snd]; simp [hcL_nb, Ne.symm hbPcL])]; exact hcLo
  · have hbL_nb : bL ∉ bWires ts := fun h => hbLR (mem_tripleWires_of_bWires h)
    rw [her_keep bL (by rw [hab_snd]; simp [hbL_nb, Ne.symm hbPbL])]; exact hbLo
  · exact her_zero (aP, bP) (by simp [ab])
  · intro w hw
    obtain ⟨a, u, hm⟩ := exists_of_mem_bWires hw
    exact her_zero (a, w) (by simp [ab]; exact Or.inl ⟨u, hm⟩)
  · intro w hw
    have hnb : w ∉ bWires ts := not_mem_bWires_of_u hndR hw
    have hnbP : w ≠ bP := fun e => hbPR (e ▸ mem_tripleWires_of_uWires hw)
    rw [her_keep w (by rw [hab_snd]; simp [hnb, hnbP])]; exact huo w hw
  · intro w h1 h2 h3 h4 h5
    rw [her_keep w (by rw [hab_snd]; simp [h4, h2])]; exact hoto w h1 h2 h3 h4 h5

/-! ### `origLowErase` (exact post-`readoutSwapAt` model of reverse `lowRest.inv`!) -/

def origLowCore (L cPrev aP bP aL bL cL : Wire) : List (Wire × Wire × Wire) → Program
  | [] => [.CX cPrev bP, .CX cL bL, .measureX cL [] [], .X bL,
           .measureX bL [] [.CZ bP cPrev, .CZ L aL]]
  | (_, b, cNext) :: rest =>
      .CX cPrev b :: .CCX b cPrev cNext ::
      (origLowCore L cNext aP bP aL bL cL rest ++
       [.measureX cNext [] [.CZ b cPrev]])

def origLowErase (L c0 aP bP aL bL cL : Wire) (ts : List (Wire × Wire × Wire)) : Program :=
  xsProg ((bWires ts ++ [bP, bL]).reverse) ++
  origLowCore L c0 aP bP aL bL cL ts ++
  xsProg ((bWires ts ++ [bP]).reverse) ++
  eraseList L (((ts.map fun (t : Wire × Wire × Wire) => (t.1, t.2.1)) ++ [(aP, bP)]).reverse)

/-- Running carry of `origLowCore` on inverted bits `!b_orig`: `cNext = cVal && !b_inv`! -/
def lowChainTop (cVal : Bool) (st : BasisState) : List (Wire × Wire × Wire) → Bool
  | [] => cVal
  | (_, b, _) :: rest => lowChainTop (cVal && !st b) st rest

def lowOutRel (cVal : Bool) (st out : BasisState) (bP : Wire) : List (Wire × Wire × Wire) → Prop
  | [] => out bP = (st bP ^^ cVal)
  | (_, b, _) :: rest =>
      out b = (st b ^^ cVal) ∧ lowOutRel (cVal && !st b) st out bP rest

theorem lowChainTop_congr {v : Bool} {b1 b2 : BasisState} {ts : List (Wire × Wire × Wire)}
    (h : ∀ w ∈ bWires ts, b1 w = b2 w) : lowChainTop v b1 ts = lowChainTop v b2 ts := by
  induction ts generalizing v with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨_, b, _⟩
    simp only [lowChainTop]; rw [h b (by simp [bWires])]
    exact ih (fun w hw => h w (by simp [bWires, hw]))

theorem origLowCore_phaseConst (L cPrev aP bP aL bL cL : Wire)
    (ts : List (Wire × Wire × Wire))
    (hnd : (L :: cPrev :: aP :: bP :: aL :: bL :: cL :: tripleWires ts).Nodup) :
    ∀ s : State,
      PhaseConst (origLowCore L cPrev aP bP aL bL cL ts) s →
      s.basis cL = false ∧
      (∀ w ∈ uWires ts, s.basis w = false) ∧
      (let out := run (origLowCore L cPrev aP bP aL bL cL ts) [] s
       let cTop := lowChainTop (s.basis cPrev) s.basis ts
       (!s.basis bL) = ((s.basis L && s.basis aL) ^^ (cTop && !s.basis bP)) ∧
       lowOutRel (s.basis cPrev) s.basis out.basis bP ts ∧
       out.basis cL = false ∧
       out.basis bL = false ∧
       (∀ w ∈ uWires ts, out.basis w = false) ∧
       (∀ w, w ≠ bL → w ≠ bP → w ≠ cL → w ∉ bWires ts → w ∉ uWires ts → out.basis w = s.basis w)) := by
  induction ts generalizing cPrev with
  | nil =>
    intro s hpc
    simp only [tripleWires, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    rcases hnd with ⟨⟨hLP, hLaP, hLbP, hLaL, hLbL, hLcL⟩,
                     ⟨hPaP, hPbP, hPaL, hPbL, hPcL⟩,
                     ⟨haPbP, haPaL, haPbL, haPcL⟩,
                     ⟨hbPaL, hbPbL, hbPcL⟩,
                     ⟨haLbL, haLcL⟩,
                     ⟨hbLcL, _⟩⟩
    simp only [origLowCore] at hpc ⊢
    set s1 : State := ⟨s.phase, writeBit (writeBit s.basis bP (s.basis bP ^^ s.basis cPrev)) bL
        (s.basis bL ^^ s.basis cL)⟩
    have hpc1 : PhaseConst [.measureX cL [] [], .X bL, .measureX bL [] [.CZ bP cPrev, .CZ L aL]] s1 := by
      simpa only [PhaseConst, run, s1, writeBit, Function.update_of_ne (Ne.symm hbPbL),
        Function.update_of_ne (Ne.symm hbPcL)] using hpc
    have hmx1 := phaseConst_mx_head hpc1
    have hcL0 : s.basis cL = false := by
      simp only [corrParity, s1, writeBit, Function.update_of_ne (Ne.symm hbLcL),
        Function.update_of_ne (Ne.symm hbPcL)] at hmx1
      exact hmx1
    have hpc2 : PhaseConst [.measureX bL [] [.CZ bP cPrev, .CZ L aL]]
        (run [.measureX cL [] [], .X bL] [] s1) :=
      phaseConst_append_right (A := [.measureX cL [] [], .X bL]) hpc1 []
    have hmx2 := phaseConst_mx_head hpc2
    simp only [run, measureAndCorrect, correct_eq, corrParity, Bool.xor_false, s1, writeBit,
      Function.update_self, Function.update_of_ne (Ne.symm hbLcL), Function.update_of_ne hbLcL,
      Function.update_of_ne hbPbL, Function.update_of_ne hbPcL, Function.update_of_ne hPbL,
      Function.update_of_ne hPcL, Function.update_of_ne hLbL, Function.update_of_ne hLcL,
      Function.update_of_ne haLbL, Function.update_of_ne haLcL,
      Function.update_of_ne hPbP, Function.update_of_ne hLbP,
      Function.update_of_ne (Ne.symm hbPaL), hcL0] at hmx2
    have hbL_eq : (!s.basis bL) = ((s.basis L && s.basis aL) ^^ (s.basis cPrev && !s.basis bP)) := by
      rw [hmx2]
      cases s.basis L <;> cases s.basis aL <;> cases s.basis cPrev <;> cases s.basis bP <;> rfl
    refine ⟨hcL0, fun _ h => absurd h (List.not_mem_nil), ?_⟩
    dsimp only [lowChainTop, lowOutRel, bWires, uWires]
    have hout : (run [.CX cPrev bP, .CX cL bL, .measureX cL [] [], .X bL,
        .measureX bL [] [.CZ bP cPrev, .CZ L aL]] [] s).basis =
        writeBit (writeBit (writeBit s1.basis cL false) bL (!s.basis bL)) bL false := by
      simp [run, measureAndCorrect, correct_eq, s1, writeBit, Function.update_of_ne (Ne.symm hbPbL),
        Function.update_of_ne (Ne.symm hbPcL), Function.update_of_ne hbLcL, hcL0]
    rw [hout]
    refine ⟨hbL_eq,
      by simp [s1, writeBit, Function.update_of_ne hbPbL, Function.update_of_ne hbPcL],
      by simp [writeBit, Function.update_of_ne (Ne.symm hbLcL)],
      by simp [writeBit],
      fun _ h => absurd h (List.not_mem_nil), ?_⟩
    intro w h1 h2 h3 _ _
    simp [s1, writeBit, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  | cons t rest ih =>
    rcases t with ⟨a, b, cNext⟩
    intro s hpc
    simp only [tripleWires, List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases hnd with ⟨⟨hLP, hLaP, hLbP, hLaL, hLbL, hLcL, hLa, hLb, hLcN, hLR⟩,
                     ⟨hPaP, hPbP, hPaL, hPbL, hPcL, hPa, hPb, hPcN, hPR⟩,
                     ⟨haPbP, haPaL, haPbL, haPcL, haPa, haPb, haPcN, haPR⟩,
                     ⟨hbPaL, hbPbL, hbPcL, hbPa, hbPb, hbPcN, hbPR⟩,
                     ⟨haLbL, haLcL, haLa, haLb, haLcN, haLR⟩,
                     ⟨hbLcL, hbLa, hbLb, hbLcN, hbLR⟩,
                     ⟨hcLa, hcLb, hcLcN, hcLR⟩,
                     ⟨hab, hacN, haR⟩,
                     ⟨hbcN, hbR⟩,
                     ⟨hcNR, hndR⟩⟩
    have hnd_rest : (L :: cNext :: aP :: bP :: aL :: bL :: cL :: tripleWires rest).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hLcN, hLaP, hLbP, hLaL, hLbL, hLcL, hLR⟩,
             ⟨Ne.symm haPcN, Ne.symm hbPcN, Ne.symm haLcN, Ne.symm hbLcN, Ne.symm hcLcN, hcNR⟩,
             ⟨haPbP, haPaL, haPbL, haPcL, haPR⟩,
             ⟨hbPaL, hbPbL, hbPcL, hbPR⟩,
             ⟨haLbL, haLcL, haLR⟩,
             ⟨hbLcL, hbLR⟩,
             ⟨hcLR, hndR⟩⟩
    set inner := origLowCore L cNext aP bP aL bL cL rest
    have hprog : origLowCore L cPrev aP bP aL bL cL ((a, b, cNext) :: rest) =
        .CX cPrev b :: .CCX b cPrev cNext :: (inner ++ [.measureX cNext [] [.CZ b cPrev]]) := rfl
    rw [hprog] at hpc ⊢
    set bFlip := s.basis b ^^ s.basis cPrev
    set s1 : State := ⟨s.phase, writeBit (writeBit s.basis b bFlip) cNext (s.basis cNext ^^ (bFlip && s.basis cPrev))⟩
    have hpc_s1 : PhaseConst (inner ++ [.measureX cNext [] [.CZ b cPrev]]) s1 := by
      simpa only [PhaseConst, run, s1, bFlip, writeBit, Function.update_self,
        Function.update_of_ne (Ne.symm hbcN), Function.update_of_ne hPb] using hpc
    have hpc_inner : PhaseConst inner s1 := phaseConst_append_left hpc_s1
    have hpc_tail : PhaseConst [.measureX cNext [] [.CZ b cPrev]] (run inner [] s1) :=
      phaseConst_append_right hpc_s1 []
    have hmx := phaseConst_mx_head hpc_tail
    obtain ⟨hcL0_s1, hu0_s1, hbL_s1, hrel_s1, hcLo, hbLo, huo, hoto⟩ := ih cNext hnd_rest s1 hpc_inner
    have hnotb (w : Wire) (hw : w ∉ tripleWires rest) : w ∉ bWires rest := fun h => hw (mem_tripleWires_of_bWires h)
    have hnotu (w : Wire) (hw : w ∉ tripleWires rest) : w ∉ uWires rest := fun h => hw (mem_tripleWires_of_uWires h)
    set s2 := run inner [] s1
    have hs2_cN : s2.basis cNext = s1.basis cNext :=
      hoto cNext (Ne.symm hbLcN) (Ne.symm hbPcN) (Ne.symm hcLcN) (hnotb cNext hcNR) (hnotu cNext hcNR)
    have hs2_b : s2.basis b = bFlip :=
      (hoto b (Ne.symm hbLb) (Ne.symm hbPb) (Ne.symm hcLb) (hnotb b hbR) (hnotu b hbR)).trans
        (by simp [s1, writeBit, Function.update_of_ne hbcN])
    have hs2_P : s2.basis cPrev = s.basis cPrev :=
      (hoto cPrev hPbL hPbP hPcL (hnotb cPrev hPR) (hnotu cPrev hPR)).trans
        (by simp [s1, writeBit, Function.update_of_ne hPcN, Function.update_of_ne hPb])
    simp only [corrParity, Bool.xor_false, writeBit, Function.update_of_ne hbcN, Function.update_of_ne hPcN] at hmx
    change s2.basis cNext = (s2.basis b && s2.basis cPrev) at hmx
    rw [hs2_cN, hs2_b, hs2_P] at hmx
    have hcN0 : s.basis cNext = false := by
      simp only [s1, writeBit, Function.update_self] at hmx
      cases hc : s.basis cNext <;> cases h1 : (bFlip && s.basis cPrev) <;>
        simp only [hc, h1, Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false] at hmx ⊢ <;>
        first | rfl | exact Bool.noConfusion hmx
    have hs1_cN : s1.basis cNext = (s.basis cPrev && !s.basis b) := by
      simp only [s1, writeBit, Function.update_self, hcN0, Bool.false_xor, bFlip]
      cases s.basis cPrev <;> cases s.basis b <;> rfl
    have hcL0 : s.basis cL = false := by
      simpa [s1, writeBit, Function.update_of_ne hcLcN, Function.update_of_ne hcLb] using hcL0_s1
    have hallu0 : ∀ w ∈ uWires ((a, b, cNext) :: rest), s.basis w = false := by
      intro w hw; simp only [uWires, List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact hcN0
      · have hwcN : w ≠ cNext := fun e => hcNR (e ▸ mem_tripleWires_of_uWires hw)
        have hwb : w ≠ b := fun e => hbR (e ▸ mem_tripleWires_of_uWires hw)
        simpa [s1, writeBit, Function.update_of_ne hwcN, Function.update_of_ne hwb] using hu0_s1 w hw
    have htop_eq : lowChainTop (s1.basis cNext) s1.basis rest = lowChainTop (s.basis cPrev) s.basis ((a, b, cNext) :: rest) := by
      simp only [lowChainTop, hs1_cN]
      exact lowChainTop_congr (fun w hw => by
        have hwcN : w ≠ cNext := fun e => hcNR (e ▸ mem_tripleWires_of_bWires hw)
        have hwb : w ≠ b := fun e => hbR (e ▸ mem_tripleWires_of_bWires hw)
        simp [s1, writeBit, Function.update_of_ne hwcN, Function.update_of_ne hwb])
    have hbL_eq : (!s.basis bL) = ((s.basis L && s.basis aL) ^^ (lowChainTop (s.basis cPrev) s.basis ((a, b, cNext) :: rest) && !s.basis bP)) := by
      rw [← htop_eq]
      simpa [s1, writeBit, Function.update_of_ne hbLcN, Function.update_of_ne hbLb,
        Function.update_of_ne hLcN, Function.update_of_ne hLb,
        Function.update_of_ne haLcN, Function.update_of_ne haLb,
        Function.update_of_ne hbPcN, Function.update_of_ne hbPb] using hbL_s1
    refine ⟨hcL0, hallu0, ?_⟩
    dsimp only
    have hout_eq : (run (.CX cPrev b :: .CCX b cPrev cNext :: (inner ++ [.measureX cNext [] [.CZ b cPrev]])) [] s).basis =
        writeBit s2.basis cNext false := by
      simp only [run, run_append, List.take_nil, List.drop_nil, measureAndCorrect, correct_eq]
      have hs1' : (⟨s.phase, writeBit (writeBit s.basis b (s.basis b ^^ s.basis cPrev)) cNext
          (writeBit s.basis b (s.basis b ^^ s.basis cPrev) cNext ^^
            (writeBit s.basis b (s.basis b ^^ s.basis cPrev) b &&
              writeBit s.basis b (s.basis b ^^ s.basis cPrev) cPrev))⟩ : State) = s1 := by
        simp [s1, bFlip, writeBit, Function.update_of_ne (Ne.symm hbcN), Function.update_of_ne hPb]
      rw [hs1']
    rw [hout_eq]
    refine ⟨hbL_eq, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [lowOutRel, writeBit, Function.update_of_ne hbcN, hs2_b, bFlip, true_and]
      have hrel' : lowOutRel (s1.basis cNext) s1.basis s2.basis bP rest := hrel_s1
      rw [hs1_cN] at hrel'
      suffices ∀ (v : Bool) (l : List (Wire × Wire × Wire)),
          b ∉ tripleWires l → cNext ∉ tripleWires l →
          lowOutRel v s1.basis s2.basis bP l →
          lowOutRel v s.basis (writeBit s2.basis cNext false) bP l
        from this (s.basis cPrev && !s.basis b) rest hbR hcNR hrel'
      intro v l hbl hcNl hl
      induction l generalizing v with
      | nil =>
        simp only [lowOutRel] at hl ⊢
        simp only [s1, writeBit, Function.update_of_ne hbPb, Function.update_of_ne hbPcN] at hl ⊢
        exact hl
      | cons x xs ihx =>
        rcases x with ⟨a', b', u'⟩
        simp only [tripleWires, List.mem_cons, not_or] at hbl hcNl
        simp only [lowOutRel] at hl ⊢
        have eb1 : s1.basis b' = s.basis b' := by
          simp [s1, writeBit, Function.update_of_ne (Ne.symm hcNl.2.1), Function.update_of_ne (Ne.symm hbl.2.1)]
        have eb2 : writeBit s2.basis cNext false b' = s2.basis b' := by
          simp [writeBit, Function.update_of_ne (Ne.symm hcNl.2.1)]
        rw [eb2, ← eb1]
        exact ⟨hl.1, ihx _ hbl.2.2.2 hcNl.2.2.2 hl.2⟩
    · simp [writeBit, Function.update_of_ne hcLcN, hcLo]
    · simp [writeBit, Function.update_of_ne hbLcN, hbLo]
    · intro w hw; simp only [uWires, List.mem_cons] at hw
      rcases hw with rfl | hw
      · simp [writeBit]
      · have hwcN : w ≠ cNext := fun e => hcNR (e ▸ mem_tripleWires_of_uWires hw)
        simp [writeBit, Function.update_of_ne hwcN, huo w hw]
    · intro w h1 h2 h3 h4 h5
      simp only [bWires, uWires, List.mem_cons, not_or] at h4 h5
      simp only [writeBit, Function.update_of_ne h5.1]
      rw [hoto w h1 h2 h3 h4.2 h5.2]
      simp [s1, writeBit, Function.update_of_ne h5.1, Function.update_of_ne h4.1]

/-- Complete `origLowErase` extractor: unwraps outer `xsProg` + `origLowCore` + reverse `eraseList`! -/
theorem origLowErase_phaseConst (L c0 aP bP aL bL cL : Wire)
    (ts : List (Wire × Wire × Wire))
    (hnd : (L :: c0 :: aP :: bP :: aL :: bL :: cL :: tripleWires ts).Nodup) :
    ∀ s : State,
      PhaseConst (origLowErase L c0 aP bP aL bL cL ts) s →
      s.basis cL = false ∧
      addEraseInv (s.basis L) (s.basis c0) s.basis aP bP aL bL ts ∧
      (let out := run (origLowErase L c0 aP bP aL bL cL ts) [] s
       out.basis cL = false ∧
       out.basis bL = false ∧
       out.basis bP = false ∧
       (∀ w ∈ bWires ts, out.basis w = false) ∧
       (∀ w ∈ uWires ts, out.basis w = false) ∧
       (∀ w, w ≠ bL → w ≠ bP → w ≠ cL → w ∉ bWires ts → w ∉ uWires ts → out.basis w = s.basis w)) := by
  intro s hpc
  simp only [origLowErase] at hpc ⊢
  -- Pull Nodup for bAll = bWires ts ++ [bP, bL] and bSub = bWires ts ++ [bP]
  have hnd_copy := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd_copy
  rcases hnd_copy with ⟨⟨hLP, hLaP, hLbP, hLaL, hLbL, hLcL, hLR⟩,
                        ⟨hc0aP, hc0bP, hc0aL, hc0bL, hc0cL, hc0R⟩,
                        ⟨haPbP, haPaL, haPbL, haPcL, haPR⟩,
                        ⟨hbPaL, hbPbL, hbPcL, hbPR⟩,
                        ⟨haLbL, haLcL, haLR⟩,
                        ⟨hbLcL, hbLR⟩,
                        ⟨hcLR, hndR⟩⟩
  have hbW_nd : (bWires ts).Nodup := nodup_bWires hndR
  have hbAll_nd : (bWires ts ++ [bP, bL]).reverse.Nodup := by
    rw [List.nodup_reverse, List.nodup_append]
    refine ⟨hbW_nd, by simp [hbPbL], fun w1 hw1 w2 hw2 e => ?_⟩
    subst e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
    rcases hw2 with rfl | rfl
    · exact hbPR (mem_tripleWires_of_bWires hw1)
    · exact hbLR (mem_tripleWires_of_bWires hw1)
  have hbSub_nd : (bWires ts ++ [bP]).reverse.Nodup := by
    rw [List.nodup_reverse, List.nodup_append]
    refine ⟨hbW_nd, by simp, fun w1 hw1 w2 hw2 e => ?_⟩
    subst e
    simp only [List.mem_singleton] at hw2; subst hw2
    exact hbPR (mem_tripleWires_of_bWires hw1)
  -- Split PhaseConst across the 4 stages: xs1 ++ core ++ xs2 ++ er!
  set xs1 := xsProg (bWires ts ++ [bP, bL]).reverse
  set core := origLowCore L c0 aP bP aL bL cL ts
  set xs2 := xsProg (bWires ts ++ [bP]).reverse
  set ab := ((ts.map fun (t : Wire × Wire × Wire) => (t.1, t.2.1)) ++ [(aP, bP)]).reverse
  set er := eraseList L ab
  have hpc_123 : PhaseConst (xs1 ++ core ++ xs2) s := phaseConst_append_left hpc
  have hpc_12 : PhaseConst (xs1 ++ core) s := phaseConst_append_left hpc_123
  set s1 := run xs1 [] s
  have hpc_core : PhaseConst core s1 := phaseConst_append_right hpc_12 []
  set s2 := run core [] s1
  set s3 := run xs2 [] s2
  have hpc_er : PhaseConst er s3 := by
    have h := phaseConst_append_right hpc []
    simpa [s3, s2, s1, run_append, List.take_nil, List.drop_nil] using h
  obtain ⟨_, hxs1_in, hxs1_out⟩ := run_xsProg _ hbAll_nd [] s
  obtain ⟨_, hxs2_in, hxs2_out⟩ := run_xsProg _ hbSub_nd [] s2
  obtain ⟨hcL0_s1, hu0_s1, hbL_s1, hrel_s1, hcLo, hbLo, huo, hoto⟩ := origLowCore_phaseConst L c0 aP bP aL bL cL ts hnd s1 hpc_core
  -- Nodup for (L :: pairWires ab)
  obtain ⟨hnd_pw, hmem_pw⟩ := nodup_ab ts aP bP haPbP hndR haPR hbPR
  have hpw_rev : ∀ l : List (Wire × Wire), (pairWires l).Nodup → (pairWires l.reverse).Nodup ∧ (∀ w, w ∈ pairWires l.reverse ↔ w ∈ pairWires l) := by
    intro l hl
    induction l with
    | nil => simp [pairWires]
    | cons p ps ih =>
      rcases p with ⟨a, b⟩
      simp only [pairWires, List.nodup_cons, List.mem_cons, not_or] at hl
      obtain ⟨hnd_r, hiff_r⟩ := ih hl.2.2
      have hpw_app : ∀ (x y : List (Wire × Wire)), pairWires (x ++ y) = pairWires x ++ pairWires y := by
        intro x y; induction x with | nil => rfl | cons z zs ihz => rcases z with ⟨u, v⟩; simp [pairWires, ihz]
      rw [List.reverse_cons, hpw_app]
      refine ⟨List.nodup_append.mpr ⟨hnd_r, by simp [pairWires, hl.1.1], fun w1 hw1 w2 hw2 e => ?_⟩, fun w => ?_⟩
      · subst e
        simp only [pairWires, List.mem_cons, List.not_mem_nil, or_false] at hw2
        rw [hiff_r] at hw1
        rcases hw2 with rfl | rfl
        · exact hl.1.2 hw1
        · exact hl.2.1 hw1
      · simp only [List.mem_append, hiff_r, pairWires, List.mem_cons, List.not_mem_nil, or_false]
        tauto
  obtain ⟨hnd_ab_r, hiff_ab_r⟩ := hpw_rev _ hnd_pw
  have hnd_ab : (L :: pairWires ab).Nodup := List.nodup_cons.mpr ⟨fun h => by
    rw [hiff_ab_r] at h
    rcases hmem_pw L h with rfl | rfl | h
    · exact hLaP rfl
    · exact hLbP rfl
    · exact hLR h, hnd_ab_r⟩
  obtain ⟨her_eq, her_zero, her_keep⟩ := eraseList_phaseConst L ab hnd_ab s3 hpc_er
  -- Key preserved values on s1, s2, s3
  have hs1_out (w : Wire) (h1 : w ≠ bL) (h2 : w ≠ bP) (h3 : w ∉ bWires ts) : s1.basis w = s.basis w :=
    hxs1_out w (by simp [h1, h2, h3])
  have hs1_in (w : Wire) (h : w ∈ bWires ts ∨ w = bP ∨ w = bL) : s1.basis w = !s.basis w :=
    hxs1_in w (by simp only [List.mem_reverse, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; tauto)
  have hs2_L : s2.basis L = s.basis L :=
    (hoto L hLbL hLbP hLcL (fun h => hLR (mem_tripleWires_of_bWires h)) (fun h => hLR (mem_tripleWires_of_uWires h))).trans
      (hs1_out L hLbL hLbP (fun h => hLR (mem_tripleWires_of_bWires h)))
  have hs3_L : s3.basis L = s.basis L :=
    (hxs2_out L (by have : L ∉ bWires ts := fun h => hLR (mem_tripleWires_of_bWires h); simp [hLbP, this])).trans hs2_L
  have hs1_c0 : s1.basis c0 = s.basis c0 :=
    hs1_out c0 hc0bL hc0bP (fun h => hc0R (mem_tripleWires_of_bWires h))
  have hcL0 : s.basis cL = false := by
    rw [← hs1_out cL (Ne.symm hbLcL) (Ne.symm hbPcL) (fun h => hcLR (mem_tripleWires_of_bWires h))]; exact hcL0_s1
  -- Equivalence: lowChainTop on s1 = uChainTop on s (because s1 flips bWires!)
  have htop_eq : ∀ (v : Bool) (l : List (Wire × Wire × Wire)),
      (∀ w ∈ bWires l, s1.basis w = !s.basis w) → lowChainTop v s1.basis l = uChainTop v s.basis l := by
    intro v l hl
    induction l generalizing v with
    | nil => rfl
    | cons x xs ihx =>
      rcases x with ⟨_, b, _⟩
      simp only [lowChainTop, uChainTop, hl b (by simp [bWires]), Bool.not_not]
      exact ihx _ (fun w hw => hl w (by simp [bWires, hw]))
  have hs3_aP : s3.basis aP = s.basis aP :=
    (hxs2_out aP (by have : aP ∉ bWires ts := fun h => haPR (mem_tripleWires_of_bWires h); simp [haPbP, this])).trans
      ((hoto aP haPbL haPbP haPcL (fun h => haPR (mem_tripleWires_of_bWires h)) (fun h => haPR (mem_tripleWires_of_uWires h))).trans
        (hs1_out aP haPbL haPbP (fun h => haPR (mem_tripleWires_of_bWires h))))
  have hs2_bP : s2.basis bP = !(s.basis L && s.basis aP) := by
    have h := her_eq (aP, bP) (by simp [ab])
    rw [hs3_L, hs3_aP] at h
    have h2 := hxs2_in bP (by simp)
    rw [h2] at h
    cases hb : s2.basis bP <;> cases hx : (s.basis L && s.basis aP) <;>
      simp only [hb, hx, Bool.not_true, Bool.not_false] at h ⊢ <;>
      first | rfl | exact Bool.noConfusion h
  have hinv : addEraseInv (s.basis L) (s.basis c0) s.basis aP bP aL bL ts := by
    have hbL_eq : s.basis bL = ((s.basis L && s.basis aL) ^^ (uChainTop (s.basis c0) s.basis ts && s.basis bP)) := by
      have haL_s1 : s1.basis aL = s.basis aL := hs1_out aL haLbL (Ne.symm hbPaL) (fun h => haLR (mem_tripleWires_of_bWires h))
      have hL_s1 : s1.basis L = s.basis L := hs1_out L hLbL hLbP (fun h => hLR (mem_tripleWires_of_bWires h))
      rw [hs1_in bL (Or.inr (Or.inr rfl)), Bool.not_not, hL_s1, haL_s1, hs1_c0,
          htop_eq _ ts (fun w hw => hs1_in w (Or.inl hw)), hs1_in bP (Or.inr (Or.inl rfl)), Bool.not_not] at hbL_s1
      exact hbL_s1
    suffices ∀ (cVal : Bool) (l : List (Wire × Wire × Wire)),
        (∀ w ∈ uWires l, s.basis w = false) →
        (∀ w ∈ bWires l, s1.basis w = !s.basis w) →
        lowOutRel cVal s1.basis s2.basis bP l →
        s.basis bL = ((s.basis L && s.basis aL) ^^ (uChainTop cVal s.basis l && s.basis bP)) →
        (∀ a b u, (a, b, u) ∈ l → s2.basis b = !(s.basis L && s.basis a)) →
        addEraseInv (s.basis L) cVal s.basis aP bP aL bL l by
      refine this (s.basis c0) ts ?_ (fun w hw => hs1_in w (Or.inl hw)) (hs1_c0 ▸ hrel_s1) hbL_eq ?_
      · intro w hw
        have hnb := not_mem_bWires_of_u hndR hw
        have hnbP : w ≠ bP := fun e => hbPR (e ▸ mem_tripleWires_of_uWires hw)
        have hnbL : w ≠ bL := fun e => hbLR (e ▸ mem_tripleWires_of_uWires hw)
        rw [← hs1_out w hnbL hnbP hnb]; exact hu0_s1 w hw
      · intro a b u hmem
        have he := her_eq (a, b) (by simp [ab]; exact Or.inr ⟨u, hmem⟩)
        have ha_mem := mem_tripleWires_of_a hmem
        have ha_nb := not_mem_bWires_of_a hndR hmem
        have ha_nu := not_mem_uWires_of_a hndR hmem
        have ha_nbP : a ≠ bP := fun e => hbPR (e ▸ ha_mem)
        have ha_nbL : a ≠ bL := fun e => hbLR (e ▸ ha_mem)
        have ha_ncL : a ≠ cL := fun e => hcLR (e ▸ ha_mem)
        have ha_s3 : s3.basis a = s.basis a :=
          (hxs2_out a (by simp [ha_nbP, ha_nb])).trans
            ((hoto a ha_nbL ha_nbP ha_ncL ha_nb ha_nu).trans
              (hs1_out a ha_nbL ha_nbP ha_nb))
        have hb_mem : b ∈ bWires ts := mem_bWires_of_mem hmem
        have hb_s3 : s3.basis b = !s2.basis b := hxs2_in b (by simp [hb_mem])
        rw [hs3_L, ha_s3, hb_s3] at he
        cases hb2 : s2.basis b <;> cases hx : (s.basis L && s.basis a) <;>
          simp only [hb2, hx, Bool.not_true, Bool.not_false] at he ⊢ <;>
          first | rfl | exact Bool.noConfusion he
    intro cVal l hu_l hs1_l hrel_l hbL_l her_l
    induction l generalizing cVal with
    | nil =>
      simp only [lowOutRel, uChainTop, addEraseInv] at hrel_l hbL_l ⊢
      refine ⟨?_, hbL_l⟩
      rw [hs2_bP, hs1_in bP (Or.inr (Or.inl rfl))] at hrel_l
      cases h1 : s.basis bP <;> cases h2 : (s.basis L && s.basis aP) <;> cases h3 : cVal <;>
        simp only [h1, h2, h3, Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false] at hrel_l ⊢ <;>
        first | rfl | exact Bool.noConfusion hrel_l
    | cons x xs ihx =>
      rcases x with ⟨a, b, u⟩
      simp only [lowOutRel, uChainTop, addEraseInv] at hrel_l hbL_l ⊢
      have hb_s1 := hs1_l b (by simp [bWires])
      have hr1 := hrel_l.1; rw [her_l a b u (by simp), hb_s1] at hr1
      have hr2 := hrel_l.2; rw [hb_s1, Bool.not_not] at hr2
      refine ⟨hu_l u (by simp [uWires]), ?_, ihx (cVal && s.basis b)
        (fun w hw => hu_l w (by simp [uWires, hw]))
        (fun w hw => hs1_l w (by simp [bWires, hw])) hr2 hbL_l
        (fun a' b' u' hm => her_l a' b' u' (by simp [hm]))⟩
      cases h1 : s.basis b <;> cases h2 : (s.basis L && s.basis a) <;> cases h3 : cVal <;>
        simp only [h1, h2, h3, Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false] at hr1 ⊢ <;>
        first | rfl | exact Bool.noConfusion hr1
  refine ⟨hcL0, hinv, ?_⟩
  dsimp only
  have hout_eq : (run (xs1 ++ core ++ xs2 ++ er) [] s).basis = (run er [] s3).basis := by
    simp only [s3, s2, s1, run_append, List.take_nil, List.drop_nil]
  rw [hout_eq]
  have hab_snd : ab.map Prod.snd = (bWires ts ++ [bP]).reverse := by
    simp only [ab, List.map_reverse]; congr 1; exact map_snd_ab ts aP bP
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcL_nb : cL ∉ bWires ts := fun h => hcLR (mem_tripleWires_of_bWires h)
    rw [her_keep cL (by rw [hab_snd]; simp [hcL_nb, Ne.symm hbPcL]),
        hxs2_out cL (by simp [hcL_nb, Ne.symm hbPcL])]; exact hcLo
  · have hbL_nb : bL ∉ bWires ts := fun h => hbLR (mem_tripleWires_of_bWires h)
    rw [her_keep bL (by rw [hab_snd]; simp [hbL_nb, Ne.symm hbPbL]),
        hxs2_out bL (by simp [hbL_nb, Ne.symm hbPbL])]; exact hbLo
  · exact her_zero (aP, bP) (by simp [ab])
  · intro w hw
    obtain ⟨a, u, hm⟩ := exists_of_mem_bWires hw
    exact her_zero (a, w) (by simp [ab]; exact Or.inr ⟨u, hm⟩)
  · intro w hw
    have hnb := not_mem_bWires_of_u hndR hw
    have hnbP : w ≠ bP := fun e => hbPR (e ▸ mem_tripleWires_of_uWires hw)
    rw [her_keep w (by rw [hab_snd]; simp [hnb, hnbP]),
        hxs2_out w (by simp [hnb, hnbP])]; exact huo w hw
  · intro w h1 h2 h3 h4 h5
    rw [her_keep w (by rw [hab_snd]; simp [h4, h2]),
        hxs2_out w (by simp [h4, h2]),
        hoto w h1 h2 h3 h4 h5,
        hs1_out w h1 h2 h4]

/-! ## Section 5: Bridge Helpers & Parametric `portal`, `fix2`, `rev`, `linkNew`, `newMidE5` Proofs! -/

def c0Nil : Program → Bool
  | [] => true
  | .measureX _ c0 _ :: p => c0.isEmpty && c0Nil p
  | _ :: p => c0Nil p

theorem run_nil_phase_of_c0Nil {P : Program} (h : c0Nil P = true) (s : State) :
    (run P [] s).phase = s.phase := by
  induction P generalizing s with
  | nil => rfl
  | cons i p ih =>
    cases i with
    | X t => exact ih h _
    | CX c t => exact ih h _
    | CCX a b t => exact ih h _
    | measureX t c0 c1 =>
      simp only [c0Nil, Bool.and_eq_true, List.isEmpty_iff] at h
      rcases h with ⟨rfl, hp⟩
      simp only [run, List.headD_nil, List.tail_nil, measureAndCorrect, Bool.false_and,
        Bool.false_eq_true, ↓reduceIte, correct_eq, corrParity, Bool.xor_false]
      exact ih hp _

theorem c0Nil_append {A B : Program} (hA : c0Nil A = true) (hB : c0Nil B = true) :
    c0Nil (A ++ B) = true := by
  induction A with
  | nil => exact hB
  | cons i p ih => cases i <;> simp_all [c0Nil]

/-- Bridge lemma connecting `addEraseInv` directly to `uChainInv` + `uChainTop` for BOTH `portal` and `fix2`! -/
theorem uChainInv_of_addEraseInv (s_sel L_out cTrue uFalse : Bool)
    (st stF : BasisState) (aP bP uP aL bL uL : Wire) (ts : List (Wire × Wire × Wire))
    (huP0 : stF uP = false) (huL0 : stF uL = false)
    (h_u : ∀ w ∈ uWires ts, stF w = st w)
    (h_a : ∀ a b u, (a, b, u) ∈ ts → stF a = st a)
    (h_aP : stF aP = st aP) (h_aL : stF aL = st aL)
    (h_b : ∀ w ∈ bWires ts ++ [bP, bL], stF w = (st w ^^ !s_sel))
    (hadd : addEraseInv L_out (if s_sel then cTrue else false) st aP bP aL bL ts) :
    uChainInv s_sel L_out (if s_sel then cTrue else uFalse) stF (ts ++ [(aP, bP, uP), (aL, bL, uL)]) ∧
    (s_sel = false →
      uChainTop uFalse stF (ts ++ [(aP, bP, uP), (aL, bL, uL)]) =
      foldAnd uFalse (fun w => !st w) ((ts.map fun (t : Wire × Wire × Wire) => (t.2.1, t.2.2)) ++ [(bP, uP), (bL, uL)])) := by
  induction ts generalizing cTrue uFalse with
  | nil =>
    rcases hadd with ⟨hbP, hbL⟩
    have hfbP : stF bP = (st bP ^^ !s_sel) := h_b bP (by simp)
    have hfbL : stF bL = (st bL ^^ !s_sel) := h_b bL (by simp)
    simp only [List.nil_append, List.map_nil, uChainInv, uChainTop, foldAnd]
    refine ⟨⟨huP0, ?_, huL0, ?_, trivial⟩, ?_⟩
    · rw [hfbP, h_aP, hbP]; cases s_sel <;> cases L_out <;> cases st aP <;> cases cTrue <;> cases uFalse <;> rfl
    · rw [hfbL, h_aL, hbL, hfbP]
      cases s_sel <;> cases L_out <;> cases st aL <;> cases cTrue <;> cases uFalse <;> cases st bP <;> rfl
    · intro hsf; subst hsf
      simp only [Bool.not_false, Bool.xor_true] at hfbP hfbL
      rw [hfbP, hfbL]
  | cons x xs ih =>
    rcases x with ⟨a, b, u⟩
    rcases hadd with ⟨hu0, hb_eq, hrest⟩
    have hfb : stF b = (st b ^^ !s_sel) := h_b b (by simp [bWires])
    have hfa : stF a = st a := h_a a b u (by simp)
    have hfu : stF u = false := (h_u u (by simp [uWires])).trans hu0
    have hnext_val : ((if s_sel then cTrue else uFalse) && stF b) =
        (if s_sel then (cTrue && st b) else (uFalse && !st b)) := by
      rw [hfb]; cases s_sel <;> simp
    have hrest' : addEraseInv L_out (if s_sel then (cTrue && st b) else false) st aP bP aL bL xs := by
      cases s_sel <;> simpa using hrest
    obtain ⟨hinv_r, htop_r⟩ := ih (cTrue && st b) (uFalse && !st b)
      (fun w hw => h_u w (by simp [uWires, hw]))
      (fun a' b' u' hm => h_a a' b' u' (by simp [hm]))
      (fun w hw => h_b w (by simp only [bWires, List.cons_append, List.mem_cons]; exact Or.inr hw))
      hrest'
    simp only [List.cons_append, List.map_cons, uChainInv, uChainTop, foldAnd]
    refine ⟨⟨hfu, ?_, hnext_val ▸ hinv_r⟩, ?_⟩
    · rw [hfb, hfa, hb_eq]; cases s_sel <;> cases L_out <;> cases st a <;> cases cTrue <;> cases uFalse <;> rfl
    · intro hsf; subst hsf
      simp only [Bool.not_false, Bool.xor_true] at hfb
      rw [hfb]; exact htop_r rfl

/-- Bridge lemma for `rev` (`lowStore_seq2_super_rev`): `bL` is erased directly at top (NOT in `uChain`)! -/
theorem uChainInv_of_addEraseInv_rev (s_sel L_out cTrue uFalse : Bool)
    (st stF : BasisState) (aP bP uP aL bL : Wire) (ts : List (Wire × Wire × Wire))
    (huP0 : stF uP = false)
    (h_u : ∀ w ∈ uWires ts, stF w = st w)
    (h_a : ∀ a b u, (a, b, u) ∈ ts → stF a = st a)
    (h_aP : stF aP = st aP)
    (h_b : ∀ w ∈ bWires ts ++ [bP], stF w = (st w ^^ !s_sel))
    (hadd : addEraseInv L_out (if s_sel then cTrue else false) st aP bP aL bL ts) :
    uChainInv s_sel L_out (if s_sel then cTrue else uFalse) stF (ts ++ [(aP, bP, uP)]) ∧
    st bL = ((L_out && st aL) ^^ (s_sel && uChainTop (if s_sel then cTrue else uFalse) stF (ts ++ [(aP, bP, uP)]))) ∧
    (s_sel = false →
      uChainTop uFalse stF (ts ++ [(aP, bP, uP)]) =
      foldAnd uFalse (fun w => !st w) ((ts.map fun (t : Wire × Wire × Wire) => (t.2.1, t.2.2)) ++ [(bP, uP)])) := by
  induction ts generalizing cTrue uFalse with
  | nil =>
    rcases hadd with ⟨hbP, hbL⟩
    have hfbP : stF bP = (st bP ^^ !s_sel) := h_b bP (by simp)
    simp only [List.nil_append, List.map_nil, uChainInv, uChainTop, foldAnd]
    refine ⟨⟨huP0, ?_, trivial⟩, ?_, ?_⟩
    · rw [hfbP, h_aP, hbP]; cases s_sel <;> cases L_out <;> cases st aP <;> cases cTrue <;> cases uFalse <;> rfl
    · rw [hbL, hfbP]; cases s_sel <;> cases L_out <;> cases st aL <;> cases cTrue <;> cases uFalse <;> cases st bP <;> rfl
    · intro hsf; subst hsf; simp only [Bool.not_false, Bool.xor_true] at hfbP; rw [hfbP]
  | cons x xs ih =>
    rcases x with ⟨a, b, u⟩
    rcases hadd with ⟨hu0, hb_eq, hrest⟩
    have hfb : stF b = (st b ^^ !s_sel) := h_b b (by simp [bWires])
    have hfa : stF a = st a := h_a a b u (by simp)
    have hfu : stF u = false := (h_u u (by simp [uWires])).trans hu0
    have hnext_val : ((if s_sel then cTrue else uFalse) && stF b) =
        (if s_sel then (cTrue && st b) else (uFalse && !st b)) := by
      rw [hfb]; cases s_sel <;> simp
    have hrest' : addEraseInv L_out (if s_sel then (cTrue && st b) else false) st aP bP aL bL xs := by
      cases s_sel <;> simpa using hrest
    obtain ⟨hinv_r, hbL_r, htop_r⟩ := ih (cTrue && st b) (uFalse && !st b)
      (fun w hw => h_u w (by simp [uWires, hw]))
      (fun a' b' u' hm => h_a a' b' u' (by simp [hm]))
      (fun w hw => h_b w (by simp only [bWires, List.cons_append, List.mem_cons]; exact Or.inr hw))
      hrest'
    simp only [List.cons_append, List.map_cons, uChainInv, uChainTop, foldAnd]
    refine ⟨⟨hfu, ?_, hnext_val ▸ hinv_r⟩, hnext_val ▸ hbL_r, ?_⟩
    · rw [hfb, hfa, hb_eq]; cases s_sel <;> cases L_out <;> cases st a <;> cases cTrue <;> cases uFalse <;> rfl
    · intro hsf; subst hsf; simp only [Bool.not_false, Bool.xor_true] at hfb; rw [hfb]; exact htop_r rfl

/-! ### 5.1 Atomic `linkNew` (`-1 T, -1 M`) and `newMidE5` Rev (`-1 T`) -/

private theorem state_eq {s1 s2 : State} (hp : s1.phase = s2.phase) (hb : s1.basis = s2.basis) : s1 = s2 := by
  cases s1; cases s2; cases hp; cases hb; rfl

def linkOldRev (c s t out : Wire) : Program :=
  [.CCX c s t, .X out, .CX t out, .measureX t [] [.CZ c s]]

def linkNewRev (c s out : Wire) : Program :=
  [.X out, .measureX out [] [.CZ c s]]

/-- `linkNewRev` simulates `linkOldRev` whenever `out` is forced `false` AFTER `linkOldRev`! -/
theorem linkNew_sim {c s t out : Wire} (hnd : [c, s, t, out].Nodup)
    (st : State) (hpc : PhaseConst (linkOldRev c s t out) st)
    (hout_after : (run (linkOldRev c s t out) [] st).basis out = false) :
    ∀ m : List Bool, run (linkNewRev c s out) m st = run (linkOldRev c s t out) [] st := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨hcs, hct, hco⟩, ⟨hst, hso⟩, ⟨hto, _⟩⟩
  have hpc_mx : PhaseConst [.measureX t [] [.CZ c s]]
      (run [.CCX c s t, .X out, .CX t out] [] st) :=
    phaseConst_append_right (A := [.CCX c s t, .X out, .CX t out]) (B := [.measureX t [] [.CZ c s]]) hpc []
  have hmx := phaseConst_mx_head hpc_mx
  simp only [run, corrParity, Bool.xor_false, writeBit, Function.update_self,
    Function.update_of_ne hto, Function.update_of_ne (Ne.symm hto),
    Function.update_of_ne hco, Function.update_of_ne hso,
    Function.update_of_ne hct, Function.update_of_ne hst] at hmx
  have ht0 : st.basis t = false := by
    cases ht : st.basis t <;> cases h1 : (st.basis c && st.basis s) <;>
      simp only [ht, h1, Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false] at hmx ⊢ <;>
      first | rfl | exact Bool.noConfusion hmx
  simp only [linkOldRev, run, measureAndCorrect, correct_eq, writeBit, Function.update_self,
    Function.update_of_ne (Ne.symm hto), Function.update_of_ne hto, ht0, Bool.false_xor] at hout_after
  have hout_eq : (!st.basis out) = (st.basis c && st.basis s) := by
    cases ho : st.basis out <;> cases h1 : (st.basis c && st.basis s) <;>
      simp only [ho, h1, Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false] at hout_after ⊢ <;>
      first | rfl | exact Bool.noConfusion hout_after
  intro m
  apply state_eq
  · simp only [linkNewRev, linkOldRev, run, measureAndCorrect, correct_eq, corrParity, Bool.false_and,
      Bool.xor_false, List.headD_nil, Bool.false_eq_true, ↓reduceIte]
    cases hm : m.headD false
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, corrParity, Bool.xor_false]
    · simp only [Bool.true_and, ↓reduceIte, corrParity, Bool.xor_false, writeBit,
        Function.update_self, Function.update_of_ne hco, Function.update_of_ne hso, hout_eq]
      cases st.phase <;> cases (st.basis c && st.basis s) <;> rfl
  · funext w
    simp only [linkNewRev, linkOldRev, run, measureAndCorrect, correct_eq]
    by_cases hwo : w = out
    · subst hwo
      simp only [writeBit, Function.update_self, Function.update_of_ne (Ne.symm hto),
        Function.update_of_ne hto, ht0, Bool.false_xor]
      exact hout_after.symm
    · by_cases hwt : w = t
      · subst hwt
        simp only [writeBit, Function.update_self, Function.update_of_ne hwo, ht0]
      · simp only [writeBit, Function.update_of_ne hwo, Function.update_of_ne hwt]

def oldMidE5Rev (far sw0 side allz L tmp : Wire) : Program :=
  [.CCX far sw0 tmp, .CCX tmp allz L, .measureX tmp [] [.CZ far sw0], .CCX side allz L, .X L, .CX allz L]

def newMidE5Rev (far sw0 side allz L tmp : Wire) : Program :=
  [.X L, .CX allz L, .CCX far sw0 tmp, .CX side tmp, .CCX tmp allz L, .CX side tmp, .measureX tmp [] [.CZ far sw0]]

theorem newMidE5_sim {far sw0 side allz L tmp : Wire}
    (hnd : [far, sw0, side, allz, L, tmp].Nodup)
    (st : State) (hpc : PhaseConst (oldMidE5Rev far sw0 side allz L tmp) st) :
    ∀ m : List Bool, run (newMidE5Rev far sw0 side allz L tmp) m st = run (oldMidE5Rev far sw0 side allz L tmp) [] st := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨hfs, hfS, hfa, hfL, hft⟩, ⟨hsS, hsa, hsL, hst⟩, ⟨hSa, hSL, hSt⟩, ⟨haL, hat⟩, ⟨hLt, _⟩⟩
  have hpc_mx : PhaseConst [.measureX tmp [] [.CZ far sw0], .CCX side allz L, .X L, .CX allz L]
      (run [.CCX far sw0 tmp, .CCX tmp allz L] [] st) :=
    phaseConst_append_right (A := [.CCX far sw0 tmp, .CCX tmp allz L]) hpc []
  have hmx := phaseConst_mx_head hpc_mx
  simp only [run, corrParity, Bool.xor_false, writeBit, Function.update_self,
    Function.update_of_ne (Ne.symm hLt), Function.update_of_ne hft, Function.update_of_ne hst,
    Function.update_of_ne hfL, Function.update_of_ne hsL] at hmx
  have ht0 : st.basis tmp = false := by
    cases ht : st.basis tmp <;> cases h1 : (st.basis far && st.basis sw0) <;>
      simp only [ht, h1, Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false] at hmx ⊢ <;>
      first | rfl | exact Bool.noConfusion hmx
  intro m
  apply state_eq
  · simp only [newMidE5Rev, oldMidE5Rev, run, measureAndCorrect, correct_eq, corrParity, Bool.false_and,
      Bool.xor_false, List.headD_nil, Bool.false_eq_true, ↓reduceIte]
    cases m.headD false
    · simp [corrParity]
    · simp only [Bool.true_and, ↓reduceIte, corrParity, Bool.xor_false, writeBit, Function.update_self,
        Function.update_of_ne hft, Function.update_of_ne hst, Function.update_of_ne hSt,
        Function.update_of_ne hfL, Function.update_of_ne hsL, Function.update_of_ne hSL,
        Function.update_of_ne (Ne.symm hLt), ht0, Bool.false_xor]
      cases st.phase <;> cases st.basis far <;> cases st.basis sw0 <;> cases st.basis side <;> rfl
  · funext w
    simp only [newMidE5Rev, oldMidE5Rev, run, measureAndCorrect, correct_eq]
    by_cases hwL : w = L
    · subst hwL
      simp only [writeBit, Function.update_self, Function.update_of_ne hLt, Function.update_of_ne (Ne.symm hLt),
        Function.update_of_ne haL, Function.update_of_ne hSL, Function.update_of_ne hfL, Function.update_of_ne hsL,
        Function.update_of_ne hSt, Function.update_of_ne hat, ht0, Bool.false_xor]
      cases st.basis w <;> cases st.basis allz <;> cases st.basis far <;> cases st.basis sw0 <;> cases st.basis side <;> rfl
    · by_cases hwt : w = tmp
      · subst hwt
        simp only [writeBit, Function.update_self, Function.update_of_ne (Ne.symm hLt)]
      · simp only [writeBit, Function.update_of_ne hwL, Function.update_of_ne hwt]

/-! ### 5.2 `RefP` Structural Combinators (`renameOn`, `rename`, `flatten`, `of_cutM`) -/

private def pullF (f : Wire → Wire) (s : State) : State := ⟨s.phase, fun w => s.basis (f w)⟩

private theorem corrParity_rename (f : Wire → Wire) (cs : List Correction) (b : BasisState) :
    corrParity (cs.map (renameCorrection f)) b = corrParity cs (fun w => b (f w)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | Z t => simp [renameCorrection, corrParity, ih]
    | CZ x y => simp [renameCorrection, corrParity, ih]

private theorem mem_wires_cons_left (i : Instr) (p : Program) (w : Wire) (hw : w ∈ i.wires) :
    w ∈ wires (i :: p) := by
  simp only [wires, Finset.mem_union]; exact Or.inl hw

private theorem mem_wires_cons_right (i : Instr) (p : Program) (w : Wire) (hw : w ∈ wires p) :
    w ∈ wires (i :: p) := by
  simp only [wires, Finset.mem_union]; exact Or.inr hw

private theorem run_rename_on (f : Wire → Wire) (P : Program)
    (hf : ∀ a ∈ wires P, ∀ b ∈ wires P, f a = f b → a = b) (m : List Bool) (s : State) :
    (run (renameProgram f P) m s).phase = (run P m (pullF f s)).phase ∧
    (∀ a ∈ wires P, (run (renameProgram f P) m s).basis (f a) = (run P m (pullF f s)).basis a) ∧
    (∀ w, (∀ a ∈ wires P, f a ≠ w) → (run (renameProgram f P) m s).basis w = s.basis w) := by
  induction P generalizing m s with
  | nil => exact ⟨rfl, fun _ h => by simp [wires] at h, fun _ _ => rfl⟩
  | cons i p ih =>
    have hfp : ∀ a ∈ wires p, ∀ b ∈ wires p, f a = f b → a = b :=
      fun a ha b hb => hf a (mem_wires_cons_right i p a ha) b (mem_wires_cons_right i p b hb)
    have hstep_b (t : Wire) (ht : t ∈ i.wires) (v : Bool) :
        ∀ (b : BasisState),
          (∀ a ∈ wires (i :: p), (writeBit b (f t) v) (f a) = (writeBit (fun w => b (f w)) t v) a) ∧
          (∀ w, (∀ a ∈ wires (i :: p), f a ≠ w) → (writeBit b (f t) v) w = b w) := by
      intro b
      refine ⟨fun a ha => ?_, fun w hw => ?_⟩
      · by_cases h : a = t
        · subst h; simp [writeBit]
        · have hne : f a ≠ f t := fun e => h (hf a ha t (mem_wires_cons_left i p t ht) e)
          simp [writeBit, Function.update_of_ne hne, Function.update_of_ne h]
      · exact Function.update_of_ne (Ne.symm (hw t (mem_wires_cons_left i p t ht))) _ _
    have hstep_run (s' : State) (ph' : Bool) (t : Wire) (ht : t ∈ i.wires) (v : Bool) (m' : List Bool)
        (hs' : s' = ⟨ph', writeBit s.basis (f t) v⟩) :
        (run (renameProgram f p) m' s').phase = (run p m' ⟨ph', writeBit (fun w => s.basis (f w)) t v⟩).phase ∧
        (∀ a ∈ wires (i :: p), (run (renameProgram f p) m' s').basis (f a) =
          (run p m' ⟨ph', writeBit (fun w => s.basis (f w)) t v⟩).basis a) ∧
        (∀ w, (∀ a ∈ wires (i :: p), f a ≠ w) → (run (renameProgram f p) m' s').basis w = s.basis w) := by
      subst hs'
      obtain ⟨h1, h2, h3⟩ := ih hfp m' ⟨ph', writeBit s.basis (f t) v⟩
      obtain ⟨hb_in, hb_out⟩ := hstep_b t ht v s.basis
      have hloc := Arithmetic.run_local_increment p (pullF f ⟨ph', writeBit s.basis (f t) v⟩)
        ⟨ph', writeBit (fun w => s.basis (f w)) t v⟩ m'
        (fun a ha => hb_in a (mem_wires_cons_right i p a ha))
      refine ⟨h1.trans (by
        have hp0 := hloc.1
        cases ph' <;> simpa [pullF] using hp0), fun a ha => ?_, fun w hw => ?_⟩
      · by_cases hap : a ∈ wires p
        · exact (h2 a hap).trans (hloc.2 a hap)
        · have hfa : ∀ x ∈ wires p, f x ≠ f a := fun x hx e => hap (hf x (mem_wires_cons_right i p x hx) a ha e ▸ hx)
          rw [h3 (f a) hfa, run_preserves_outside p m' _ a hap]
          exact hb_in a ha
      · rw [h3 w (fun a ha => hw a (mem_wires_cons_right i p a ha))]
        exact hb_out w hw
    cases i with
    | X t =>
      simpa only [renameProgram, List.map_cons, renameInstr, run, pullF] using
        hstep_run ⟨s.phase, writeBit s.basis (f t) (!s.basis (f t))⟩ s.phase t (by simp [Instr.wires]) (!s.basis (f t)) m rfl
    | CX c t =>
      simpa only [renameProgram, List.map_cons, renameInstr, run, pullF] using
        hstep_run ⟨s.phase, writeBit s.basis (f t) (s.basis (f t) ^^ s.basis (f c))⟩ s.phase t
          (by simp [Instr.wires]) (s.basis (f t) ^^ s.basis (f c)) m rfl
    | CCX a b t =>
      simpa only [renameProgram, List.map_cons, renameInstr, run, pullF] using
        hstep_run ⟨s.phase, writeBit s.basis (f t) (s.basis (f t) ^^ (s.basis (f a) && s.basis (f b)))⟩ s.phase t
          (by simp [Instr.wires]) (s.basis (f t) ^^ (s.basis (f a) && s.basis (f b))) m rfl
    | measureX t c0 c1 =>
      have ht : t ∈ (Instr.measureX t c0 c1).wires := by simp [Instr.wires]
      have hcp_congr : ∀ cs : List Correction,
          (∀ w ∈ correctionWires cs, w ∈ (Instr.measureX t c0 c1).wires) →
          corrParity cs (fun w => writeBit s.basis (f t) false (f w)) =
          corrParity cs (writeBit (fun w => s.basis (f w)) t false) := by
        intro cs hcs
        have hb_in := (hstep_b t ht false s.basis).1
        induction cs with
        | nil => rfl
        | cons c cs ihc =>
          cases c with
          | Z q =>
            simp only [corrParity, correctionWires, Finset.mem_union, Finset.mem_singleton] at hcs ⊢
            rw [hb_in q (mem_wires_cons_left _ p q (hcs q (Or.inl rfl))),
                ihc (fun w hw => hcs w (Or.inr hw))]
          | CZ x y =>
            simp only [corrParity, correctionWires, Finset.mem_union, Finset.mem_insert,
              Finset.mem_singleton] at hcs ⊢
            rw [hb_in x (mem_wires_cons_left _ p x (hcs x (Or.inl (Or.inl rfl)))),
                hb_in y (mem_wires_cons_left _ p y (hcs y (Or.inl (Or.inr rfl)))),
                ihc (fun w hw => hcs w (Or.inr hw))]
      have hph_eq :
          ((s.phase ^^ (m.headD false && s.basis (f t))) ^^
            corrParity (if m.headD false = true then c1.map (renameCorrection f) else c0.map (renameCorrection f))
              (writeBit s.basis (f t) false)) =
          ((s.phase ^^ (m.headD false && s.basis (f t))) ^^
            corrParity (if m.headD false = true then c1 else c0)
              (writeBit (fun w => s.basis (f w)) t false)) := by
        cases hm : m.headD false <;> simp only [hm, Bool.false_eq_true, ↓reduceIte, corrParity_rename]
        · congr 1; exact hcp_congr c0 (fun w hw => by simp [Instr.wires, hw])
        · congr 1; exact hcp_congr c1 (fun w hw => by simp [Instr.wires, hw])
      have hres := hstep_run
        ⟨(s.phase ^^ (m.headD false && s.basis (f t))) ^^
          corrParity (if m.headD false = true then c1.map (renameCorrection f) else c0.map (renameCorrection f))
            (writeBit s.basis (f t) false),
         writeBit s.basis (f t) false⟩
        ((s.phase ^^ (m.headD false && s.basis (f t))) ^^
          corrParity (if m.headD false = true then c1.map (renameCorrection f) else c0.map (renameCorrection f))
            (writeBit s.basis (f t) false))
        t ht false m.tail rfl
      simp only [renameProgram, List.map_cons, renameInstr, run, measureAndCorrect, correct_eq, pullF]
      rw [← hph_eq]
      exact hres

/-- `RefP` survives `renameProgram f` whenever `f` is injective on `wires Q`. -/
theorem RefP.renameOn {P Q : Program} {d : Nat} (f : Wire → Wire) (h : RefP P Q d)
    (hf : ∀ a ∈ wires Q, ∀ b ∈ wires Q, f a = f b → a = b) :
    RefP (renameProgram f P) (renameProgram f Q) d where
  sim := by
    intro s hpc m
    have hpcQ : PhaseConst Q (pullF f s) := fun m1 m2 => by
      have e1 := (run_rename_on f Q hf m1 s).1
      have e2 := (run_rename_on f Q hf m2 s).1
      rw [← e1, ← e2]; exact hpc m1 m2
    obtain ⟨m', hm'⟩ := h.sim (pullF f s) hpcQ m
    refine ⟨m', state_eq ?_ ?_⟩
    · have hfp : ∀ a ∈ wires P, ∀ b ∈ wires P, f a = f b → a = b :=
        fun a ha b hb => hf a (h.wsub ha) b (h.wsub hb)
      rw [(run_rename_on f P hfp m s).1, (run_rename_on f Q hf m' s).1, hm']
    · funext w
      have hfp : ∀ a ∈ wires P, ∀ b ∈ wires P, f a = f b → a = b :=
        fun a ha b hb => hf a (h.wsub ha) b (h.wsub hb)
      by_cases hex : ∃ a ∈ wires Q, f a = w
      · obtain ⟨a, haQ, rfl⟩ := hex
        rw [(run_rename_on f Q hf m' s).2.1 a haQ, ← hm']
        by_cases haP : a ∈ wires P
        · exact (run_rename_on f P hfp m s).2.1 a haP
        · have hfa : ∀ x ∈ wires P, f x ≠ f a := fun x hx e => haP (hf x (h.wsub hx) a haQ e ▸ hx)
          rw [(run_rename_on f P hfp m s).2.2 (f a) hfa, run_preserves_outside P m (pullF f s) a haP]
          rfl
      · push_neg at hex
        rw [(run_rename_on f P hfp m s).2.2 w (fun a ha => hex a (h.wsub ha)),
            (run_rename_on f Q hf m' s).2.2 w hex]
  phys hq := gatePhysical_rename_support f P (fun a ha b hb => hf a (h.wsub ha) b (h.wsub hb))
    (h.phys (by
      intro i hi
      have hi' := hq (renameInstr f i) (List.mem_map.mpr ⟨i, hi, rfl⟩)
      cases i with
      | X _ => trivial
      | CX _ _ => exact fun e => hi' (congrArg f e)
      | CCX _ _ _ => exact ⟨fun e => hi'.1 (congrArg f e), fun e => hi'.2 (congrArg f e)⟩
      | measureX _ _ _ => trivial))
  wsub := by rw [renameProgram_support, renameProgram_support]; exact Finset.image_subset_image h.wsub
  tof := by rw [(renameProgram_counts f P).1, (renameProgram_counts f Q).1]; exact h.tof
  mle := by rw [(renameProgram_counts f P).2, (renameProgram_counts f Q).2]; exact h.mle
  slots := by rw [rename_gateSlots, rename_gateSlots]; exact h.slots

theorem RefP.rename {P Q : Program} {d : Nat} (f : Wire → Wire) (hf : Function.Injective f)
    (h : RefP P Q d) : RefP (renameProgram f P) (renameProgram f Q) d :=
  h.renameOn f (fun _ _ _ _ e => hf e)

theorem RefP.flatten {Ps Qs : List Program} {ds : List Nat}
    (hlen : Ps.length = Qs.length) (hds : ds.length = Qs.length)
    (hall : ∀ i (hi : i < Qs.length), RefP (Ps[i]'(hlen ▸ hi)) (Qs[i]'hi) (ds[i]'(hds ▸ hi))) :
    RefP Ps.flatten Qs.flatten ds.sum := by
  induction Ps generalizing Qs ds with
  | nil =>
    cases Qs with
    | nil => cases ds with | nil => exact RefP.refl [] | cons _ _ => simp at hds
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases Qs with
    | nil => simp at hlen
    | cons q qs =>
      cases ds with
      | nil => simp at hds
      | cons d ds' =>
        simp only [List.flatten_cons, List.sum_cons]
        have h0 := hall 0 (Nat.zero_lt_succ _)
        have hrest := ih (Nat.succ.inj hlen) (Nat.succ.inj hds) (fun i hi => hall (i + 1) (Nat.succ_lt_succ hi))
        exact h0.app hrest

theorem c0Nil_xsProg (ws : List Wire) : c0Nil (xsProg ws) = true := by
  induction ws with | nil => rfl | cons _ _ ih => exact ih

theorem c0Nil_uChainMake (uPrev : Wire) (ps : List (Wire × Wire)) : c0Nil (uChainMake uPrev ps) = true := by
  induction ps generalizing uPrev with | nil => rfl | cons p _ ih => rcases p with ⟨b, u⟩; exact ih u

theorem c0Nil_uChainPop (uPrev : Wire) (ps : List (Wire × Wire)) : c0Nil (uChainPop uPrev ps) = true := by
  induction ps generalizing uPrev with
  | nil => rfl
  | cons p _ ih => rcases p with ⟨b, u⟩; exact c0Nil_append (ih u) rfl

theorem c0Nil_eraseList (L : Wire) (ab : List (Wire × Wire)) : c0Nil (eraseList L ab) = true := by
  induction ab with | nil => rfl | cons p _ ih => rcases p with ⟨a, b⟩; simpa [eraseList, c0Nil] using ih

theorem c0Nil_origAddCore (L c0 aP bP aL bL cL : Wire) (ts : List (Wire × Wire × Wire)) :
    c0Nil (origAddCore L c0 aP bP aL bL cL ts) = true := by
  induction ts generalizing c0 with
  | nil => rfl
  | cons t _ ih =>
    rcases t with ⟨a, b, u⟩
    simp only [origAddCore, List.cons_append, c0Nil]
    exact c0Nil_append (ih u) rfl

theorem origAddErase_eq_eraseList (L c0 aP bP aL bL cL : Wire) (ts : List (Wire × Wire × Wire)) :
    origAddErase L c0 aP bP aL bL cL ts =
      origAddCore L c0 aP bP aL bL cL ts ++
      eraseList L ((ts.map fun (t : Wire × Wire × Wire) => (t.1, t.2.1)) ++ [(aP, bP)]) := by
  unfold origAddErase
  rw [eraseList_eq_map]
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  rfl

theorem c0Nil_origAddErase (L c0 aP bP aL bL cL : Wire) (ts : List (Wire × Wire × Wire)) :
    c0Nil (origAddErase L c0 aP bP aL bL cL ts) = true := by
  rw [origAddErase_eq_eraseList]
  exact c0Nil_append (c0Nil_origAddCore _ _ _ _ _ _ _ _) (c0Nil_eraseList _ _)

theorem c0Nil_origLowCore (L c0 aP bP aL bL cL : Wire) (ts : List (Wire × Wire × Wire)) :
    c0Nil (origLowCore L c0 aP bP aL bL cL ts) = true := by
  induction ts generalizing c0 with
  | nil => rfl
  | cons t _ ih =>
    rcases t with ⟨a, b, u⟩
    simp only [origLowCore, List.cons_append, c0Nil]
    exact c0Nil_append (ih u) rfl

theorem c0Nil_origLowErase (L c0 aP bP aL bL cL : Wire) (ts : List (Wire × Wire × Wire)) :
    c0Nil (origLowErase L c0 aP bP aL bL cL ts) = true := by
  unfold origLowErase
  exact c0Nil_append (c0Nil_append (c0Nil_append (c0Nil_xsProg _) (c0Nil_origLowCore _ _ _ _ _ _ _ _))
    (c0Nil_xsProg _)) (c0Nil_eraseList _ _)

theorem gateSlots_nil : gateSlots [] = 0 := rfl

theorem gateSlots_cons (i : Instr) (p : Program) :
    gateSlots (i :: p) = instructionSlots i + gateSlots p := rfl

theorem xsProg_counts (ws : List Wire) :
    toffoliCount (xsProg ws) = 0 ∧ measurementCount (xsProg ws) = 0 ∧ gateSlots (xsProg ws) = ws.length := by
  induction ws with
  | nil => simp [xsProg, toffoliCount, measurementCount, gateSlots]
  | cons _ _ ih =>
    simp only [xsProg, toffoliCount, measurementCount, gateSlots_cons, instructionSlots, List.length_cons,
      ih.1, ih.2.1, ih.2.2]
    exact ⟨trivial, trivial, by omega⟩

theorem cxFromProg_counts (c : Wire) (ws : List Wire) :
    toffoliCount (cxFromProg c ws) = 0 ∧ measurementCount (cxFromProg c ws) = 0 ∧ gateSlots (cxFromProg c ws) = ws.length := by
  induction ws with
  | nil => simp [cxFromProg, toffoliCount, measurementCount, gateSlots]
  | cons _ _ ih =>
    simp only [cxFromProg, toffoliCount, measurementCount, gateSlots_cons, instructionSlots, List.length_cons,
      ih.1, ih.2.1, ih.2.2]
    exact ⟨trivial, trivial, by omega⟩

theorem uChainPop_counts (uPrev : Wire) (ps : List (Wire × Wire)) :
    toffoliCount (uChainPop uPrev ps) = 0 ∧ measurementCount (uChainPop uPrev ps) = ps.length ∧
    gateSlots (uChainPop uPrev ps) = 2 * ps.length := by
  induction ps generalizing uPrev with
  | nil => simp [uChainPop, toffoliCount, measurementCount, gateSlots]
  | cons p _ ih =>
    rcases p with ⟨b, u⟩
    obtain ⟨h1, h2, h3⟩ := ih u
    simp only [uChainPop, toffoliCount_append, measurementCount_append, gateSlots_append, h1, h2, h3, List.length_cons]
    refine ⟨by simp [toffoliCount], ?_, ?_⟩
    · simp [measurementCount]
    · simp [gateSlots, instructionSlots]; omega

theorem eraseList_counts (L : Wire) (ab : List (Wire × Wire)) :
    toffoliCount (eraseList L ab) = 0 ∧ measurementCount (eraseList L ab) = ab.length ∧
    gateSlots (eraseList L ab) = 2 * ab.length := by
  induction ab with
  | nil => simp [eraseList, toffoliCount, measurementCount, gateSlots]
  | cons p _ ih =>
    rcases p with ⟨a, b⟩
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [eraseList, toffoliCount, measurementCount, gateSlots_cons, instructionSlots,
      List.length_cons, List.length_nil, h1, h2, h3]
    exact ⟨trivial, by omega, by omega⟩

theorem origAddCore_counts (L c0 aP bP aL bL cL : Wire) (ts : List (Wire × Wire × Wire)) :
    toffoliCount (origAddCore L c0 aP bP aL bL cL ts) = ts.length ∧
    measurementCount (origAddCore L c0 aP bP aL bL cL ts) = ts.length + 2 ∧
    gateSlots (origAddCore L c0 aP bP aL bL cL ts) = 4 * ts.length + 6 := by
  induction ts generalizing c0 with
  | nil => simp [origAddCore, toffoliCount, measurementCount, gateSlots, instructionSlots]
  | cons t _ ih =>
    rcases t with ⟨a, b, u⟩
    obtain ⟨h1, h2, h3⟩ := ih u
    simp only [origAddCore, toffoliCount, toffoliCount_append, measurementCount, measurementCount_append,
      gateSlots_cons, gateSlots_append, instructionSlots, List.length_cons]
    rw [h1, h2, h3]
    refine ⟨by omega, by omega, by simp [gateSlots]; omega⟩

theorem origLowCore_counts (L c0 aP bP aL bL cL : Wire) (ts : List (Wire × Wire × Wire)) :
    toffoliCount (origLowCore L c0 aP bP aL bL cL ts) = ts.length ∧
    measurementCount (origLowCore L c0 aP bP aL bL cL ts) = ts.length + 2 ∧
    gateSlots (origLowCore L c0 aP bP aL bL cL ts) = 4 * ts.length + 7 := by
  induction ts generalizing c0 with
  | nil => simp [origLowCore, toffoliCount, measurementCount, gateSlots, instructionSlots]
  | cons t _ ih =>
    rcases t with ⟨a, b, u⟩
    obtain ⟨h1, h2, h3⟩ := ih u
    simp only [origLowCore, toffoliCount, toffoliCount_append, measurementCount, measurementCount_append,
      gateSlots_cons, gateSlots_append, instructionSlots, List.length_cons]
    rw [h1, h2, h3]
    refine ⟨by omega, by omega, by simp [gateSlots]; omega⟩

/-- Shared 5-gate 1-CCX mux: sets `u0 := if sel then !a0 else !s0` (starting from `u0 = false`). -/
def u0MuxMake (s0 sel a0 u0 : Wire) : Program :=
  [.CX s0 a0, .CCX sel a0 u0, .CX s0 a0, .CX s0 u0, .X u0]

/-- Shared 5-gate 0-CCX mux pop: uncomputes `u0` back to `false` with zero phase error. -/
def u0MuxPop (s0 sel a0 u0 : Wire) : Program :=
  [.X u0, .CX s0 u0, .CX s0 a0, .measureX u0 [] [.CZ sel a0], .CX s0 a0]

theorem u0MuxMake_run {s0 sel a0 u0 : Wire} (hnd : [s0, sel, a0, u0].Nodup)
    (s : State) (hu0 : s.basis u0 = false) (m : List Bool) :
    run (u0MuxMake s0 sel a0 u0) m s =
      ⟨s.phase, writeBit s.basis u0 (if s.basis sel then !s.basis a0 else !s.basis s0)⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨hss, hsa, hsu⟩, ⟨hsela, hselu⟩, ⟨hau, _⟩⟩
  apply state_eq
  · rfl
  · funext w
    simp only [u0MuxMake, run]
    by_cases hwu : w = u0
    · subst hwu
      simp only [writeBit, Function.update_self, Function.update_of_ne (Ne.symm hau),
        Function.update_of_ne hsu, Function.update_of_ne hselu, Function.update_of_ne hsa,
        Function.update_of_ne hsela, hu0, Bool.false_xor]
      cases s.basis sel <;> cases s.basis a0 <;> cases s.basis s0 <;> rfl
    · by_cases hwa : w = a0
      · subst hwa
        simp only [writeBit, Function.update_self, Function.update_of_ne hwu,
          Function.update_of_ne (Ne.symm hau), Function.update_of_ne hsa, Function.update_of_ne hsu]
        cases s.basis w <;> cases s.basis s0 <;> rfl
      · simp only [writeBit, Function.update_of_ne hwu, Function.update_of_ne hwa]

theorem u0MuxPop_run {s0 sel a0 u0 : Wire} (hnd : [s0, sel, a0, u0].Nodup)
    (s : State) (hu0 : s.basis u0 = (if s.basis sel then !s.basis a0 else !s.basis s0)) (m : List Bool) :
    run (u0MuxPop s0 sel a0 u0) m s = ⟨s.phase, writeBit s.basis u0 false⟩ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨hss, hsa, hsu⟩, ⟨hsela, hselu⟩, ⟨hau, _⟩⟩
  apply state_eq
  · simp only [u0MuxPop, run, measureAndCorrect, correct_eq]
    cases m.headD false
    · simp [corrParity]
    · simp only [Bool.true_and, ↓reduceIte, corrParity, Bool.xor_false, writeBit, Function.update_self,
        Function.update_of_ne hsu, Function.update_of_ne hselu, Function.update_of_ne (Ne.symm hau),
        Function.update_of_ne hau, Function.update_of_ne hsa, Function.update_of_ne hsela, hu0]
      cases s.phase <;> cases s.basis sel <;> cases s.basis a0 <;> cases s.basis s0 <;> rfl
  · funext w
    simp only [u0MuxPop, run, measureAndCorrect, correct_eq]
    by_cases hwu : w = u0
    · subst hwu
      simp only [writeBit, Function.update_self, Function.update_of_ne (Ne.symm hau)]
    · by_cases hwa : w = a0
      · subst hwa
        simp only [writeBit, Function.update_self, Function.update_of_ne hwu,
          Function.update_of_ne (Ne.symm hau), Function.update_of_ne hsa, Function.update_of_ne hsu]
        cases s.basis w <;> cases s.basis s0 <;> rfl
      · simp only [writeBit, Function.update_of_ne hwu, Function.update_of_ne hwa]

theorem foldAnd_zip_indep (v : Bool) (st : BasisState) (bs us1 us2 : List Wire)
    (h1 : us1.length = bs.length) (h2 : us2.length = bs.length) :
    foldAnd v st (bs.zip us1) = foldAnd v st (bs.zip us2) := by
  induction bs generalizing v us1 us2 with
  | nil => rfl
  | cons b bs ih =>
    cases us1 with
    | nil => simp at h1
    | cons u1 us1 =>
      cases us2 with
      | nil => simp at h2
      | cons u2 us2 =>
        simp only [List.zip_cons_cons, foldAnd]
        exact ih (v && st b) us1 us2 (Nat.succ.inj h1) (Nat.succ.inj h2)

theorem pairLast_zip (uPrev : Wire) (bs us : List Wire) (hlen : us.length = bs.length) :
    pairLast uPrev (bs.zip us) = us.getLastD uPrev := by
  induction bs generalizing uPrev us with
  | nil =>
    cases us with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b bs ih =>
    cases us with
    | nil => simp at hlen
    | cons u us =>
      simp only [List.zip_cons_cons, pairLast]
      rw [ih u us (Nat.succ.inj hlen)]
      cases us <;> rfl

theorem map_snd_zip (bs us : List Wire) (hlen : us.length = bs.length) :
    (bs.zip us).map Prod.snd = us := by
  induction bs generalizing us with
  | nil => cases us with | nil => rfl | cons _ _ => simp at hlen
  | cons b bs ih =>
    cases us with
    | nil => simp at hlen
    | cons u us => simp [ih us (Nat.succ.inj hlen)]

theorem mem_pairWires_zip (w : Wire) (bs us : List Wire) (hlen : us.length = bs.length) :
    w ∈ pairWires (bs.zip us) ↔ w ∈ bs ∨ w ∈ us := by
  induction bs generalizing us with
  | nil => cases us with | nil => simp [pairWires] | cons _ _ => simp at hlen
  | cons b bs ih =>
    cases us with
    | nil => simp at hlen
    | cons u us =>
      simp only [List.zip_cons_cons, pairWires, List.mem_cons, ih us (Nat.succ.inj hlen)]
      tauto

theorem nodup_pairWires_zip (bs us : List Wire) (hlen : us.length = bs.length)
    (hnd : (bs ++ us).Nodup) : (pairWires (bs.zip us)).Nodup := by
  induction bs generalizing us with
  | nil => cases us with | nil => exact List.nodup_nil | cons _ _ => simp at hlen
  | cons b bs ih =>
    cases us with
    | nil => simp at hlen
    | cons u us =>
      simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or] at hnd
      rcases hnd with ⟨⟨hb_bs, hbu, hb_us⟩, hnd_mid⟩
      rw [List.nodup_append] at hnd_mid
      rcases hnd_mid with ⟨hnd_bs, hnd_uus, hdisj⟩
      simp only [List.nodup_cons] at hnd_uus
      have hnd_rest : (bs ++ us).Nodup :=
        List.nodup_append.mpr ⟨hnd_bs, hnd_uus.2, fun x hx y hy e => hdisj x hx y (List.mem_cons_of_mem u hy) e⟩
      have hlen' := Nat.succ.inj hlen
      simp only [List.zip_cons_cons, pairWires, List.nodup_cons, List.mem_cons, mem_pairWires_zip _ _ _ hlen', not_or]
      exact ⟨⟨hbu, hb_bs, hb_us⟩, ⟨fun h => hdisj u h u (List.mem_cons_self ..) rfl, hnd_uus.1⟩, ih us hlen' hnd_rest⟩

theorem uChainLast_append (uPrev : Wire) (ts1 ts2 : List (Wire × Wire × Wire)) :
    uChainLast uPrev (ts1 ++ ts2) = uChainLast (uChainLast uPrev ts1) ts2 := by
  induction ts1 generalizing uPrev with
  | nil => rfl
  | cons t ts ih => rcases t with ⟨a, b, u⟩; exact ih u

theorem len_bWires (ts : List (Wire × Wire × Wire)) : (bWires ts).length = ts.length := by
  induction ts with | nil => rfl | cons t ts ih => rcases t with ⟨a, b, u⟩; simp [bWires, ih]

theorem len_uWires (ts : List (Wire × Wire × Wire)) : (uWires ts).length = ts.length := by
  induction ts with | nil => rfl | cons t ts ih => rcases t with ⟨a, b, u⟩; simp [uWires, ih]

theorem bWires_append (ts1 ts2 : List (Wire × Wire × Wire)) :
    bWires (ts1 ++ ts2) = bWires ts1 ++ bWires ts2 := by
  induction ts1 with | nil => rfl | cons t ts ih => rcases t with ⟨a, b, u⟩; simp [bWires, ih]

theorem uWires_append (ts1 ts2 : List (Wire × Wire × Wire)) :
    uWires (ts1 ++ ts2) = uWires ts1 ++ uWires ts2 := by
  induction ts1 with | nil => rfl | cons t ts ih => rcases t with ⟨a, b, u⟩; simp [uWires, ih]

theorem tripleWires_append (ts1 ts2 : List (Wire × Wire × Wire)) :
    tripleWires (ts1 ++ ts2) = tripleWires ts1 ++ tripleWires ts2 := by
  induction ts1 with | nil => rfl | cons t ts ih => rcases t with ⟨a, b, u⟩; simp [tripleWires, ih]

theorem zip_ts_eq (ts : List (Wire × Wire × Wire)) :
    (bWires ts).zip (uWires ts) = ts.map fun (t : Wire × Wire × Wire) => (t.2.1, t.2.2) := by
  induction ts with | nil => rfl | cons t ts ih => rcases t with ⟨a, b, u⟩; simp [bWires, uWires, ih]

theorem foldAnd_zip_ts_2 (v : Bool) (st : BasisState) (ts : List (Wire × Wire × Wire))
    (bP uP bL uL : Wire) (us : List Wire) (hlen : us.length = ts.length + 2) :
    foldAnd v st ((bWires ts ++ [bP, bL]).zip us) =
    foldAnd v st ((ts.map fun (t : Wire × Wire × Wire) => (t.2.1, t.2.2)) ++ [(bP, uP), (bL, uL)]) := by
  have hlen1 : (bWires ts ++ [bP, bL]).length = ts.length + 2 := by simp [len_bWires]
  have hlen2 : (uWires ts ++ [uP, uL]).length = (bWires ts ++ [bP, bL]).length := by simp [len_uWires, len_bWires]
  rw [foldAnd_zip_indep v st _ us (uWires ts ++ [uP, uL]) (hlen.trans hlen1.symm) hlen2]
  have hz : (bWires ts ++ [bP, bL]).zip (uWires ts ++ [uP, uL]) =
      (bWires ts).zip (uWires ts) ++ [(bP, uP), (bL, uL)] := by
    rw [List.zip_append (by simp [len_bWires, len_uWires])]; rfl
  rw [hz, zip_ts_eq]

theorem nodup_uWires {l : List (Wire × Wire × Wire)}
    (hnd : (tripleWires l).Nodup) : (uWires l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rcases x with ⟨a, b, u⟩
    simp only [tripleWires, List.nodup_cons, List.mem_cons, not_or] at hnd
    exact List.nodup_cons.mpr ⟨fun h => hnd.2.2.1 (mem_tripleWires_of_uWires h), ih hnd.2.2.2⟩

theorem foldAnd_congr_fst {v : Bool} {b1 b2 : BasisState} {ps : List (Wire × Wire)}
    (h : ∀ p ∈ ps, b1 p.1 = b2 p.1) : foldAnd v b1 ps = foldAnd v b2 ps := by
  induction ps generalizing v with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨b, u⟩
    simp only [foldAnd, h (b, u) (by simp)]
    exact ih (fun p hp => h p (by simp [hp]))

theorem foldAnd_and_left (v1 v2 : Bool) (st : BasisState) (ps : List (Wire × Wire)) :
    foldAnd (v1 && v2) st ps = (v1 && foldAnd v2 st ps) := by
  induction ps generalizing v2 with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨b, u⟩
    simp only [foldAnd, Bool.and_assoc]
    exact ih (v2 && st b)

/-- Exact `portalC` tail in `origin/master` (`portalC45_S [136..265)`, `portalCM450_S [194..379)`). -/
def portalOrig (b0 b1 a1 aP bP aL bL cL allz f3 L u0 : Wire)
    (ts : List (Wire × Wire × Wire)) : Program :=
  let bs := b0 :: b1 :: bWires ts ++ [bP, bL]
  let ps := (ts.map fun (t : Wire × Wire × Wire) => (t.2.1, t.2.2)) ++ [(bP, cL), (bL, allz)]
  xsProg bs ++
  [.CCX b0 b1 u0] ++
  uChainMake u0 ps ++
  [.CX f3 L, .CCX f3 allz L] ++
  uChainPop u0 ps ++
  [.measureX u0 [] [.CZ b0 b1]] ++
  xsProg bs ++
  [.X a1, .CCX b1 a1 u0] ++
  origAddErase L u0 aP bP aL bL cL ts ++
  [.measureX u0 [] [.CZ b1 a1], .X a1]

/-- Unified-chain `portalSuper`: saves `ts.length` Toffolis (`-13` on `portalC45_S`, `-20` on `portalCM450_S`)! -/
def portalSuper (b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 : Wire)
    (ts : List (Wire × Wire × Wire)) : Program :=
  let tsAll := ts ++ [(aP, bP, cL), (aL, bL, allz)]
  u0MuxMake b0 b1 a1 u0 ++
  [.X b1] ++ cxFromProg b1 (bWires tsAll) ++
  uChainMake u0 (tsAll.map fun (_, b, u) => (b, u)) ++
  [.CCX b1 allz tmp2, .CX f3 L, .CCX f3 tmp2 L, .measureX tmp2 [] [.CZ b1 allz]] ++
  uChainUnwind b1 L u0 tsAll ++
  [.X b1] ++
  u0MuxPop b0 b1 a1 u0

theorem getLastD_append_two (xs : List Wire) (a b d : Wire) : (xs ++ [a, b]).getLastD d = b := by
  induction xs with | nil => rfl | cons _ xs ih => cases xs <;> simpa [List.getLastD] using ih

theorem portal_counts (b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 : Wire)
    (ts : List (Wire × Wire × Wire)) (hts : 3 ≤ ts.length) :
    toffoliCount (portalSuper b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 ts) + ts.length =
      toffoliCount (portalOrig b0 b1 a1 aP bP aL bL cL allz f3 L u0 ts) ∧
    measurementCount (portalSuper b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 ts) ≤
      measurementCount (portalOrig b0 b1 a1 aP bP aL bL cL allz f3 L u0 ts) ∧
    gateSlots (portalSuper b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 ts) ≤
      gateSlots (portalOrig b0 b1 a1 aP bP aL bL cL allz f3 L u0 ts) := by
  unfold portalSuper portalOrig
  rw [origAddErase_eq_eraseList]
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    u0MuxMake, u0MuxPop, toffoliCount, measurementCount, gateSlots_cons, gateSlots_nil, instructionSlots,
    (xsProg_counts _).1, (xsProg_counts _).2.1, (xsProg_counts _).2.2,
    (cxFromProg_counts _ _).1, (cxFromProg_counts _ _).2.1, (cxFromProg_counts _ _).2.2,
    (uChainMake_counts _ _).1, (uChainMake_counts _ _).2.1, (uChainMake_counts _ _).2.2,
    (uChainPop_counts _ _).1, (uChainPop_counts _ _).2.1, (uChainPop_counts _ _).2.2,
    (uChainUnwind_counts _ _ _ _).1, (uChainUnwind_counts _ _ _ _).2.1, (uChainUnwind_counts _ _ _ _).2.2,
    (origAddCore_counts _ _ _ _ _ _ _ _).1, (origAddCore_counts _ _ _ _ _ _ _ _).2.1, (origAddCore_counts _ _ _ _ _ _ _ _).2.2,
    (eraseList_counts _ _).1, (eraseList_counts _ _).2.1, (eraseList_counts _ _).2.2,
    bWires_append, bWires, len_bWires, List.length_append, List.length_map, List.length_cons, List.length_nil]
  exact ⟨by omega, by omega, by omega⟩

/-- Complete `portal` simulation theorem: ZERO Skywalk invariants, pure `PhaseConst` + `s.basis tmp2 = false`! -/
theorem portal_sim (b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 : Wire)
    (ts : List (Wire × Wire × Wire))
    (hnd : (b0 :: b1 :: a1 :: aP :: bP :: aL :: bL :: cL :: allz :: f3 :: L :: u0 :: tmp2 :: tripleWires ts).Nodup)
    (s : State) (htmp2 : s.basis tmp2 = false)
    (hpc : PhaseConst (portalOrig b0 b1 a1 aP bP aL bL cL allz f3 L u0 ts) s) :
    ∀ m : List Bool,
      run (portalSuper b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 ts) m s =
      run (portalOrig b0 b1 a1 aP bP aL bL cL allz f3 L u0 ts) [] s := by
  have hnd_orig := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  rcases hnd with ⟨⟨hb0b1, hb0a1, hb0aP, hb0bP, hb0aL, hb0bL, hb0cL, hb0az, hb0f3, hb0L, hb0u0, hb0t2, hb0R⟩,
                   ⟨hb1a1, hb1aP, hb1bP, hb1aL, hb1bL, hb1cL, hb1az, hb1f3, hb1L, hb1u0, hb1t2, hb1R⟩,
                   ⟨ha1aP, ha1bP, ha1aL, ha1bL, ha1cL, ha1az, ha1f3, ha1L, ha1u0, ha1t2, ha1R⟩,
                   ⟨haPbP, haPaL, haPbL, haPcL, haPaz, haPf3, haPL, haPu0, haPt2, haPR⟩,
                   ⟨hbPaL, hbPbL, hbPcL, hbPaz, hbPf3, hbPL, hbPu0, hbPt2, hbPR⟩,
                   ⟨haLbL, haLcL, haLaz, haLf3, haLL, haLu0, haLt2, haLR⟩,
                   ⟨hbLcL, hbLaz, hbLf3, hbLL, hbLu0, hbLt2, hbLR⟩,
                   ⟨hcLaz, hcLf3, hcLL, hcLu0, hcLt2, hcLR⟩,
                   ⟨hazf3, hazL, hazu0, hazt2, hazR⟩,
                   ⟨hf3L, hf3u0, hf3t2, hf3R⟩,
                   ⟨hLu0, hLt2, hLR⟩,
                   ⟨hu0t2, hu0R⟩,
                   ⟨ht2R, hndR⟩⟩
  set bs := b0 :: b1 :: bWires ts ++ [bP, bL]
  set ps := (ts.map fun (t : Wire × Wire × Wire) => (t.2.1, t.2.2)) ++ [(bP, cL), (bL, allz)]
  set psAll := (b1, u0) :: ps
  set tsAll := ts ++ [(aP, bP, cL), (aL, bL, allz)]
  have hnd_bs : bs.Nodup := by
    simp only [bs, List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or]
    refine ⟨⟨hb0b1, fun h => hb0R (mem_tripleWires_of_bWires h), hb0bP, hb0bL, List.not_mem_nil⟩,
      ⟨fun h => hb1R (mem_tripleWires_of_bWires h), hb1bP, hb1bL, List.not_mem_nil⟩, ?_⟩
    rw [List.nodup_append]
    refine ⟨nodup_bWires hndR, by simp [hbPbL], fun w1 hw1 w2 hw2 e => ?_⟩
    subst e; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
    rcases hw2 with rfl | rfl
    · exact hbPR (mem_tripleWires_of_bWires hw1)
    · exact hbLR (mem_tripleWires_of_bWires hw1)
  have hps_eq : ps = (bWires ts ++ [bP, bL]).zip (uWires ts ++ [cL, allz]) := by
    rw [List.zip_append (by simp [len_bWires, len_uWires]), zip_ts_eq]; rfl
  have hps_snd : ps.map Prod.snd = uWires ts ++ [cL, allz] := by
    rw [hps_eq, map_snd_zip _ _ (by simp [len_bWires, len_uWires])]
  have hpsAll_snd : psAll.map Prod.snd = u0 :: uWires ts ++ [cL, allz] := by simp [psAll, hps_snd]
  have hpsAll_last : pairLast b0 psAll = allz := by
    simp only [psAll, pairLast]
    rw [hps_eq, pairLast_zip _ _ _ (by simp [len_bWires, len_uWires])]
    exact getLastD_append_two (uWires ts) cL allz u0
  have hnd_psAll : (b0 :: pairWires psAll).Nodup := by
    have hnd_bu : ((b1 :: bWires ts ++ [bP, bL]) ++ (u0 :: uWires ts ++ [cL, allz])).Nodup := by
      -- Build directly via List.nodup_append
      have h1 : (b1 :: bWires ts ++ [bP, bL]).Nodup := (List.nodup_cons.mp hnd_bs).2
      have h2 : (u0 :: uWires ts ++ [cL, allz]).Nodup := by
        simp only [List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or]
        refine ⟨⟨fun h => hu0R (mem_tripleWires_of_uWires h), Ne.symm hcLu0, Ne.symm hazu0, List.not_mem_nil⟩, ?_⟩
        rw [List.nodup_append]
        refine ⟨nodup_uWires hndR, by simp [hcLaz], fun w1 hw1 w2 hw2 e => ?_⟩
        subst e; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
        rcases hw2 with rfl | rfl
        · exact hcLR (mem_tripleWires_of_uWires hw1)
        · exact hazR (mem_tripleWires_of_uWires hw1)
      rw [List.nodup_append]
      refine ⟨h1, h2, fun x hx y hy e => ?_⟩
      subst e
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | hx | rfl | rfl <;> rcases hy with rfl | hy | rfl | rfl
      · exact hb1u0 rfl
      · exact hb1R (mem_tripleWires_of_uWires hy)
      · exact hb1cL rfl
      · exact hb1az rfl
      · exact hu0R (mem_tripleWires_of_bWires hx)
      · exact not_mem_bWires_of_u hndR hy hx
      · exact hcLR (mem_tripleWires_of_bWires hx)
      · exact hazR (mem_tripleWires_of_bWires hx)
      · exact hbPu0 rfl
      · exact hbPR (mem_tripleWires_of_uWires hy)
      · exact hbPcL rfl
      · exact hbPaz rfl
      · exact hbLu0 rfl
      · exact hbLR (mem_tripleWires_of_uWires hy)
      · exact hbLcL rfl
      · exact hbLaz rfl
    have hps_zip : psAll = (b1 :: bWires ts ++ [bP, bL]).zip (u0 :: uWires ts ++ [cL, allz]) := by
      simp only [psAll, List.cons_append, List.zip_cons_cons, hps_eq]
    rw [hps_zip]
    refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_pairWires_zip _ _ (by simp [len_bWires, len_uWires]) hnd_bu⟩
    rw [mem_pairWires_zip _ _ _ (by simp [len_bWires, len_uWires])] at h
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with (rfl | h | rfl | rfl) | (rfl | h | rfl | rfl)
    · exact hb0b1 rfl
    · exact hb0R (mem_tripleWires_of_bWires h)
    · exact hb0bP rfl
    · exact hb0bL rfl
    · exact hb0u0 rfl
    · exact hb0R (mem_tripleWires_of_uWires h)
    · exact hb0cL rfl
    · exact hb0az rfl
  -- Part 1: Extract facts from `portalOrig` via `makePopChain_phaseConst` + `origAddErase_phaseConst`!
  set pLatch := uChainMake b0 psAll ++ [.CX f3 L, .CCX f3 allz L] ++ uChainPop b0 psAll
  set pAdd := origAddErase L u0 aP bP aL bL cL ts
  have hOrig_split : portalOrig b0 b1 a1 aP bP aL bL cL allz f3 L u0 ts =
      xsProg bs ++ pLatch ++ xsProg bs ++ ([.X a1, .CCX b1 a1 u0] ++ pAdd ++ [.measureX u0 [] [.CZ b1 a1], .X a1]) := by
    simp only [portalOrig, pLatch, pAdd, psAll, ps, bs, uChainMake, uChainPop, List.cons_append, List.nil_append, List.append_assoc]
  have hc0_orig : c0Nil (portalOrig b0 b1 a1 aP bP aL bL cL allz f3 L u0 ts) = true := by
    rw [hOrig_split]
    exact c0Nil_append (c0Nil_append (c0Nil_append (c0Nil_xsProg _)
      (c0Nil_append (c0Nil_append (c0Nil_uChainMake _ _) rfl) (c0Nil_uChainPop _ _)))
      (c0Nil_xsProg _))
      (c0Nil_append (c0Nil_append rfl (c0Nil_origAddErase _ _ _ _ _ _ _ _)) rfl)
  rw [hOrig_split] at hpc
  have hpc_1 : PhaseConst (xsProg bs ++ pLatch) s := phaseConst_append_left (phaseConst_append_left hpc)
  set s1 := run (xsProg bs) [] s
  have hpc_latch : PhaseConst pLatch s1 := phaseConst_append_right hpc_1 []
  have hmid_nw : ∀ w ∈ b0 :: pairWires psAll, noWrite w [.CX f3 L, .CCX f3 allz L] = true := by
    intro w hw
    have hwL : w ≠ L := by
      have hps_zip : psAll = (b1 :: bWires ts ++ [bP, bL]).zip (u0 :: uWires ts ++ [cL, allz]) := by
        simp only [psAll, List.cons_append, List.zip_cons_cons, hps_eq]
      simp only [List.mem_cons] at hw
      have hw_or : w = b0 ∨ w ∈ b1 :: bWires ts ++ [bP, bL] ∨ w ∈ u0 :: uWires ts ++ [cL, allz] := by
        rcases hw with rfl | hw
        · exact Or.inl rfl
        · rw [hps_zip, mem_pairWires_zip _ _ _ (by simp [len_bWires, len_uWires])] at hw
          exact Or.inr hw
      simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw_or
      rintro rfl
      rcases hw_or with rfl | (rfl | h | rfl | rfl) | (rfl | h | rfl | rfl)
      · exact hb0L rfl
      · exact hb1L rfl
      · exact hLR (mem_tripleWires_of_bWires h)
      · exact hbPL rfl
      · exact hbLL rfl
      · exact hLu0 rfl
      · exact hLR (mem_tripleWires_of_uWires h)
      · exact hcLL rfl
      · exact hazL rfl
    simp [noWrite, instrWrites, hwL, Ne.symm hwL]
  obtain ⟨hu0_all_s1, sMid, _, hlastMid, hagMid, _, houtLatch, huLatch⟩ :=
    makePopChain_phaseConst b0 psAll [.CX f3 L, .CCX f3 allz L] hnd_psAll hmid_nw s1 hpc_latch
  obtain ⟨_, hxs1_in, hxs1_out⟩ := run_xsProg bs hnd_bs [] s
  set s2 := run pLatch [] s1
  set s3 := run (xsProg bs) [] s2
  obtain ⟨_, hxs3_in, hxs3_out⟩ := run_xsProg bs hnd_bs [] s2
  have hnot_bs (w : Wire) (hw : w ∈ u0 :: uWires ts ++ [cL, allz]) : w ∉ bs := by
    intro h
    simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
    simp only [bs, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases hw with rfl | hw | rfl | rfl <;> rcases h with rfl | rfl | h | rfl | rfl
    · exact hb0u0 rfl
    · exact hb1u0 rfl
    · exact hu0R (mem_tripleWires_of_bWires h)
    · exact hbPu0 rfl
    · exact hbLu0 rfl
    · exact hb0R (mem_tripleWires_of_uWires hw)
    · exact hb1R (mem_tripleWires_of_uWires hw)
    · exact not_mem_bWires_of_u hndR hw h
    · exact hbPR (mem_tripleWires_of_uWires hw)
    · exact hbLR (mem_tripleWires_of_uWires hw)
    · exact hb0cL rfl
    · exact hb1cL rfl
    · exact hcLR (mem_tripleWires_of_bWires h)
    · exact hbPcL rfl
    · exact hbLcL rfl
    · exact hb0az rfl
    · exact hb1az rfl
    · exact hazR (mem_tripleWires_of_bWires h)
    · exact hbPaz rfl
    · exact hbLaz rfl
  have hu0_all (w : Wire) (hw : w ∈ u0 :: uWires ts ++ [cL, allz]) : s.basis w = false := by
    rw [← hxs1_out w (hnot_bs w hw)]
    exact hu0_all_s1 w (by rw [hpsAll_snd]; exact hw)
  have hallz_val : sMid.basis allz = (!s.basis b0 && !s.basis b1 && foldAnd true (fun w => !s.basis w) ps) := by
    rw [← hpsAll_last, hlastMid]
    simp only [psAll, foldAnd]
    rw [hxs1_in b0 (by simp [bs]), hxs1_in b1 (by simp [bs])]
    have hcongr : foldAnd (!s.basis b0 && !s.basis b1) s1.basis ps =
        foldAnd (!s.basis b0 && !s.basis b1) (fun w => !s.basis w) ps :=
      foldAnd_congr_fst (fun p hp => by
        have hp1 : p.1 ∈ bWires ts ++ [bP, bL] := by
          simp only [ps, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with ⟨⟨a, b, u⟩, hm, rfl⟩ | rfl | rfl
          · exact List.mem_append_left _ (mem_bWires_of_mem hm)
          · simp
          · simp
        exact hxs1_in p.1 (by simp only [bs, List.cons_append, List.mem_cons]; right; right; exact hp1))
    rw [hcongr, ← Bool.and_true (!s.basis b0 && !s.basis b1), foldAnd_and_left, Bool.and_true]
  set allz_v := !s.basis b0 && !s.basis b1 && foldAnd true (fun w => !s.basis w) ps
  set L_out := s.basis L ^^ (s.basis f3 && !allz_v)
  have hf3_not_u : f3 ∉ psAll.map Prod.snd := by
    rw [hpsAll_snd]; simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
    exact ⟨hf3u0, fun h => hf3R (mem_tripleWires_of_uWires h), Ne.symm hcLf3, Ne.symm hazf3⟩
  have hL_not_u : L ∉ psAll.map Prod.snd := by
    rw [hpsAll_snd]; simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
    exact ⟨hLu0, fun h => hLR (mem_tripleWires_of_uWires h), Ne.symm hcLL, Ne.symm hazL⟩
  have hf3_not_bs : f3 ∉ bs := by
    simp only [bs, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
    exact ⟨Ne.symm hb0f3, Ne.symm hb1f3, fun h => hf3R (mem_tripleWires_of_bWires h), Ne.symm hbPf3, Ne.symm hbLf3⟩
  have hL_not_bs : L ∉ bs := by
    simp only [bs, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
    exact ⟨Ne.symm hb0L, Ne.symm hb1L, fun h => hLR (mem_tripleWires_of_bWires h), Ne.symm hbPL, Ne.symm hbLL⟩
  have hsMid_f3 : sMid.basis f3 = s.basis f3 := (hagMid f3 hf3_not_u).trans (hxs1_out f3 hf3_not_bs)
  have hsMid_L : sMid.basis L = s.basis L := (hagMid L hL_not_u).trans (hxs1_out L hL_not_bs)
  have hs2_L : s2.basis L = L_out := by
    rw [houtLatch L hL_not_u]
    simp only [run, writeBit, Function.update_self, Function.update_of_ne hf3L, Function.update_of_ne hazL,
      hsMid_L, hsMid_f3, hallz_val, L_out]
    cases s.basis L <;> cases s.basis f3 <;> cases allz_v <;> rfl
  have hs2_other (w : Wire) (hwL : w ≠ L) : s2.basis w = s1.basis w := by
    by_cases hwu : w ∈ psAll.map Prod.snd
    · rw [huLatch w hwu, hu0_all_s1 w hwu]
    · rw [houtLatch w hwu]
      simp only [run, writeBit, Function.update_of_ne hwL, hagMid w hwu]
  have hs3_L : s3.basis L = L_out := (hxs3_out L hL_not_bs).trans hs2_L
  have hs3_other (w : Wire) (hwL : w ≠ L) : s3.basis w = s.basis w := by
    by_cases hwb : w ∈ bs
    · rw [hxs3_in w hwb, hs2_other w hwL, hxs1_in w hwb, Bool.not_not]
    · rw [hxs3_out w hwb, hs2_other w hwL, hxs1_out w hwb]
  -- Extract addEraseInv from the second half of `portalOrig`!
  have hpc_half2 : PhaseConst ([.X a1, .CCX b1 a1 u0] ++ pAdd ++ [.measureX u0 [] [.CZ b1 a1], .X a1]) s3 := by
    have h := phaseConst_append_right hpc []
    simpa only [s3, s2, s1, run_append, List.take_nil, List.drop_nil] using h
  set s4 := run [.X a1, .CCX b1 a1 u0] [] s3
  have hpc_pAdd : PhaseConst pAdd s4 :=
    phaseConst_append_right (phaseConst_append_left hpc_half2) []
  have hnd_add : (L :: u0 :: aP :: bP :: aL :: bL :: cL :: tripleWires ts).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨hLu0, Ne.symm haPL, Ne.symm hbPL, Ne.symm haLL, Ne.symm hbLL, Ne.symm hcLL, hLR⟩,
      ⟨Ne.symm haPu0, Ne.symm hbPu0, Ne.symm haLu0, Ne.symm hbLu0, Ne.symm hcLu0, hu0R⟩,
      ⟨haPbP, haPaL, haPbL, haPcL, haPR⟩, ⟨hbPaL, hbPbL, hbPcL, hbPR⟩,
      ⟨haLbL, haLcL, haLR⟩, ⟨hbLcL, hbLR⟩, ⟨hcLR, hndR⟩⟩
  obtain ⟨_, hadd_s4, _, hbLo_orig, hbPo_orig, hbo_orig, huo_orig, hoto_orig⟩ :=
    origAddErase_phaseConst L u0 aP bP aL bL cL ts hnd_add s4 hpc_pAdd
  -- Compute exact `s4` values
  have hs3_u0 : s3.basis u0 = false := (hs3_other u0 (Ne.symm hLu0)).trans (hu0_all u0 (by simp))
  have hs4_L : s4.basis L = L_out := by
    simp only [s4, run, writeBit, Function.update_of_ne hLu0, Function.update_of_ne (Ne.symm ha1L), hs3_L]
  have hs4_u0 : s4.basis u0 = (s.basis b1 && !s.basis a1) := by
    simp only [s4, run, writeBit, Function.update_self, Function.update_of_ne hb1a1, Function.update_of_ne (Ne.symm ha1u0),
      hs3_u0, hs3_other b1 hb1L, hs3_other a1 ha1L, Bool.false_xor]
  have hs4_other (w : Wire) (hw1 : w ≠ a1) (hw2 : w ≠ u0) (hw3 : w ≠ L) : s4.basis w = s.basis w := by
    simp only [s4, run, writeBit, Function.update_of_ne hw2, Function.update_of_ne hw1, hs3_other w hw3]
  -- Transfer `addEraseInv` from `s4` to `s`!
  have hadd_s : addEraseInv L_out (if s.basis b1 then !s.basis a1 else false) s.basis aP bP aL bL ts := by
    have hif : (s.basis b1 && !s.basis a1) = (if s.basis b1 then !s.basis a1 else false) := by cases s.basis b1 <;> rfl
    rw [hs4_L, hs4_u0, hif] at hadd_s4
    suffices ∀ (cV : Bool) (l : List (Wire × Wire × Wire)),
        (∀ a b u, (a, b, u) ∈ l → a ≠ a1 ∧ a ≠ u0 ∧ a ≠ L ∧ b ≠ a1 ∧ b ≠ u0 ∧ b ≠ L ∧ u ≠ a1 ∧ u ≠ u0 ∧ u ≠ L) →
        addEraseInv L_out cV s4.basis aP bP aL bL l →
        addEraseInv L_out cV s.basis aP bP aL bL l by
      refine this _ ts (fun a b u hm => ?_) hadd_s4
      have ham := mem_tripleWires_of_a hm
      have hbm := mem_tripleWires_of_bWires (mem_bWires_of_mem hm)
      have hum := mem_tripleWires_of_uWires (mem_uWires_of_mem hm)
      exact ⟨fun e => ha1R (e ▸ ham), fun e => hu0R (e ▸ ham), fun e => hLR (e ▸ ham),
             fun e => ha1R (e ▸ hbm), fun e => hu0R (e ▸ hbm), fun e => hLR (e ▸ hbm),
             fun e => ha1R (e ▸ hum), fun e => hu0R (e ▸ hum), fun e => hLR (e ▸ hum)⟩
    intro cV l hdisj hl
    induction l generalizing cV with
    | nil =>
      rcases hl with ⟨h1, h2⟩
      simp only [addEraseInv]
      rw [hs4_other bP (Ne.symm ha1bP) hbPu0 hbPL, hs4_other aP (Ne.symm ha1aP) haPu0 haPL] at h1
      rw [hs4_other bL (Ne.symm ha1bL) hbLu0 hbLL, hs4_other aL (Ne.symm ha1aL) haLu0 haLL,
          hs4_other bP (Ne.symm ha1bP) hbPu0 hbPL] at h2
      exact ⟨h1, h2⟩
    | cons x xs ihx =>
      rcases x with ⟨a, b, u⟩
      rcases hl with ⟨h1, h2, h3⟩
      rcases hdisj a b u (by simp) with ⟨ha1', hau', haL', hb1', hbu', hbL', hu1', huu', huL'⟩
      rw [hs4_other u hu1' huu' huL'] at h1
      rw [hs4_other b hb1' hbu' hbL', hs4_other a ha1' hau' haL'] at h2
      rw [hs4_other b hb1' hbu' hbL'] at h3
      exact ⟨h1, h2, ihx _ (fun a' b' u' hm => hdisj a' b' u' (by simp [hm])) h3⟩
  -- Part 2: Execute `portalSuper` on `s` using `u0MuxMake_run`, `run_cxFromProg`, `uChain_spec`, `u0MuxPop_run`!
  intro m
  set p1 : Program := u0MuxMake b0 b1 a1 u0
  set p2 : Program := [.X b1] ++ cxFromProg b1 (bWires tsAll)
  set pMid : Program := [.CCX b1 allz tmp2, .CX f3 L, .CCX f3 tmp2 L, .measureX tmp2 [] [.CZ b1 allz]]
  set pChain : Program := uChainMake u0 (tsAll.map fun (_, b, u) => (b, u)) ++ pMid ++ uChainUnwind b1 L u0 tsAll
  set pTail : Program := [.X b1] ++ u0MuxPop b0 b1 a1 u0
  have hSup_split : portalSuper b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 ts =
      p1 ++ p2 ++ pChain ++ pTail := by
    simp only [portalSuper, p1, p2, pMid, pChain, pTail, tsAll, List.append_assoc]
  rw [hSup_split, run_append (p1 ++ p2 ++ pChain) pTail, run_append (p1 ++ p2) pChain, run_append p1 p2]
  have hnd_mux : [b0, b1, a1, u0].Nodup := by simp [hb0b1, hb0a1, hb0u0, hb1a1, hb1u0, ha1u0]
  have h1_run : ∀ m1, run p1 m1 s =
      ⟨s.phase, writeBit s.basis u0 (if s.basis b1 then !s.basis a1 else !s.basis b0)⟩ :=
    fun m1 => u0MuxMake_run hnd_mux s (hu0_all u0 (by simp)) m1
  set q1 : State := ⟨s.phase, writeBit s.basis u0 (if s.basis b1 then !s.basis a1 else !s.basis b0)⟩
  have hnd_bAll : (bWires tsAll).Nodup := by
    rw [bWires_append]; simp only [bWires]
    exact (List.nodup_cons.mp (List.nodup_cons.mp hnd_bs).2).2
  have hb1_nbAll : b1 ∉ bWires tsAll := by
    rw [bWires_append]; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => hb1R (mem_tripleWires_of_bWires h), hb1bP, hb1bL⟩
  set q1' : State := ⟨s.phase, writeBit q1.basis b1 (!s.basis b1)⟩
  have hq1_b1 : q1.basis b1 = s.basis b1 := by simp [q1, writeBit, Function.update_of_ne hb1u0]
  have hq1'_b1 : q1'.basis b1 = !s.basis b1 := by simp [q1', writeBit]
  set q2 := run (cxFromProg b1 (bWires tsAll)) [] q1'
  have hq2_run : ∀ m2, run p2 m2 q1 = q2 := fun m2 => by
    obtain ⟨hph_m, hin_m, hout_m⟩ := run_cxFromProg b1 (bWires tsAll) hb1_nbAll hnd_bAll m2 q1'
    obtain ⟨hph_0, hin_0, hout_0⟩ := run_cxFromProg b1 (bWires tsAll) hb1_nbAll hnd_bAll [] q1'
    have hstep : run p2 m2 q1 = run (cxFromProg b1 (bWires tsAll)) m2 q1' := by
      simp only [p2, List.cons_append, List.nil_append, run, hq1_b1]; rfl
    rw [hstep]
    apply state_eq (hph_m.trans hph_0.symm)
    funext w
    by_cases hw : w ∈ bWires tsAll
    · exact (hin_m w hw).trans (hin_0 w hw).symm
    · exact (hout_m w hw).trans (hout_0 w hw).symm
  obtain ⟨hq2_ph', hq2_in, hq2_out'⟩ := run_cxFromProg b1 (bWires tsAll) hb1_nbAll hnd_bAll [] q1'
  have hq2_in' : ∀ w ∈ bWires tsAll, q2.basis w = (s.basis w ^^ !s.basis b1) := fun w hw => by
    rw [hq2_in w hw, hq1'_b1]
    have hwb1 : w ≠ b1 := fun e => hb1_nbAll (e ▸ hw)
    have hwu0 : w ≠ u0 := fun e => by
      rw [e, bWires_append] at hw; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw | rfl | rfl
      · exact hu0R (mem_tripleWires_of_bWires hw)
      · exact hbPu0 rfl
      · exact hbLu0 rfl
    simp [q1', q1, writeBit, Function.update_of_ne hwb1, Function.update_of_ne hwu0]
  have hnd_chain : (b1 :: L :: u0 :: tripleWires tsAll).Nodup := by
    rw [tripleWires_append]
    simp only [tripleWires, List.nodup_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨⟨hb1L, hb1u0, hb1R, hb1aP, hb1bP, hb1cL, hb1aL, hb1bL, hb1az⟩,
      ⟨hLu0, hLR, Ne.symm haPL, Ne.symm hbPL, Ne.symm hcLL, Ne.symm haLL, Ne.symm hbLL, Ne.symm hazL⟩,
      ⟨hu0R, Ne.symm haPu0, Ne.symm hbPu0, Ne.symm hcLu0, Ne.symm haLu0, Ne.symm hbLu0, Ne.symm hazu0⟩, ?_⟩
    rw [List.nodup_append]
    refine ⟨hndR, by simp [haPbP, haPcL, haPaL, haPbL, haPaz, hbPcL, hbPaL, hbPbL, hbPaz, hcLaz, haLcL, hbLcL, haLbL, haLaz, hbLaz, Ne.symm haLcL, Ne.symm hbLcL],
      fun x hx y hy e => ?_⟩
    subst e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact haPR hx
    · exact hbPR hx
    · exact hcLR hx
    · exact haLR hx
    · exact hbLR hx
    · exact hazR hx
  have hq2_u0 : q2.basis u0 = (if s.basis b1 then !s.basis a1 else !s.basis b0) := by
    rw [hq2_out' u0 (fun h => by
      rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | rfl | rfl
      · exact hu0R (mem_tripleWires_of_bWires h)
      · exact hbPu0 rfl
      · exact hbLu0 rfl)]
    simp [q1', q1, writeBit, Function.update_of_ne (Ne.symm hb1u0)]
  have hq2_b1 : q2.basis b1 = !s.basis b1 := (hq2_out' b1 hb1_nbAll).trans hq1'_b1
  have hq2_other (w : Wire) (h1 : w ≠ u0) (h2 : w ≠ b1) (h3 : w ∉ bWires tsAll) : q2.basis w = s.basis w := by
    rw [hq2_out' w h3]; simp [q1', q1, writeBit, Function.update_of_ne h2, Function.update_of_ne h1]
  -- Apply bridge lemma `uChainInv_of_addEraseInv`!
  have hbridge := uChainInv_of_addEraseInv (s.basis b1) L_out (!s.basis a1) (!s.basis b0)
    s.basis q2.basis aP bP cL aL bL allz ts
    ((hq2_other cL hcLu0 (Ne.symm hb1cL) (fun h => by
      rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | rfl | rfl
      · exact hcLR (mem_tripleWires_of_bWires h)
      · exact hbPcL rfl
      · exact hbLcL rfl)).trans (hu0_all cL (by simp)))
    ((hq2_other allz hazu0 (Ne.symm hb1az) (fun h => by
      rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | rfl | rfl
      · exact hazR (mem_tripleWires_of_bWires h)
      · exact hbPaz rfl
      · exact hbLaz rfl)).trans (hu0_all allz (by simp)))
    (fun w hw => hq2_other w (fun e => hu0R (e ▸ mem_tripleWires_of_uWires hw))
      (fun e => hb1R (e ▸ mem_tripleWires_of_uWires hw))
      (fun h => by
        rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | rfl | rfl
        · exact not_mem_bWires_of_u hndR hw h
        · exact hbPR (mem_tripleWires_of_uWires hw)
        · exact hbLR (mem_tripleWires_of_uWires hw)))
    (fun a b u hm => hq2_other a (fun e => hu0R (e ▸ mem_tripleWires_of_a hm))
      (fun e => hb1R (e ▸ mem_tripleWires_of_a hm))
      (fun h => by
        rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | rfl | rfl
        · exact not_mem_bWires_of_a hndR hm h
        · exact hbPR (mem_tripleWires_of_a hm)
        · exact hbLR (mem_tripleWires_of_a hm)))
    (hq2_other aP haPu0 (Ne.symm hb1aP) (fun h => by
      rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | rfl | rfl
      · exact haPR (mem_tripleWires_of_bWires h)
      · exact haPbP rfl
      · exact haPbL rfl))
    (hq2_other aL haLu0 (Ne.symm hb1aL) (fun h => by
      rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | rfl | rfl
      · exact haLR (mem_tripleWires_of_bWires h)
      · exact hbPaL rfl
      · exact haLbL rfl))
    (fun w hw => hq2_in' w (by rw [bWires_append]; exact hw))
    hadd_s
  have hlast_tsAll : uChainLast u0 tsAll = allz := by
    rw [uChainLast_append]; rfl
  have hmid_spec : ∀ st : State, ∀ mm : List Bool,
      st.basis (uChainLast u0 tsAll) = uChainTop (q2.basis u0) q2.basis tsAll →
      (∀ w, w ∉ uWires tsAll → st.basis w = q2.basis w) →
      run pMid mm st = ⟨st.phase, postMid L L_out none st.basis⟩ := by
    intro st mm htop hst
    have hnotu (w : Wire) (h1 : w ∉ tripleWires ts) (h2 : w ≠ cL) (h3 : w ≠ allz) : w ∉ uWires tsAll := by
      rw [uWires_append]; simp only [uWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => h1 (mem_tripleWires_of_uWires h), h2, h3⟩
    have hst_b1 : st.basis b1 = !s.basis b1 := (hst b1 (hnotu b1 hb1R hb1cL hb1az)).trans hq2_b1
    have hst_t2 : st.basis tmp2 = false :=
      (hst tmp2 (hnotu tmp2 ht2R (Ne.symm hcLt2) (Ne.symm hazt2))).trans
        ((hq2_other tmp2 (Ne.symm hu0t2) (Ne.symm hb1t2) (fun h => by
          rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | rfl | rfl
          · exact ht2R (mem_tripleWires_of_bWires h)
          · exact hbPt2 rfl
          · exact hbLt2 rfl)).trans htmp2)
    have hst_f3 : st.basis f3 = s.basis f3 :=
      (hst f3 (hnotu f3 hf3R (Ne.symm hcLf3) (Ne.symm hazf3))).trans
        (hq2_other f3 hf3u0 (Ne.symm hb1f3) (fun h => by
          rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | rfl | rfl
          · exact hf3R (mem_tripleWires_of_bWires h)
          · exact hbPf3 rfl
          · exact hbLf3 rfl))
    have hst_L : st.basis L = s.basis L :=
      (hst L (hnotu L hLR (Ne.symm hcLL) (Ne.symm hazL))).trans
        (hq2_other L hLu0 (Ne.symm hb1L) (fun h => by
          rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | rfl | rfl
          · exact hLR (mem_tripleWires_of_bWires h)
          · exact hbPL rfl
          · exact hbLL rfl))
    have hprod : (st.basis b1 && st.basis allz) = allz_v := by
      rw [hst_b1, ← hlast_tsAll, htop, hq2_u0]
      cases hb1 : s.basis b1
      · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        rw [hbridge.2 hb1]
        simp only [allz_v, hb1, Bool.not_false, Bool.and_true, ps]
        rw [← Bool.and_true (!s.basis b0), foldAnd_and_left, Bool.and_true]
      · simp [allz_v, hb1]
    apply state_eq
    · simp only [pMid, run, measureAndCorrect, correct_eq]
      cases mm.headD false
      · simp [corrParity]
      · simp only [Bool.true_and, ↓reduceIte, corrParity, Bool.xor_false, writeBit, Function.update_self,
          Function.update_of_ne (Ne.symm hLt2), Function.update_of_ne hLt2,
          Function.update_of_ne hb1L, Function.update_of_ne hb1t2,
          Function.update_of_ne hazL, Function.update_of_ne hazt2,
          Function.update_of_ne hf3L, Function.update_of_ne hf3t2, hst_t2, Bool.false_xor]
        cases st.phase <;> cases (st.basis b1 && st.basis allz) <;> rfl
    · funext w
      simp only [pMid, run, measureAndCorrect, correct_eq, postMid]
      by_cases hwL : w = L
      · subst hwL
        simp only [writeBit, Function.update_self, Function.update_of_ne hLt2, Function.update_of_ne (Ne.symm hLt2),
          Function.update_of_ne hf3L, Function.update_of_ne hf3t2, hst_t2, Bool.false_xor, hprod, hst_f3, hst_L, L_out]
        cases s.basis w <;> cases s.basis f3 <;> cases allz_v <;> rfl
      · by_cases hwt : w = tmp2
        · subst hwt
          simp only [writeBit, Function.update_self, Function.update_of_ne hwL, hst_t2]
        · simp only [writeBit, Function.update_of_ne hwt, Function.update_of_ne hwL]
  set mChain := ((m.take (measurementCount (p1 ++ p2 ++ pChain))).drop (measurementCount (p1 ++ p2)))
  have hchain := uChain_spec b1 L u0 tsAll pMid (s.basis b1) L_out none hnd_chain (fun _ h => by cases h)
    q2 mChain hq2_b1 (hq2_u0.symm ▸ hbridge.1) hmid_spec
  set q3 := run pChain mChain q2
  obtain ⟨hq3_ph, hq3_L, _, hq3_b, hq3_u, hq3_ot⟩ := hchain
  -- Run `pTail = [.X b1] ++ u0MuxPop b0 b1 a1 u0` on `q3`!
  have hq3_b1 : q3.basis b1 = !s.basis b1 :=
    (hq3_ot b1 hb1L (by simp) hb1_nbAll (fun h => by
      rw [uWires_append] at h; simp only [uWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | rfl | rfl
      · exact hb1R (mem_tripleWires_of_uWires h)
      · exact hb1cL rfl
      · exact hb1az rfl)).trans hq2_b1
  have hq3_u0 : q3.basis u0 = (if s.basis b1 then !s.basis a1 else !s.basis b0) :=
    (hq3_ot u0 (Ne.symm hLu0) (by simp)
      (fun h => by
        rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | rfl | rfl
        · exact hu0R (mem_tripleWires_of_bWires h)
        · exact hbPu0 rfl
        · exact hbLu0 rfl)
      (fun h => by
        rw [uWires_append] at h; simp only [uWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | rfl | rfl
        · exact hu0R (mem_tripleWires_of_uWires h)
        · exact hcLu0 rfl
        · exact hazu0 rfl)).trans hq2_u0
  have hq3_b0 : q3.basis b0 = s.basis b0 :=
    (hq3_ot b0 hb0L (by simp)
      (fun h => by
        rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | rfl | rfl
        · exact hb0R (mem_tripleWires_of_bWires h)
        · exact hb0bP rfl
        · exact hb0bL rfl)
      (fun h => by
        rw [uWires_append] at h; simp only [uWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | rfl | rfl
        · exact hb0R (mem_tripleWires_of_uWires h)
        · exact hb0cL rfl
        · exact hb0az rfl)).trans
      (hq2_other b0 hb0u0 hb0b1 (fun h => by
        rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | rfl | rfl
        · exact hb0R (mem_tripleWires_of_bWires h)
        · exact hb0bP rfl
        · exact hb0bL rfl))
  have hq3_a1 : q3.basis a1 = s.basis a1 :=
    (hq3_ot a1 ha1L (by simp)
      (fun h => by
        rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | rfl | rfl
        · exact ha1R (mem_tripleWires_of_bWires h)
        · exact ha1bP rfl
        · exact ha1bL rfl)
      (fun h => by
        rw [uWires_append] at h; simp only [uWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | rfl | rfl
        · exact ha1R (mem_tripleWires_of_uWires h)
        · exact ha1cL rfl
        · exact ha1az rfl)).trans
      (hq2_other a1 ha1u0 (Ne.symm hb1a1) (fun h => by
        rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | rfl | rfl
        · exact ha1R (mem_tripleWires_of_bWires h)
        · exact ha1bP rfl
        · exact ha1bL rfl))
  set q3' : State := ⟨q3.phase, writeBit q3.basis b1 (s.basis b1)⟩
  have hq4_eq : ∀ m4, run pTail m4 q3 =
      ⟨q3.phase, writeBit q3'.basis u0 false⟩ := fun m4 => by
    simp only [pTail, List.cons_append, List.nil_append, run, hq3_b1, Bool.not_not]
    exact u0MuxPop_run hnd_mux q3' (by
      simp only [q3', writeBit, Function.update_self, Function.update_of_ne (Ne.symm hb1u0),
        Function.update_of_ne (Ne.symm hb1a1), Function.update_of_ne hb0b1, hq3_u0, hq3_a1, hq3_b0]) m4
  rw [h1_run, hq2_run]
  change run pTail (m.drop (measurementCount (p1 ++ p2 ++ pChain))) q3 = _
  rw [hq4_eq]
  apply state_eq
  · rw [hq3_ph, hq2_ph', run_nil_phase_of_c0Nil hc0_orig s]
  · funext w
    -- Compute RHS basis at `w`!
    rw [hOrig_split]
    simp only [run_append, List.take_nil, List.drop_nil]
    change (writeBit q3'.basis u0 false) w =
      (run [.measureX u0 [] [.CZ b1 a1], .X a1] [] (run pAdd [] s4)).basis w
    simp only [run, measureAndCorrect, correct_eq]
    by_cases hwu0 : w = u0
    · subst w; simp [writeBit, Function.update_of_ne (Ne.symm ha1u0)]
    · by_cases hwa1 : w = a1
      · subst w
        have ha1_out : (run pAdd [] s4).basis a1 = s4.basis a1 :=
          hoto_orig a1 ha1bL ha1bP ha1cL
            (fun h => ha1R (mem_tripleWires_of_bWires h)) (fun h => ha1R (mem_tripleWires_of_uWires h))
        simp only [writeBit, Function.update_self, Function.update_of_ne hwu0, Function.update_of_ne (Ne.symm hb1a1)]
        rw [ha1_out]
        simp only [q3', writeBit, Function.update_of_ne (Ne.symm hb1a1), hq3_a1, s4, run,
          Function.update_self, Function.update_of_ne ha1u0, hs3_other a1 ha1L, Bool.not_not]
      · by_cases hwL : w = L
        · subst w
          have hL_out : (run pAdd [] s4).basis L = s4.basis L :=
            hoto_orig L (Ne.symm hbLL) (Ne.symm hbPL) (Ne.symm hcLL)
              (fun h => hLR (mem_tripleWires_of_bWires h)) (fun h => hLR (mem_tripleWires_of_uWires h))
          simp only [writeBit, Function.update_of_ne hwu0, Function.update_of_ne hwa1,
            Function.update_of_ne (Ne.symm hb1L), q3', hq3_L]
          rw [hL_out, hs4_L]
        · by_cases hwb1 : w = b1
          · subst w
            have hb1_out : (run pAdd [] s4).basis b1 = s4.basis b1 :=
              hoto_orig b1 hb1bL hb1bP hb1cL
                (fun h => hb1R (mem_tripleWires_of_bWires h)) (fun h => hb1R (mem_tripleWires_of_uWires h))
            simp only [writeBit, Function.update_self, Function.update_of_ne hwu0, Function.update_of_ne hwa1, q3']
            rw [hb1_out, hs4_other b1 hb1a1 hb1u0 hb1L]
          · by_cases hwbL : w = bL
            · subst w
              simp only [writeBit, Function.update_of_ne hwu0, Function.update_of_ne hwa1,
                Function.update_of_ne hwb1, q3', hq3_b bL (by rw [bWires_append]; simp [bWires]), pAdd, hbLo_orig]
            · by_cases hwbP : w = bP
              · subst w
                simp only [writeBit, Function.update_of_ne hwu0, Function.update_of_ne hwa1,
                  Function.update_of_ne hwb1, q3', hq3_b bP (by rw [bWires_append]; simp [bWires]), pAdd, hbPo_orig]
              · by_cases hwcL : w = cL
                · subst w
                  have hcL_out : (run pAdd [] s4).basis cL = false := by
                    obtain ⟨_, _, hcLo, _⟩ := origAddErase_phaseConst L u0 aP bP aL bL cL ts hnd_add s4 hpc_pAdd
                    exact hcLo
                  simp only [writeBit, Function.update_of_ne hwu0, Function.update_of_ne hwa1,
                    Function.update_of_ne hwb1, q3', hq3_u cL (by rw [uWires_append]; simp [uWires])]
                  rw [hcL_out]
                · by_cases hwaz : w = allz
                  · subst w
                    have haz_out : (run pAdd [] s4).basis allz = s4.basis allz :=
                      hoto_orig allz (Ne.symm hbLaz) (Ne.symm hbPaz) (Ne.symm hcLaz)
                        (fun h => hazR (mem_tripleWires_of_bWires h)) (fun h => hazR (mem_tripleWires_of_uWires h))
                    simp only [writeBit, Function.update_of_ne hwu0, Function.update_of_ne hwa1,
                      Function.update_of_ne hwb1, q3', hq3_u allz (by rw [uWires_append]; simp [uWires])]
                    rw [haz_out, hs4_other allz (Ne.symm ha1az) hazu0 hazL, hu0_all allz (by simp)]
                  · by_cases hwb : w ∈ bWires ts
                    · simp only [writeBit, Function.update_of_ne hwu0, Function.update_of_ne hwa1,
                        Function.update_of_ne hwb1, q3', hq3_b w (by rw [bWires_append]; exact List.mem_append_left _ hwb),
                        pAdd, hbo_orig w hwb]
                    · by_cases hwu : w ∈ uWires ts
                      · simp only [writeBit, Function.update_of_ne hwu0, Function.update_of_ne hwa1,
                          Function.update_of_ne hwb1, q3', hq3_u w (by rw [uWires_append]; exact List.mem_append_left _ hwu),
                          pAdd, huo_orig w hwu]
                      · have hnbA : w ∉ bWires tsAll := by
                          rw [bWires_append]; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
                          exact ⟨hwb, hwbP, hwbL⟩
                        have hnuA : w ∉ uWires tsAll := by
                          rw [uWires_append]; simp only [uWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
                          exact ⟨hwu, hwcL, hwaz⟩
                        simp only [writeBit, Function.update_of_ne hwu0, Function.update_of_ne hwa1,
                          Function.update_of_ne hwb1, q3', hq3_ot w hwL (by simp) hnbA hnuA,
                          hq2_other w hwu0 hwb1 hnbA, pAdd,
                          hoto_orig w hwbL hwbP hwcL hwb hwu, hs4_other w hwa1 hwu0 hwL]

/-! ### 5.4 Parametric `fix2` (`newGlue` & `oldGlue`) — `-668 T` across 24 forward leaves × 2 -/

def glueProg (isOldGlue : Bool) (far side sw0 allz L cL : Wire) : Program :=
  if isOldGlue then
    [.CX allz L, .X L, .CCX side allz L, .CCX far sw0 cL, .CCX cL allz L, .measureX cL [] [.CZ far sw0]]
  else
    [.CCX far sw0 cL, .CX side cL, .CCX cL allz L, .CX side cL, .measureX cL [] [.CZ far sw0], .CX allz L, .X L]

theorem c0Nil_glueProg (isOldGlue : Bool) (far side sw0 allz L cL : Wire) :
    c0Nil (glueProg isOldGlue far side sw0 allz L cL) = true := by
  cases isOldGlue <;> rfl

theorem glueProg_counts (isOldGlue : Bool) (far side sw0 allz L cL : Wire) :
    toffoliCount (glueProg isOldGlue far side sw0 allz L cL) = (if isOldGlue then 3 else 2) ∧
    measurementCount (glueProg isOldGlue far side sw0 allz L cL) = 1 ∧
    gateSlots (glueProg isOldGlue far side sw0 allz L cL) = (if isOldGlue then 7 else 8) := by
  cases isOldGlue <;> simp [glueProg, toffoliCount, measurementCount, gateSlots_cons, gateSlots_nil, instructionSlots]

theorem glueProg_phaseConst (isOldGlue : Bool) (far side sw0 allz L cL : Wire)
    (hnd : [far, side, sw0, allz, L, cL].Nodup) (s : State)
    (hpc : PhaseConst (glueProg isOldGlue far side sw0 allz L cL) s) :
    s.basis cL = false ∧
    (run (glueProg isOldGlue far side sw0 allz L cL) [] s).basis L =
      !(s.basis L ^^ (s.basis allz && !(s.basis side ^^ (s.basis far && s.basis sw0)))) ∧
    (∀ w, w ≠ L → (run (glueProg isOldGlue far side sw0 allz L cL) [] s).basis w = s.basis w) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨hfS, hfs, hfa, hfL, hfc⟩, ⟨hSs, hSa, hSL, hSc⟩, ⟨hsa, hsL, hsc⟩, ⟨haL, hac⟩, ⟨hLc, _⟩⟩
  cases isOldGlue
  · -- `newGlue` (`false`)
    simp only [glueProg, Bool.false_eq_true, ↓reduceIte] at hpc ⊢
    have hpc_mx : PhaseConst [.measureX cL [] [.CZ far sw0], .CX allz L, .X L]
        (run [.CCX far sw0 cL, .CX side cL, .CCX cL allz L, .CX side cL] [] s) :=
      phaseConst_append_right (A := [.CCX far sw0 cL, .CX side cL, .CCX cL allz L, .CX side cL]) hpc []
    have hmx := phaseConst_mx_head hpc_mx
    simp only [run, corrParity, Bool.xor_false, writeBit, Function.update_self,
      Function.update_of_ne (Ne.symm hLc), Function.update_of_ne hfc, Function.update_of_ne hsc,
      Function.update_of_ne hSc, Function.update_of_ne hfL, Function.update_of_ne hsL,
      Function.update_of_ne hSL] at hmx
    have hc0 : s.basis cL = false := by
      cases hc : s.basis cL <;> cases h1 : (s.basis far && s.basis sw0) <;> cases h2 : s.basis side <;>
        simp only [hc, h1, h2, Bool.true_xor, Bool.false_xor] at hmx ⊢ <;>
        first | rfl | exact Bool.noConfusion hmx
    refine ⟨hc0, ?_, ?_⟩
    · simp only [run, measureAndCorrect, correct_eq, writeBit, Function.update_self,
        Function.update_of_ne hLc, Function.update_of_ne (Ne.symm hLc),
        Function.update_of_ne haL, Function.update_of_ne hac, Function.update_of_ne hSc,
        Function.update_of_ne hfc, Function.update_of_ne hsc, hc0, Bool.false_xor]
      cases s.basis L <;> cases s.basis allz <;> cases s.basis side <;> cases s.basis far <;> cases s.basis sw0 <;> rfl
    · intro w hwL
      simp only [run, measureAndCorrect, correct_eq]
      by_cases hwc : w = cL
      · subst hwc; simp [writeBit, Function.update_of_ne hwL, hc0]
      · simp [writeBit, Function.update_of_ne hwL, Function.update_of_ne hwc]
  · -- `oldGlue` (`true`)
    simp only [glueProg, ↓reduceIte] at hpc ⊢
    have hpc_mx : PhaseConst [.measureX cL [] [.CZ far sw0]]
        (run [.CX allz L, .X L, .CCX side allz L, .CCX far sw0 cL, .CCX cL allz L] [] s) :=
      phaseConst_append_right (A := [.CX allz L, .X L, .CCX side allz L, .CCX far sw0 cL, .CCX cL allz L]) hpc []
    have hmx := phaseConst_mx_head hpc_mx
    simp only [run, corrParity, Bool.xor_false, writeBit, Function.update_self,
      Function.update_of_ne (Ne.symm hLc), Function.update_of_ne hfc, Function.update_of_ne hsc,
      Function.update_of_ne hfL, Function.update_of_ne hsL] at hmx
    have hc0 : s.basis cL = false := by
      cases hc : s.basis cL <;> cases h1 : (s.basis far && s.basis sw0) <;>
        simp only [hc, h1, Bool.true_xor, Bool.false_xor] at hmx ⊢ <;>
        first | rfl | exact Bool.noConfusion hmx
    refine ⟨hc0, ?_, ?_⟩
    · simp only [run, measureAndCorrect, correct_eq, writeBit, Function.update_self,
        Function.update_of_ne hLc, Function.update_of_ne (Ne.symm hLc),
        Function.update_of_ne haL, Function.update_of_ne hac, Function.update_of_ne hSL,
        Function.update_of_ne hfL, Function.update_of_ne hsL, hc0, Bool.false_xor]
      cases s.basis L <;> cases s.basis allz <;> cases s.basis side <;> cases s.basis far <;> cases s.basis sw0 <;> rfl
    · intro w hwL
      simp only [run, measureAndCorrect, correct_eq]
      by_cases hwc : w = cL
      · subst hwc; simp [writeBit, Function.update_of_ne hwL, hc0]
      · simp [writeBit, Function.update_of_ne hwL, Function.update_of_ne hwc]

theorem getLastD_uWires (c1 : Wire) (ts : List (Wire × Wire × Wire)) :
    (uWires ts).getLastD c1 = uChainLast c1 ts := by
  induction ts generalizing c1 with
  | nil => rfl
  | cons t xs ih =>
    rcases t with ⟨a, b, u⟩
    simp only [uWires, uChainLast]
    rw [← ih u]
    cases uWires xs <;> rfl

theorem pairLast_fix2 (b0 c0 c1 : Wire) (bP bL : Wire) (ts : List (Wire × Wire × Wire)) :
    pairLast b0 ((bWires ts ++ [bP, bL]).zip (c0 :: c1 :: uWires ts)) = uChainLast c1 ts := by
  rw [pairLast_zip _ _ _ (by simp [len_bWires, len_uWires])]
  have h : (c0 :: c1 :: uWires ts).getLastD b0 = (uWires ts).getLastD c1 := by
    cases uWires ts <;> rfl
  exact h.trans (getLastD_uWires c1 ts)

/-- Exact `fix2` block in `origin/master` (`preMid_F_*`, `leave15EC_*`, `leaveXE5_S`, etc.). -/
def fix2Orig (isOldGlue : Bool) (a0 b0 aP bP aL bL c0 c1 cL far side sw0 L : Wire)
    (ts : List (Wire × Wire × Wire)) : Program :=
  let bs := b0 :: bWires ts ++ [bP, bL]
  let ps := (bWires ts ++ [bP, bL]).zip (c0 :: c1 :: uWires ts)
  let allz := uChainLast c1 ts
  xsProg bs ++
  uChainMake b0 ps ++
  glueProg isOldGlue far side sw0 allz L cL ++
  uChainPop b0 ps ++
  xsProg bs.reverse ++
  [.X c0, .CX a0 c0, .CCX b0 c0 c1] ++
  origAddErase L c1 aP bP aL bL cL ts ++
  [.measureX c1 [] [.CZ b0 c0], .CX a0 c0, .X c0]

/-- Unified-chain `fix2Super`: saves `ts.length` (`newGlue`) or `ts.length + 1` (`oldGlue`) Toffolis! -/
def fix2Super (a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp : Wire)
    (ts : List (Wire × Wire × Wire)) : Program :=
  let tsAll := ts ++ [(aP, bP, cL), (aL, bL, c0)]
  [.CCX far sw0 tmp, .CX side tmp] ++
  u0MuxMake tmp b0 a0 c1 ++
  [.X b0] ++ cxFromProg b0 (bWires tsAll) ++
  uChainMake c1 (tsAll.map fun (_, b, u) => (b, u)) ++
  [.CCX b0 c0 L, .X L] ++
  uChainUnwind b0 L c1 tsAll ++
  [.X b0] ++
  u0MuxPop tmp b0 a0 c1 ++
  [.CX side tmp, .measureX tmp [] [.CZ far sw0]]

theorem fix2_counts (isOldGlue : Bool) (a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp : Wire)
    (ts : List (Wire × Wire × Wire)) (hts : 6 ≤ ts.length) :
    toffoliCount (fix2Super a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp ts) +
      (if isOldGlue then ts.length + 1 else ts.length) =
      toffoliCount (fix2Orig isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L ts) ∧
    measurementCount (fix2Super a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp ts) ≤
      measurementCount (fix2Orig isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L ts) ∧
    gateSlots (fix2Super a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp ts) ≤
      gateSlots (fix2Orig isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L ts) := by
  unfold fix2Super fix2Orig
  rw [origAddErase_eq_eraseList]
  have hlen_zip : ((bWires ts ++ [bP, bL]).zip (c0 :: c1 :: uWires ts)).length = ts.length + 2 := by
    simp [len_bWires, len_uWires]
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    u0MuxMake, u0MuxPop, toffoliCount, measurementCount, gateSlots_cons, gateSlots_nil, instructionSlots,
    (xsProg_counts _).1, (xsProg_counts _).2.1, (xsProg_counts _).2.2,
    (cxFromProg_counts _ _).1, (cxFromProg_counts _ _).2.1, (cxFromProg_counts _ _).2.2,
    (uChainMake_counts _ _).1, (uChainMake_counts _ _).2.1, (uChainMake_counts _ _).2.2,
    (uChainPop_counts _ _).1, (uChainPop_counts _ _).2.1, (uChainPop_counts _ _).2.2,
    (uChainUnwind_counts _ _ _ _).1, (uChainUnwind_counts _ _ _ _).2.1, (uChainUnwind_counts _ _ _ _).2.2,
    (origAddCore_counts _ _ _ _ _ _ _ _).1, (origAddCore_counts _ _ _ _ _ _ _ _).2.1, (origAddCore_counts _ _ _ _ _ _ _ _).2.2,
    (eraseList_counts _ _).1, (eraseList_counts _ _).2.1, (eraseList_counts _ _).2.2,
    (glueProg_counts _ _ _ _ _ _ _).1, (glueProg_counts _ _ _ _ _ _ _).2.1, (glueProg_counts _ _ _ _ _ _ _).2.2,
    hlen_zip, bWires_append, bWires, len_bWires, List.length_reverse, List.length_append,
    List.length_map, List.length_cons, List.length_nil]
  cases isOldGlue <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact ⟨by omega, by omega, by omega⟩

theorem mem_uChainLast_c1 (c1 : Wire) (ts : List (Wire × Wire × Wire)) :
    uChainLast c1 ts = c1 ∨ uChainLast c1 ts ∈ uWires ts := by
  induction ts generalizing c1 with
  | nil => exact Or.inl rfl
  | cons t xs ih =>
    rcases t with ⟨a, b, u⟩
    simp only [uChainLast, uWires, List.mem_cons]
    rcases ih u with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- Complete `fix2` simulation theorem (BOTH `newGlue` and `oldGlue`!): ZERO Skywalk invariants! -/
theorem fix2_sim (isOldGlue : Bool) (a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp : Wire)
    (ts : List (Wire × Wire × Wire))
    (hnd : (a0 :: b0 :: aP :: bP :: aL :: bL :: c0 :: c1 :: cL :: far :: side :: sw0 :: L :: tmp :: tripleWires ts).Nodup)
    (s : State) (htmp : s.basis tmp = false)
    (hpc : PhaseConst (fix2Orig isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L ts) s) :
    ∀ m : List Bool,
      run (fix2Super a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp ts) m s =
      run (fix2Orig isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L ts) [] s := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  rcases hnd with ⟨⟨ha0b0, ha0aP, ha0bP, ha0aL, ha0bL, ha0c0, ha0c1, ha0cL, ha0f, ha0S, ha0sw, ha0L, ha0t, ha0R⟩,
                   ⟨hb0aP, hb0bP, hb0aL, hb0bL, hb0c0, hb0c1, hb0cL, hb0f, hb0S, hb0sw, hb0L, hb0t, hb0R⟩,
                   ⟨haPbP, haPaL, haPbL, haPc0, haPc1, haPcL, haPf, haPS, haPsw, haPL, haPt, haPR⟩,
                   ⟨hbPaL, hbPbL, hbPc0, hbPc1, hbPcL, hbPf, hbPS, hbPsw, hbPL, hbPt, hbPR⟩,
                   ⟨haLbL, haLc0, haLc1, haLcL, haLf, haLS, haLsw, haLL, haLt, haLR⟩,
                   ⟨hbLc0, hbLc1, hbLcL, hbLf, hbLS, hbLsw, hbLL, hbLt, hbLR⟩,
                   ⟨hc0c1, hc0cL, hc0f, hc0S, hc0sw, hc0L, hc0t, hc0R⟩,
                   ⟨hc1cL, hc1f, hc1S, hc1sw, hc1L, hc1t, hc1R⟩,
                   ⟨hcLf, hcLS, hcLsw, hcLL, hcLt, hcLR⟩,
                   ⟨hfS, hfsw, hfL, hft, hfR⟩,
                   ⟨hSsw, hSL, hSt, hSR⟩,
                   ⟨hswL, hswt, hswR⟩,
                   ⟨hLt, hLR⟩,
                   ⟨htR, hndR⟩⟩
  set bs := b0 :: bWires ts ++ [bP, bL]
  set us := c0 :: c1 :: uWires ts
  set ps := (bWires ts ++ [bP, bL]).zip us
  set allz := uChainLast c1 ts
  set tsAll := ts ++ [(aP, bP, cL), (aL, bL, c0)]
  have hlen_us : us.length = (bWires ts ++ [bP, bL]).length := by simp [us, len_bWires, len_uWires]
  have hnd_bs : bs.Nodup := by
    simp only [bs, List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, not_or]
    refine ⟨⟨fun h => hb0R (mem_tripleWires_of_bWires h), hb0bP, hb0bL, List.not_mem_nil⟩, ?_⟩
    rw [List.nodup_append]
    refine ⟨nodup_bWires hndR, by simp [hbPbL], fun w1 hw1 w2 hw2 e => ?_⟩
    subst e; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw2
    rcases hw2 with rfl | rfl
    · exact hbPR (mem_tripleWires_of_bWires hw1)
    · exact hbLR (mem_tripleWires_of_bWires hw1)
  have hnd_ps : (b0 :: pairWires ps).Nodup := by
    have hnd_bu : ((bWires ts ++ [bP, bL]) ++ us).Nodup := by
      have h1 : (bWires ts ++ [bP, bL]).Nodup := (List.nodup_cons.mp hnd_bs).2
      have h2 : us.Nodup := by
        simp only [us, List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨hc0c1, fun h => hc0R (mem_tripleWires_of_uWires h)⟩,
          ⟨fun h => hc1R (mem_tripleWires_of_uWires h), nodup_uWires hndR⟩⟩
      rw [List.nodup_append]
      refine ⟨h1, h2, fun x hx y hy e => ?_⟩
      subst e
      simp only [us, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with hx | rfl | rfl <;> rcases hy with rfl | rfl | hy
      · exact hc0R (mem_tripleWires_of_bWires hx)
      · exact hc1R (mem_tripleWires_of_bWires hx)
      · exact not_mem_bWires_of_u hndR hy hx
      · exact hbPc0 rfl
      · exact hbPc1 rfl
      · exact hbPR (mem_tripleWires_of_uWires hy)
      · exact hbLc0 rfl
      · exact hbLc1 rfl
      · exact hbLR (mem_tripleWires_of_uWires hy)
    refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_pairWires_zip _ _ hlen_us hnd_bu⟩
    rw [mem_pairWires_zip _ _ _ hlen_us] at h
    simp only [us, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (h | rfl | rfl) | (rfl | rfl | h)
    · exact hb0R (mem_tripleWires_of_bWires h)
    · exact hb0bP rfl
    · exact hb0bL rfl
    · exact hb0c0 rfl
    · exact hb0c1 rfl
    · exact hb0R (mem_tripleWires_of_uWires h)
  have hps_snd : ps.map Prod.snd = us := map_snd_zip _ _ hlen_us
  have hps_last : pairLast b0 ps = allz := pairLast_fix2 b0 c0 c1 bP bL ts
  have hallz_ne (w : Wire) (h1 : w ≠ c1) (h2 : w ∉ tripleWires ts) : w ≠ allz := fun e => by
    rcases mem_uChainLast_c1 c1 ts with h | h
    · exact h1 (e.trans h)
    · exact h2 (e ▸ mem_tripleWires_of_uWires h)
  have hnd_glue : [far, side, sw0, allz, L, cL].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨⟨hfS, hfsw, hallz_ne far (Ne.symm hc1f) hfR, hfL, Ne.symm hcLf⟩,
      ⟨hSsw, hallz_ne side (Ne.symm hc1S) hSR, hSL, Ne.symm hcLS⟩,
      ⟨hallz_ne sw0 (Ne.symm hc1sw) hswR, hswL, Ne.symm hcLsw⟩,
      ⟨Ne.symm (hallz_ne L (Ne.symm hc1L) hLR), Ne.symm (hallz_ne cL (Ne.symm hc1cL) hcLR)⟩,
      ⟨Ne.symm hcLL, not_false, List.nodup_nil⟩⟩
  -- Part 1: Extract facts from `fix2Orig`!
  set pGlue := glueProg isOldGlue far side sw0 allz L cL
  set pLatch := uChainMake b0 ps ++ pGlue ++ uChainPop b0 ps
  set pAdd := origAddErase L c1 aP bP aL bL cL ts
  have hOrig_split : fix2Orig isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L ts =
      xsProg bs ++ pLatch ++ xsProg bs.reverse ++
      ([.X c0, .CX a0 c0, .CCX b0 c0 c1] ++ pAdd ++ [.measureX c1 [] [.CZ b0 c0], .CX a0 c0, .X c0]) := by
    simp only [fix2Orig, pLatch, pGlue, pAdd, ps, bs, us, allz, List.append_assoc]
  have hc0_orig : c0Nil (fix2Orig isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L ts) = true := by
    rw [hOrig_split]
    exact c0Nil_append (c0Nil_append (c0Nil_append (c0Nil_xsProg _)
      (c0Nil_append (c0Nil_append (c0Nil_uChainMake _ _) (c0Nil_glueProg _ _ _ _ _ _ _)) (c0Nil_uChainPop _ _)))
      (c0Nil_xsProg _))
      (c0Nil_append (c0Nil_append rfl (c0Nil_origAddErase _ _ _ _ _ _ _ _)) rfl)
  rw [hOrig_split] at hpc
  have hpc_1 : PhaseConst (xsProg bs ++ pLatch) s := phaseConst_append_left (phaseConst_append_left hpc)
  set s1 := run (xsProg bs) [] s
  have hpc_latch : PhaseConst pLatch s1 := phaseConst_append_right hpc_1 []
  have hmid_nw : ∀ w ∈ b0 :: pairWires ps, noWrite w pGlue = true := by
    intro w hw
    simp only [List.mem_cons] at hw
    have hw_or : w = b0 ∨ w ∈ bWires ts ++ [bP, bL] ∨ w ∈ us := by
      rcases hw with rfl | hw
      · exact Or.inl rfl
      · exact Or.inr ((mem_pairWires_zip w _ _ hlen_us).mp hw)
    simp only [us, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw_or
    have hwL : w ≠ L := by
      rintro rfl
      rcases hw_or with rfl | (h | rfl | rfl) | (rfl | rfl | h)
      · exact hb0L rfl
      · exact hLR (mem_tripleWires_of_bWires h)
      · exact hbPL rfl
      · exact hbLL rfl
      · exact hc0L rfl
      · exact hc1L rfl
      · exact hLR (mem_tripleWires_of_uWires h)
    have hwcL : w ≠ cL := by
      rintro rfl
      rcases hw_or with rfl | (h | rfl | rfl) | (rfl | rfl | h)
      · exact hb0cL rfl
      · exact hcLR (mem_tripleWires_of_bWires h)
      · exact hbPcL rfl
      · exact hbLcL rfl
      · exact hc0cL rfl
      · exact hc1cL rfl
      · exact hcLR (mem_tripleWires_of_uWires h)
    cases isOldGlue <;> simp [pGlue, glueProg, noWrite, instrWrites, hwL, Ne.symm hwL, hwcL, Ne.symm hwcL]
  obtain ⟨hu0_all_s1, sMid, _, hlastMid, hagMid, hpcGlue, houtLatch, huLatch⟩ :=
    makePopChain_phaseConst b0 ps pGlue hnd_ps hmid_nw s1 hpc_latch
  obtain ⟨hcL_sMid, hglue_L, hglue_ot⟩ := glueProg_phaseConst isOldGlue far side sw0 allz L cL hnd_glue sMid hpcGlue
  obtain ⟨_, hxs1_in, hxs1_out⟩ := run_xsProg bs hnd_bs [] s
  set s2 := run pLatch [] s1
  set s3 := run (xsProg bs.reverse) [] s2
  obtain ⟨_, hxs3_in, hxs3_out⟩ := run_xsProg bs.reverse (List.nodup_reverse.mpr hnd_bs) [] s2
  have hnot_bs_us (w : Wire) (hw : w ∈ us) : w ∉ bs := by
    intro h
    simp only [us, List.mem_cons] at hw
    simp only [bs, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases hw with rfl | rfl | hw <;> rcases h with rfl | h | rfl | rfl
    · exact hb0c0 rfl
    · exact hc0R (mem_tripleWires_of_bWires h)
    · exact hbPc0 rfl
    · exact hbLc0 rfl
    · exact hb0c1 rfl
    · exact hc1R (mem_tripleWires_of_bWires h)
    · exact hbPc1 rfl
    · exact hbLc1 rfl
    · exact hb0R (mem_tripleWires_of_uWires hw)
    · exact not_mem_bWires_of_u hndR hw h
    · exact hbPR (mem_tripleWires_of_uWires hw)
    · exact hbLR (mem_tripleWires_of_uWires hw)
  have hu0_all (w : Wire) (hw : w ∈ us) : s.basis w = false := by
    rw [← hxs1_out w (hnot_bs_us w hw)]; exact hu0_all_s1 w (by rw [hps_snd]; exact hw)
  have hnot_us (w : Wire) (h1 : w ≠ c0) (h2 : w ≠ c1) (h3 : w ∉ tripleWires ts) : w ∉ ps.map Prod.snd := by
    rw [hps_snd]; simp only [us, List.mem_cons, not_or]; exact ⟨h1, h2, fun h => h3 (mem_tripleWires_of_uWires h)⟩
  have hnot_bs (w : Wire) (h1 : w ≠ b0) (h2 : w ≠ bP) (h3 : w ≠ bL) (h4 : w ∉ tripleWires ts) : w ∉ bs := by
    simp only [bs, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
    exact ⟨h1, fun h => h4 (mem_tripleWires_of_bWires h), h2, h3⟩
  have hcL0 : s.basis cL = false := by
    rw [← hxs1_out cL (hnot_bs cL (Ne.symm hb0cL) (Ne.symm hbPcL) (Ne.symm hbLcL) hcLR),
        ← hagMid cL (hnot_us cL (Ne.symm hc0cL) (Ne.symm hc1cL) hcLR)]
    exact hcL_sMid
  set psT := (ts.map fun (t : Wire × Wire × Wire) => (t.2.1, t.2.2)) ++ [(bP, cL), (bL, c0)]
  set allz_v := !s.basis b0 && foldAnd true (fun w => !s.basis w) psT
  have hallz_val : sMid.basis allz = allz_v := by
    rw [← hps_last, hlastMid, hxs1_in b0 (by simp [bs])]
    have hcongr : foldAnd (!s.basis b0) s1.basis ps = foldAnd (!s.basis b0) (fun w => !s.basis w) ps :=
      foldAnd_congr_fst (fun p hp => by
        have hp1 : p.1 ∈ bWires ts ++ [bP, bL] := by
          have := mem_pairWires_fst hp; rw [mem_pairWires_zip _ _ _ hlen_us] at this
          -- p.1 comes from List.zip's left list!
          exact (List.of_mem_zip hp).1
        exact hxs1_in p.1 (by simp only [bs, List.cons_append, List.mem_cons]; right; exact hp1))
    rw [hcongr, foldAnd_zip_ts_2 _ _ ts bP cL bL c0 us (by simp [us, len_uWires]),
        ← Bool.and_true (!s.basis b0), foldAnd_and_left]
  set tmp_v := s.basis side ^^ (s.basis far && s.basis sw0)
  set L_out := !(s.basis L ^^ (allz_v && !tmp_v))
  have hsMid_L : sMid.basis L = s.basis L :=
    (hagMid L (hnot_us L (Ne.symm hc0L) (Ne.symm hc1L) hLR)).trans (hxs1_out L (hnot_bs L (Ne.symm hb0L) (Ne.symm hbPL) (Ne.symm hbLL) hLR))
  have hsMid_f : sMid.basis far = s.basis far :=
    (hagMid far (hnot_us far (Ne.symm hc0f) (Ne.symm hc1f) hfR)).trans (hxs1_out far (hnot_bs far (Ne.symm hb0f) (Ne.symm hbPf) (Ne.symm hbLf) hfR))
  have hsMid_S : sMid.basis side = s.basis side :=
    (hagMid side (hnot_us side (Ne.symm hc0S) (Ne.symm hc1S) hSR)).trans (hxs1_out side (hnot_bs side (Ne.symm hb0S) (Ne.symm hbPS) (Ne.symm hbLS) hSR))
  have hsMid_sw : sMid.basis sw0 = s.basis sw0 :=
    (hagMid sw0 (hnot_us sw0 (Ne.symm hc0sw) (Ne.symm hc1sw) hswR)).trans (hxs1_out sw0 (hnot_bs sw0 (Ne.symm hb0sw) (Ne.symm hbPsw) (Ne.symm hbLsw) hswR))
  have hs2_L : s2.basis L = L_out := by
    rw [houtLatch L (hnot_us L (Ne.symm hc0L) (Ne.symm hc1L) hLR), hglue_L, hsMid_L, hallz_val, hsMid_S, hsMid_f, hsMid_sw]
  have hs2_other (w : Wire) (hwL : w ≠ L) : s2.basis w = s1.basis w := by
    by_cases hwu : w ∈ ps.map Prod.snd
    · rw [huLatch w hwu, hu0_all_s1 w hwu]
    · rw [houtLatch w hwu, hglue_ot w hwL, hagMid w hwu]
  have hs3_L : s3.basis L = L_out :=
    (hxs3_out L (by rw [List.mem_reverse]; exact hnot_bs L (Ne.symm hb0L) (Ne.symm hbPL) (Ne.symm hbLL) hLR)).trans hs2_L
  have hs3_other (w : Wire) (hwL : w ≠ L) : s3.basis w = s.basis w := by
    by_cases hwb : w ∈ bs
    · rw [hxs3_in w (List.mem_reverse.mpr hwb), hs2_other w hwL, hxs1_in w hwb, Bool.not_not]
    · rw [hxs3_out w (by rw [List.mem_reverse]; exact hwb), hs2_other w hwL, hxs1_out w hwb]
  -- Extract `addEraseInv` from the second half of `fix2Orig`!
  have hpc_half2 : PhaseConst ([.X c0, .CX a0 c0, .CCX b0 c0 c1] ++ pAdd ++
      [.measureX c1 [] [.CZ b0 c0], .CX a0 c0, .X c0]) s3 := by
    have h := phaseConst_append_right hpc []
    simpa only [s3, s2, s1, run_append, List.take_nil, List.drop_nil] using h
  set s4 := run [.X c0, .CX a0 c0, .CCX b0 c0 c1] [] s3
  have hpc_pAdd : PhaseConst pAdd s4 := phaseConst_append_right (phaseConst_append_left hpc_half2) []
  have hnd_add : (L :: c1 :: aP :: bP :: aL :: bL :: cL :: tripleWires ts).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨Ne.symm hc1L, Ne.symm haPL, Ne.symm hbPL, Ne.symm haLL, Ne.symm hbLL, Ne.symm hcLL, hLR⟩,
      ⟨Ne.symm haPc1, Ne.symm hbPc1, Ne.symm haLc1, Ne.symm hbLc1, hc1cL, hc1R⟩,
      ⟨haPbP, haPaL, haPbL, haPcL, haPR⟩, ⟨hbPaL, hbPbL, hbPcL, hbPR⟩,
      ⟨haLbL, haLcL, haLR⟩, ⟨hbLcL, hbLR⟩, ⟨hcLR, hndR⟩⟩
  obtain ⟨_, hadd_s4, hcLo_orig, hbLo_orig, hbPo_orig, hbo_orig, huo_orig, hoto_orig⟩ :=
    origAddErase_phaseConst L c1 aP bP aL bL cL ts hnd_add s4 hpc_pAdd
  have hs3_c0 : s3.basis c0 = false := (hs3_other c0 hc0L).trans (hu0_all c0 (by simp [us]))
  have hs3_c1 : s3.basis c1 = false := (hs3_other c1 hc1L).trans (hu0_all c1 (by simp [us]))
  have hs4_L : s4.basis L = L_out := by
    simp only [s4, run, writeBit, Function.update_of_ne (Ne.symm hc1L), Function.update_of_ne (Ne.symm hc0L), hs3_L]
  have hs4_c1 : s4.basis c1 = (s.basis b0 && !s.basis a0) := by
    simp only [s4, run, writeBit, Function.update_self, Function.update_of_ne ha0c0, Function.update_of_ne (Ne.symm ha0c0),
      Function.update_of_ne hb0c0, Function.update_of_ne (Ne.symm hb0c0), Function.update_of_ne hc0c1,
      Function.update_of_ne (Ne.symm hc0c1), hs3_c0, hs3_c1, hs3_other b0 hb0L, hs3_other a0 ha0L,
      Bool.not_false, Bool.false_xor]
    cases s.basis b0 <;> cases s.basis a0 <;> rfl
  have hs4_other (w : Wire) (hw1 : w ≠ c0) (hw2 : w ≠ c1) (hw3 : w ≠ L) : s4.basis w = s.basis w := by
    simp only [s4, run, writeBit, Function.update_of_ne hw2, Function.update_of_ne hw1, hs3_other w hw3]
  have hadd_s : addEraseInv L_out (if s.basis b0 then !s.basis a0 else false) s.basis aP bP aL bL ts := by
    have hif : (s.basis b0 && !s.basis a0) = (if s.basis b0 then !s.basis a0 else false) := by cases s.basis b0 <;> rfl
    rw [hs4_L, hs4_c1, hif] at hadd_s4
    suffices ∀ (cV : Bool) (l : List (Wire × Wire × Wire)),
        (∀ a b u, (a, b, u) ∈ l → a ≠ c0 ∧ a ≠ c1 ∧ a ≠ L ∧ b ≠ c0 ∧ b ≠ c1 ∧ b ≠ L ∧ u ≠ c0 ∧ u ≠ c1 ∧ u ≠ L) →
        addEraseInv L_out cV s4.basis aP bP aL bL l →
        addEraseInv L_out cV s.basis aP bP aL bL l by
      refine this _ ts (fun a b u hm => ?_) hadd_s4
      have ham := mem_tripleWires_of_a hm
      have hbm := mem_tripleWires_of_bWires (mem_bWires_of_mem hm)
      have hum := mem_tripleWires_of_uWires (mem_uWires_of_mem hm)
      exact ⟨fun e => hc0R (e ▸ ham), fun e => hc1R (e ▸ ham), fun e => hLR (e ▸ ham),
             fun e => hc0R (e ▸ hbm), fun e => hc1R (e ▸ hbm), fun e => hLR (e ▸ hbm),
             fun e => hc0R (e ▸ hum), fun e => hc1R (e ▸ hum), fun e => hLR (e ▸ hum)⟩
    intro cV l hdisj hl
    induction l generalizing cV with
    | nil =>
      rcases hl with ⟨h1, h2⟩
      simp only [addEraseInv]
      rw [hs4_other bP hbPc0 hbPc1 hbPL, hs4_other aP haPc0 haPc1 haPL] at h1
      rw [hs4_other bL hbLc0 hbLc1 hbLL, hs4_other aL haLc0 haLc1 haLL, hs4_other bP hbPc0 hbPc1 hbPL] at h2
      exact ⟨h1, h2⟩
    | cons x xs ihx =>
      rcases x with ⟨a, b, u⟩
      rcases hl with ⟨h1, h2, h3⟩
      rcases hdisj a b u (by simp) with ⟨hac0, hac1, haL', hbc0, hbc1, hbL', huc0, huc1, huL'⟩
      rw [hs4_other u huc0 huc1 huL'] at h1
      rw [hs4_other b hbc0 hbc1 hbL', hs4_other a hac0 hac1 haL'] at h2
      rw [hs4_other b hbc0 hbc1 hbL'] at h3
      exact ⟨h1, h2, ihx _ (fun a' b' u' hm => hdisj a' b' u' (by simp [hm])) h3⟩
  -- Part 2: Execute `fix2Super` on `s`!
  intro m
  set p0 : Program := [.CCX far sw0 tmp, .CX side tmp]
  set p1 : Program := u0MuxMake tmp b0 a0 c1
  set p2 : Program := [.X b0] ++ cxFromProg b0 (bWires tsAll)
  set pMid : Program := [.CCX b0 c0 L, .X L]
  set pChain : Program := uChainMake c1 (tsAll.map fun (_, b, u) => (b, u)) ++ pMid ++ uChainUnwind b0 L c1 tsAll
  set pTail1 : Program := [.X b0] ++ u0MuxPop tmp b0 a0 c1
  set pTail2 : Program := [.CX side tmp, .measureX tmp [] [.CZ far sw0]]
  have hSup_split : fix2Super a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp ts =
      p0 ++ p1 ++ p2 ++ pChain ++ pTail1 ++ pTail2 := by
    simp only [fix2Super, p0, p1, p2, pMid, pChain, pTail1, pTail2, tsAll, List.append_assoc]
  rw [hSup_split, run_append (p0 ++ p1 ++ p2 ++ pChain ++ pTail1) pTail2,
      run_append (p0 ++ p1 ++ p2 ++ pChain) pTail1, run_append (p0 ++ p1 ++ p2) pChain,
      run_append (p0 ++ p1) p2, run_append p0 p1]
  set q0 : State := ⟨s.phase, writeBit s.basis tmp tmp_v⟩
  have h0_run : ∀ m0, run p0 m0 s = q0 := fun m0 => by
    apply state_eq
    · rfl
    · funext w; simp only [p0, run, q0]
      by_cases hwt : w = tmp
      · subst hwt
        simp only [writeBit, Function.update_self, Function.update_of_ne hSt, htmp, Bool.false_xor, tmp_v]
        cases s.basis side <;> cases s.basis far <;> cases s.basis sw0 <;> rfl
      · simp only [writeBit, Function.update_of_ne hwt]
  have hnd_mux : [tmp, b0, a0, c1].Nodup := by
    simp [Ne.symm hb0t, Ne.symm ha0t, Ne.symm hc1t, Ne.symm ha0b0, hb0c1, ha0c1]
  have hq0_c1 : q0.basis c1 = false := by simp [q0, writeBit, Function.update_of_ne hc1t, hu0_all c1 (by simp [us])]
  set q1 : State := ⟨s.phase, writeBit q0.basis c1 (if s.basis b0 then !s.basis a0 else !tmp_v)⟩
  have h1_run : ∀ m1, run p1 m1 q0 = q1 := fun m1 => by
    have h := u0MuxMake_run hnd_mux q0 hq0_c1 m1
    simpa only [p1, q1, q0, writeBit, Function.update_self, Function.update_of_ne hb0t,
      Function.update_of_ne ha0t] using h
  have hnd_bAll : (bWires tsAll).Nodup := by
    rw [bWires_append]; simp only [bWires]; exact (List.nodup_cons.mp hnd_bs).2
  have hb0_nbAll : b0 ∉ bWires tsAll := by
    rw [bWires_append]; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => hb0R (mem_tripleWires_of_bWires h), hb0bP, hb0bL⟩
  have hq1_b0 : q1.basis b0 = s.basis b0 := by
    simp [q1, q0, writeBit, Function.update_of_ne hb0c1, Function.update_of_ne hb0t]
  set q1' : State := ⟨s.phase, writeBit q1.basis b0 (!s.basis b0)⟩
  have hq1'_b0 : q1'.basis b0 = !s.basis b0 := by simp [q1', writeBit]
  set q2 := run (cxFromProg b0 (bWires tsAll)) [] q1'
  have hq2_run : ∀ m2, run p2 m2 q1 = q2 := fun m2 => by
    obtain ⟨hph_m, hin_m, hout_m⟩ := run_cxFromProg b0 (bWires tsAll) hb0_nbAll hnd_bAll m2 q1'
    obtain ⟨hph_0, hin_0, hout_0⟩ := run_cxFromProg b0 (bWires tsAll) hb0_nbAll hnd_bAll [] q1'
    have hstep : run p2 m2 q1 = run (cxFromProg b0 (bWires tsAll)) m2 q1' := by
      simp only [p2, List.cons_append, List.nil_append, run, hq1_b0]; rfl
    rw [hstep]
    apply state_eq (hph_m.trans hph_0.symm)
    funext w
    by_cases hw : w ∈ bWires tsAll
    · exact (hin_m w hw).trans (hin_0 w hw).symm
    · exact (hout_m w hw).trans (hout_0 w hw).symm
  obtain ⟨hq2_ph', hq2_in, hq2_out'⟩ := run_cxFromProg b0 (bWires tsAll) hb0_nbAll hnd_bAll [] q1'
  have hq2_in' : ∀ w ∈ bWires tsAll, q2.basis w = (s.basis w ^^ !s.basis b0) := fun w hw => by
    rw [hq2_in w hw, hq1'_b0]
    have hwb0 : w ≠ b0 := fun e => hb0_nbAll (e ▸ hw)
    have hwc1 : w ≠ c1 := fun e => by
      rw [e, bWires_append] at hw; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw | rfl | rfl
      · exact hc1R (mem_tripleWires_of_bWires hw)
      · exact hbPc1 rfl
      · exact hbLc1 rfl
    have hwt : w ≠ tmp := fun e => by
      rw [e, bWires_append] at hw; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw | rfl | rfl
      · exact htR (mem_tripleWires_of_bWires hw)
      · exact hbPt rfl
      · exact hbLt rfl
    simp [q1', q1, q0, writeBit, Function.update_of_ne hwb0, Function.update_of_ne hwc1, Function.update_of_ne hwt]
  have hq2_b0 : q2.basis b0 = !s.basis b0 := (hq2_out' b0 hb0_nbAll).trans hq1'_b0
  have hq2_other (w : Wire) (h1 : w ≠ c1) (h2 : w ≠ b0) (h3 : w ≠ tmp) (h4 : w ∉ bWires tsAll) : q2.basis w = s.basis w := by
    rw [hq2_out' w h4]
    simp [q1', q1, q0, writeBit, Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h3]
  have hq2_c1 : q2.basis c1 = (if s.basis b0 then !s.basis a0 else !tmp_v) := by
    rw [hq2_out' c1 (fun h => by
      rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | rfl | rfl
      · exact hc1R (mem_tripleWires_of_bWires h)
      · exact hbPc1 rfl
      · exact hbLc1 rfl)]
    simp [q1', q1, writeBit, Function.update_of_ne (Ne.symm hb0c1)]
  have hq2_tmp : q2.basis tmp = tmp_v := by
    rw [hq2_out' tmp (fun h => by
      rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | rfl | rfl
      · exact htR (mem_tripleWires_of_bWires h)
      · exact hbPt rfl
      · exact hbLt rfl)]
    simp [q1', q1, q0, writeBit, Function.update_of_ne (Ne.symm hb0t), Function.update_of_ne (Ne.symm hc1t)]
  have hnd_chain : (b0 :: L :: c1 :: tripleWires tsAll).Nodup := by
    rw [tripleWires_append]
    simp only [tripleWires, List.nodup_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨⟨hb0L, hb0c1, hb0R, hb0aP, hb0bP, hb0cL, hb0aL, hb0bL, hb0c0⟩,
      ⟨Ne.symm hc1L, hLR, Ne.symm haPL, Ne.symm hbPL, Ne.symm hcLL, Ne.symm haLL, Ne.symm hbLL, Ne.symm hc0L⟩,
      ⟨hc1R, Ne.symm haPc1, Ne.symm hbPc1, hc1cL, Ne.symm haLc1, Ne.symm hbLc1, Ne.symm hc0c1⟩, ?_⟩
    rw [List.nodup_append]
    refine ⟨hndR, by simp [haPbP, haPcL, haPaL, haPbL, haPc0, hbPcL, hbPaL, hbPbL, hbPc0, hc0cL, haLcL, hbLcL, haLbL, haLc0, hbLc0, Ne.symm haLcL, Ne.symm hbLcL, Ne.symm hc0cL],
      fun x hx y hy e => ?_⟩
    subst e
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact haPR hx
    · exact hbPR hx
    · exact hcLR hx
    · exact haLR hx
    · exact hbLR hx
    · exact hc0R hx
  have hbridge := uChainInv_of_addEraseInv (s.basis b0) L_out (!s.basis a0) (!tmp_v)
    s.basis q2.basis aP bP cL aL bL c0 ts
    ((hq2_other cL (Ne.symm hc1cL) (Ne.symm hb0cL) hcLt (fun h => by
      rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | rfl | rfl
      · exact hcLR (mem_tripleWires_of_bWires h)
      · exact hbPcL rfl
      · exact hbLcL rfl)).trans hcL0)
    ((hq2_other c0 hc0c1 (Ne.symm hb0c0) hc0t (fun h => by
      rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | rfl | rfl
      · exact hc0R (mem_tripleWires_of_bWires h)
      · exact hbPc0 rfl
      · exact hbLc0 rfl)).trans (hu0_all c0 (by simp [us])))
    (fun w hw => hq2_other w (fun e => hc1R (e ▸ mem_tripleWires_of_uWires hw))
      (fun e => hb0R (e ▸ mem_tripleWires_of_uWires hw))
      (fun e => htR (e ▸ mem_tripleWires_of_uWires hw))
      (fun h => by
        rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | rfl | rfl
        · exact not_mem_bWires_of_u hndR hw h
        · exact hbPR (mem_tripleWires_of_uWires hw)
        · exact hbLR (mem_tripleWires_of_uWires hw)))
    (fun a b u hm => hq2_other a (fun e => hc1R (e ▸ mem_tripleWires_of_a hm))
      (fun e => hb0R (e ▸ mem_tripleWires_of_a hm))
      (fun e => htR (e ▸ mem_tripleWires_of_a hm))
      (fun h => by
        rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with h | rfl | rfl
        · exact not_mem_bWires_of_a hndR hm h
        · exact hbPR (mem_tripleWires_of_a hm)
        · exact hbLR (mem_tripleWires_of_a hm)))
    (hq2_other aP haPc1 (Ne.symm hb0aP) haPt (fun h => by
      rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | rfl | rfl
      · exact haPR (mem_tripleWires_of_bWires h)
      · exact haPbP rfl
      · exact haPbL rfl))
    (hq2_other aL haLc1 (Ne.symm hb0aL) haLt (fun h => by
      rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with h | rfl | rfl
      · exact haLR (mem_tripleWires_of_bWires h)
      · exact hbPaL rfl
      · exact haLbL rfl))
    (fun w hw => hq2_in' w (by rw [bWires_append]; exact hw))
    hadd_s
  have hlast_tsAll : uChainLast c1 tsAll = c0 := by rw [uChainLast_append]; rfl
  have hmid_spec : ∀ st : State, ∀ mm : List Bool,
      st.basis (uChainLast c1 tsAll) = uChainTop (q2.basis c1) q2.basis tsAll →
      (∀ w, w ∉ uWires tsAll → st.basis w = q2.basis w) →
      run pMid mm st = ⟨st.phase, postMid L L_out none st.basis⟩ := by
    intro st mm htop hst
    have hnotu (w : Wire) (h1 : w ∉ tripleWires ts) (h2 : w ≠ cL) (h3 : w ≠ c0) : w ∉ uWires tsAll := by
      rw [uWires_append]; simp only [uWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => h1 (mem_tripleWires_of_uWires h), h2, h3⟩
    have hst_b0 : st.basis b0 = !s.basis b0 := (hst b0 (hnotu b0 hb0R hb0cL hb0c0)).trans hq2_b0
    have hst_L : st.basis L = s.basis L :=
      (hst L (hnotu L hLR (Ne.symm hcLL) (Ne.symm hc0L))).trans
        (hq2_other L (Ne.symm hc1L) (Ne.symm hb0L) hLt (fun h => by
          rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | rfl | rfl
          · exact hLR (mem_tripleWires_of_bWires h)
          · exact hbPL rfl
          · exact hbLL rfl))
    have hprod : (st.basis b0 && st.basis c0) = (allz_v && !tmp_v) := by
      rw [hst_b0, ← hlast_tsAll, htop, hq2_c1]
      cases hb0 : s.basis b0
      · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
        rw [hbridge.2 hb0]
        simp only [allz_v, hb0, Bool.not_false, Bool.true_and, psT]
        rw [← Bool.and_true (!tmp_v), foldAnd_and_left, Bool.and_comm, Bool.and_true]
      · simp [allz_v, hb0]
    apply state_eq
    · rfl
    · funext w
      simp only [pMid, run, postMid]
      by_cases hwL : w = L
      · subst hwL
        simp only [writeBit, Function.update_self, hprod, hst_L, L_out]
      · simp only [writeBit, Function.update_of_ne hwL]
  set mChain := ((m.take (measurementCount (p0 ++ p1 ++ p2 ++ pChain ++ pTail1))).take
    (measurementCount (p0 ++ p1 ++ p2 ++ pChain))).drop (measurementCount (p0 ++ p1 ++ p2))
  have hchain := uChain_spec b0 L c1 tsAll pMid (s.basis b0) L_out none hnd_chain (fun _ h => by cases h)
    q2 mChain hq2_b0 (hq2_c1.symm ▸ hbridge.1) hmid_spec
  set q3 := run pChain mChain q2
  obtain ⟨hq3_ph, hq3_L, _, hq3_b, hq3_u, hq3_ot⟩ := hchain
  have hnotbu (w : Wire) (h1 : w ∉ tripleWires ts) (h2 : w ≠ bP) (h3 : w ≠ bL) (h4 : w ≠ cL) (h5 : w ≠ c0) :
      w ∉ bWires tsAll ∧ w ∉ uWires tsAll := by
    constructor
    · rw [bWires_append]; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => h1 (mem_tripleWires_of_bWires h), h2, h3⟩
    · rw [uWires_append]; simp only [uWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => h1 (mem_tripleWires_of_uWires h), h4, h5⟩
  have hq3_b0 : q3.basis b0 = !s.basis b0 :=
    (hq3_ot b0 hb0L (by simp) (hnotbu b0 hb0R hb0bP hb0bL hb0cL hb0c0).1 (hnotbu b0 hb0R hb0bP hb0bL hb0cL hb0c0).2).trans hq2_b0
  have hq3_c1 : q3.basis c1 = (if s.basis b0 then !s.basis a0 else !tmp_v) :=
    (hq3_ot c1 hc1L (by simp) (hnotbu c1 hc1R (Ne.symm hbPc1) (Ne.symm hbLc1) hc1cL (Ne.symm hc0c1)).1
      (hnotbu c1 hc1R (Ne.symm hbPc1) (Ne.symm hbLc1) hc1cL (Ne.symm hc0c1)).2).trans hq2_c1
  have hq3_tmp : q3.basis tmp = tmp_v :=
    (hq3_ot tmp (Ne.symm hLt) (by simp) (hnotbu tmp htR (Ne.symm hbPt) (Ne.symm hbLt) (Ne.symm hcLt) (Ne.symm hc0t)).1
      (hnotbu tmp htR (Ne.symm hbPt) (Ne.symm hbLt) (Ne.symm hcLt) (Ne.symm hc0t)).2).trans hq2_tmp
  have hq3_a0 : q3.basis a0 = s.basis a0 :=
    (hq3_ot a0 ha0L (by simp) (hnotbu a0 ha0R ha0bP ha0bL ha0cL ha0c0).1
      (hnotbu a0 ha0R ha0bP ha0bL ha0cL ha0c0).2).trans
      (hq2_other a0 ha0c1 ha0b0 ha0t (hnotbu a0 ha0R ha0bP ha0bL ha0cL ha0c0).1)
  have hq3_f : q3.basis far = s.basis far :=
    (hq3_ot far hfL (by simp) (hnotbu far hfR (Ne.symm hbPf) (Ne.symm hbLf) (Ne.symm hcLf) (Ne.symm hc0f)).1
      (hnotbu far hfR (Ne.symm hbPf) (Ne.symm hbLf) (Ne.symm hcLf) (Ne.symm hc0f)).2).trans
      (hq2_other far (Ne.symm hc1f) (Ne.symm hb0f) hft (hnotbu far hfR (Ne.symm hbPf) (Ne.symm hbLf) (Ne.symm hcLf) (Ne.symm hc0f)).1)
  have hq3_S : q3.basis side = s.basis side :=
    (hq3_ot side hSL (by simp) (hnotbu side hSR (Ne.symm hbPS) (Ne.symm hbLS) (Ne.symm hcLS) (Ne.symm hc0S)).1
      (hnotbu side hSR (Ne.symm hbPS) (Ne.symm hbLS) (Ne.symm hcLS) (Ne.symm hc0S)).2).trans
      (hq2_other side (Ne.symm hc1S) (Ne.symm hb0S) hSt (hnotbu side hSR (Ne.symm hbPS) (Ne.symm hbLS) (Ne.symm hcLS) (Ne.symm hc0S)).1)
  have hq3_sw : q3.basis sw0 = s.basis sw0 :=
    (hq3_ot sw0 hswL (by simp) (hnotbu sw0 hswR (Ne.symm hbPsw) (Ne.symm hbLsw) (Ne.symm hcLsw) (Ne.symm hc0sw)).1
      (hnotbu sw0 hswR (Ne.symm hbPsw) (Ne.symm hbLsw) (Ne.symm hcLsw) (Ne.symm hc0sw)).2).trans
      (hq2_other sw0 (Ne.symm hc1sw) (Ne.symm hb0sw) hswt (hnotbu sw0 hswR (Ne.symm hbPsw) (Ne.symm hbLsw) (Ne.symm hcLsw) (Ne.symm hc0sw)).1)
  set q3' : State := ⟨q3.phase, writeBit q3.basis b0 (s.basis b0)⟩
  set q4 : State := ⟨q3.phase, writeBit q3'.basis c1 false⟩
  have hq4_eq : ∀ m4, run pTail1 m4 q3 = q4 := fun m4 => by
    simp only [pTail1, List.cons_append, List.nil_append, run, hq3_b0, Bool.not_not]
    exact u0MuxPop_run hnd_mux q3' (by
      simp only [q3', writeBit, Function.update_self, Function.update_of_ne (Ne.symm hb0c1),
        Function.update_of_ne ha0b0, Function.update_of_ne (Ne.symm hb0t), hq3_c1, hq3_a0, hq3_tmp]) m4
  set q5 : State := ⟨q3.phase, writeBit q4.basis tmp false⟩
  have hq5_eq : ∀ m5, run pTail2 m5 q4 = q5 := fun m5 => by
    have hq4_tmp : q4.basis tmp = tmp_v := by
      simp only [q4, q3', writeBit, Function.update_of_ne (Ne.symm hc1t), Function.update_of_ne (Ne.symm hb0t), hq3_tmp]
    have hq4_S : q4.basis side = s.basis side := by
      simp only [q4, q3', writeBit, Function.update_of_ne (Ne.symm hc1S), Function.update_of_ne (Ne.symm hb0S), hq3_S]
    have hq4_f : q4.basis far = s.basis far := by
      simp only [q4, q3', writeBit, Function.update_of_ne (Ne.symm hc1f), Function.update_of_ne (Ne.symm hb0f), hq3_f]
    have hq4_sw : q4.basis sw0 = s.basis sw0 := by
      simp only [q4, q3', writeBit, Function.update_of_ne (Ne.symm hc1sw), Function.update_of_ne (Ne.symm hb0sw), hq3_sw]
    apply state_eq
    · simp only [pTail2, run, measureAndCorrect, correct_eq, q5]
      cases m5.headD false
      · simp [corrParity, q4]
      · simp only [Bool.true_and, ↓reduceIte, corrParity, Bool.xor_false, writeBit, Function.update_self,
          Function.update_of_ne hft, Function.update_of_ne hswt, hq4_tmp, hq4_S, hq4_f, hq4_sw, tmp_v]
        cases q4.phase <;> cases s.basis side <;> cases s.basis far <;> cases s.basis sw0 <;> rfl
    · funext w
      simp only [pTail2, run, measureAndCorrect, correct_eq, q5]
      by_cases hwt : w = tmp
      · subst hwt; simp [writeBit]
      · simp [writeBit, Function.update_of_ne hwt]
  rw [h0_run, h1_run, hq2_run]
  change run pTail2 (m.drop (measurementCount (p0 ++ p1 ++ p2 ++ pChain ++ pTail1)))
    (run pTail1 ((m.take (measurementCount (p0 ++ p1 ++ p2 ++ pChain ++ pTail1))).drop
      (measurementCount (p0 ++ p1 ++ p2 ++ pChain))) q3) = _
  rw [hq4_eq, hq5_eq]
  apply state_eq
  · rw [show q5.phase = q3.phase from rfl, hq3_ph, hq2_ph', run_nil_phase_of_c0Nil hc0_orig s]
  · funext w
    rw [hOrig_split]
    simp only [run_append, List.take_nil, List.drop_nil]
    change q5.basis w = (run [.measureX c1 [] [.CZ b0 c0], .CX a0 c0, .X c0] [] (run pAdd [] s4)).basis w
    simp only [run, measureAndCorrect, correct_eq]
    by_cases hwt : w = tmp
    · subst w
      have htmp_out : (run pAdd [] s4).basis tmp = s4.basis tmp :=
        hoto_orig tmp (Ne.symm hbLt) (Ne.symm hbPt) (Ne.symm hcLt)
          (fun h => htR (mem_tripleWires_of_bWires h)) (fun h => htR (mem_tripleWires_of_uWires h))
      simp only [q5, writeBit, Function.update_self, Function.update_of_ne (Ne.symm hc0t),
        Function.update_of_ne (Ne.symm hc1t), htmp_out, hs4_other tmp (Ne.symm hc0t) (Ne.symm hc1t) (Ne.symm hLt), htmp]
    · by_cases hwc1 : w = c1
      · subst w
        simp only [q5, q4, writeBit, Function.update_self, Function.update_of_ne hwt,
          Function.update_of_ne (Ne.symm hc0c1)]
      · by_cases hwc0 : w = c0
        · subst w
          have hc0_out : (run pAdd [] s4).basis c0 = s4.basis c0 :=
            hoto_orig c0 (Ne.symm hbLc0) (Ne.symm hbPc0) hc0cL
              (fun h => hc0R (mem_tripleWires_of_bWires h)) (fun h => hc0R (mem_tripleWires_of_uWires h))
          have ha0_out : (run pAdd [] s4).basis a0 = s4.basis a0 :=
            hoto_orig a0 ha0bL ha0bP ha0cL
              (fun h => ha0R (mem_tripleWires_of_bWires h)) (fun h => ha0R (mem_tripleWires_of_uWires h))
          simp only [q5, q4, q3', writeBit, Function.update_self, Function.update_of_ne hwt,
            Function.update_of_ne hwc1, Function.update_of_ne (Ne.symm hb0c0),
            Function.update_of_ne ha0c1, Function.update_of_ne hc0c1,
            hq3_u c0 (by rw [uWires_append]; simp [uWires])]
          rw [hc0_out, ha0_out]
          simp only [s4, run, writeBit, Function.update_self, Function.update_of_ne hc0c1,
            Function.update_of_ne (Ne.symm hc0c1), Function.update_of_ne ha0c1,
            Function.update_of_ne ha0c0, hs3_c0, Bool.not_false]
          cases s3.basis a0 <;> rfl
        · by_cases hwb0 : w = b0
          · subst w
            have hb0_out : (run pAdd [] s4).basis b0 = s4.basis b0 :=
              hoto_orig b0 hb0bL hb0bP hb0cL
                (fun h => hb0R (mem_tripleWires_of_bWires h)) (fun h => hb0R (mem_tripleWires_of_uWires h))
            simp only [q5, q4, q3', writeBit, Function.update_self, Function.update_of_ne hwt,
              Function.update_of_ne hwc1, Function.update_of_ne hwc0]
            rw [hb0_out, hs4_other b0 hb0c0 hb0c1 hb0L]
          · by_cases hwL : w = L
            · subst w
              have hL_out : (run pAdd [] s4).basis L = s4.basis L :=
                hoto_orig L (Ne.symm hbLL) (Ne.symm hbPL) (Ne.symm hcLL)
                  (fun h => hLR (mem_tripleWires_of_bWires h)) (fun h => hLR (mem_tripleWires_of_uWires h))
              simp only [q5, q4, q3', writeBit, Function.update_of_ne hwt, Function.update_of_ne hwc1,
                Function.update_of_ne hwc0, Function.update_of_ne hwb0, hq3_L]
              rw [hL_out, hs4_L]
            · by_cases hwbL : w = bL
              · subst w
                simp only [q5, q4, q3', writeBit, Function.update_of_ne hwt, Function.update_of_ne hwc1,
                  Function.update_of_ne hwc0, Function.update_of_ne hwb0,
                  hq3_b bL (by rw [bWires_append]; simp [bWires]), pAdd, hbLo_orig]
              · by_cases hwbP : w = bP
                · subst w
                  simp only [q5, q4, q3', writeBit, Function.update_of_ne hwt, Function.update_of_ne hwc1,
                    Function.update_of_ne hwc0, Function.update_of_ne hwb0,
                    hq3_b bP (by rw [bWires_append]; simp [bWires]), pAdd, hbPo_orig]
                · by_cases hwcL : w = cL
                  · subst w
                    simp only [q5, q4, q3', writeBit, Function.update_of_ne hwt, Function.update_of_ne hwc1,
                      Function.update_of_ne hwc0, Function.update_of_ne hwb0,
                      hq3_u cL (by rw [uWires_append]; simp [uWires]), pAdd, hcLo_orig]
                  · by_cases hwb : w ∈ bWires ts
                    · simp only [q5, q4, q3', writeBit, Function.update_of_ne hwt, Function.update_of_ne hwc1,
                        Function.update_of_ne hwc0, Function.update_of_ne hwb0,
                        hq3_b w (by rw [bWires_append]; exact List.mem_append_left _ hwb), pAdd, hbo_orig w hwb]
                    · by_cases hwu : w ∈ uWires ts
                      · simp only [q5, q4, q3', writeBit, Function.update_of_ne hwt, Function.update_of_ne hwc1,
                          Function.update_of_ne hwc0, Function.update_of_ne hwb0,
                          hq3_u w (by rw [uWires_append]; exact List.mem_append_left _ hwu), pAdd, huo_orig w hwu]
                      · have hnbA : w ∉ bWires tsAll := by
                          rw [bWires_append]; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
                          exact ⟨hwb, hwbP, hwbL⟩
                        have hnuA : w ∉ uWires tsAll := by
                          rw [uWires_append]; simp only [uWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
                          exact ⟨hwu, hwcL, hwc0⟩
                        simp only [q5, q4, q3', writeBit, Function.update_of_ne hwt, Function.update_of_ne hwc1,
                          Function.update_of_ne hwc0, Function.update_of_ne hwb0,
                          hq3_ot w hwL (by simp) hnbA hnuA, hq2_other w hwc1 hwb0 hwt hnbA, pAdd,
                          hoto_orig w hwbL hwbP hwcL hwb hwu, hs4_other w hwc0 hwc1 hwL]

/-! ### 5.5 Parametric `rev` (`lowNew` & `lowOld`) — `-358 T` across 24 reverse unleaves × 2 -/

def seq2Mid (hasLowOld : Bool) (cL bP L uEx : Wire) : Program :=
  if hasLowOld then [.CCX cL bP uEx, .X L, .CX uEx L, .measureX uEx [] [.CZ cL bP]]
  else [.CCX cL bP L, .X L]

theorem c0Nil_seq2Mid (hasLowOld : Bool) (cL bP L uEx : Wire) :
    c0Nil (seq2Mid hasLowOld cL bP L uEx) = true := by
  cases hasLowOld <;> rfl

theorem seq2Mid_counts (hasLowOld : Bool) (cL bP L uEx : Wire) :
    toffoliCount (seq2Mid hasLowOld cL bP L uEx) = 1 ∧
    measurementCount (seq2Mid hasLowOld cL bP L uEx) = (if hasLowOld then 1 else 0) ∧
    gateSlots (seq2Mid hasLowOld cL bP L uEx) = (if hasLowOld then 5 else 2) := by
  cases hasLowOld <;> simp [seq2Mid, toffoliCount, measurementCount, gateSlots, instructionSlots]

theorem seq2Mid_phaseConst (hasLowOld : Bool) (cL bP L uEx : Wire)
    (hnd : [cL, bP, L, uEx].Nodup) (s : State)
    (hpc : PhaseConst (seq2Mid hasLowOld cL bP L uEx) s) :
    (hasLowOld = true → s.basis uEx = false) ∧
    (run (seq2Mid hasLowOld cL bP L uEx) [] s).basis L = !(s.basis L ^^ (s.basis cL && s.basis bP)) ∧
    (∀ w, w ≠ L → (run (seq2Mid hasLowOld cL bP L uEx) [] s).basis w = s.basis w) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨hcLbP, hcLL, hcLu⟩, ⟨hbPL, hbPu⟩, ⟨hLu, _⟩⟩
  cases hasLowOld
  · simp only [seq2Mid, Bool.false_eq_true, ↓reduceIte, false_implies, true_and]
    refine ⟨by simp [run, writeBit], fun w hwL => by simp [run, writeBit, Function.update_of_ne hwL]⟩
  · simp only [seq2Mid, ↓reduceIte] at hpc ⊢
    have hpc_mx : PhaseConst [.measureX uEx [] [.CZ cL bP]]
        (run [.CCX cL bP uEx, .X L, .CX uEx L] [] s) :=
      phaseConst_append_right (A := [.CCX cL bP uEx, .X L, .CX uEx L]) hpc []
    have hmx := phaseConst_mx_head hpc_mx
    simp only [run, corrParity, Bool.xor_false, writeBit, Function.update_self,
      Function.update_of_ne hLu, Function.update_of_ne (Ne.symm hLu),
      Function.update_of_ne hcLL, Function.update_of_ne hbPL,
      Function.update_of_ne hcLu, Function.update_of_ne hbPu] at hmx
    have hu0 : s.basis uEx = false := by
      cases hu : s.basis uEx <;> cases h1 : (s.basis cL && s.basis bP) <;>
        simp only [hu, h1, Bool.true_xor, Bool.false_xor] at hmx ⊢ <;>
        first | rfl | exact Bool.noConfusion hmx
    refine ⟨fun _ => hu0, ?_, ?_⟩
    · simp only [run, measureAndCorrect, correct_eq, writeBit, Function.update_self,
        Function.update_of_ne hLu, Function.update_of_ne (Ne.symm hLu), hu0, Bool.false_xor]
      cases s.basis L <;> cases (s.basis cL && s.basis bP) <;> rfl
    · intro w hwL
      simp only [run, measureAndCorrect, correct_eq]
      by_cases hwu : w = uEx
      · subst hwu; simp [writeBit, Function.update_of_ne hwL, hu0]
      · simp [writeBit, Function.update_of_ne hwL, Function.update_of_ne hwu]

theorem getLastD_append_one (xs : List Wire) (a d : Wire) : (xs ++ [a]).getLastD d = a := by
  induction xs with | nil => rfl | cons _ xs ih => cases xs <;> simpa [List.getLastD] using ih

theorem foldAnd_zip_ts_1 (v : Bool) (st : BasisState) (ts : List (Wire × Wire × Wire))
    (b0 cL : Wire) :
    foldAnd v st ((b0 :: bWires ts).zip (uWires ts ++ [cL])) =
    foldAnd (v && st b0) st (ts.map fun (t : Wire × Wire × Wire) => (t.2.1, t.2.2)) := by
  have h1 : (uWires ts ++ [cL]).length = (b0 :: bWires ts).length := by simp [len_uWires, len_bWires]
  have h2 : (cL :: uWires ts).length = (b0 :: bWires ts).length := by simp [len_uWires, len_bWires]
  rw [foldAnd_zip_indep v st _ (uWires ts ++ [cL]) (cL :: uWires ts) h1 h2]
  simp only [List.zip_cons_cons, foldAnd, zip_ts_eq]

def seq2Inv (hasLowOld : Bool) (b0 bP L f4 c0 cL uEx : Wire)
    (ts : List (Wire × Wire × Wire)) : Program :=
  let bs := b0 :: bWires ts ++ [bP]
  let ps := (b0 :: bWires ts).zip (uWires ts ++ [cL])
  [.X c0] ++ xsProg bs ++ uChainMake c0 ps ++ seq2Mid hasLowOld cL bP L uEx ++
  uChainPop c0 ps ++ xsProg bs.reverse ++ [.X c0, .measureX c0 [] [.CZ L f4]]

def lrInv (a0 b0 aP bP aL bL L f4 c0 cL : Wire) (ts : List (Wire × Wire × Wire)) : Program :=
  [.X f4, .CX a0 f4, .CCX b0 f4 c0] ++ origLowErase L c0 aP bP aL bL cL ts ++
  [.measureX c0 [] [.CZ b0 f4], .X f4, .CX a0 f4]

def revOrig (hasLowOld : Bool) (a0 b0 aP bP aL bL L f4 c0 cL uEx : Wire)
    (ts : List (Wire × Wire × Wire)) (chainInv : Program) : Program :=
  seq2Inv hasLowOld b0 bP L f4 c0 cL uEx ts ++ chainInv ++ lrInv a0 b0 aP bP aL bL L f4 c0 cL ts

def revSuperBody (a0 b0 aP bP aL bL L f4 c0 cL uEx : Wire)
    (ts : List (Wire × Wire × Wire)) : Program :=
  let tsAll := ts ++ [(aP, bP, cL)]
  u0MuxMake c0 b0 a0 uEx ++
  [.X b0] ++ cxFromProg b0 (bWires tsAll) ++
  uChainMake uEx (tsAll.map fun (_, b, u) => (b, u)) ++
  [.CCX b0 cL L, .X L, .measureX bL [] [.Z cL, .CZ L aL, .CZ b0 cL]] ++
  uChainUnwind b0 L uEx tsAll ++
  [.X b0] ++
  u0MuxPop c0 b0 a0 uEx ++
  [.measureX c0 [] [.CZ L f4]]

def revSuper (a0 b0 aP bP aL bL L f4 c0 cL uEx : Wire)
    (ts : List (Wire × Wire × Wire)) (chainInv : Program) : Program :=
  revSuperBody a0 b0 aP bP aL bL L f4 c0 cL uEx ts ++ chainInv

theorem rev_counts (hasLowOld : Bool) (a0 b0 aP bP aL bL L f4 c0 cL uEx : Wire)
    (ts : List (Wire × Wire × Wire)) (chainInv : Program) (hts : 1 ≤ ts.length) :
    toffoliCount (revSuper a0 b0 aP bP aL bL L f4 c0 cL uEx ts chainInv) + ts.length =
      toffoliCount (revOrig hasLowOld a0 b0 aP bP aL bL L f4 c0 cL uEx ts chainInv) ∧
    measurementCount (revSuper a0 b0 aP bP aL bL L f4 c0 cL uEx ts chainInv) ≤
      measurementCount (revOrig hasLowOld a0 b0 aP bP aL bL L f4 c0 cL uEx ts chainInv) ∧
    gateSlots (revSuper a0 b0 aP bP aL bL L f4 c0 cL uEx ts chainInv) ≤
      gateSlots (revOrig hasLowOld a0 b0 aP bP aL bL L f4 c0 cL uEx ts chainInv) := by
  unfold revSuper revSuperBody revOrig seq2Inv lrInv origLowErase
  have hlen_zip : ((b0 :: bWires ts).zip (uWires ts ++ [cL])).length = ts.length + 1 := by
    simp [len_bWires, len_uWires]
  simp only [toffoliCount_append, measurementCount_append, gateSlots_append,
    u0MuxMake, u0MuxPop, toffoliCount, measurementCount, gateSlots_cons, gateSlots_nil, instructionSlots,
    (xsProg_counts _).1, (xsProg_counts _).2.1, (xsProg_counts _).2.2,
    (cxFromProg_counts _ _).1, (cxFromProg_counts _ _).2.1, (cxFromProg_counts _ _).2.2,
    (uChainMake_counts _ _).1, (uChainMake_counts _ _).2.1, (uChainMake_counts _ _).2.2,
    (uChainPop_counts _ _).1, (uChainPop_counts _ _).2.1, (uChainPop_counts _ _).2.2,
    (uChainUnwind_counts _ _ _ _).1, (uChainUnwind_counts _ _ _ _).2.1, (uChainUnwind_counts _ _ _ _).2.2,
    (origLowCore_counts _ _ _ _ _ _ _ _).1, (origLowCore_counts _ _ _ _ _ _ _ _).2.1, (origLowCore_counts _ _ _ _ _ _ _ _).2.2,
    (eraseList_counts _ _).1, (eraseList_counts _ _).2.1, (eraseList_counts _ _).2.2,
    (seq2Mid_counts _ _ _ _ _).1, (seq2Mid_counts _ _ _ _ _).2.1, (seq2Mid_counts _ _ _ _ _).2.2,
    hlen_zip, bWires_append, bWires, len_bWires, List.length_reverse, List.length_append,
    List.length_map, List.length_cons, List.length_nil]
  cases hasLowOld <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> exact ⟨by omega, by omega, by omega⟩

theorem run_frame_avoids_list (P : Program) (ws : List Wire)
    (hav : ∀ w ∈ ws, avoids w P = true) (m : List Bool) (s1 s2 : State)
    (hph : s1.phase = s2.phase) (hag : ∀ w, w ∉ ws → s1.basis w = s2.basis w) :
    (run P m s1).phase = (run P m s2).phase ∧
    (∀ w ∈ ws, (run P m s1).basis w = s1.basis w) ∧
    (∀ w, w ∉ ws → (run P m s1).basis w = (run P m s2).basis w) := by
  have hfr := run_frame_avoids (S := fun w => w ∈ ws) hav m hph hag
  exact ⟨hfr.1, fun w hw => run_preserves_of_noWrite (noWrite_of_avoids (hav w hw)) m s1, hfr.2.1⟩

theorem run_append_replicate_false (A B : Program) (mB : List Bool) (s : State) :
    run (A ++ B) (List.replicate (measurementCount A) false ++ mB) s = run B mB (run A [] s) := by
  rw [run_append]
  have h1 : (List.replicate (measurementCount A) false ++ mB).take (measurementCount A) =
      List.replicate (measurementCount A) false := by
    rw [List.take_left' (List.length_replicate ..)]
  have h2 : (List.replicate (measurementCount A) false ++ mB).drop (measurementCount A) = mB := by
    rw [List.drop_left' (List.length_replicate ..)]
  rw [h1, h2]
  have h3 : List.replicate (measurementCount A) false = [] ++ List.replicate (measurementCount A) false := rfl
  rw [h3, run_pad_false]

/-- Complete `rev` simulation theorem (`lowNew` & `lowOld`): commutes `chainInv` via `run_frame_avoids_list`! -/
theorem rev_sim (hasLowOld : Bool) (a0 b0 aP bP aL bL L f4 c0 cL uEx : Wire)
    (ts : List (Wire × Wire × Wire)) (chainInv : Program)
    (hnd : (a0 :: b0 :: aP :: bP :: aL :: bL :: L :: f4 :: c0 :: cL :: uEx :: tripleWires ts).Nodup)
    (hchain_av : ∀ w ∈ bWires ts ++ [bP, bL], avoids w chainInv = true)
    (hchain_nw : ∀ w ∈ [L, a0, b0, aP] ++ (ts.map Prod.fst), noWrite w chainInv = true)
    (hchain_aL : ∀ st m, (run chainInv m st).basis aL = st.basis aL)
    (hchain_c0 : ∀ st m, (run chainInv m st).basis c0 = st.basis c0)
    (hchain_f4 : ∀ st m, (run chainInv m st).basis f4 = false)
    (huEx0 : hasLowOld = false → ∀ st, PhaseConst chainInv st → st.basis uEx = false)
    (s : State) (hpc : PhaseConst (revOrig hasLowOld a0 b0 aP bP aL bL L f4 c0 cL uEx ts chainInv) s) :
    ∀ m : List Bool, ∃ m',
      run (revSuper a0 b0 aP bP aL bL L f4 c0 cL uEx ts chainInv) m s =
      run (revOrig hasLowOld a0 b0 aP bP aL bL L f4 c0 cL uEx ts chainInv) m' s := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  rcases hnd with ⟨⟨ha0b0, ha0aP, ha0bP, ha0aL, ha0bL, ha0L, ha0f4, ha0c0, ha0cL, ha0uE, ha0R⟩,
                   ⟨hb0aP, hb0bP, hb0aL, hb0bL, hb0L, hb0f4, hb0c0, hb0cL, hb0uE, hb0R⟩,
                   ⟨haPbP, haPaL, haPbL, haPL, haPf4, haPc0, haPcL, haPuE, haPR⟩,
                   ⟨hbPaL, hbPbL, hbPL, hbPf4, hbPc0, hbPcL, hbPuE, hbPR⟩,
                   ⟨haLbL, haLL, haLf4, haLc0, haLcL, haLuE, haLR⟩,
                   ⟨hbLL, hbLf4, hbLc0, hbLcL, hbLuE, hbLR⟩,
                   ⟨hLf4, hLc0, hLcL, hLuE, hLR⟩,
                   ⟨hf4c0, hf4cL, hf4uE, hf4R⟩,
                   ⟨hc0cL, hc0uE, hc0R⟩,
                   ⟨hcLuE, hcLR⟩,
                   ⟨huER, hndR⟩⟩
  set bs := b0 :: bWires ts ++ [bP]
  set us := uWires ts ++ [cL]
  set ps := (b0 :: bWires ts).zip us
  set tsAll := ts ++ [(aP, bP, cL)]
  set pSeq2 := seq2Inv hasLowOld b0 bP L f4 c0 cL uEx ts
  set pLr := lrInv a0 b0 aP bP aL bL L f4 c0 cL ts
  have hlen_us : us.length = (b0 :: bWires ts).length := by simp [us, len_bWires, len_uWires]
  have hnd_bs : bs.Nodup := by
    simp only [bs, List.cons_append, List.nodup_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨⟨fun h => hb0R (mem_tripleWires_of_bWires h), hb0bP⟩, ?_⟩
    rw [List.nodup_append]
    refine ⟨nodup_bWires hndR, by simp, fun w1 hw1 w2 hw2 e => ?_⟩
    subst e; simp only [List.mem_singleton] at hw2; subst hw2; exact hbPR (mem_tripleWires_of_bWires hw1)
  have hnd_ps : (c0 :: pairWires ps).Nodup := by
    have hnd_bu : ((b0 :: bWires ts) ++ us).Nodup := by
      have h1 : (b0 :: bWires ts).Nodup := List.nodup_cons.mpr ⟨fun h => hb0R (mem_tripleWires_of_bWires h), nodup_bWires hndR⟩
      have h2 : us.Nodup := by
        rw [List.nodup_append]
        refine ⟨nodup_uWires hndR, by simp, fun w1 hw1 w2 hw2 e => ?_⟩
        subst e; simp only [List.mem_singleton] at hw2; subst hw2; exact hcLR (mem_tripleWires_of_uWires hw1)
      rw [List.nodup_append]
      refine ⟨h1, h2, fun x hx y hy e => ?_⟩
      subst e; simp only [us, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | hx <;> rcases hy with hy | rfl
      · exact hb0R (mem_tripleWires_of_uWires hy)
      · exact hb0cL rfl
      · exact not_mem_bWires_of_u hndR hy hx
      · exact hcLR (mem_tripleWires_of_bWires hx)
    refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_pairWires_zip _ _ hlen_us hnd_bu⟩
    rw [mem_pairWires_zip _ _ _ hlen_us] at h
    simp only [us, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with (rfl | h) | (h | rfl)
    · exact hb0c0 rfl
    · exact hc0R (mem_tripleWires_of_bWires h)
    · exact hc0R (mem_tripleWires_of_uWires h)
    · exact hc0cL rfl
  have hps_snd : ps.map Prod.snd = us := map_snd_zip _ _ hlen_us
  have hps_last : pairLast c0 ps = cL := by
    rw [pairLast_zip _ _ _ hlen_us]; exact getLastD_append_one (uWires ts) cL c0
  -- Part 1: Extract facts from `pSeq2`, `chainInv`, `pLr`!
  have hpc_seq2 : PhaseConst pSeq2 s := phaseConst_append_left (phaseConst_append_left hpc)
  set pMidS := seq2Mid hasLowOld cL bP L uEx
  set pLatch := uChainMake c0 ps ++ pMidS ++ uChainPop c0 ps
  have hSeq2_split : pSeq2 = ([.X c0] ++ xsProg bs) ++ pLatch ++ (xsProg bs.reverse ++ [.X c0]) ++
      [.measureX c0 [] [.CZ L f4]] := by
    simp only [pSeq2, seq2Inv, pLatch, pMidS, ps, bs, us, List.cons_append, List.nil_append, List.append_assoc]
  have hc0_seq2 : c0Nil pSeq2 = true := by
    rw [hSeq2_split]
    exact c0Nil_append (c0Nil_append (c0Nil_append (c0Nil_append rfl (c0Nil_xsProg _))
      (c0Nil_append (c0Nil_append (c0Nil_uChainMake _ _) (c0Nil_seq2Mid _ _ _ _ _)) (c0Nil_uChainPop _ _)))
      (c0Nil_append (c0Nil_xsProg _) rfl)) rfl
  have hc0_lr : c0Nil pLr = true := by
    unfold pLr lrInv
    exact c0Nil_append (c0Nil_append rfl (c0Nil_origLowErase _ _ _ _ _ _ _ _)) rfl
  rw [hSeq2_split] at hpc_seq2
  set s1 := run ([.X c0] ++ xsProg bs) [] s
  have hpc_latch : PhaseConst pLatch s1 :=
    phaseConst_append_right (phaseConst_append_left (phaseConst_append_left hpc_seq2)) []
  have hmid_nw : ∀ w ∈ c0 :: pairWires ps, noWrite w pMidS = true := by
    intro w hw
    simp only [List.mem_cons] at hw
    have hw_or : w = c0 ∨ w ∈ b0 :: bWires ts ∨ w ∈ us := by
      rcases hw with rfl | hw
      · exact Or.inl rfl
      · exact Or.inr ((mem_pairWires_zip w _ _ hlen_us).mp hw)
    simp only [us, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw_or
    have hwL : w ≠ L := by
      rintro rfl
      rcases hw_or with rfl | (rfl | h) | (h | rfl)
      · exact hLc0 rfl
      · exact hb0L rfl
      · exact hLR (mem_tripleWires_of_bWires h)
      · exact hLR (mem_tripleWires_of_uWires h)
      · exact hLcL rfl
    have hwuE : w ≠ uEx := by
      rintro rfl
      rcases hw_or with rfl | (rfl | h) | (h | rfl)
      · exact hc0uE rfl
      · exact hb0uE rfl
      · exact huER (mem_tripleWires_of_bWires h)
      · exact huER (mem_tripleWires_of_uWires h)
      · exact hcLuE rfl
    cases hasLowOld <;> simp [pMidS, seq2Mid, noWrite, instrWrites, hwL, Ne.symm hwL, hwuE, Ne.symm hwuE]
  obtain ⟨hu0_all_s1, sMid, _, hlastMid, hagMid, hpcMidS, houtLatch, huLatch⟩ :=
    makePopChain_phaseConst c0 ps pMidS hnd_ps hmid_nw s1 hpc_latch
  have hnd_midS : [cL, bP, L, uEx].Nodup := by
    simp [Ne.symm hbPcL, Ne.symm hLcL, hcLuE, hbPL, hbPuE, hLuE]
  obtain ⟨huEx_old, hmidS_L, hmidS_ot⟩ := seq2Mid_phaseConst hasLowOld cL bP L uEx hnd_midS sMid hpcMidS
  set s0x : State := ⟨s.phase, writeBit s.basis c0 (!s.basis c0)⟩
  obtain ⟨_, hxs1_in, hxs1_out⟩ := run_xsProg bs hnd_bs [] s0x
  have hs1_eq : s1 = run (xsProg bs) [] s0x := rfl
  have hc0_nbs : c0 ∉ bs := by
    simp only [bs, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
    exact ⟨Ne.symm hb0c0, fun h => hc0R (mem_tripleWires_of_bWires h), Ne.symm hbPc0⟩
  have hs1_in (w : Wire) (hw : w ∈ bs) : s1.basis w = !s.basis w := by
    rw [hs1_eq, hxs1_in w hw]
    have hwc0 : w ≠ c0 := fun e => hc0_nbs (e ▸ hw)
    simp [s0x, writeBit, Function.update_of_ne hwc0]
  have hs1_c0 : s1.basis c0 = !s.basis c0 := by rw [hs1_eq, hxs1_out c0 hc0_nbs]; simp [s0x, writeBit]
  have hs1_out (w : Wire) (hw1 : w ≠ c0) (hw2 : w ∉ bs) : s1.basis w = s.basis w := by
    rw [hs1_eq, hxs1_out w hw2]; simp [s0x, writeBit, Function.update_of_ne hw1]
  have hnot_bs_us (w : Wire) (hw : w ∈ us) : w ∉ bs := by
    intro h
    simp only [us, List.mem_append, List.mem_singleton] at hw
    simp only [bs, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases hw with hw | rfl <;> rcases h with rfl | h | rfl
    · exact hb0R (mem_tripleWires_of_uWires hw)
    · exact not_mem_bWires_of_u hndR hw h
    · exact hbPR (mem_tripleWires_of_uWires hw)
    · exact hb0cL rfl
    · exact hcLR (mem_tripleWires_of_bWires h)
    · exact hbPcL rfl
  have hu0_all (w : Wire) (hw : w ∈ us) : s.basis w = false := by
    have hwc0 : w ≠ c0 := by
      simp only [us, List.mem_append, List.mem_singleton] at hw
      rcases hw with hw | rfl
      · exact fun e => hc0R (e ▸ mem_tripleWires_of_uWires hw)
      · exact Ne.symm hc0cL
    rw [← hs1_out w hwc0 (hnot_bs_us w hw)]
    exact hu0_all_s1 w (by rw [hps_snd]; exact hw)
  have hnot_us (w : Wire) (h1 : w ≠ cL) (h2 : w ∉ tripleWires ts) : w ∉ ps.map Prod.snd := by
    rw [hps_snd]; simp only [us, List.mem_append, List.mem_singleton, not_or]
    exact ⟨fun h => h2 (mem_tripleWires_of_uWires h), h1⟩
  have hnot_bs (w : Wire) (h1 : w ≠ b0) (h2 : w ≠ bP) (h3 : w ∉ tripleWires ts) : w ∉ bs := by
    simp only [bs, List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
    exact ⟨h1, fun h => h3 (mem_tripleWires_of_bWires h), h2⟩
  set psT := (ts.map fun (t : Wire × Wire × Wire) => (t.2.1, t.2.2)) ++ [(bP, cL)]
  set allz_v := !s.basis c0 && !s.basis b0 && foldAnd true (fun w => !s.basis w) psT
  set L_out := !(s.basis L ^^ allz_v)
  have hcL_sMid : sMid.basis cL = (!s.basis c0 && !s.basis b0 && foldAnd true (fun w => !s.basis w) (ts.map fun (t : Wire × Wire × Wire) => (t.2.1, t.2.2))) := by
    rw [← hps_last, hlastMid, hs1_c0]
    have hcongr : foldAnd (!s.basis c0) s1.basis ps = foldAnd (!s.basis c0) (fun w => !s.basis w) ps :=
      foldAnd_congr_fst (fun p hp => by
        have hp1 : p.1 ∈ b0 :: bWires ts := (List.of_mem_zip hp).1
        exact hs1_in p.1 (by simp only [bs, List.cons_append, List.mem_cons, List.mem_append] at hp1 ⊢; rcases hp1 with rfl | h; exact Or.inl rfl; exact Or.inr (Or.inl h)))
    rw [hcongr, foldAnd_zip_ts_1, ← Bool.and_true (!s.basis c0 && !s.basis b0), foldAnd_and_left, Bool.and_true]
  have hsMid_L : sMid.basis L = s.basis L :=
    (hagMid L (hnot_us L hLcL hLR)).trans (hs1_out L hLc0 (hnot_bs L (Ne.symm hb0L) (Ne.symm hbPL) hLR))
  have hsMid_bP : sMid.basis bP = !s.basis bP :=
    (hagMid bP (hnot_us bP hbPcL hbPR)).trans (hs1_in bP (by simp [bs]))
  have hallz_prod : (sMid.basis cL && sMid.basis bP) = allz_v := by
    rw [hcL_sMid, hsMid_bP]
    have hfold_app : ∀ (v : Bool) (l1 l2 : List (Wire × Wire)),
        foldAnd v (fun w => !s.basis w) (l1 ++ l2) = foldAnd (foldAnd v (fun w => !s.basis w) l1) (fun w => !s.basis w) l2 := by
      intro v l1 l2; induction l1 generalizing v with | nil => rfl | cons x xs ih => rcases x with ⟨b, u⟩; exact ih (v && !s.basis b)
    simp only [allz_v, psT, hfold_app, foldAnd, Bool.and_assoc]
  set s2 := run pLatch [] s1
  have hs2_L : s2.basis L = L_out := by
    rw [houtLatch L (hnot_us L hLcL hLR), hmidS_L, hsMid_L, hallz_prod]
  have hs2_other (w : Wire) (hwL : w ≠ L) : s2.basis w = s1.basis w := by
    by_cases hwu : w ∈ ps.map Prod.snd
    · rw [huLatch w hwu, hu0_all_s1 w hwu]
    · rw [houtLatch w hwu, hmidS_ot w hwL, hagMid w hwu]
  set s3 := run (xsProg bs.reverse ++ [.X c0]) [] s2
  obtain ⟨_, hxs3_in, hxs3_out⟩ := run_xsProg bs.reverse (List.nodup_reverse.mpr hnd_bs) [] s2
  have hs3_L : s3.basis L = L_out := by
    simp only [s3, run_append, List.take_nil, List.drop_nil, run, writeBit, Function.update_of_ne hLc0]
    rw [hxs3_out L (by rw [List.mem_reverse]; exact hnot_bs L (Ne.symm hb0L) (Ne.symm hbPL) hLR)]; exact hs2_L
  have hs3_other (w : Wire) (hwL : w ≠ L) : s3.basis w = s.basis w := by
    simp only [s3, run_append, List.take_nil, List.drop_nil, run]
    by_cases hwc0 : w = c0
    · subst hwc0
      simp only [writeBit, Function.update_self]
      rw [hxs3_out w (by rw [List.mem_reverse]; exact hc0_nbs), hs2_other w hwL, hs1_c0, Bool.not_not]
    · simp only [writeBit, Function.update_of_ne hwc0]
      by_cases hwb : w ∈ bs
      · rw [hxs3_in w (List.mem_reverse.mpr hwb), hs2_other w hwL, hs1_in w hwb, Bool.not_not]
      · rw [hxs3_out w (by rw [List.mem_reverse]; exact hwb), hs2_other w hwL, hs1_out w hwc0 hwb]
  have hpc_mx58 : PhaseConst [.measureX c0 [] [.CZ L f4]] s3 := by
    have h := phaseConst_append_right hpc_seq2 []
    simpa only [s3, s2, s1, run_append, List.take_nil, List.drop_nil] using h
  have hc0_eq : s.basis c0 = (L_out && s.basis f4) := by
    have hmx := phaseConst_mx_head hpc_mx58
    simp only [corrParity, Bool.xor_false, writeBit, Function.update_of_ne hLc0, Function.update_of_ne hf4c0,
      hs3_L, hs3_other c0 (Ne.symm hLc0), hs3_other f4 (Ne.symm hLf4)] at hmx
    exact hmx
  set s4 := run pSeq2 [] s
  have hs4_eq : s4 = ⟨s.phase, writeBit (writeBit s.basis L L_out) c0 false⟩ := by
    apply state_eq
    · exact run_nil_phase_of_c0Nil hc0_seq2 s
    · funext w
      have hs4_step : s4 = run [.measureX c0 [] [.CZ L f4]] [] s3 := by
        simp only [s4, hSeq2_split, s3, s2, s1, run_append, List.take_nil, List.drop_nil]
      rw [hs4_step]; simp only [run, measureAndCorrect, correct_eq]
      by_cases hwc0 : w = c0
      · subst hwc0; simp [writeBit]
      · by_cases hwL : w = L
        · subst hwL; simp [writeBit, Function.update_of_ne hwc0, hs3_L]
        · simp [writeBit, Function.update_of_ne hwc0, Function.update_of_ne hwL, hs3_other w hwL]
  -- Extract `uEx = false` (from `seq2Mid` if `hasLowOld = true`, or from `chainInv` if `hasLowOld = false`)!
  have hpc_chain : PhaseConst chainInv s4 :=
    phaseConst_append_right (phaseConst_append_left hpc) []
  have huEx_zero : s.basis uEx = false := by
    cases hlo : hasLowOld
    · have h := huEx0 hlo s4 hpc_chain
      simp only [hs4_eq, writeBit, Function.update_of_ne (Ne.symm hc0uE), Function.update_of_ne (Ne.symm hLuE)] at h
      exact h
    · have h := huEx_old hlo
      rw [hagMid uEx (hnot_us uEx (Ne.symm hcLuE) huER),
          hs1_out uEx (Ne.symm hc0uE) (hnot_bs uEx (Ne.symm hb0uE) (Ne.symm hbPuE) huER)] at h
      exact h
  -- Extract `addEraseInv` from `pLr` after `chainInv`!
  set s5 := run chainInv [] s4
  have hpc_lr : PhaseConst pLr s5 := by
    have h := phaseConst_append_right hpc []
    simpa only [revOrig, pSeq2, pLr, s5, s4, run_append, List.take_nil, List.drop_nil] using h
  have hs5_nw (w : Wire) (hw : w ∈ [L, a0, b0, aP] ++ ts.map Prod.fst) : s5.basis w = s4.basis w :=
    run_preserves_of_noWrite (hchain_nw w hw) [] s4
  have hs5_av (w : Wire) (hw : w ∈ bWires ts ++ [bP, bL]) : s5.basis w = s4.basis w :=
    run_preserves_of_noWrite (noWrite_of_avoids (hchain_av w hw)) [] s4
  have hs5_c0 : s5.basis c0 = false := by rw [hchain_c0 s4 [], hs4_eq]; simp [writeBit]
  have hs5_f4 : s5.basis f4 = false := hchain_f4 s4 []
  have hs5_L : s5.basis L = L_out := by
    rw [hs5_nw L (by simp), hs4_eq]; simp [writeBit, Function.update_of_ne hLc0]
  have hs5_a0 : s5.basis a0 = s.basis a0 := by
    rw [hs5_nw a0 (by simp), hs4_eq]; simp [writeBit, Function.update_of_ne ha0c0, Function.update_of_ne ha0L]
  have hs5_b0 : s5.basis b0 = s.basis b0 := by
    rw [hs5_nw b0 (by simp), hs4_eq]; simp [writeBit, Function.update_of_ne hb0c0, Function.update_of_ne hb0L]
  have hs5_aP : s5.basis aP = s.basis aP := by
    rw [hs5_nw aP (by simp), hs4_eq]; simp [writeBit, Function.update_of_ne haPc0, Function.update_of_ne haPL]
  have hs5_aL : s5.basis aL = s.basis aL := by
    rw [hchain_aL s4 [], hs4_eq]; simp [writeBit, Function.update_of_ne haLc0, Function.update_of_ne haLL]
  have hs5_bP : s5.basis bP = s.basis bP := by
    rw [hs5_av bP (by simp), hs4_eq]; simp [writeBit, Function.update_of_ne hbPc0, Function.update_of_ne hbPL]
  have hs5_bL : s5.basis bL = s.basis bL := by
    rw [hs5_av bL (by simp), hs4_eq]; simp [writeBit, Function.update_of_ne hbLc0, Function.update_of_ne hbLL]
  set s6 := run [.X f4, .CX a0 f4, .CCX b0 f4 c0] [] s5
  have hpc_lowEr : PhaseConst (origLowErase L c0 aP bP aL bL cL ts) s6 :=
    phaseConst_append_right (phaseConst_append_left hpc_lr) []
  have hnd_low : (L :: c0 :: aP :: bP :: aL :: bL :: cL :: tripleWires ts).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨hLc0, Ne.symm haPL, Ne.symm hbPL, Ne.symm haLL, Ne.symm hbLL, hLcL, hLR⟩,
      ⟨Ne.symm haPc0, Ne.symm hbPc0, Ne.symm haLc0, Ne.symm hbLc0, hc0cL, hc0R⟩,
      ⟨haPbP, haPaL, haPbL, haPcL, haPR⟩, ⟨hbPaL, hbPbL, hbPcL, hbPR⟩,
      ⟨haLbL, haLcL, haLR⟩, ⟨hbLcL, hbLR⟩, ⟨hcLR, hndR⟩⟩
  obtain ⟨hcL0_s6, hadd_s6, hcLo_lr, hbLo_lr, hbPo_lr, hbo_lr, huo_lr, hoto_lr⟩ :=
    origLowErase_phaseConst L c0 aP bP aL bL cL ts hnd_low s6 hpc_lowEr
  have hs6_L : s6.basis L = L_out := by
    simp only [s6, run, writeBit, Function.update_of_ne hLc0, Function.update_of_ne hLf4, hs5_L]
  have hs6_c0 : s6.basis c0 = (s.basis b0 && !s.basis a0) := by
    simp only [s6, run, writeBit, Function.update_self, Function.update_of_ne ha0f4, Function.update_of_ne hb0f4,
      Function.update_of_ne (Ne.symm hf4c0), hs5_c0, hs5_f4, hs5_b0, hs5_a0, Bool.not_false, Bool.false_xor]
    cases s.basis b0 <;> cases s.basis a0 <;> rfl
  have hs6_other (w : Wire) (hw1 : w ≠ f4) (hw2 : w ≠ c0) : s6.basis w = s5.basis w := by
    simp only [s6, run, writeBit, Function.update_of_ne hw2, Function.update_of_ne hw1]
  have hs5_cL : s5.basis cL = false := by rw [← hs6_other cL (Ne.symm hf4cL) (Ne.symm hc0cL)]; exact hcL0_s6
  -- Note `s5.basis u = false` for `u ∈ uWires ts` follows from `hadd_s6`, and `s.basis u = false` from `hu0_all`!
  have hs5_u_zero : ∀ w ∈ uWires ts, s5.basis w = false := by
    suffices ∀ (cV : Bool) (l : List (Wire × Wire × Wire)),
        (∀ w ∈ uWires l, w ≠ f4 ∧ w ≠ c0) → addEraseInv L_out cV s6.basis aP bP aL bL l →
        ∀ w ∈ uWires l, s5.basis w = false by
      refine this (s6.basis c0) ts (fun w hw => ⟨fun e => hf4R (e ▸ mem_tripleWires_of_uWires hw),
        fun e => hc0R (e ▸ mem_tripleWires_of_uWires hw)⟩) (hs6_L ▸ hadd_s6)
    intro cV l hdisj hl
    induction l generalizing cV with
    | nil => intro _ h; simp [uWires] at h
    | cons x xs ihx =>
      rcases x with ⟨a, b, u⟩; rcases hl with ⟨h1, _, h3⟩
      intro w hw; simp only [uWires, List.mem_cons] at hw
      rcases hw with rfl | hw
      · rw [← hs6_other w (hdisj w (by simp [uWires])).1 (hdisj w (by simp [uWires])).2]; exact h1
      · exact ihx _ (fun w' hw' => hdisj w' (by simp [uWires, hw'])) h3 w hw
  have hadd_s : addEraseInv L_out (if s.basis b0 then !s.basis a0 else false) s.basis aP bP aL bL ts := by
    have hif : (s.basis b0 && !s.basis a0) = (if s.basis b0 then !s.basis a0 else false) := by cases s.basis b0 <;> rfl
    rw [hs6_L, hs6_c0, hif] at hadd_s6
    suffices ∀ (cV : Bool) (l : List (Wire × Wire × Wire)),
        (∀ a b u, (a, b, u) ∈ l → (a, b, u) ∈ ts) →
        addEraseInv L_out cV s6.basis aP bP aL bL l →
        addEraseInv L_out cV s.basis aP bP aL bL l by
      exact this _ ts (fun _ _ _ h => h) hadd_s6
    intro cV l hsub hl
    induction l generalizing cV with
    | nil =>
      rcases hl with ⟨h1, h2⟩
      simp only [addEraseInv]
      rw [hs6_other bP hbPf4 hbPc0, hs6_other aP haPf4 haPc0, hs5_bP, hs5_aP] at h1
      rw [hs6_other bL hbLf4 hbLc0, hs6_other aL haLf4 haLc0, hs6_other bP hbPf4 hbPc0, hs5_bL, hs5_aL, hs5_bP] at h2
      exact ⟨h1, h2⟩
    | cons x xs ihx =>
      rcases x with ⟨a, b, u⟩; rcases hl with ⟨_, h2, h3⟩
      have hm : (a, b, u) ∈ ts := hsub a b u (by simp)
      have ha_s6 : s6.basis a = s.basis a := by
        have ham := mem_tripleWires_of_a hm
        have hac0 : a ≠ c0 := fun e => hc0R (e ▸ ham)
        have haL' : a ≠ L := fun e => hLR (e ▸ ham)
        rw [hs6_other a (fun e => hf4R (e ▸ ham)) hac0,
            hs5_nw a (by simp only [List.mem_append, List.mem_map]; right; exact ⟨(a, b, u), hm, rfl⟩), hs4_eq]
        simp [writeBit, Function.update_of_ne hac0, Function.update_of_ne haL']
      have hb_s6 : s6.basis b = s.basis b := by
        have hbm := mem_tripleWires_of_bWires (mem_bWires_of_mem hm)
        have hbc0 : b ≠ c0 := fun e => hc0R (e ▸ hbm)
        have hbL' : b ≠ L := fun e => hLR (e ▸ hbm)
        rw [hs6_other b (fun e => hf4R (e ▸ hbm)) hbc0,
            hs5_av b (List.mem_append_left _ (mem_bWires_of_mem hm)), hs4_eq]
        simp [writeBit, Function.update_of_ne hbc0, Function.update_of_ne hbL']
      rw [hb_s6, ha_s6] at h2
      rw [hb_s6] at h3
      exact ⟨hu0_all u (List.mem_append_left _ (mem_uWires_of_mem hm)), h2,
        ihx _ (fun a' b' u' hm' => hsub a' b' u' (by simp [hm'])) h3⟩
  -- Part 2: Execute `revSuperBody` on `s`!
  intro m
  set m1 := m.take (measurementCount (revSuperBody a0 b0 aP bP aL bL L f4 c0 cL uEx ts))
  set m2 := m.drop (measurementCount (revSuperBody a0 b0 aP bP aL bL L f4 c0 cL uEx ts))
  have hBody_res :
      (run (revSuperBody a0 b0 aP bP aL bL L f4 c0 cL uEx ts) m1 s).phase = s.phase ∧
      (∀ w ∈ bWires ts ++ [bP, bL], (run (revSuperBody a0 b0 aP bP aL bL L f4 c0 cL uEx ts) m1 s).basis w = false) ∧
      (∀ w, w ∉ bWires ts ++ [bP, bL] →
        (run (revSuperBody a0 b0 aP bP aL bL L f4 c0 cL uEx ts) m1 s).basis w = s4.basis w) := by
    set p1 : Program := u0MuxMake c0 b0 a0 uEx
    set p2 : Program := [.X b0] ++ cxFromProg b0 (bWires tsAll)
    set pMid : Program := [.CCX b0 cL L, .X L, .measureX bL [] [.Z cL, .CZ L aL, .CZ b0 cL]]
    set pChain : Program := uChainMake uEx (tsAll.map fun (_, b, u) => (b, u)) ++ pMid ++ uChainUnwind b0 L uEx tsAll
    set pTail : Program := [.X b0] ++ u0MuxPop c0 b0 a0 uEx ++ [.measureX c0 [] [.CZ L f4]]
    have hBody_split : revSuperBody a0 b0 aP bP aL bL L f4 c0 cL uEx ts = p1 ++ p2 ++ pChain ++ pTail := by
      simp only [revSuperBody, p1, p2, pMid, pChain, pTail, tsAll, List.append_assoc]
    rw [hBody_split, run_append (p1 ++ p2 ++ pChain) pTail, run_append (p1 ++ p2) pChain, run_append p1 p2]
    have hnd_mux : [c0, b0, a0, uEx].Nodup := by
      simp [Ne.symm hb0c0, Ne.symm ha0c0, hc0uE, Ne.symm ha0b0, hb0uE, ha0uE]
    set q1 : State := ⟨s.phase, writeBit s.basis uEx (if s.basis b0 then !s.basis a0 else !s.basis c0)⟩
    have h1_run : ∀ mm, run p1 mm s = q1 := fun mm => u0MuxMake_run hnd_mux s huEx_zero mm
    have hnd_bAll : (bWires tsAll).Nodup := by
      rw [bWires_append]; simp only [bWires]; exact (List.nodup_cons.mp hnd_bs).2
    have hb0_nbAll : b0 ∉ bWires tsAll := by
      rw [bWires_append]; simp only [bWires, List.mem_append, List.mem_singleton, not_or]
      exact ⟨fun h => hb0R (mem_tripleWires_of_bWires h), hb0bP⟩
    have hq1_b0 : q1.basis b0 = s.basis b0 := by simp [q1, writeBit, Function.update_of_ne hb0uE]
    set q1' : State := ⟨s.phase, writeBit q1.basis b0 (!s.basis b0)⟩
    have hq1'_b0 : q1'.basis b0 = !s.basis b0 := by simp [q1', writeBit]
    set q2 := run (cxFromProg b0 (bWires tsAll)) [] q1'
    have hq2_run : ∀ mm, run p2 mm q1 = q2 := fun mm => by
      obtain ⟨hph_m, hin_m, hout_m⟩ := run_cxFromProg b0 (bWires tsAll) hb0_nbAll hnd_bAll mm q1'
      obtain ⟨hph_0, hin_0, hout_0⟩ := run_cxFromProg b0 (bWires tsAll) hb0_nbAll hnd_bAll [] q1'
      have hstep : run p2 mm q1 = run (cxFromProg b0 (bWires tsAll)) mm q1' := by
        simp only [p2, List.cons_append, List.nil_append, run, hq1_b0]; rfl
      rw [hstep]; apply state_eq (hph_m.trans hph_0.symm)
      funext w; by_cases hw : w ∈ bWires tsAll
      · exact (hin_m w hw).trans (hin_0 w hw).symm
      · exact (hout_m w hw).trans (hout_0 w hw).symm
    obtain ⟨hq2_ph', hq2_in, hq2_out'⟩ := run_cxFromProg b0 (bWires tsAll) hb0_nbAll hnd_bAll [] q1'
    have hq2_in' : ∀ w ∈ bWires tsAll, q2.basis w = (s.basis w ^^ !s.basis b0) := fun w hw => by
      rw [hq2_in w hw, hq1'_b0]
      have hwb0 : w ≠ b0 := fun e => hb0_nbAll (e ▸ hw)
      have hwuE : w ≠ uEx := fun e => by
        rw [e, bWires_append] at hw; simp only [bWires, List.mem_append, List.mem_singleton] at hw
        rcases hw with hw | rfl
        · exact huER (mem_tripleWires_of_bWires hw)
        · exact hbPuE rfl
      simp [q1', q1, writeBit, Function.update_of_ne hwb0, Function.update_of_ne hwuE]
    have hq2_b0 : q2.basis b0 = !s.basis b0 := (hq2_out' b0 hb0_nbAll).trans hq1'_b0
    have hq2_other (w : Wire) (h1 : w ≠ uEx) (h2 : w ≠ b0) (h3 : w ∉ bWires tsAll) : q2.basis w = s.basis w := by
      rw [hq2_out' w h3]; simp [q1', q1, writeBit, Function.update_of_ne h2, Function.update_of_ne h1]
    have hq2_uE : q2.basis uEx = (if s.basis b0 then !s.basis a0 else !s.basis c0) := by
      rw [hq2_out' uEx (fun h => by
        rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact huER (mem_tripleWires_of_bWires h)
        · exact hbPuE rfl)]
      simp [q1', q1, writeBit, Function.update_of_ne (Ne.symm hb0uE)]
    have hnd_chain : (b0 :: L :: uEx :: tripleWires tsAll).Nodup := by
      rw [tripleWires_append]
      simp only [tripleWires, List.nodup_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨⟨hb0L, hb0uE, hb0R, hb0aP, hb0bP, hb0cL⟩,
        ⟨hLuE, hLR, Ne.symm haPL, Ne.symm hbPL, hLcL⟩,
        ⟨huER, Ne.symm haPuE, Ne.symm hbPuE, Ne.symm hcLuE⟩, ?_⟩
      rw [List.nodup_append]
      refine ⟨hndR, by simp [haPbP, haPcL, hbPcL], fun x hx y hy e => ?_⟩
      subst e; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · exact haPR hx
      · exact hbPR hx
      · exact hcLR hx
    have hex_bL : ∀ z, some bL = some z → z ∉ b0 :: L :: uEx :: tripleWires tsAll := by
      intro z hz; cases hz; rw [tripleWires_append]
      simp only [tripleWires, List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
      exact ⟨Ne.symm hb0bL, hbLL, hbLuE, hbLR, Ne.symm haPbL, Ne.symm hbPbL, hbLcL⟩
    have hbridge := uChainInv_of_addEraseInv_rev (s.basis b0) L_out (!s.basis a0) (!s.basis c0)
      s.basis q2.basis aP bP cL aL bL ts
      ((hq2_other cL hcLuE (Ne.symm hb0cL) (fun h => by
        rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact hcLR (mem_tripleWires_of_bWires h)
        · exact hbPcL rfl)).trans (hu0_all cL (by simp [us])))
      (fun w hw => hq2_other w (fun e => huER (e ▸ mem_tripleWires_of_uWires hw))
        (fun e => hb0R (e ▸ mem_tripleWires_of_uWires hw))
        (fun h => by
          rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_singleton] at h
          rcases h with h | rfl
          · exact not_mem_bWires_of_u hndR hw h
          · exact hbPR (mem_tripleWires_of_uWires hw)))
      (fun a b u hm => hq2_other a (fun e => huER (e ▸ mem_tripleWires_of_a hm))
        (fun e => hb0R (e ▸ mem_tripleWires_of_a hm))
        (fun h => by
          rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_singleton] at h
          rcases h with h | rfl
          · exact not_mem_bWires_of_a hndR hm h
          · exact hbPR (mem_tripleWires_of_a hm)))
      (hq2_other aP haPuE (Ne.symm hb0aP) (fun h => by
        rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact haPR (mem_tripleWires_of_bWires h)
        · exact haPbP rfl))
      (fun w hw => hq2_in' w (by rw [bWires_append]; exact hw))
      hadd_s
    have hlast_tsAll : uChainLast uEx tsAll = cL := by rw [uChainLast_append]; rfl
    have hmid_spec : ∀ st : State, ∀ mm : List Bool,
        st.basis (uChainLast uEx tsAll) = uChainTop (q2.basis uEx) q2.basis tsAll →
        (∀ w, w ∉ uWires tsAll → st.basis w = q2.basis w) →
        run pMid mm st = ⟨st.phase, postMid L L_out (some bL) st.basis⟩ := by
      intro st mm htop hst
      have hnotu (w : Wire) (h1 : w ∉ tripleWires ts) (h2 : w ≠ cL) : w ∉ uWires tsAll := by
        rw [uWires_append]; simp only [uWires, List.mem_append, List.mem_singleton, not_or]
        exact ⟨fun h => h1 (mem_tripleWires_of_uWires h), h2⟩
      have hst_b0 : st.basis b0 = !s.basis b0 := (hst b0 (hnotu b0 hb0R hb0cL)).trans hq2_b0
      have hst_L : st.basis L = s.basis L :=
        (hst L (hnotu L hLR hLcL)).trans (hq2_other L hLuE (Ne.symm hb0L) (fun h => by
          rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_singleton] at h
          rcases h with h | rfl; exact hLR (mem_tripleWires_of_bWires h); exact hbPL rfl))
      have hst_aL : st.basis aL = s.basis aL :=
        (hst aL (hnotu aL haLR haLcL)).trans (hq2_other aL haLuE (Ne.symm hb0aL) (fun h => by
          rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_singleton] at h
          rcases h with h | rfl; exact haLR (mem_tripleWires_of_bWires h); exact hbPaL rfl))
      have hst_bL : st.basis bL = s.basis bL :=
        (hst bL (hnotu bL hbLR hbLcL)).trans (hq2_other bL hbLuE (Ne.symm hb0bL) (fun h => by
          rw [bWires_append] at h; simp only [bWires, List.mem_append, List.mem_singleton] at h
          rcases h with h | rfl; exact hbLR (mem_tripleWires_of_bWires h); exact hbPbL rfl))
      have hprod : (st.basis b0 && st.basis cL) = allz_v := by
        rw [hst_b0, ← hlast_tsAll, htop, hq2_uE]
        cases hb0 : s.basis b0
        · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte]
          rw [hbridge.2.2 hb0]
          simp only [allz_v, hb0, Bool.not_false, Bool.and_true, psT]
          rw [← Bool.and_true (!s.basis c0), foldAnd_and_left, Bool.and_true]
        · simp [allz_v, hb0]
      have hbL_chk : st.basis bL = (st.basis cL ^^ ((L_out && st.basis aL) ^^ (st.basis b0 && st.basis cL))) := by
        rw [hst_bL, hst_aL, hst_b0, ← hlast_tsAll, htop, hq2_uE, hbridge.2.1]
        change (L_out && s.basis aL ^^ s.basis b0 && uChainTop (if s.basis b0 then !s.basis a0 else !s.basis c0) q2.basis tsAll) =
          (uChainTop (if s.basis b0 then !s.basis a0 else !s.basis c0) q2.basis tsAll ^^
            ((L_out && s.basis aL) ^^ (!s.basis b0 && uChainTop (if s.basis b0 then !s.basis a0 else !s.basis c0) q2.basis tsAll)))
        generalize uChainTop (if s.basis b0 then !s.basis a0 else !s.basis c0) q2.basis tsAll = v
        cases s.basis b0 <;> cases L_out <;> cases s.basis aL <;> cases v <;> rfl
      apply state_eq
      · simp only [pMid, run, measureAndCorrect, correct_eq]
        cases mm.headD false
        · simp [corrParity]
        · simp only [Bool.true_and, ↓reduceIte, corrParity, Bool.xor_false, writeBit, Function.update_self,
            Function.update_of_ne hbLL, Function.update_of_ne (Ne.symm hbLL),
            Function.update_of_ne (Ne.symm hbLcL), Function.update_of_ne (Ne.symm hLcL),
            Function.update_of_ne haLbL, Function.update_of_ne haLL,
            Function.update_of_ne hb0bL, Function.update_of_ne hb0L,
            hprod, hst_L, hbL_chk, L_out]
          cases st.phase <;> cases (st.basis cL ^^ ((!(s.basis L ^^ allz_v) && st.basis aL) ^^ allz_v)) <;> rfl
      · funext w
        simp only [pMid, run, measureAndCorrect, correct_eq, postMid]
        by_cases hwbL : w = bL
        · subst hwbL; simp [writeBit]
        · by_cases hwL : w = L
          · subst hwL; simp [writeBit, Function.update_of_ne hwbL, hprod, hst_L, L_out]
          · simp [writeBit, Function.update_of_ne hwbL, Function.update_of_ne hwL]
    set mChain := ((m1.take (measurementCount (p1 ++ p2 ++ pChain))).drop (measurementCount (p1 ++ p2)))
    have hchain := uChain_spec b0 L uEx tsAll pMid (s.basis b0) L_out (some bL) hnd_chain hex_bL
      q2 mChain hq2_b0 (hq2_uE.symm ▸ hbridge.1) hmid_spec
    set q3 := run pChain mChain q2
    obtain ⟨hq3_ph, hq3_L, hq3_ex, hq3_b, hq3_u, hq3_ot⟩ := hchain
    have hnotbu (w : Wire) (h1 : w ∉ tripleWires ts) (h2 : w ≠ bP) (h3 : w ≠ cL) :
        w ∉ bWires tsAll ∧ w ∉ uWires tsAll := by
      constructor
      · rw [bWires_append]; simp only [bWires, List.mem_append, List.mem_singleton, not_or]
        exact ⟨fun h => h1 (mem_tripleWires_of_bWires h), h2⟩
      · rw [uWires_append]; simp only [uWires, List.mem_append, List.mem_singleton, not_or]
        exact ⟨fun h => h1 (mem_tripleWires_of_uWires h), h3⟩
    have hq3_b0 : q3.basis b0 = !s.basis b0 :=
      (hq3_ot b0 hb0L (by simp [Ne.symm hb0bL]) (hnotbu b0 hb0R hb0bP hb0cL).1 (hnotbu b0 hb0R hb0bP hb0cL).2).trans hq2_b0
    have hq3_uE : q3.basis uEx = (if s.basis b0 then !s.basis a0 else !s.basis c0) :=
      (hq3_ot uEx (Ne.symm hLuE) (by simp [hbLuE]) (hnotbu uEx huER (Ne.symm hbPuE) (Ne.symm hcLuE)).1
        (hnotbu uEx huER (Ne.symm hbPuE) (Ne.symm hcLuE)).2).trans hq2_uE
    have hq3_a0 : q3.basis a0 = s.basis a0 :=
      (hq3_ot a0 ha0L (by simp [Ne.symm ha0bL]) (hnotbu a0 ha0R ha0bP ha0cL).1 (hnotbu a0 ha0R ha0bP ha0cL).2).trans
        (hq2_other a0 ha0uE ha0b0 (hnotbu a0 ha0R ha0bP ha0cL).1)
    have hq3_c0 : q3.basis c0 = s.basis c0 :=
      (hq3_ot c0 (Ne.symm hLc0) (by simp [hbLc0]) (hnotbu c0 hc0R (Ne.symm hbPc0) hc0cL).1 (hnotbu c0 hc0R (Ne.symm hbPc0) hc0cL).2).trans
        (hq2_other c0 hc0uE (Ne.symm hb0c0) (hnotbu c0 hc0R (Ne.symm hbPc0) hc0cL).1)
    have hq3_f4 : q3.basis f4 = s.basis f4 :=
      (hq3_ot f4 (Ne.symm hLf4) (by simp [hbLf4]) (hnotbu f4 hf4R (Ne.symm hbPf4) hf4cL).1 (hnotbu f4 hf4R (Ne.symm hbPf4) hf4cL).2).trans
        (hq2_other f4 hf4uE (Ne.symm hb0f4) (hnotbu f4 hf4R (Ne.symm hbPf4) hf4cL).1)
    set q3' : State := ⟨q3.phase, writeBit q3.basis b0 (s.basis b0)⟩
    set q4 : State := ⟨q3.phase, writeBit q3'.basis uEx false⟩
    set q5 : State := ⟨q3.phase, writeBit q4.basis c0 false⟩
    have hq5_run : ∀ mT, run pTail mT q3 = q5 := fun mT => by
      have hspl : pTail = ([.X b0] ++ u0MuxPop c0 b0 a0 uEx) ++ [.measureX c0 [] [.CZ L f4]] := by
        simp only [pTail, List.append_assoc]
      rw [hspl, run_append]
      have hmux : run ([.X b0] ++ u0MuxPop c0 b0 a0 uEx) (mT.take (measurementCount ([.X b0] ++ u0MuxPop c0 b0 a0 uEx))) q3 = q4 := by
        simp only [List.cons_append, List.nil_append, run, hq3_b0, Bool.not_not]
        exact u0MuxPop_run hnd_mux q3' (by
          simp only [q3', writeBit, Function.update_self, Function.update_of_ne (Ne.symm hb0uE),
            Function.update_of_ne ha0b0, Function.update_of_ne (Ne.symm hb0c0), hq3_uE, hq3_a0, hq3_c0]) _
      rw [hmux]
      apply state_eq
      · simp only [run, measureAndCorrect, correct_eq, q5]
        cases (mT.drop (measurementCount ([.X b0] ++ u0MuxPop c0 b0 a0 uEx))).headD false
        · simp [corrParity, q4]
        · simp only [Bool.true_and, ↓reduceIte, corrParity, Bool.xor_false, q4, q3', writeBit,
            Function.update_of_ne hc0uE, Function.update_of_ne (Ne.symm hb0c0),
            Function.update_of_ne hLuE, Function.update_of_ne (Ne.symm hb0L), Function.update_of_ne hLc0,
            Function.update_of_ne hf4uE, Function.update_of_ne (Ne.symm hb0f4), Function.update_of_ne hf4c0,
            hq3_c0, hq3_L, hq3_f4, hc0_eq]
          cases q3.phase <;> cases (L_out && s.basis f4) <;> rfl
      · funext w; simp only [run, measureAndCorrect, correct_eq, q5]
    rw [h1_run, hq2_run]
    change (run pTail (m1.drop (measurementCount (p1 ++ p2 ++ pChain))) q3).phase = s.phase ∧
      (∀ w ∈ bWires ts ++ [bP, bL], (run pTail (m1.drop (measurementCount (p1 ++ p2 ++ pChain))) q3).basis w = false) ∧
      (∀ w, w ∉ bWires ts ++ [bP, bL] → (run pTail (m1.drop (measurementCount (p1 ++ p2 ++ pChain))) q3).basis w = s4.basis w)
    rw [hq5_run]
    refine ⟨hq3_ph.trans hq2_ph', ?_, ?_⟩
    · intro w hw
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with hw | hwbP | hwbL
      · have hwc0 : w ≠ c0 := fun e => hc0R (e ▸ mem_tripleWires_of_bWires hw)
        have hwuE : w ≠ uEx := fun e => huER (e ▸ mem_tripleWires_of_bWires hw)
        have hwb0 : w ≠ b0 := fun e => hb0R (e ▸ mem_tripleWires_of_bWires hw)
        simp only [q5, q4, q3', writeBit, Function.update_of_ne hwc0, Function.update_of_ne hwuE, Function.update_of_ne hwb0]
        exact hq3_b w (by rw [bWires_append]; exact List.mem_append_left _ hw)
      · subst w
        simp only [q5, q4, q3', writeBit, Function.update_of_ne hbPc0, Function.update_of_ne hbPuE, Function.update_of_ne (Ne.symm hb0bP)]
        exact hq3_b bP (by rw [bWires_append]; simp [bWires])
      · subst w
        simp only [q5, q4, q3', writeBit, Function.update_of_ne hbLc0, Function.update_of_ne hbLuE, Function.update_of_ne (Ne.symm hb0bL)]
        exact hq3_ex bL rfl
    · intro w hw
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw
      rcases hw with ⟨hnb, hnbP, hnbL⟩
      rw [hs4_eq]
      by_cases hwc0 : w = c0
      · subst w; simp [q5, writeBit]
      · by_cases hwuE : w = uEx
        · subst w; simp [q5, q4, writeBit, Function.update_of_ne hwc0, Function.update_of_ne (Ne.symm hLuE), huEx_zero]
        · by_cases hwb0 : w = b0
          · subst w; simp [q5, q4, q3', writeBit, Function.update_of_ne hwc0, Function.update_of_ne hwuE, Function.update_of_ne hb0L]
          · by_cases hwL : w = L
            · subst w; simp [q5, q4, q3', writeBit, Function.update_of_ne hwc0, Function.update_of_ne hwuE, Function.update_of_ne hwb0, hq3_L]
            · by_cases hwcL : w = cL
              · subst w
                simp only [q5, q4, q3', writeBit, Function.update_of_ne hwc0, Function.update_of_ne hwuE,
                  Function.update_of_ne hwb0, Function.update_of_ne hwL,
                  hq3_u cL (by rw [uWires_append]; simp [uWires]), hu0_all cL (by simp [us])]
              · by_cases hwu : w ∈ uWires ts
                · simp only [q5, q4, q3', writeBit, Function.update_of_ne hwc0, Function.update_of_ne hwuE,
                    Function.update_of_ne hwb0, Function.update_of_ne hwL,
                    hq3_u w (by rw [uWires_append]; exact List.mem_append_left _ hwu),
                    hu0_all w (List.mem_append_left _ hwu)]
                · have hnbA : w ∉ bWires tsAll := by
                    rw [bWires_append]; simp only [bWires, List.mem_append, List.mem_singleton, not_or]; exact ⟨hnb, hnbP⟩
                  have hnuA : w ∉ uWires tsAll := by
                    rw [uWires_append]; simp only [uWires, List.mem_append, List.mem_singleton, not_or]; exact ⟨hwu, hwcL⟩
                  simp only [q5, q4, q3', writeBit, Function.update_of_ne hwc0, Function.update_of_ne hwuE,
                    Function.update_of_ne hwb0, Function.update_of_ne hwL,
                    hq3_ot w hwL (by simp [Ne.symm hnbL]) hnbA hnuA, hq2_other w hwuE hwb0 hnbA]
  -- Part 3: Commute `chainInv` past erased `bWires ts ++ [bP, bL]` and match `revOrig`!
  set m2p := m2.take (measurementCount chainInv) ++ List.replicate (measurementCount chainInv - m2.length) false
  have hm2p_len : m2p.length = measurementCount chainInv := by
    simp only [m2p, List.length_append, List.length_take, List.length_replicate]; omega
  refine ⟨List.replicate (measurementCount pSeq2) false ++ m2p, ?_⟩
  unfold revSuper revOrig
  rw [run_append, show (pSeq2 ++ chainInv ++ pLr) = pSeq2 ++ (chainInv ++ pLr) by simp only [List.append_assoc],
      run_append_replicate_false pSeq2 (chainInv ++ pLr) m2p s, run_append,
      List.take_of_length_le (le_of_eq hm2p_len), List.drop_of_length_le (le_of_eq hm2p_len)]
  set qBody := run (revSuperBody a0 b0 aP bP aL bL L f4 c0 cL uEx ts) m1 s
  have hfr := run_frame_avoids_list chainInv (bWires ts ++ [bP, bL]) hchain_av m2 qBody s4
    (hBody_res.1.trans (run_nil_phase_of_c0Nil hc0_seq2 s).symm) hBody_res.2.2
  have hchain_m2p : run chainInv m2p s4 = run chainInv m2 s4 := by
    simp only [m2p]; rw [run_pad_false, run_take]
  rw [hchain_m2p]
  set s5m := run chainInv m2 s4
  have hs5m_basis : s5m.basis = s5.basis := run_basis_eq_nil chainInv m2 s4
  apply state_eq
  · rw [hfr.1, run_nil_phase_of_c0Nil hc0_lr s5m]
  · funext w
    have hr_lr : (run pLr [] s5m).basis = (run pLr [] s5).basis := by
      cases hs5m_c : s5m with
      | mk phm bm =>
        cases hs5_c : s5 with
        | mk ph5 b5 =>
          have hbeq : bm = b5 := by simpa [hs5m_c, hs5_c] using hs5m_basis
          subst hbeq
          exact run_basis_indep_phase pLr [] phm ph5 bm
    rw [hr_lr]
    have hlr_step : (run pLr [] s5).basis w =
        (run [.measureX c0 [] [.CZ b0 f4], .X f4, .CX a0 f4] []
          (run (origLowErase L c0 aP bP aL bL cL ts) [] s6)).basis w := by
      simp only [pLr, lrInv, s6, run_append, List.take_nil, List.drop_nil]
    rw [hlr_step]
    simp only [run, measureAndCorrect, correct_eq]
    by_cases hwb : w ∈ bWires ts ++ [bP, bL]
    · rw [hfr.2.1 w hwb, hBody_res.2.1 w hwb]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hwb
      rcases hwb with hwb | rfl | rfl
      · have hwf4 : w ≠ f4 := fun e => hf4R (e ▸ mem_tripleWires_of_bWires hwb)
        have hwc0 : w ≠ c0 := fun e => hc0R (e ▸ mem_tripleWires_of_bWires hwb)
        simp [writeBit, Function.update_of_ne hwf4, Function.update_of_ne hwc0, hbo_lr w hwb]
      · simp [writeBit, Function.update_of_ne hbPf4, Function.update_of_ne hbPc0, hbPo_lr]
      · simp [writeBit, Function.update_of_ne hbLf4, Function.update_of_ne hbLc0, hbLo_lr]
    · rw [hfr.2.2 w hwb, show (run chainInv m2 s4).basis w = s5.basis w from congrFun hs5m_basis w]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hwb
      rcases hwb with ⟨hnb, hnbP, hnbL⟩
      by_cases hwf4 : w = f4
      · subst hwf4
        have hf4_out : (run (origLowErase L c0 aP bP aL bL cL ts) [] s6).basis w = s6.basis w :=
          hoto_lr w (Ne.symm hbLf4) (Ne.symm hbPf4) hf4cL
            (fun h => hf4R (mem_tripleWires_of_bWires h)) (fun h => hf4R (mem_tripleWires_of_uWires h))
        have ha0_out : (run (origLowErase L c0 aP bP aL bL cL ts) [] s6).basis a0 = s6.basis a0 :=
          hoto_lr a0 ha0bL ha0bP ha0cL
            (fun h => ha0R (mem_tripleWires_of_bWires h)) (fun h => ha0R (mem_tripleWires_of_uWires h))
        simp only [writeBit, Function.update_self, Function.update_of_ne ha0f4, Function.update_of_ne ha0c0,
          Function.update_of_ne hf4c0, hf4_out, ha0_out]
        simp only [s6, run, writeBit, Function.update_self, Function.update_of_ne ha0f4,
          Function.update_of_ne ha0c0, Function.update_of_ne hf4c0, hs5_f4, Bool.not_false]
        cases s5.basis a0 <;> rfl
      · by_cases hwc0 : w = c0
        · subst hwc0; simp [writeBit, Function.update_of_ne hwf4, hs5_c0]
        · by_cases hwcL : w = cL
          · subst hwcL; simp [writeBit, Function.update_of_ne hwf4, Function.update_of_ne hwc0, hcLo_lr, hs5_cL]
          · by_cases hwu : w ∈ uWires ts
            · simp [writeBit, Function.update_of_ne hwf4, Function.update_of_ne hwc0, huo_lr w hwu, hs5_u_zero w hwu]
            · simp [writeBit, Function.update_of_ne hwf4, Function.update_of_ne hwc0,
                hoto_lr w hnbL hnbP hwcL hnb hwu, hs6_other w hwf4 hwc0]

/-! ### 5.6 Fast Slice Checkers & Composable `RefP` Constructors -/

def instrPhys : Instr → Bool
  | .X _ => true
  | .CX c t => c != t
  | .CCX a b t => a != b && a != t && b != t
  | .measureX _ _ _ => true

def checkPhys (p : Program) : Bool := p.all instrPhys

theorem gatePhysical_of_check {p : Program} (h : checkPhys p = true) : GatePhysical p := by
  intro i hi
  have hp := List.all_eq_true.mp h i hi
  cases i with
  | X _ => trivial
  | CX c t => simp only [instrPhys, bne_iff_ne] at hp; exact hp
  | CCX a b t =>
    simp only [instrPhys, Bool.and_eq_true, bne_iff_ne] at hp
    exact ⟨hp.1.2, hp.2⟩
  | measureX _ _ _ => trivial

def corrWiresList : List Correction → List Wire
  | [] => []
  | .Z t :: cs => t :: corrWiresList cs
  | .CZ a b :: cs => a :: b :: corrWiresList cs

def instrWiresList : Instr → List Wire
  | .X t => [t]
  | .CX c t => [c, t]
  | .CCX a b t => [a, b, t]
  | .measureX t c0 c1 => t :: corrWiresList c0 ++ corrWiresList c1

theorem mem_corrWiresList_iff {w : Wire} {cs : List Correction} :
    w ∈ corrWiresList cs ↔ w ∈ correctionWires cs := by
  induction cs with
  | nil => simp [corrWiresList, correctionWires]
  | cons c cs ih =>
    cases c with
    | Z t => simp [corrWiresList, correctionWires, ih]
    | CZ a b => simp [corrWiresList, correctionWires, ih, or_assoc]

theorem mem_instrWiresList_iff {w : Wire} {i : Instr} :
    w ∈ instrWiresList i ↔ w ∈ i.wires := by
  cases i with
  | X t => simp [instrWiresList, Instr.wires]
  | CX c t => simp [instrWiresList, Instr.wires]
  | CCX a b t => simp [instrWiresList, Instr.wires, or_assoc]
  | measureX t c0 c1 =>
    simp [instrWiresList, Instr.wires, mem_corrWiresList_iff, or_assoc]

theorem mem_wires_iff {w : Wire} {p : Program} :
    w ∈ wires p ↔ ∃ i ∈ p, w ∈ i.wires := by
  induction p with
  | nil => simp [wires]
  | cons i p ih =>
    simp only [wires, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

def checkWiresSub (p q : Program) : Bool :=
  let qs := q.flatMap instrWiresList
  p.all fun i => (instrWiresList i).all fun w => qs.contains w

theorem wires_sub_of_check {p q : Program} (h : checkWiresSub p q = true) : wires p ⊆ wires q := by
  intro w hw
  rw [mem_wires_iff] at hw ⊢
  obtain ⟨i, hi, hwi⟩ := hw
  have h1 := List.all_eq_true.mp h i hi
  have h2 := List.all_eq_true.mp h1 w (mem_instrWiresList_iff.mpr hwi)
  simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_flatMap] at h2
  obtain ⟨j, hj, hwj⟩ := h2
  exact ⟨j, hj, mem_instrWiresList_iff.mp hwj⟩

/-- O(1)-tail slice replacement: leaves `p.drop j` untouched! -/
def replaceSlice (i j : Nat) (newMid p : Program) : Program :=
  p.take i ++ newMid ++ p.drop j

theorem list_split_ij {α : Type*} (i j : Nat) (hij : i ≤ j) (l : List α) :
    l = l.take i ++ (l.take j).drop i ++ l.drop j := by
  have h1 : l = l.take j ++ l.drop j := (List.take_append_drop j l).symm
  have h2 : l.take j = l.take i ++ (l.take j).drop i := by
    have h := (List.take_append_drop i (l.take j)).symm
    rwa [List.take_take, Nat.min_eq_left hij] at h
  rw [h2] at h1
  exact h1

theorem replaceSlice_refP {i j d : Nat} {oldMid newMid p : Program}
    (hij : i ≤ j) (hsub : (p.take j).drop i = oldMid) (href : RefP newMid oldMid d) :
    RefP (replaceSlice i j newMid p) p d := by
  have hp : p = p.take i ++ oldMid ++ p.drop j := by
    rw [← hsub]; exact list_split_ij i j hij p
  unfold replaceSlice
  have h : RefP (p.take i ++ newMid ++ p.drop j) (p.take i ++ oldMid ++ p.drop j) d :=
    (((RefP.refl (p.take i)).app href).app (RefP.refl (p.drop j))).cast (by omega)
  rwa [← hp] at h


/-! ### Structural `GatePhysical` & `wires_sub` Lemmas (ZERO `checkPhys` / `checkWiresSub` in kernel!) -/

private theorem map_snd_zip_eq {α β : Type*} :
    ∀ {l1 : List α} {l2 : List β}, l1.length = l2.length → (l1.zip l2).map Prod.snd = l2
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp only [List.length_cons, Nat.add_right_cancel_iff] at h; simp [map_snd_zip_eq h]

private theorem mem_tripleWires_cases {w : Wire} :
    ∀ {ts : List (Wire × Wire × Wire)}, w ∈ tripleWires ts →
      (∃ t ∈ ts, w = t.1) ∨ (∃ t ∈ ts, w = t.2.1) ∨ (∃ t ∈ ts, w = t.2.2)
  | [], h => by cases h
  | (a, b, u) :: rest, h => by
      simp only [tripleWires, List.mem_cons] at h
      rcases h with rfl | rfl | rfl | hr
      · exact Or.inl ⟨(w, b, u), List.mem_cons_self, rfl⟩
      · exact Or.inr (Or.inl ⟨(a, w, u), List.mem_cons_self, rfl⟩)
      · exact Or.inr (Or.inr ⟨(a, b, w), List.mem_cons_self, rfl⟩)
      · rcases mem_tripleWires_cases hr with ⟨t, ht, e⟩ | ⟨t, ht, e⟩ | ⟨t, ht, e⟩
        · exact Or.inl ⟨t, List.mem_cons_of_mem _ ht, e⟩
        · exact Or.inr (Or.inl ⟨t, List.mem_cons_of_mem _ ht, e⟩)
        · exact Or.inr (Or.inr ⟨t, List.mem_cons_of_mem _ ht, e⟩)

private theorem mem_bWires_st {t : Wire × Wire × Wire} {ts : List (Wire × Wire × Wire)}
    (ht : t ∈ ts) : t.2.1 ∈ bWires ts := by
  induction ts with
  | nil => cases ht
  | cons x rest ih =>
      rcases x with ⟨a, b, u⟩
      rcases List.mem_cons.mp ht with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

private theorem mem_uWires_st {t : Wire × Wire × Wire} {ts : List (Wire × Wire × Wire)}
    (ht : t ∈ ts) : t.2.2 ∈ uWires ts := by
  induction ts with
  | nil => cases ht
  | cons x rest ih =>
      rcases x with ⟨a, b, u⟩
      rcases List.mem_cons.mp ht with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

private theorem bWires_sub_tw {w : Wire} :
    ∀ {ts : List (Wire × Wire × Wire)}, w ∈ bWires ts → w ∈ tripleWires ts
  | [], h => by cases h
  | (_, _, _) :: rest, h => by
      rcases List.mem_cons.mp h with rfl | hr
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (bWires_sub_tw hr)))

private theorem gatePhysical_u0MuxMake {s0 sel a0 u0 : Wire} (hnd : [s0, sel, a0, u0].Nodup) :
    GatePhysical (u0MuxMake s0 sel a0 u0) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨hss, hsa, hsu⟩, ⟨hsela, hselu⟩, ⟨hau, _⟩⟩
  intro i hi
  simp only [u0MuxMake, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · exact hsa
  · exact ⟨hselu, hau⟩
  · exact hsa
  · exact hsu
  · trivial

private theorem gatePhysical_u0MuxPop {s0 sel a0 u0 : Wire} (hnd : [s0, sel, a0, u0].Nodup) :
    GatePhysical (u0MuxPop s0 sel a0 u0) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨hss, hsa, hsu⟩, ⟨hsela, hselu⟩, ⟨hau, _⟩⟩
  intro i hi
  simp only [u0MuxPop, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl
  · trivial
  · exact hsu
  · exact hsa
  · trivial
  · exact hsa

private theorem gatePhysical_cxFromProg {c : Wire} {bs : List Wire} (hc : c ∉ bs) :
    GatePhysical (cxFromProg c bs) := by
  induction bs with
  | nil => intro i hi; cases hi
  | cons b rest ih =>
      simp only [List.mem_cons, not_or] at hc
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hr
      · exact hc.1
      · exact ih hc.2 i hr

private theorem gatePhysical_uChainMake_ts :
    ∀ {uPrev : Wire} {ts : List (Wire × Wire × Wire)},
      (uPrev :: tripleWires ts).Nodup →
      GatePhysical (uChainMake uPrev (ts.map fun (_, b, u) => (b, u)))
  | _, [], _ => fun _ hi => by cases hi
  | uPrev, (a, b, u) :: rest, hnd => by
      simp only [tripleWires, List.nodup_cons, List.mem_cons, not_or] at hnd
      rcases hnd with ⟨⟨_, hub, huu, _⟩, ⟨_, _⟩, ⟨hbu, _⟩, ⟨hurest, hrest⟩⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hr
      · exact ⟨huu, hbu⟩
      · exact gatePhysical_uChainMake_ts (List.nodup_cons.mpr ⟨hurest, hrest⟩) i hr

private theorem gatePhysical_uChainUnwind_ts {sel L : Wire} :
    ∀ {uPrev : Wire} {ts : List (Wire × Wire × Wire)},
      (sel ∉ bWires ts) → GatePhysical (uChainUnwind sel L uPrev ts)
  | _, [], _ => fun _ hi => by cases hi
  | uPrev, (a, b, u) :: rest, hsel => by
      simp only [bWires, List.mem_cons, not_or] at hsel
      rw [uChainUnwind, gatePhysical_append]
      refine ⟨gatePhysical_uChainUnwind_ts hsel.2, fun i hi => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · trivial
      · exact hsel.1
      · trivial

private theorem wires_u0MuxMake_sub {s0 sel a0 u0 w : Wire}
    (hw : w ∈ wires (u0MuxMake s0 sel a0 u0)) : w = s0 ∨ w = sel ∨ w = a0 ∨ w = u0 := by
  obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp hw
  simp only [u0MuxMake, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [Instr.wires] at hwi <;> tauto

private theorem wires_u0MuxPop_sub {s0 sel a0 u0 w : Wire}
    (hw : w ∈ wires (u0MuxPop s0 sel a0 u0)) : w = s0 ∨ w = sel ∨ w = a0 ∨ w = u0 := by
  obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp hw
  simp only [u0MuxPop, List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [Instr.wires, correctionWires] at hwi <;> tauto

private theorem wires_cxFromProg_sub {c : Wire} {bs : List Wire} {w : Wire}
    (hw : w ∈ wires (cxFromProg c bs)) : w = c ∨ w ∈ bs := by
  induction bs with
  | nil => simp [cxFromProg, wires] at hw
  | cons b rest ih =>
      obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp hw
      rcases List.mem_cons.mp hi with rfl | hr
      · simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hwi
        rcases hwi with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr List.mem_cons_self
      · rcases ih (mem_wires_iff.mpr ⟨i, hr, hwi⟩) with rfl | h1
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ h1)

private theorem wires_uChainMake_ts_sub {w : Wire} :
    ∀ {uPrev : Wire} {ts : List (Wire × Wire × Wire)},
      w ∈ wires (uChainMake uPrev (ts.map fun (_, b, u) => (b, u))) →
      w = uPrev ∨ w ∈ tripleWires ts
  | _, [], hw => by simp [uChainMake, wires] at hw
  | uPrev, (a, b, u) :: rest, hw => by
      obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp hw
      rcases List.mem_cons.mp hi with rfl | hr
      · simp only [Instr.wires, Finset.mem_insert, Finset.mem_singleton] at hwi
        rcases hwi with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      · rcases wires_uChainMake_ts_sub (mem_wires_iff.mpr ⟨i, hr, hwi⟩) with rfl | h1
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1)))

private theorem wires_uChainUnwind_ts_sub {sel L w : Wire} :
    ∀ {uPrev : Wire} {ts : List (Wire × Wire × Wire)},
      w ∈ wires (uChainUnwind sel L uPrev ts) →
      w = sel ∨ w = L ∨ w = uPrev ∨ w ∈ tripleWires ts
  | _, [], hw => by simp [uChainUnwind, wires] at hw
  | uPrev, (a, b, u) :: rest, hw => by
      rw [uChainUnwind, wires_append] at hw
      rcases Finset.mem_union.mp hw with h1 | h2
      · rcases wires_uChainUnwind_ts_sub h1 with rfl | rfl | rfl | hr
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        · exact Or.inr (Or.inr (Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))))
      · obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> simp [Instr.wires, correctionWires, tripleWires] at hwi ⊢ <;> tauto

private theorem mem_wires_xsProg {ws : List Wire} {w : Wire} (hw : w ∈ ws) : w ∈ wires (xsProg ws) := by
  induction ws with
  | nil => cases hw
  | cons x rest ih =>
      rcases List.mem_cons.mp hw with rfl | hr
      · exact mem_wires_iff.mpr ⟨.X w, List.mem_cons_self, by simp [Instr.wires]⟩
      · obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp (ih hr)
        exact mem_wires_iff.mpr ⟨i, List.mem_cons_of_mem _ hi, hwi⟩

private theorem mem_wires_uChainMake_snd {uPrev : Wire} {ps : List (Wire × Wire)} {p : Wire × Wire}
    (hp : p ∈ ps) : p.2 ∈ wires (uChainMake uPrev ps) := by
  induction ps generalizing uPrev with
  | nil => cases hp
  | cons x rest ih =>
      rcases x with ⟨b, u⟩
      rcases List.mem_cons.mp hp with rfl | hr
      · exact mem_wires_iff.mpr ⟨.CCX uPrev b u, List.mem_cons_self, by simp [Instr.wires]⟩
      · obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp (ih hr (uPrev := u))
        exact mem_wires_iff.mpr ⟨i, List.mem_cons_of_mem _ hi, hwi⟩

private theorem mem_wires_origAddErase_a {L c0 aP bP aL bL cL : Wire} {ts : List (Wire × Wire × Wire)} :
    (∀ t ∈ ts, t.1 ∈ wires (origAddErase L c0 aP bP aL bL cL ts)) ∧
    aP ∈ wires (origAddErase L c0 aP bP aL bL cL ts) ∧
    aL ∈ wires (origAddErase L c0 aP bP aL bL cL ts) := by
  have haL : ∀ cP, aL ∈ wires (origAddCore L cP aP bP aL bL cL ts) := by
    induction ts with
    | nil =>
        intro cP
        exact mem_wires_iff.mpr ⟨.measureX bL [] [.CZ bP cP, .CZ L aL], by simp [origAddCore], by simp [Instr.wires, correctionWires]⟩
    | cons x rest ih =>
        intro cP; rcases x with ⟨_, b, cN⟩
        have h := ih cN
        obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp h
        exact mem_wires_iff.mpr ⟨i, List.mem_cons_of_mem _ (List.mem_append_left _ hi), hwi⟩
  unfold origAddErase
  refine ⟨fun t ht => ?_, ?_, ?_⟩
  · rw [wires_append]; apply Finset.mem_union_right
    exact mem_wires_iff.mpr ⟨.measureX t.2.1 [] [.CZ L t.1],
      List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, by rcases t with ⟨a, b, u⟩; rfl⟩),
      by simp [Instr.wires, correctionWires]⟩
  · rw [wires_append]; apply Finset.mem_union_right
    exact mem_wires_iff.mpr ⟨.measureX bP [] [.CZ L aP], List.mem_append_right _ List.mem_cons_self,
      by simp [Instr.wires, correctionWires]⟩
  · rw [wires_append]; exact Finset.mem_union_left _ (haL c0)

private theorem mem_wires_eraseList_fst {L : Wire} {ps : List (Wire × Wire)} {p : Wire × Wire}
    (hp : p ∈ ps) : p.1 ∈ wires (eraseList L ps) := by
  induction ps with
  | nil => cases hp
  | cons x rest ih =>
      rcases x with ⟨a, b⟩
      rcases List.mem_cons.mp hp with rfl | hr
      · exact mem_wires_iff.mpr ⟨.measureX b [] [.CZ L a], List.mem_cons_self, by simp [Instr.wires, correctionWires]⟩
      · obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp (ih hr)
        exact mem_wires_iff.mpr ⟨i, List.mem_cons_of_mem _ hi, hwi⟩

private theorem mem_wires_origLowErase_a {L c0 aP bP aL bL cL : Wire} {ts : List (Wire × Wire × Wire)} :
    (∀ t ∈ ts, t.1 ∈ wires (origLowErase L c0 aP bP aL bL cL ts)) ∧
    aP ∈ wires (origLowErase L c0 aP bP aL bL cL ts) ∧
    aL ∈ wires (origLowErase L c0 aP bP aL bL cL ts) ∧
    bL ∈ wires (origLowErase L c0 aP bP aL bL cL ts) := by
  have haLbL : ∀ cP, aL ∈ wires (origLowCore L cP aP bP aL bL cL ts) ∧ bL ∈ wires (origLowCore L cP aP bP aL bL cL ts) := by
    induction ts with
    | nil =>
        intro cP
        exact ⟨mem_wires_iff.mpr ⟨.measureX bL [] [.CZ bP cP, .CZ L aL], by simp [origLowCore], by simp [Instr.wires, correctionWires]⟩,
               mem_wires_iff.mpr ⟨.X bL, by simp [origLowCore], by simp [Instr.wires]⟩⟩
    | cons x rest ih =>
        intro cP; rcases x with ⟨_, b, cN⟩
        obtain ⟨h1, h2⟩ := ih cN
        obtain ⟨i1, hi1, hw1⟩ := mem_wires_iff.mp h1
        obtain ⟨i2, hi2, hw2⟩ := mem_wires_iff.mp h2
        exact ⟨mem_wires_iff.mpr ⟨i1, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hi1)), hw1⟩,
               mem_wires_iff.mpr ⟨i2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hi2)), hw2⟩⟩
  unfold origLowErase
  refine ⟨fun t ht => ?_, ?_, ?_, ?_⟩
  · rw [wires_append]; apply Finset.mem_union_right
    exact mem_wires_eraseList_fst (List.mem_reverse.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩)))
  · rw [wires_append]; apply Finset.mem_union_right
    exact mem_wires_eraseList_fst (List.mem_reverse.mpr (List.mem_append_right _ List.mem_cons_self))
  · rw [wires_append, wires_append, wires_append]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (haLbL c0).1))
  · rw [wires_append, wires_append, wires_append]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (haLbL c0).2))

private theorem portalSuper_phys {b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 : Wire}
    {ts : List (Wire × Wire × Wire)}
    (hnd : (b0 :: b1 :: a1 :: aP :: bP :: aL :: bL :: cL :: allz :: f3 :: L :: u0 :: tmp2 :: tripleWires ts).Nodup) :
    GatePhysical (portalSuper b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 ts) := by
  have hL := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hL
  rcases hL with ⟨hb0, hb1, ha1, haP, hbP, haL, hbL, hcL, hallz, hf3, hL0, hu0, htmp2, htw⟩
  have hmux : [b0, b1, a1, u0].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]; tauto
  have htsAll : (u0 :: tripleWires (ts ++ [(aP, bP, cL), (aL, bL, allz)])).Nodup := by
    rw [tripleWires_append]
    change (u0 :: (tripleWires ts ++ [aP, bP, cL, aL, bL, allz])).Nodup
    rw [List.nodup_cons, List.nodup_append]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_cons]
    refine ⟨⟨?_, ?_⟩, htw, ?_, ?_⟩
    · exact hu0.2
    · refine ⟨Ne.symm haP.2.2.2.2.2.2.2.1, Ne.symm hbP.2.2.2.2.2.2.1, Ne.symm hcL.2.2.2.1,
              Ne.symm haL.2.2.2.2.2.1, Ne.symm hbL.2.2.2.2.1, Ne.symm hallz.2.2.1⟩
    · refine ⟨⟨haP.1, haP.2.2.2.1, haP.2.1, haP.2.2.1, haP.2.2.2.2.1⟩,
              ⟨hbP.2.2.1, hbP.1, hbP.2.1, hbP.2.2.2.1⟩,
              ⟨Ne.symm haL.2.1, Ne.symm hbL.1, hcL.1⟩,
              ⟨haL.1, haL.2.2.1⟩, hbL.2.1, ⟨fun h => h, List.nodup_nil⟩⟩
    · intro x hx y hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun e => haP.2.2.2.2.2.2.2.2.2 (e ▸ hx)
      · exact fun e => hbP.2.2.2.2.2.2.2.2 (e ▸ hx)
      · exact fun e => hcL.2.2.2.2.2 (e ▸ hx)
      · exact fun e => haL.2.2.2.2.2.2.2 (e ▸ hx)
      · exact fun e => hbL.2.2.2.2.2.2 (e ▸ hx)
      · exact fun e => hallz.2.2.2.2 (e ▸ hx)
  have hb1_not : b1 ∉ bWires (ts ++ [(aP, bP, cL), (aL, bL, allz)]) := by
    rw [bWires_append]; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun hm => hb1.2.2.2.2.2.2.2.2.2.2.2 (bWires_sub_tw hm), hb1.2.2.1, hb1.2.2.2.2.1⟩
  unfold portalSuper
  repeat rw [gatePhysical_append]
  refine ⟨⟨⟨⟨⟨⟨⟨gatePhysical_u0MuxMake hmux, fun i hi => by simp at hi; subst hi; trivial⟩,
    gatePhysical_cxFromProg hb1_not⟩, gatePhysical_uChainMake_ts htsAll⟩, fun i hi => ?_⟩,
    gatePhysical_uChainUnwind_ts hb1_not⟩, fun i hi => by simp at hi; subst hi; trivial⟩,
    gatePhysical_u0MuxPop hmux⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact ⟨hb1.2.2.2.2.2.2.2.2.2.2.1, hallz.2.2.2.1⟩
  · exact hf3.1
  · exact ⟨hf3.1, Ne.symm hL0.2.1⟩
  · trivial

private theorem portalSuper_wsub {b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 : Wire}
    {ts : List (Wire × Wire × Wire)} {c0 c1 : List Correction} :
    wires (portalSuper b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 ts) ⊆
      wires ([.measureX tmp2 c0 c1] ++ portalOrig b0 b1 a1 aP bP aL bL cL allz f3 L u0 ts) := by
  intro w hw
  have hall : w = b0 ∨ w = b1 ∨ w = a1 ∨ w = aP ∨ w = bP ∨ w = aL ∨ w = bL ∨ w = cL ∨
      w = allz ∨ w = f3 ∨ w = L ∨ w = u0 ∨ w = tmp2 ∨ w ∈ tripleWires ts := by
    unfold portalSuper at hw
    repeat rw [wires_append] at hw
    simp only [Finset.mem_union] at hw
    rcases hw with (((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8)
    · rcases wires_u0MuxMake_sub h1 with rfl | rfl | rfl | rfl <;> simp
    · obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp h2; simp at hi; subst hi; simp [Instr.wires] at hwi; simp [hwi]
    · have := wires_cxFromProg_sub h3; rw [bWires_append] at this; simp [bWires] at this
      rcases this with rfl | h3a | rfl | rfl
      · simp
      · simp [bWires_sub_tw h3a]
      · simp
      · simp
    · have := wires_uChainMake_ts_sub h4; rw [tripleWires_append] at this; simp [tripleWires] at this
      rcases this with rfl | h4a | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [*]
    · obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp h5
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp [Instr.wires, correctionWires] at hwi <;>
        rcases hwi with rfl | rfl | rfl <;> simp
    · have := wires_uChainUnwind_ts_sub h6; rw [tripleWires_append] at this; simp [tripleWires] at this
      rcases this with rfl | rfl | rfl | h6a | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [*]
    · obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp h7; simp at hi; subst hi; simp [Instr.wires] at hwi; simp [hwi]
    · rcases wires_u0MuxPop_sub h8 with rfl | rfl | rfl | rfl <;> simp
  rw [wires_append]
  have hInOrig : ∀ x, (x ∈ wires (xsProg (b0 :: b1 :: bWires ts ++ [bP, bL])) ∨
      x ∈ wires [.CCX b0 b1 u0] ∨
      x ∈ wires (uChainMake u0 ((ts.map fun t => (t.2.1, t.2.2)) ++ [(bP, cL), (bL, allz)])) ∨
      x ∈ wires [.CX f3 L, .CCX f3 allz L] ∨
      x ∈ wires [.X a1, .CCX b1 a1 u0] ∨
      x ∈ wires (origAddErase L u0 aP bP aL bL cL ts)) →
      x ∈ wires (portalOrig b0 b1 a1 aP bP aL bL cL allz f3 L u0 ts) := by
    intro x hx; unfold portalOrig; dsimp only; simp only [wires_append, Finset.mem_union]
    rcases hx with h | h | h | h | h | h <;> simp only [h, true_or, or_true]
  rcases hall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | htw
  · exact Finset.mem_union_right _ (hInOrig _ (Or.inl (mem_wires_xsProg (by simp))))
  · exact Finset.mem_union_right _ (hInOrig _ (Or.inl (mem_wires_xsProg (by simp))))
  · exact Finset.mem_union_right _ (hInOrig _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mem_wires_iff.mpr ⟨.X w, by simp, by simp [Instr.wires]⟩)))))))
  · exact Finset.mem_union_right _ (hInOrig _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr mem_wires_origAddErase_a.2.1))))))
  · exact Finset.mem_union_right _ (hInOrig _ (Or.inl (mem_wires_xsProg (by simp))))
  · exact Finset.mem_union_right _ (hInOrig _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr mem_wires_origAddErase_a.2.2))))))
  · exact Finset.mem_union_right _ (hInOrig _ (Or.inl (mem_wires_xsProg (by simp))))
  · exact Finset.mem_union_right _ (hInOrig _ (Or.inr (Or.inr (Or.inl (mem_wires_uChainMake_snd (p := (bP, w)) (by simp))))))
  · exact Finset.mem_union_right _ (hInOrig _ (Or.inr (Or.inr (Or.inl (mem_wires_uChainMake_snd (p := (bL, w)) (by simp))))))
  · exact Finset.mem_union_right _ (hInOrig _ (Or.inr (Or.inr (Or.inr (Or.inl (mem_wires_iff.mpr ⟨.CX w L, by simp, by simp [Instr.wires]⟩))))))
  · exact Finset.mem_union_right _ (hInOrig _ (Or.inr (Or.inr (Or.inr (Or.inl (mem_wires_iff.mpr ⟨.CX f3 w, by simp, by simp [Instr.wires]⟩))))))
  · exact Finset.mem_union_right _ (hInOrig _ (Or.inr (Or.inl (mem_wires_iff.mpr ⟨.CCX b0 b1 w, by simp, by simp [Instr.wires]⟩))))
  · exact Finset.mem_union_left _ (mem_wires_iff.mpr ⟨.measureX w c0 c1, List.mem_cons_self, by simp [Instr.wires]⟩)
  · apply Finset.mem_union_right
    rcases mem_tripleWires_cases htw with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact hInOrig _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mem_wires_origAddErase_a.1 t ht))))))
    · exact hInOrig _ (Or.inl (mem_wires_xsProg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (mem_bWires_st ht))))))
    · exact hInOrig _ (Or.inr (Or.inr (Or.inl (mem_wires_uChainMake_snd (p := (t.2.1, t.2.2)) (List.mem_append_left _ (List.mem_map.mpr ⟨t, ht, rfl⟩))))))

private theorem fix2Super_phys {a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp : Wire}
    {ts : List (Wire × Wire × Wire)}
    (hnd : (a0 :: b0 :: aP :: bP :: aL :: bL :: c0 :: c1 :: cL :: far :: side :: sw0 :: L :: tmp :: tripleWires ts).Nodup) :
    GatePhysical (fix2Super a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp ts) := by
  have hL := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hL
  rcases hL with ⟨ha0, hb0, haP, hbP, haL, hbL, hc0, hc1, hcL, hfar, hside, hsw0, hL0, htmp, htw⟩
  have hmux : [tmp, b0, a0, c1].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨⟨Ne.symm hb0.2.2.2.2.2.2.2.2.2.2.2.1, Ne.symm ha0.2.2.2.2.2.2.2.2.2.2.2.2.1, Ne.symm hc1.2.2.2.2.2.1⟩,
            ⟨Ne.symm ha0.1, hb0.2.2.2.2.2.1⟩, ha0.2.2.2.2.2.2.1, ⟨fun h => h, List.nodup_nil⟩⟩
  have htsAll : (c1 :: tripleWires (ts ++ [(aP, bP, cL), (aL, bL, c0)])).Nodup := by
    rw [tripleWires_append]
    change (c1 :: (tripleWires ts ++ [aP, bP, cL, aL, bL, c0])).Nodup
    rw [List.nodup_cons, List.nodup_append]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_cons]
    refine ⟨⟨hc1.2.2.2.2.2.2, ?_⟩, htw, ?_, ?_⟩
    · exact ⟨Ne.symm haP.2.2.2.2.1, Ne.symm hbP.2.2.2.1, hc1.1, Ne.symm haL.2.2.1, Ne.symm hbL.2.1, Ne.symm hc0.1⟩
    · refine ⟨⟨haP.1, haP.2.2.2.2.2.1, haP.2.1, haP.2.2.1, haP.2.2.2.1⟩,
              ⟨hbP.2.2.2.2.1, hbP.1, hbP.2.1, hbP.2.2.1⟩,
              ⟨Ne.symm haL.2.2.2.1, Ne.symm hbL.2.2.1, Ne.symm hc0.2.1⟩,
              ⟨haL.1, haL.2.1⟩, hbL.1, ⟨fun h => h, List.nodup_nil⟩⟩
    · intro x hx y hy
      rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
      · exact fun e => haP.2.2.2.2.2.2.2.2.2.2.2 (e ▸ hx)
      · exact fun e => hbP.2.2.2.2.2.2.2.2.2.2 (e ▸ hx)
      · exact fun e => hcL.2.2.2.2.2 (e ▸ hx)
      · exact fun e => haL.2.2.2.2.2.2.2.2.2 (e ▸ hx)
      · exact fun e => hbL.2.2.2.2.2.2.2.2 (e ▸ hx)
      · exact fun e => hc0.2.2.2.2.2.2.2 (e ▸ hx)
  have hb0_not : b0 ∉ bWires (ts ++ [(aP, bP, cL), (aL, bL, c0)]) := by
    rw [bWires_append]; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun hm => hb0.2.2.2.2.2.2.2.2.2.2.2.2 (bWires_sub_tw hm), hb0.2.1, hb0.2.2.2.1⟩
  unfold fix2Super
  repeat rw [gatePhysical_append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨fun i hi => ?_, gatePhysical_u0MuxMake hmux⟩,
    fun i hi => by simp at hi; subst hi; trivial⟩,
    gatePhysical_cxFromProg hb0_not⟩, gatePhysical_uChainMake_ts htsAll⟩, fun i hi => ?_⟩,
    gatePhysical_uChainUnwind_ts hb0_not⟩, fun i hi => by simp at hi; subst hi; trivial⟩,
    gatePhysical_u0MuxPop hmux⟩, fun i hi => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨hfar.2.2.2.1, hsw0.2.1⟩
    · exact hside.2.2.1
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨hb0.2.2.2.2.2.2.2.2.2.2.1, hc0.2.2.2.2.2.1⟩
    · trivial
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hside.2.2.1
    · trivial

private theorem fix2Super_wsub_core {isOldGlue : Bool} {a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp : Wire}
    {ts : List (Wire × Wire × Wire)} {w : Wire}
    (hw : w ∈ wires (fix2Super a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp ts)) :
    w = tmp ∨ w ∈ wires (fix2Orig isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L ts) := by
  have hall : w = a0 ∨ w = b0 ∨ w = aP ∨ w = bP ∨ w = aL ∨ w = bL ∨ w = c0 ∨ w = c1 ∨ w = cL ∨
      w = far ∨ w = side ∨ w = sw0 ∨ w = L ∨ w = tmp ∨ w ∈ tripleWires ts := by
    unfold fix2Super at hw
    repeat rw [wires_append] at hw
    simp only [Finset.mem_union] at hw
    rcases hw with (((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10)
    · obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp h1; simp at hi
      rcases hi with rfl | rfl <;> simp [Instr.wires] at hwi <;> rcases hwi with rfl | rfl | rfl <;> simp
    · rcases wires_u0MuxMake_sub h2 with rfl | rfl | rfl | rfl <;> simp
    · obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp h3; simp at hi; subst hi; simp [Instr.wires] at hwi; simp [hwi]
    · have := wires_cxFromProg_sub h4; rw [bWires_append] at this; simp [bWires] at this
      rcases this with rfl | h4a | rfl | rfl
      · simp
      · simp [bWires_sub_tw h4a]
      · simp
      · simp
    · have := wires_uChainMake_ts_sub h5; rw [tripleWires_append] at this; simp [tripleWires] at this
      rcases this with rfl | h5a | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [*]
    · obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp h6; simp at hi
      rcases hi with rfl | rfl <;> simp [Instr.wires] at hwi <;> rcases hwi with rfl | rfl | rfl <;> simp
    · have := wires_uChainUnwind_ts_sub h7; rw [tripleWires_append] at this; simp [tripleWires] at this
      rcases this with rfl | rfl | rfl | h7a | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [*]
    · obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp h8; simp at hi; subst hi; simp [Instr.wires] at hwi; simp [hwi]
    · rcases wires_u0MuxPop_sub h9 with rfl | rfl | rfl | rfl <;> simp
    · obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp h10; simp at hi
      rcases hi with rfl | rfl <;> simp [Instr.wires, correctionWires] at hwi <;> rcases hwi with rfl | rfl | rfl <;> simp
  have hzip_snd : ∀ u ∈ (c0 :: c1 :: uWires ts), u ∈ wires (uChainMake b0 ((bWires ts ++ [bP, bL]).zip (c0 :: c1 :: uWires ts))) := by
    intro u hu
    have hlen : (bWires ts ++ [bP, bL]).length = (c0 :: c1 :: uWires ts).length := by simp [len_bWires, len_uWires]
    have hms := map_snd_zip_eq hlen
    rw [← hms] at hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    exact mem_wires_uChainMake_snd hp
  have hglue : ∀ u, (u = far ∨ u = side ∨ u = sw0 ∨ u = L ∨ u = cL) →
      u ∈ wires (glueProg isOldGlue far side sw0 (uChainLast c1 ts) L cL) := by
    intro u hu; cases isOldGlue
    · rcases hu with rfl | rfl | rfl | rfl | rfl
      · exact mem_wires_iff.mpr ⟨.CCX u sw0 cL, by simp [glueProg], by simp [Instr.wires]⟩
      · exact mem_wires_iff.mpr ⟨.CX u cL, by simp [glueProg], by simp [Instr.wires]⟩
      · exact mem_wires_iff.mpr ⟨.CCX far u cL, by simp [glueProg], by simp [Instr.wires]⟩
      · exact mem_wires_iff.mpr ⟨.X u, by simp [glueProg], by simp [Instr.wires]⟩
      · exact mem_wires_iff.mpr ⟨.CCX far sw0 u, by simp [glueProg], by simp [Instr.wires]⟩
    · rcases hu with rfl | rfl | rfl | rfl | rfl
      · exact mem_wires_iff.mpr ⟨.CCX u sw0 cL, by simp [glueProg], by simp [Instr.wires]⟩
      · exact mem_wires_iff.mpr ⟨.CCX u (uChainLast c1 ts) L, by simp [glueProg], by simp [Instr.wires]⟩
      · exact mem_wires_iff.mpr ⟨.CCX far u cL, by simp [glueProg], by simp [Instr.wires]⟩
      · exact mem_wires_iff.mpr ⟨.X u, by simp [glueProg], by simp [Instr.wires]⟩
      · exact mem_wires_iff.mpr ⟨.CCX far sw0 u, by simp [glueProg], by simp [Instr.wires]⟩
  have hInOrig : ∀ x, (x ∈ wires (xsProg (b0 :: bWires ts ++ [bP, bL])) ∨
      x ∈ wires (uChainMake b0 ((bWires ts ++ [bP, bL]).zip (c0 :: c1 :: uWires ts))) ∨
      x ∈ wires (glueProg isOldGlue far side sw0 (uChainLast c1 ts) L cL) ∨
      x ∈ wires [.X c0, .CX a0 c0, .CCX b0 c0 c1] ∨
      x ∈ wires (origAddErase L c1 aP bP aL bL cL ts)) →
      x ∈ wires (fix2Orig isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L ts) := by
    intro x hx; unfold fix2Orig; dsimp only; simp only [wires_append, Finset.mem_union]
    rcases hx with h | h | h | h | h <;> simp only [h, true_or, or_true]
  rcases hall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | htw
  · exact Or.inr (hInOrig _ (Or.inr (Or.inr (Or.inr (Or.inl (mem_wires_iff.mpr ⟨.CX w c0, by simp, by simp [Instr.wires]⟩))))))
  · exact Or.inr (hInOrig _ (Or.inl (mem_wires_xsProg (by simp))))
  · exact Or.inr (hInOrig _ (Or.inr (Or.inr (Or.inr (Or.inr mem_wires_origAddErase_a.2.1)))))
  · exact Or.inr (hInOrig _ (Or.inl (mem_wires_xsProg (by simp))))
  · exact Or.inr (hInOrig _ (Or.inr (Or.inr (Or.inr (Or.inr mem_wires_origAddErase_a.2.2)))))
  · exact Or.inr (hInOrig _ (Or.inl (mem_wires_xsProg (by simp))))
  · exact Or.inr (hInOrig _ (Or.inr (Or.inl (hzip_snd _ (by simp)))))
  · exact Or.inr (hInOrig _ (Or.inr (Or.inl (hzip_snd _ (by simp)))))
  · exact Or.inr (hInOrig _ (Or.inr (Or.inr (Or.inl (hglue _ (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))
  · exact Or.inr (hInOrig _ (Or.inr (Or.inr (Or.inl (hglue _ (Or.inl rfl))))))
  · exact Or.inr (hInOrig _ (Or.inr (Or.inr (Or.inl (hglue _ (Or.inr (Or.inl rfl)))))))
  · exact Or.inr (hInOrig _ (Or.inr (Or.inr (Or.inl (hglue _ (Or.inr (Or.inr (Or.inl rfl))))))))
  · exact Or.inr (hInOrig _ (Or.inr (Or.inr (Or.inl (hglue _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  · exact Or.inl rfl
  · apply Or.inr
    rcases mem_tripleWires_cases htw with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact hInOrig _ (Or.inr (Or.inr (Or.inr (Or.inr (mem_wires_origAddErase_a.1 t ht)))))
    · exact hInOrig _ (Or.inl (mem_wires_xsProg (List.mem_cons_of_mem _ (List.mem_append_left _ (mem_bWires_st ht)))))
    · exact hInOrig _ (Or.inr (Or.inl (hzip_snd _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_uWires_st ht))))))

private theorem revSuperBody_phys {a0 b0 aP bP aL bL L f4 c0 cL uEx : Wire}
    {ts : List (Wire × Wire × Wire)}
    (hnd : (a0 :: b0 :: aP :: bP :: aL :: bL :: L :: f4 :: c0 :: cL :: uEx :: tripleWires ts).Nodup) :
    GatePhysical (revSuperBody a0 b0 aP bP aL bL L f4 c0 cL uEx ts) := by
  have hL := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hL
  rcases hL with ⟨ha0, hb0, haP, hbP, haL, hbL, hL0, hf4, hc0, hcL, huEx, htw⟩
  have hmux : [c0, b0, a0, uEx].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or]
    refine ⟨⟨Ne.symm hb0.2.2.2.2.2.2.1, Ne.symm ha0.2.2.2.2.2.2.2.1, hc0.2.1⟩,
            ⟨Ne.symm ha0.1, hb0.2.2.2.2.2.2.2.2.1⟩, ha0.2.2.2.2.2.2.2.2.2.1, ⟨fun h => h, List.nodup_nil⟩⟩
  have htsAll : (uEx :: tripleWires (ts ++ [(aP, bP, cL)])).Nodup := by
    rw [tripleWires_append]
    change (uEx :: (tripleWires ts ++ [aP, bP, cL])).Nodup
    rw [List.nodup_cons, List.nodup_append]
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_cons]
    refine ⟨⟨huEx, ⟨Ne.symm haP.2.2.2.2.2.2.2.1, Ne.symm hbP.2.2.2.2.2.2.1, Ne.symm hcL.1⟩⟩, htw, ?_, ?_⟩
    · exact ⟨⟨haP.1, haP.2.2.2.2.2.2.1⟩, hbP.2.2.2.2.2.1, ⟨fun h => h, List.nodup_nil⟩⟩
    · intro x hx y hy
      rcases hy with rfl | rfl | rfl
      · exact fun e => haP.2.2.2.2.2.2.2.2 (e ▸ hx)
      · exact fun e => hbP.2.2.2.2.2.2.2 (e ▸ hx)
      · exact fun e => hcL.2 (e ▸ hx)
  have hb0_not : b0 ∉ bWires (ts ++ [(aP, bP, cL)]) := by
    rw [bWires_append]; simp only [bWires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun hm => hb0.2.2.2.2.2.2.2.2.2 (bWires_sub_tw hm), hb0.2.1⟩
  unfold revSuperBody
  repeat rw [gatePhysical_append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨gatePhysical_u0MuxMake hmux, fun i hi => by simp at hi; subst hi; trivial⟩,
    gatePhysical_cxFromProg hb0_not⟩, gatePhysical_uChainMake_ts htsAll⟩, fun i hi => ?_⟩,
    gatePhysical_uChainUnwind_ts hb0_not⟩, fun i hi => by simp at hi; subst hi; trivial⟩,
    gatePhysical_u0MuxPop hmux⟩, fun i hi => by simp at hi; subst hi; trivial⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl | rfl
  · exact ⟨hb0.2.2.2.2.1, Ne.symm hL0.2.2.1⟩
  · trivial
  · trivial

private theorem revSuperBody_wsub {hasLowOld : Bool} {a0 b0 aP bP aL bL L f4 c0 cL uEx : Wire}
    {ts : List (Wire × Wire × Wire)} {w : Wire}
    (hw : w ∈ wires (revSuperBody a0 b0 aP bP aL bL L f4 c0 cL uEx ts)) :
    (hasLowOld = false ∧ w = uEx) ∨
    w ∈ wires (seq2Inv hasLowOld b0 bP L f4 c0 cL uEx ts ++ lrInv a0 b0 aP bP aL bL L f4 c0 cL ts) := by
  have hall : w = a0 ∨ w = b0 ∨ w = aP ∨ w = bP ∨ w = aL ∨ w = bL ∨ w = L ∨ w = f4 ∨
      w = c0 ∨ w = cL ∨ w = uEx ∨ w ∈ tripleWires ts := by
    unfold revSuperBody at hw
    repeat rw [wires_append] at hw
    simp only [Finset.mem_union] at hw
    rcases hw with ((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9)
    · rcases wires_u0MuxMake_sub h1 with rfl | rfl | rfl | rfl <;> simp
    · obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp h2; simp at hi; subst hi; simp [Instr.wires] at hwi; simp [hwi]
    · have := wires_cxFromProg_sub h3; rw [bWires_append] at this; simp [bWires] at this
      rcases this with rfl | h3a | rfl
      · simp
      · simp [bWires_sub_tw h3a]
      · simp
    · have := wires_uChainMake_ts_sub h4; rw [tripleWires_append] at this; simp [tripleWires] at this
      rcases this with rfl | h4a | rfl | rfl | rfl <;> simp [*]
    · obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp h5
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl <;> simp [Instr.wires, correctionWires] at hwi <;> rcases hwi with rfl | rfl | rfl | rfl | rfl <;> simp
    · have := wires_uChainUnwind_ts_sub h6; rw [tripleWires_append] at this; simp [tripleWires] at this
      rcases this with rfl | rfl | rfl | h6a | rfl | rfl | rfl <;> simp [*]
    · obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp h7; simp at hi; subst hi; simp [Instr.wires] at hwi; simp [hwi]
    · rcases wires_u0MuxPop_sub h8 with rfl | rfl | rfl | rfl <;> simp
    · obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp h9; simp at hi; subst hi; simp [Instr.wires, correctionWires] at hwi
      rcases hwi with rfl | rfl | rfl <;> simp
  have hzip_snd : ∀ u ∈ (uWires ts ++ [cL]), u ∈ wires (uChainMake c0 ((b0 :: bWires ts).zip (uWires ts ++ [cL]))) := by
    intro u hu
    have hlen : (b0 :: bWires ts).length = (uWires ts ++ [cL]).length := by simp [len_bWires, len_uWires]
    have hms := map_snd_zip_eq hlen
    rw [← hms] at hu
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hu
    exact mem_wires_uChainMake_snd hp
  have hInSeq : ∀ x, (x ∈ wires (xsProg (b0 :: bWires ts ++ [bP])) ∨
      x ∈ wires (uChainMake c0 ((b0 :: bWires ts).zip (uWires ts ++ [cL]))) ∨
      x ∈ wires (seq2Mid hasLowOld cL bP L uEx) ∨
      x ∈ wires [.X c0, .measureX c0 [] [.CZ L f4]]) →
      x ∈ wires (seq2Inv hasLowOld b0 bP L f4 c0 cL uEx ts ++ lrInv a0 b0 aP bP aL bL L f4 c0 cL ts) := by
    intro x hx; rw [wires_append]; apply Finset.mem_union_left
    unfold seq2Inv; dsimp only; simp only [wires_append, Finset.mem_union]
    rcases hx with h | h | h | h <;> simp only [h, true_or, or_true]
  have hInLr : ∀ x, (x ∈ wires [.X f4, .CX a0 f4, .CCX b0 f4 c0] ∨
      x ∈ wires (origLowErase L c0 aP bP aL bL cL ts)) →
      x ∈ wires (seq2Inv hasLowOld b0 bP L f4 c0 cL uEx ts ++ lrInv a0 b0 aP bP aL bL L f4 c0 cL ts) := by
    intro x hx; rw [wires_append]; apply Finset.mem_union_right
    unfold lrInv; simp only [wires_append, Finset.mem_union]
    rcases hx with h | h <;> simp only [h, true_or, or_true]
  rcases hall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | htw
  · exact Or.inr (hInLr _ (Or.inl (mem_wires_iff.mpr ⟨.CX w f4, by simp, by simp [Instr.wires]⟩)))
  · exact Or.inr (hInSeq _ (Or.inl (mem_wires_xsProg (by simp))))
  · exact Or.inr (hInLr _ (Or.inr mem_wires_origLowErase_a.2.1))
  · exact Or.inr (hInSeq _ (Or.inl (mem_wires_xsProg (by simp))))
  · exact Or.inr (hInLr _ (Or.inr mem_wires_origLowErase_a.2.2.1))
  · exact Or.inr (hInLr _ (Or.inr mem_wires_origLowErase_a.2.2.2))
  · exact Or.inr (hInSeq _ (Or.inr (Or.inr (Or.inr (mem_wires_iff.mpr ⟨.measureX c0 [] [.CZ w f4], by simp, by simp [Instr.wires, correctionWires]⟩)))))
  · exact Or.inr (hInSeq _ (Or.inr (Or.inr (Or.inr (mem_wires_iff.mpr ⟨.measureX c0 [] [.CZ L w], by simp, by simp [Instr.wires, correctionWires]⟩)))))
  · exact Or.inr (hInSeq _ (Or.inr (Or.inr (Or.inr (mem_wires_iff.mpr ⟨.X w, by simp, by simp [Instr.wires]⟩)))))
  · exact Or.inr (hInSeq _ (Or.inr (Or.inl (hzip_snd _ (by simp)))))
  · cases hasLowOld
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (hInSeq w (Or.inr (Or.inr (Or.inl (mem_wires_iff.mpr ⟨.CCX cL bP w, by simp [seq2Mid], by simp [Instr.wires]⟩)))))
  · apply Or.inr
    rcases mem_tripleWires_cases htw with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact hInLr _ (Or.inr (mem_wires_origLowErase_a.1 t ht))
    · exact hInSeq _ (Or.inl (mem_wires_xsProg (List.mem_cons_of_mem _ (List.mem_append_left _ (mem_bWires_st ht)))))
    · exact hInSeq _ (Or.inr (Or.inl (hzip_snd _ (List.mem_append_left _ (mem_uWires_st ht)))))

/-- Composable `RefP` for `pre ++ portalSuper` vs `pre ++ portalOrig` (`pre` starts at `MX tmp2`)! -/
theorem portal_slice_refP (b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 : Wire)
    (ts : List (Wire × Wire × Wire)) (preRest : Program) (c0 c1 : List Correction)
    (hts : 3 ≤ ts.length)
    (hnd : (b0 :: b1 :: a1 :: aP :: bP :: aL :: bL :: cL :: allz :: f3 :: L :: u0 :: tmp2 :: tripleWires ts).Nodup)
    (hnw : noWrite tmp2 preRest = true) :
    RefP (([.measureX tmp2 c0 c1] ++ preRest) ++ portalSuper b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 ts)
         (([.measureX tmp2 c0 c1] ++ preRest) ++ portalOrig b0 b1 a1 aP bP aL bL cL allz f3 L u0 ts)
         ts.length := by
  set pre : Program := [.measureX tmp2 c0 c1] ++ preRest
  set P := portalSuper b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 ts
  set Q := portalOrig b0 b1 a1 aP bP aL bL cL allz f3 L u0 ts
  obtain ⟨htof, hmle, hslots⟩ := portal_counts b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 ts hts
  change toffoliCount P + ts.length = toffoliCount Q at htof
  change measurementCount P ≤ measurementCount Q at hmle
  change gateSlots P ≤ gateSlots Q at hslots
  show RefP (pre ++ P) (pre ++ Q) ts.length
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hpc m
    set m1 := m.take (measurementCount pre)
    set m2 := m.drop (measurementCount pre)
    have hpcQ : PhaseConst Q (run pre m1 s) := phaseConst_append_right hpc m1
    have htmp2 : (run pre m1 s).basis tmp2 = false := by
      have h0 : (run pre m1 s).basis tmp2 = (run preRest m1.tail (measureAndCorrect tmp2 c0 c1 (m1.headD false) s)).basis tmp2 := rfl
      rw [h0, run_preserves_of_noWrite hnw]; simp [measureAndCorrect, correct_eq, writeBit]
    set m1p := m1.take (measurementCount pre) ++ List.replicate (measurementCount pre - m1.length) false
    have hm1p_len : m1p.length = measurementCount pre := by
      simp only [m1p, List.length_append, List.length_take, List.length_replicate]; omega
    refine ⟨m1p, ?_⟩
    rw [run_append pre P, run_append pre Q,
        List.take_of_length_le (le_of_eq hm1p_len), List.drop_of_length_le (le_of_eq hm1p_len)]
    have hpre_eq : run pre m1p s = run pre m1 s := by simp only [m1p]; rw [run_pad_false, run_take]
    rw [hpre_eq]
    exact portal_sim b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 ts hnd (run pre m1 s) htmp2 hpcQ m2
  · intro hq
    rw [gatePhysical_append] at hq ⊢
    exact ⟨hq.1, portalSuper_phys hnd⟩
  · rw [wires_append pre P, wires_append pre Q]
    have hsub : wires P ⊆ wires pre ∪ wires Q := by
      intro w hw
      have h := portalSuper_wsub (c0 := c0) (c1 := c1) hw
      rw [wires_append] at h
      rcases Finset.mem_union.mp h with h1 | h2
      · exact Finset.mem_union_left _ (by simp only [pre, wires_append]; exact Finset.mem_union_left _ h1)
      · exact Finset.mem_union_right _ h2
    exact Finset.union_subset Finset.subset_union_left hsub
  · simp only [toffoliCount_append]; omega
  · simp only [measurementCount_append]; omega
  · simp only [gateSlots_append]; omega

/-- Composable `RefP` for `fix2Super ++ post` vs `fix2Orig ++ post` (`post` ends with clean pair for `tmp`)! -/
theorem fix2_slice_refP (isOldGlue : Bool) (a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp p q : Wire)
    (ts : List (Wire × Wire × Wire)) (preCp midCp : Program)
    (hts : 6 ≤ ts.length)
    (hnd : (a0 :: b0 :: aP :: bP :: aL :: bL :: c0 :: c1 :: cL :: far :: side :: sw0 :: L :: tmp :: tripleWires ts).Nodup)
    (hpq : p ≠ tmp ∧ q ≠ tmp)
    (hnw_orig : noWrite tmp (fix2Orig isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L ts) = true)
    (hnw_pre : noWrite tmp preCp = true)
    (hnw_mid : noWrite p midCp = true ∧ noWrite q midCp = true ∧ noWrite tmp midCp = true) :
    RefP (fix2Super a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp ts ++
            (preCp ++ [.CCX p q tmp] ++ midCp ++ [.measureX tmp [] [.CZ p q]]))
         (fix2Orig isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L ts ++
            (preCp ++ [.CCX p q tmp] ++ midCp ++ [.measureX tmp [] [.CZ p q]]))
         (if isOldGlue then ts.length + 1 else ts.length) := by
  set P := fix2Super a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp ts
  set Q := fix2Orig isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L ts
  set post : Program := preCp ++ [.CCX p q tmp] ++ midCp ++ [.measureX tmp [] [.CZ p q]]
  obtain ⟨htof, hmle, hslots⟩ := fix2_counts isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp ts hts
  change toffoliCount P + (if isOldGlue then ts.length + 1 else ts.length) = toffoliCount Q at htof
  change measurementCount P ≤ measurementCount Q at hmle
  change gateSlots P ≤ gateSlots Q at hslots
  show RefP (P ++ post) (Q ++ post) (if isOldGlue then ts.length + 1 else ts.length)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hpc m
    have hpcQ : PhaseConst Q s := phaseConst_append_left hpc
    have hpcPost : PhaseConst post (run Q [] s) := phaseConst_append_right hpc []
    have hpcCp : PhaseConst ([.CCX p q tmp] ++ midCp ++ [.measureX tmp [] [.CZ p q]]) (run preCp [] (run Q [] s)) := by
      have h : post = preCp ++ ([.CCX p q tmp] ++ midCp ++ [.measureX tmp [] [.CZ p q]]) := by
        simp only [post, List.append_assoc]
      rw [h] at hpcPost
      exact phaseConst_append_right hpcPost []
    have htmp_cp : (run preCp [] (run Q [] s)).basis tmp = false :=
      zero_of_cleanPair_after (mid := []) (tail := [])
        (by simpa only [List.nil_append, List.append_nil, List.append_assoc] using hpcCp)
        rfl hnw_mid.1 hnw_mid.2.1 hnw_mid.2.2 hpq.1 hpq.2
    have htmp : s.basis tmp = false := by
      rw [run_preserves_of_noWrite hnw_pre, run_preserves_of_noWrite hnw_orig] at htmp_cp
      exact htmp_cp
    set m1 := m.take (measurementCount P)
    set m2 := m.drop (measurementCount P)
    refine ⟨List.replicate (measurementCount Q) false ++ m2, ?_⟩
    rw [run_append P post, run_append_replicate_false Q post m2 s,
        fix2_sim isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp ts hnd s htmp hpcQ m1]
  · intro hq
    rw [gatePhysical_append] at hq ⊢
    exact ⟨fix2Super_phys hnd, hq.2⟩
  · rw [wires_append P post, wires_append Q post]
    have hsub : wires P ⊆ wires Q ∪ wires post := by
      intro w hw
      rcases fix2Super_wsub_core (isOldGlue := isOldGlue) hw with rfl | hQ
      · apply Finset.mem_union_right
        simp only [post, wires_append]
        exact Finset.mem_union_right _ (mem_wires_iff.mpr ⟨.measureX w [] [.CZ p q], List.mem_cons_self, by simp [Instr.wires]⟩)
      · exact Finset.mem_union_left _ hQ
    exact Finset.union_subset hsub Finset.subset_union_right
  · simp only [toffoliCount_append]; omega
  · simp only [measurementCount_append]; omega
  · simp only [gateSlots_append]; omega

/-- Preserves `c0` and `aL` across `[.X c0, .X aL] ++ mid ++ [.X aL, .X c0]`. -/
theorem chainWrap_preserves (c0 aL : Wire) (mid : Program)
    (hne : c0 ≠ aL) (hnwc0 : noWrite c0 mid = true) (hnwaL : noWrite aL mid = true) (st : State) (m : List Bool) :
    (run ([.X c0, .X aL] ++ mid ++ [.X aL, .X c0]) m st).basis c0 = st.basis c0 ∧
    (run ([.X c0, .X aL] ++ mid ++ [.X aL, .X c0]) m st).basis aL = st.basis aL := by
  rw [run_append ([Instr.X c0, Instr.X aL] ++ mid) [Instr.X aL, Instr.X c0], run_append [Instr.X c0, Instr.X aL] mid]
  set s1 := run [.X c0, .X aL] ((m.take (measurementCount ([.X c0, .X aL] ++ mid))).take (measurementCount [.X c0, .X aL])) st
  set s2 := run mid ((m.take (measurementCount ([.X c0, .X aL] ++ mid))).drop (measurementCount [.X c0, .X aL])) s1
  have hc0 : s2.basis c0 = !st.basis c0 := by
    rw [run_preserves_of_noWrite hnwc0]; simp [s1, run, writeBit, Function.update_of_ne hne]
  have haL : s2.basis aL = !st.basis aL := by
    rw [run_preserves_of_noWrite hnwaL]; simp [s1, run, writeBit, Function.update_of_ne (Ne.symm hne)]
  simp only [run, writeBit, Function.update_self, Function.update_of_ne hne, Function.update_of_ne (Ne.symm hne), hc0, haL, Bool.not_not, and_self]

/-- Finds `MX w` followed by `noWrite w` inside a program `P` (proves `(run P m st).basis w = false`). -/
def hasMxZero (w : Wire) : Program → Bool
  | [] => false
  | .measureX t _ _ :: rest => if t == w then noWrite w rest else hasMxZero w rest
  | _ :: rest => hasMxZero w rest

theorem zero_of_hasMxZero {w : Wire} {P : Program} (h : hasMxZero w P = true) (st : State) (m : List Bool) :
    (run P m st).basis w = false := by
  induction P generalizing st m with
  | nil => simp [hasMxZero] at h
  | cons i rest ih =>
    cases i with
    | X _ => exact ih h _ _
    | CX _ _ => exact ih h _ _
    | CCX _ _ _ => exact ih h _ _
    | measureX t c0 c1 =>
      simp only [hasMxZero] at h
      by_cases ht : t = w
      · subst ht
        simp only [beq_self_eq_true, ↓reduceIte] at h
        simp only [run]
        rw [run_preserves_of_noWrite h]
        simp [measureAndCorrect, correct_eq, writeBit]
      · have hne : (t == w) = false := beq_false_of_ne ht
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
        exact ih h _ _

/-- Finds a clean make/pop pair for `w` inside `P` with `noWrite w` before it (proves `st.basis w = false` from `PhaseConst P st`). -/
def hasCleanPairEnd (p q w : Wire) : Program → Bool
  | [] => false
  | .measureX t c0 c1 :: rest =>
    if t == w then c0.isEmpty && (c1 == [.CZ p q])
    else !instrWrites p (.measureX t c0 c1) && !instrWrites q (.measureX t c0 c1) && hasCleanPairEnd p q w rest
  | i :: rest => !instrWrites p i && !instrWrites q i && !instrWrites w i && hasCleanPairEnd p q w rest

def hasCleanPair (w : Wire) : Program → Bool
  | [] => false
  | .CCX p q t :: rest =>
    if t == w then (p != w) && (q != w) && hasCleanPairEnd p q w rest
    else !instrWrites w (.CCX p q t) && hasCleanPair w rest
  | i :: rest => !instrWrites w i && hasCleanPair w rest

private theorem noWrite_append_one {x : Wire} {mid : Program} {i : Instr}
    (h1 : noWrite x mid = true) (h2 : instrWrites x i = false) :
    noWrite x (mid ++ [i]) = true := by
  simp only [noWrite, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨h1, by simp [h2]⟩

theorem zero_of_hasCleanPairEnd {p q w : Wire} {P : Program}
    (hp : p ≠ w) (hq : q ≠ w) (h : hasCleanPairEnd p q w P = true)
    (st : State) (hpc : PhaseConst (.CCX p q w :: P) st) : st.basis w = false := by
  suffices ∀ (mid : Program), noWrite p mid = true → noWrite q mid = true → noWrite w mid = true →
      ∀ (P' : Program), hasCleanPairEnd p q w P' = true →
      PhaseConst (.CCX p q w :: (mid ++ P')) st → st.basis w = false by
    exact this [] rfl rfl rfl P h hpc
  intro mid hnp hnq hnw P' h' hpc'
  induction P' generalizing mid with
  | nil => simp [hasCleanPairEnd] at h'
  | cons i rest ih =>
    cases i with
    | measureX t c0 c1 =>
      simp only [hasCleanPairEnd] at h'
      by_cases htw : t = w
      · subst t
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at h'
        rcases h' with ⟨rfl, rfl⟩
        exact zero_of_cleanPair_after (mid := []) (tail := rest)
          (by simpa only [List.nil_append, List.cons_append, List.append_assoc] using hpc')
          rfl hnp hnq hnw hp hq
      · simp only [beq_false_of_ne htw, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h'
        have hnw1 : instrWrites w (.measureX t c0 c1) = false := by simp [instrWrites, htw]
        exact ih (mid ++ [.measureX t c0 c1]) (noWrite_append_one hnp h'.1.1) (noWrite_append_one hnq h'.1.2)
          (noWrite_append_one hnw hnw1) h'.2
          (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hpc')
    | X t =>
      simp only [hasCleanPairEnd, Bool.and_eq_true, Bool.not_eq_true'] at h'
      exact ih (mid ++ [.X t]) (noWrite_append_one hnp h'.1.1.1) (noWrite_append_one hnq h'.1.1.2)
        (noWrite_append_one hnw h'.1.2) h'.2
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hpc')
    | CX c t =>
      simp only [hasCleanPairEnd, Bool.and_eq_true, Bool.not_eq_true'] at h'
      exact ih (mid ++ [.CX c t]) (noWrite_append_one hnp h'.1.1.1) (noWrite_append_one hnq h'.1.1.2)
        (noWrite_append_one hnw h'.1.2) h'.2
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hpc')
    | CCX a b t =>
      simp only [hasCleanPairEnd, Bool.and_eq_true, Bool.not_eq_true'] at h'
      exact ih (mid ++ [.CCX a b t]) (noWrite_append_one hnp h'.1.1.1) (noWrite_append_one hnq h'.1.1.2)
        (noWrite_append_one hnw h'.1.2) h'.2
        (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using hpc')

theorem zero_of_hasCleanPair {w : Wire} {P : Program} (h : hasCleanPair w P = true)
    (st : State) (hpc : PhaseConst P st) : st.basis w = false := by
  induction P generalizing st with
  | nil => simp [hasCleanPair] at h
  | cons i rest ih =>
    cases i with
    | CCX p q t =>
      simp only [hasCleanPair] at h
      by_cases ht : t = w
      · subst ht
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, bne_iff_ne] at h
        exact zero_of_hasCleanPairEnd h.1.1 h.1.2 h.2 st hpc
      · simp only [beq_false_of_ne ht, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at h
        have h1 := ih h.2 (run [.CCX p q t] [] st) (phaseConst_append_right (A := [.CCX p q t]) hpc [])
        rw [run_preserves_of_noWrite (by simp [noWrite, h.1])] at h1; exact h1
    | X t =>
      simp only [hasCleanPair, Bool.and_eq_true, Bool.not_eq_true'] at h
      have h1 := ih h.2 (run [.X t] [] st) (phaseConst_append_right (A := [.X t]) hpc [])
      rw [run_preserves_of_noWrite (by simp [noWrite, h.1])] at h1; exact h1
    | CX c t =>
      simp only [hasCleanPair, Bool.and_eq_true, Bool.not_eq_true'] at h
      have h1 := ih h.2 (run [.CX c t] [] st) (phaseConst_append_right (A := [.CX c t]) hpc [])
      rw [run_preserves_of_noWrite (by simp [noWrite, h.1])] at h1; exact h1
    | measureX t c0 c1 =>
      simp only [hasCleanPair, Bool.and_eq_true, Bool.not_eq_true'] at h
      have h1 := ih h.2 (run [.measureX t c0 c1] [] st) (phaseConst_append_right (A := [.measureX t c0 c1]) hpc [])
      rw [run_preserves_of_noWrite (by simp [noWrite, h.1])] at h1; exact h1

/-- Composable `RefP` for `revSuper` vs `revOrig`! -/
theorem mem_wires_of_hasCleanPair {w : Wire} : ∀ {P : Program}, hasCleanPair w P = true → w ∈ wires P
  | [], h => by simp [hasCleanPair] at h
  | .CCX p q t :: rest, h => by
      simp only [hasCleanPair] at h
      split at h
      · next ht =>
          have hteq : t = w := beq_iff_eq.mp ht
          subst hteq
          exact mem_wires_iff.mpr ⟨.CCX p q t, List.mem_cons_self, by simp [Instr.wires]⟩
      · simp only [Bool.and_eq_true] at h
        obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp (mem_wires_of_hasCleanPair h.2)
        exact mem_wires_iff.mpr ⟨i, List.mem_cons_of_mem _ hi, hwi⟩
  | .X t :: rest, h | .CX c t :: rest, h | .measureX t c0 c1 :: rest, h => by
      simp only [hasCleanPair, Bool.and_eq_true] at h
      obtain ⟨i, hi, hwi⟩ := mem_wires_iff.mp (mem_wires_of_hasCleanPair h.2)
      exact mem_wires_iff.mpr ⟨i, List.mem_cons_of_mem _ hi, hwi⟩

theorem rev_slice_refP (hasLowOld : Bool) (a0 b0 aP bP aL bL L f4 c0 cL uEx : Wire)
    (ts : List (Wire × Wire × Wire)) (chainMid : Program)
    (hts : 1 ≤ ts.length)
    (hnd : (a0 :: b0 :: aP :: bP :: aL :: bL :: L :: f4 :: c0 :: cL :: uEx :: tripleWires ts).Nodup)
    (hc0aL : c0 ≠ aL)
    (hnw_mid : noWrite c0 chainMid = true ∧ noWrite aL chainMid = true)
    (hav : (bWires ts ++ [bP, bL]).all (fun w => avoids w ([.X c0, .X aL] ++ chainMid ++ [.X aL, .X c0])) = true)
    (hnw : ([L, a0, b0, aP] ++ ts.map Prod.fst).all (fun w => noWrite w ([.X c0, .X aL] ++ chainMid ++ [.X aL, .X c0])) = true)
    (hmx_f4 : hasMxZero f4 ([.X c0, .X aL] ++ chainMid ++ [.X aL, .X c0]) = true)
    (huEx : hasLowOld = false → hasCleanPair uEx ([.X c0, .X aL] ++ chainMid ++ [.X aL, .X c0]) = true) :
    RefP (revSuper a0 b0 aP bP aL bL L f4 c0 cL uEx ts ([.X c0, .X aL] ++ chainMid ++ [.X aL, .X c0]))
         (revOrig hasLowOld a0 b0 aP bP aL bL L f4 c0 cL uEx ts ([.X c0, .X aL] ++ chainMid ++ [.X aL, .X c0]))
         ts.length := by
  set ch : Program := [.X c0, .X aL] ++ chainMid ++ [.X aL, .X c0]
  obtain ⟨htof, hmle, hslots⟩ := rev_counts hasLowOld a0 b0 aP bP aL bL L f4 c0 cL uEx ts ch hts
  refine ⟨?_, ?_, ?_, htof, hmle, hslots⟩
  · exact rev_sim hasLowOld a0 b0 aP bP aL bL L f4 c0 cL uEx ts ch hnd
      (fun w hw => List.all_eq_true.mp hav w hw)
      (fun w hw => List.all_eq_true.mp hnw w hw)
      (fun st m => (chainWrap_preserves c0 aL chainMid hc0aL hnw_mid.1 hnw_mid.2 st m).2)
      (fun st m => (chainWrap_preserves c0 aL chainMid hc0aL hnw_mid.1 hnw_mid.2 st m).1)
      (fun st m => zero_of_hasMxZero hmx_f4 st m)
      (fun hlo st hpc => zero_of_hasCleanPair (huEx hlo) st hpc)
  · intro hq
    unfold revSuper
    unfold revOrig at hq
    rw [gatePhysical_append] at hq ⊢
    rw [gatePhysical_append] at hq
    exact ⟨revSuperBody_phys hnd, hq.1.2⟩
  · unfold revSuper
    rw [wires_append]
    have hsub : wires (revSuperBody a0 b0 aP bP aL bL L f4 c0 cL uEx ts) ⊆
        wires (revOrig hasLowOld a0 b0 aP bP aL bL L f4 c0 cL uEx ts ch) := by
      intro w hw
      unfold revOrig; rw [wires_append, wires_append]
      rcases revSuperBody_wsub (hasLowOld := hasLowOld) hw with ⟨hlo, rfl⟩ | h2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (mem_wires_of_hasCleanPair (huEx hlo)))
      · rw [wires_append] at h2
        rcases Finset.mem_union.mp h2 with h2a | h2b
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h2a)
        · exact Finset.mem_union_right _ h2b
    refine Finset.union_subset hsub ?_
    unfold revOrig
    rw [wires_append (seq2Inv hasLowOld b0 bP L f4 c0 cL uEx ts ++ ch) (lrInv a0 b0 aP bP aL bL L f4 c0 cL ts),
        wires_append (seq2Inv hasLowOld b0 bP L f4 c0 cL uEx ts) ch]
    exact Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left

/-- `RefPS P Q dT dS`: like `RefP` with bounded `+dS` gate-slot slack (for `newMidE5Rev` `+1` slot). -/
structure RefPS (P Q : Program) (dT dS : Nat) : Prop where
  sim   : ∀ s, PhaseConst Q s → ∀ m, ∃ m', run P m s = run Q m' s
  phys  : GatePhysical Q → GatePhysical P
  wsub  : wires P ⊆ wires Q
  tof   : toffoliCount P + dT = toffoliCount Q
  mle   : measurementCount P ≤ measurementCount Q
  slots : gateSlots P ≤ gateSlots Q + dS

theorem RefP.toRefPS {P Q : Program} {dT : Nat} (h : RefP P Q dT) : RefPS P Q dT 0 where
  sim := h.sim
  phys := h.phys
  wsub := h.wsub
  tof := h.tof
  mle := h.mle
  slots := by have := h.slots; omega

theorem RefPS.refl (P : Program) : RefPS P P 0 0 := (RefP.refl P).toRefPS

theorem RefPS.cast {P Q : Program} {n1 m1 n2 m2 : Nat} (h : RefPS P Q n1 n2)
    (e1 : n1 = m1) (e2 : n2 = m2) : RefPS P Q m1 m2 := e1 ▸ e2 ▸ h

theorem RefPS.trans {P Q R : Program} {n1 n2 s1 s2 : Nat}
    (h1 : RefPS P Q n1 s1) (h2 : RefPS Q R n2 s2) : RefPS P R (n1 + n2) (s1 + s2) where
  sim s hR m := by
    have hQ : PhaseConst Q s := fun m₁ m₂ => by
      obtain ⟨r₁, e₁⟩ := h2.sim s hR m₁
      obtain ⟨r₂, e₂⟩ := h2.sim s hR m₂
      rw [e₁, e₂]; exact hR r₁ r₂
    obtain ⟨mQ, eQ⟩ := h1.sim s hQ m
    obtain ⟨mR, eR⟩ := h2.sim s hR mQ
    exact ⟨mR, eQ.trans eR⟩
  phys hr := h1.phys (h2.phys hr)
  wsub := Finset.Subset.trans h1.wsub h2.wsub
  tof := by have := h1.tof; have := h2.tof; omega
  mle := le_trans h1.mle h2.mle
  slots := by have := h1.slots; have := h2.slots; omega

theorem RefPS.app {A A' B B' : Program} {n1 n2 s1 s2 : Nat}
    (h1 : RefPS A A' n1 s1) (h2 : RefPS B B' n2 s2) : RefPS (A ++ B) (A' ++ B') (n1 + n2) (s1 + s2) where
  sim s hAB m := by
    have hA' : PhaseConst A' s := phaseConst_append_left hAB
    obtain ⟨mA', eA⟩ := h1.sim s hA' (m.take (measurementCount A))
    have hB' : PhaseConst B' (run A' mA' s) := phaseConst_append_right hAB mA'
    obtain ⟨mB', eB⟩ := h2.sim (run A' mA' s) hB' (m.drop (measurementCount A))
    let X := mA'.take (measurementCount A') ++ List.replicate (measurementCount A' - mA'.length) false
    have hlen : X.length = measurementCount A' := by
      simp only [X, List.length_append, List.length_take, List.length_replicate]; omega
    refine ⟨X ++ mB', ?_⟩
    rw [run_append, run_append, List.take_left' hlen, List.drop_left' hlen]
    have hX : run A' X s = run A' mA' s := by simp only [X, run_pad_false, run_take]
    rw [hX, eA, eB]
  phys hq := by rw [gatePhysical_append] at hq ⊢; exact ⟨h1.phys hq.1, h2.phys hq.2⟩
  wsub := by rw [wires_append, wires_append]; exact Finset.union_subset_union h1.wsub h2.wsub
  tof := by have := h1.tof; have := h2.tof; simp only [toffoliCount_append]; omega
  mle := by have := h1.mle; have := h2.mle; simp only [measurementCount_append]; omega
  slots := by have := h1.slots; have := h2.slots; simp only [gateSlots_append]; omega

theorem replaceSlice_refPS {i j dT dS : Nat} {oldMid newMid p : Program}
    (hij : i ≤ j) (hsub : (p.take j).drop i = oldMid) (href : RefPS newMid oldMid dT dS) :
    RefPS (replaceSlice i j newMid p) p dT dS := by
  have hp : p = p.take i ++ oldMid ++ p.drop j := by
    rw [← hsub]; exact list_split_ij i j hij p
  unfold replaceSlice
  have h : RefPS (p.take i ++ newMid ++ p.drop j) (p.take i ++ oldMid ++ p.drop j) dT dS :=
    (((RefPS.refl (p.take i)).app href).app (RefPS.refl (p.drop j))).cast (by omega) (by omega)
  rwa [← hp] at h

/-- Composable `RefPS` for `newMidE5Rev` vs `oldMidE5Rev` (`-1 T`, `+1` slot on `unleaveXE5_S`)! -/
theorem newMidE5_slice_refPS (far sw0 side allz L tmp : Wire)
    (hnd : [far, sw0, side, allz, L, tmp].Nodup)
    (hphys : checkPhys (newMidE5Rev far sw0 side allz L tmp) = true)
    (hwsub : checkWiresSub (newMidE5Rev far sw0 side allz L tmp) (oldMidE5Rev far sw0 side allz L tmp) = true) :
    RefPS (newMidE5Rev far sw0 side allz L tmp) (oldMidE5Rev far sw0 side allz L tmp) 1 1 where
  sim st hpc m := ⟨[], newMidE5_sim hnd st hpc m⟩
  phys _ := gatePhysical_of_check hphys
  wsub := wires_sub_of_check hwsub
  tof := by simp [newMidE5Rev, oldMidE5Rev, toffoliCount]
  mle := by simp [newMidE5Rev, oldMidE5Rev, measurementCount]
  slots := by simp [newMidE5Rev, oldMidE5Rev, gateSlots, instructionSlots]

/-- Affine-tracker clean-pair checker for `linkNew` (tracks `w := orig_w ^^ c ^^ k` across flip pairs up to clean pair!). -/
def hasAffineCleanPair (w : Wire) (c : Bool) (k : Option Wire) : Program → Bool
  | [] => false
  | .X t :: rest =>
    if t == w then hasAffineCleanPair w (!c) k rest
    else if k == some t then false
    else hasAffineCleanPair w c k rest
  | .CX a t :: rest =>
    if t == w then
      if a == w then false
      else match k with
        | none => hasAffineCleanPair w c (some a) rest
        | some x => if x == a then hasAffineCleanPair w c none rest else false
    else if k == some t then false
    else hasAffineCleanPair w c k rest
  | .CCX p q t :: rest =>
    if t == w then
      !c && k.isNone && (p != w) && (q != w) && hasCleanPairEnd p q w rest
    else if k == some t then false
    else hasAffineCleanPair w c k rest
  | .measureX t _ _ :: rest =>
    if t == w || k == some t then false
    else hasAffineCleanPair w c k rest

theorem zero_of_hasAffineCleanPair {w : Wire} {P : Program} :
    ∀ (c : Bool) (k : Option Wire) (orig : Bool),
      (∀ x, k = some x → x ≠ w) →
      hasAffineCleanPair w c k P = true →
      ∀ (st : State),
        st.basis w = (orig ^^ c ^^ match k with | none => false | some x => st.basis x) →
        PhaseConst P st → orig = false := by
  induction P with
  | nil => intro c k orig _ h; simp [hasAffineCleanPair] at h
  | cons i rest ih =>
    intro c k orig hk h st hrel hpc
    cases i with
    | X t =>
      simp only [hasAffineCleanPair] at h
      by_cases htw : t = w
      · subst t
        simp only [beq_self_eq_true, ↓reduceIte] at h
        refine ih (!c) k orig hk h (run [.X w] [] st) ?_ (phaseConst_append_right (A := [.X w]) hpc [])
        simp only [run, writeBit, Function.update_self, hrel]
        cases k with
        | none => cases orig <;> cases c <;> rfl
        | some x =>
          have hxw : x ≠ w := hk x rfl
          simp only [Function.update_of_ne hxw]; cases orig <;> cases c <;> cases st.basis x <;> rfl
      · simp only [beq_false_of_ne htw, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · exact Bool.noConfusion h
        · rename_i hnk
          refine ih c k orig hk h (run [.X t] [] st) ?_ (phaseConst_append_right (A := [.X t]) hpc [])
          simp only [run, writeBit, Function.update_of_ne (Ne.symm htw), hrel]
          cases k with
          | none => rfl
          | some x =>
            have hxt : x ≠ t := fun e => hnk (by simp [e])
            simp only [Function.update_of_ne hxt]
    | CX a t =>
      simp only [hasAffineCleanPair] at h
      by_cases htw : t = w
      · subst t
        simp only [beq_self_eq_true, ↓reduceIte] at h
        by_cases haw : a = w
        · simp [haw] at h
        · simp only [beq_false_of_ne haw, Bool.false_eq_true, ↓reduceIte] at h
          cases k with
          | none =>
            refine ih c (some a) orig (fun x hx => by cases hx; exact haw) h
              (run [.CX a w] [] st) ?_ (phaseConst_append_right (A := [.CX a w]) hpc [])
            simp only [run, writeBit, Function.update_self, Function.update_of_ne haw, hrel]
            cases orig <;> cases c <;> cases st.basis a <;> rfl
          | some x =>
            by_cases hxa : x = a
            · subst hxa
              simp only [beq_self_eq_true, ↓reduceIte] at h
              refine ih c none orig (fun _ hx => by cases hx) h
                (run [.CX x w] [] st) ?_ (phaseConst_append_right (A := [.CX x w]) hpc [])
              simp only [run, writeBit, Function.update_self, hrel]
              cases orig <;> cases c <;> cases st.basis x <;> rfl
            · simp only [beq_false_of_ne hxa, Bool.false_eq_true, ↓reduceIte] at h
      · simp only [beq_false_of_ne htw, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · exact Bool.noConfusion h
        · rename_i hnk
          refine ih c k orig hk h (run [.CX a t] [] st) ?_ (phaseConst_append_right (A := [.CX a t]) hpc [])
          simp only [run, writeBit, Function.update_of_ne (Ne.symm htw), hrel]
          cases k with
          | none => rfl
          | some x =>
            have hxt : x ≠ t := fun e => hnk (by simp [e])
            simp only [Function.update_of_ne hxt]
    | CCX p q t =>
      simp only [hasAffineCleanPair] at h
      by_cases htw : t = w
      · subst t
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none, bne_iff_ne] at h
        rcases h with ⟨⟨⟨⟨rfl, rfl⟩, hp⟩, hq⟩, hend⟩
        have hw0 := zero_of_hasCleanPairEnd hp hq hend st hpc
        simp only [Bool.xor_false] at hrel; exact hrel.symm.trans hw0
      · simp only [beq_false_of_ne htw, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · exact Bool.noConfusion h
        · rename_i hnk
          refine ih c k orig hk h (run [.CCX p q t] [] st) ?_ (phaseConst_append_right (A := [.CCX p q t]) hpc [])
          simp only [run, writeBit, Function.update_of_ne (Ne.symm htw), hrel]
          cases k with
          | none => rfl
          | some x =>
            have hxt : x ≠ t := fun e => hnk (by simp [e])
            simp only [Function.update_of_ne hxt]
    | measureX t c0 c1 =>
      simp only [hasAffineCleanPair] at h
      by_cases hbad : (t == w || k == some t) = true
      · simp [hbad] at h
      · simp only [Bool.not_eq_true] at hbad
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbad
        refine ih c k orig hk h (run [.measureX t c0 c1] [] st) ?_ (phaseConst_append_right (A := [.measureX t c0 c1]) hpc [])
        simp only [run, measureAndCorrect, correct_eq, writeBit, Function.update_of_ne (Ne.symm hbad.1), hrel]
        cases k with
        | none => rfl
        | some x =>
          have hxt : x ≠ t := fun e => hbad.2 (by simp [e])
          simp only [Function.update_of_ne hxt]

theorem fix2_pre_slice_refP (isOldGlue : Bool) (a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp : Wire)
    (ts : List (Wire × Wire × Wire)) (preRest : Program) (mc0 mc1 : List Correction)
    (hts : 6 ≤ ts.length)
    (hnd : (a0 :: b0 :: aP :: bP :: aL :: bL :: c0 :: c1 :: cL :: far :: side :: sw0 :: L :: tmp :: tripleWires ts).Nodup)
    (hnw : noWrite tmp preRest = true) :
    RefP (([.measureX tmp mc0 mc1] ++ preRest) ++ fix2Super a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp ts)
         (([.measureX tmp mc0 mc1] ++ preRest) ++ fix2Orig isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L ts)
         (if isOldGlue then ts.length + 1 else ts.length) := by
  set pre : Program := [.measureX tmp mc0 mc1] ++ preRest
  set P := fix2Super a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp ts
  set Q := fix2Orig isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L ts
  obtain ⟨htof, hmle, hslots⟩ := fix2_counts isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp ts hts
  change toffoliCount P + (if isOldGlue then ts.length + 1 else ts.length) = toffoliCount Q at htof
  change measurementCount P ≤ measurementCount Q at hmle
  change gateSlots P ≤ gateSlots Q at hslots
  show RefP (pre ++ P) (pre ++ Q) (if isOldGlue then ts.length + 1 else ts.length)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hpc m
    set m1 := m.take (measurementCount pre)
    set m2 := m.drop (measurementCount pre)
    have hpcQ : PhaseConst Q (run pre m1 s) := phaseConst_append_right hpc m1
    have htmp : (run pre m1 s).basis tmp = false := by
      have h0 : (run pre m1 s).basis tmp = (run preRest m1.tail (measureAndCorrect tmp mc0 mc1 (m1.headD false) s)).basis tmp := rfl
      rw [h0, run_preserves_of_noWrite hnw]; simp [measureAndCorrect, correct_eq, writeBit]
    set m1p := m1.take (measurementCount pre) ++ List.replicate (measurementCount pre - m1.length) false
    have hm1p_len : m1p.length = measurementCount pre := by
      simp only [m1p, List.length_append, List.length_take, List.length_replicate]; omega
    refine ⟨m1p, ?_⟩
    rw [run_append pre P, run_append pre Q,
        List.take_of_length_le (le_of_eq hm1p_len), List.drop_of_length_le (le_of_eq hm1p_len)]
    have hpre_eq : run pre m1p s = run pre m1 s := by simp only [m1p]; rw [run_pad_false, run_take]
    rw [hpre_eq]
    exact fix2_sim isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp ts hnd (run pre m1 s) htmp hpcQ m2
  · intro hq
    rw [gatePhysical_append] at hq ⊢
    exact ⟨hq.1, fix2Super_phys hnd⟩
  · rw [wires_append pre P, wires_append pre Q]
    have hsub : wires P ⊆ wires pre ∪ wires Q := by
      intro w hw
      rcases fix2Super_wsub_core (isOldGlue := isOldGlue) hw with rfl | hQ
      · exact Finset.mem_union_left _ (by simp only [pre, wires_append]; exact Finset.mem_union_left _ (mem_wires_iff.mpr ⟨.measureX w mc0 mc1, List.mem_cons_self, by simp [Instr.wires]⟩))
      · exact Finset.mem_union_right _ hQ
    exact Finset.union_subset Finset.subset_union_left hsub
  · simp only [toffoliCount_append]; omega
  · simp only [measurementCount_append]; omega
  · simp only [gateSlots_append]; omega

theorem RefPS.triple {P Q : Program} {dT dS : Nat} (h : RefPS P Q dT dS)
    {Pre Post : BasisState → Prop} (ht : Triple Pre Q Post) : Triple Pre P Post := by
  intro s m hpre
  have hQ : PhaseConst Q s := phaseConst_of_phaseSafe (fun m' => (ht s m' hpre).1)
  obtain ⟨m', e⟩ := h.sim s hQ m
  rw [e]
  exact ht s m' hpre

theorem RefPS.appL (A : Program) {B B' : Program} {dT dS : Nat} (h : RefPS B B' dT dS) :
    RefPS (A ++ B) (A ++ B') dT dS := ((RefPS.refl A).app h).cast (by omega) (by omega)

theorem RefPS.appR {A A' : Program} (B : Program) {dT dS : Nat} (h : RefPS A A' dT dS) :
    RefPS (A ++ B) (A' ++ B) dT dS := (h.app (RefPS.refl B)).cast (by omega) (by omega)

theorem RefPS.rename_inj (f : Wire → Wire) (hf : Function.Injective f)
    {P Q : Program} {dT dS : Nat} (h : RefPS P Q dT dS) :
    RefPS (renameProgram f P) (renameProgram f Q) dT dS where
  sim s hQ m := by
    have hQ' : PhaseConst Q (pullState f s) := fun m₁ m₂ => by
      have h1 := run_rename f hf Q m₁ s
      have h2 := run_rename f hf Q m₂ s
      have heq := hQ m₁ m₂
      rw [← (congrArg State.phase h1), ← (congrArg State.phase h2)]
      exact heq
    obtain ⟨m', hm'⟩ := h.sim (pullState f s) hQ' m
    refine ⟨m', ?_⟩
    apply state_eq
    · have hp1 := congrArg State.phase (run_rename f hf P m s)
      have hp2 := congrArg State.phase (run_rename f hf Q m' s)
      change (pullState f (run (renameProgram f P) m s)).phase = (pullState f (run (renameProgram f Q) m' s)).phase
      rw [hp1, hp2, hm']
    · funext w
      by_cases hmem : ∃ x, f x = w
      · obtain ⟨x, rfl⟩ := hmem
        have hb1 := congrFun (congrArg State.basis (run_rename f hf P m s)) x
        have hb2 := congrFun (congrArg State.basis (run_rename f hf Q m' s)) x
        change (pullState f (run (renameProgram f P) m s)).basis x = (pullState f (run (renameProgram f Q) m' s)).basis x
        rw [hb1, hb2, hm']
      · have hnotP : w ∉ wires (renameProgram f P) := by
          rw [renameProgram_support, Finset.mem_image]; rintro ⟨x, _, rfl⟩; exact hmem ⟨x, rfl⟩
        have hnotQ : w ∉ wires (renameProgram f Q) := by
          rw [renameProgram_support, Finset.mem_image]; rintro ⟨x, _, rfl⟩; exact hmem ⟨x, rfl⟩
        rw [run_preserves_outside (renameProgram f P) m s w hnotP,
            run_preserves_outside (renameProgram f Q) m' s w hnotQ]
  phys hq := by
    refine gatePhysical_rename f hf P (h.phys ?_)
    intro g hg
    have hp := hq _ (List.mem_map_of_mem hg)
    cases g with
    | X _ => trivial
    | CX a b => exact fun e => hp (congrArg f e)
    | CCX a b c => exact ⟨fun e => hp.1 (congrArg f e), fun e => hp.2 (congrArg f e)⟩
    | measureX _ _ _ => trivial
  wsub := by
    intro q hq; rw [renameProgram_support, Finset.mem_image] at hq ⊢
    obtain ⟨u, hu, rfl⟩ := hq; exact ⟨u, h.wsub hu, rfl⟩
  tof := by rw [(renameProgram_counts f P).1, (renameProgram_counts f Q).1]; exact h.tof
  mle := by rw [(renameProgram_counts f P).2, (renameProgram_counts f Q).2]; exact h.mle
  slots := by rw [Baselines.rename_gateSlots, Baselines.rename_gateSlots]; exact h.slots


/-- Zero-barrel affine pass-through checker: verifies `pre` leaves `w` equal to its entry value `orig`! -/
def hasAffinePass (w : Wire) (c : Bool) (k : Option Wire) : Program → Bool
  | [] => !c && k.isNone
  | .X t :: rest =>
    if t == w then hasAffinePass w (!c) k rest
    else if k == some t then false
    else hasAffinePass w c k rest
  | .CX a t :: rest =>
    if t == w then
      if a == w then false
      else match k with
        | none => hasAffinePass w c (some a) rest
        | some x => if x == a then hasAffinePass w c none rest else false
    else if k == some t then false
    else hasAffinePass w c k rest
  | .CCX _ _ t :: rest =>
    if t == w || k == some t then false
    else hasAffinePass w c k rest
  | .measureX t _ _ :: rest =>
    if t == w || k == some t then false
    else hasAffinePass w c k rest

theorem run_basis_of_hasAffinePass {w : Wire} {P : Program} :
    ∀ (c : Bool) (k : Option Wire) (orig : Bool),
      (∀ x, k = some x → x ≠ w) →
      hasAffinePass w c k P = true →
      ∀ (st : State) (m : List Bool),
        st.basis w = (orig ^^ c ^^ match k with | none => false | some x => st.basis x) →
        (run P m st).basis w = orig := by
  induction P with
  | nil =>
    intro c k orig _ h st m hrel
    simp only [hasAffinePass, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [run, hrel, Bool.xor_false]
  | cons i rest ih =>
    intro c k orig hk h st m hrel
    cases i with
    | X t =>
      simp only [hasAffinePass] at h
      by_cases htw : t = w
      · subst t
        simp only [beq_self_eq_true, ↓reduceIte] at h
        refine ih (!c) k orig hk h (run [.X w] [] st) m ?_
        simp only [run, writeBit, Function.update_self, hrel]
        cases k with
        | none => cases orig <;> cases c <;> rfl
        | some x =>
          have hxw : x ≠ w := hk x rfl
          simp only [Function.update_of_ne hxw]; cases orig <;> cases c <;> cases st.basis x <;> rfl
      · simp only [beq_false_of_ne htw, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · exact Bool.noConfusion h
        · rename_i hnk
          refine ih c k orig hk h (run [.X t] [] st) m ?_
          simp only [run, writeBit, Function.update_of_ne (Ne.symm htw), hrel]
          cases k with
          | none => rfl
          | some x =>
            have hxt : x ≠ t := fun e => hnk (by simp [e])
            simp only [Function.update_of_ne hxt]
    | CX a t =>
      simp only [hasAffinePass] at h
      by_cases htw : t = w
      · subst t
        simp only [beq_self_eq_true, ↓reduceIte] at h
        by_cases haw : a = w
        · simp [haw] at h
        · simp only [beq_false_of_ne haw, Bool.false_eq_true, ↓reduceIte] at h
          cases k with
          | none =>
            refine ih c (some a) orig (fun x hx => by cases hx; exact haw) h (run [.CX a w] [] st) m ?_
            simp only [run, writeBit, Function.update_self, Function.update_of_ne haw, hrel]
            cases orig <;> cases c <;> cases st.basis a <;> rfl
          | some x =>
            by_cases hxa : x = a
            · subst hxa
              simp only [beq_self_eq_true, ↓reduceIte] at h
              refine ih c none orig (fun _ hx => by cases hx) h (run [.CX x w] [] st) m ?_
              simp only [run, writeBit, Function.update_self, hrel]
              cases orig <;> cases c <;> cases st.basis x <;> rfl
            · simp only [beq_false_of_ne hxa, Bool.false_eq_true, ↓reduceIte] at h
      · simp only [beq_false_of_ne htw, Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · exact Bool.noConfusion h
        · rename_i hnk
          refine ih c k orig hk h (run [.CX a t] [] st) m ?_
          simp only [run, writeBit, Function.update_of_ne (Ne.symm htw), hrel]
          cases k with
          | none => rfl
          | some x =>
            have hxt : x ≠ t := fun e => hnk (by simp [e])
            simp only [Function.update_of_ne hxt]
    | CCX p q t =>
      simp only [hasAffinePass] at h
      by_cases hbad : (t == w || k == some t) = true
      · simp [hbad] at h
      · simp only [Bool.not_eq_true] at hbad
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbad
        refine ih c k orig hk h (run [.CCX p q t] [] st) m ?_
        simp only [run, writeBit, Function.update_of_ne (Ne.symm hbad.1), hrel]
        cases k with
        | none => rfl
        | some x =>
          have hxt : x ≠ t := fun e => hbad.2 (by simp [e])
          simp only [Function.update_of_ne hxt]
    | measureX t c0 c1 =>
      simp only [hasAffinePass] at h
      by_cases hbad : (t == w || k == some t) = true
      · simp [hbad] at h
      · simp only [Bool.not_eq_true] at hbad
        simp only [hbad, Bool.false_eq_true, ↓reduceIte] at h
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbad
        refine ih c k orig hk h (measureAndCorrect t c0 c1 (m.headD false) st) m.tail ?_
        simp only [measureAndCorrect, correct_eq, writeBit, Function.update_of_ne (Ne.symm hbad.1), hrel]
        cases k with
        | none => rfl
        | some x =>
          have hxt : x ≠ t := fun e => hbad.2 (by simp [e])
          simp only [Function.update_of_ne hxt]

theorem RefPS.renameOn (f : Wire → Wire) {P Q : Program} {dT dS : Nat}
    (hf : ∀ a ∈ wires Q, ∀ b ∈ wires Q, f a = f b → a = b) (h : RefPS P Q dT dS) :
    RefPS (renameProgram f P) (renameProgram f Q) dT dS where
  sim s hQ m := by
    have hQ' : PhaseConst Q (pullState f s) := fun m₁ m₂ => by
      have r1 := (run_rename_pool f (wires Q) hf Q (Finset.Subset.refl _) m₁ (pullState f s) s rfl (fun _ _ => rfl)).1
      have r2 := (run_rename_pool f (wires Q) hf Q (Finset.Subset.refl _) m₂ (pullState f s) s rfl (fun _ _ => rfl)).1
      rw [← r1, ← r2]; exact hQ m₁ m₂
    obtain ⟨m', hm'⟩ := h.sim (pullState f s) hQ' m
    refine ⟨m', ?_⟩
    have rP := run_rename_pool f (wires Q) hf P h.wsub m (pullState f s) s rfl (fun _ _ => rfl)
    have rQ := run_rename_pool f (wires Q) hf Q (Finset.Subset.refl _) m' (pullState f s) s rfl (fun _ _ => rfl)
    apply state_eq
    · exact rP.1.trans ((congrArg State.phase hm').trans rQ.1.symm)
    · funext w
      by_cases hw : w ∈ (wires Q).image f
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hw
        exact (rP.2 a ha).trans ((congrFun (congrArg State.basis hm') a).trans (rQ.2 a ha).symm)
      · exact (run_rename_pool_outside f (wires Q) P h.wsub m s w hw).trans
          (run_rename_pool_outside f (wires Q) Q (Finset.Subset.refl _) m' s w hw).symm
  phys hq := by
    have hQphys : GatePhysical Q := by
      intro g hg
      have hp := hq _ (List.mem_map_of_mem hg)
      cases g with
      | X _ => trivial
      | CX a b => exact fun e => hp (congrArg f e)
      | CCX a b c => exact ⟨fun e => hp.1 (congrArg f e), fun e => hp.2 (congrArg f e)⟩
      | measureX _ _ _ => trivial
    exact gatePhysical_rename_support f P (fun a ha b hb => hf a (h.wsub ha) b (h.wsub hb)) (h.phys hQphys)
  wsub := by
    rw [renameProgram_support, renameProgram_support]
    exact Finset.image_subset_image h.wsub
  tof := by rw [(renameProgram_counts f P).1, (renameProgram_counts f Q).1]; exact h.tof
  mle := by rw [(renameProgram_counts f P).2, (renameProgram_counts f Q).2]; exact h.mle
  slots := by rw [Baselines.rename_gateSlots, Baselines.rename_gateSlots]; exact h.slots

end ECDSAAdd.Entrant.UnifiedEraseChain
end UEC_Engine_Inlined

section UEC_Blocks_Inlined

/-!
# `UECBlocks`: Zero-Barrel, Zero-`OB5.sig` Per-Block `RefPS` Proofs for ALL 50 UEC Pieces (`-1,086 T`)
-/

namespace ECDSAAdd.Entrant.UECBlocks

open ECDSAAdd ECDSAAdd.Challenge ECDSAAdd.Baselines ECDSAAdd.Arithmetic
open ECDSAAdd.Entrant ECDSAAdd.Entrant.StairPacket ECDSAAdd.Entrant.W4_Q1518_Late450_Stack
open ECDSAAdd.Entrant.UnifiedEraseChain

set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

/-! ## Section 1: Fast Single-Pass Zero-Barrel Checkers & Soundness Theorems -/

private def corrEqB : Correction → Correction → Bool
  | .Z a, .Z b => a == b
  | .CZ a b, .CZ c d => a == c && b == d
  | _, _ => false

private theorem corrEqB_eq {a b : Correction} (h : corrEqB a b = true) : a = b := by
  cases a <;> cases b <;> simp [corrEqB] at h
  · rw [h]
  · rw [h.1, h.2]

private def corrListEqB : List Correction → List Correction → Bool
  | [], [] => true
  | x :: xs, y :: ys => corrEqB x y && corrListEqB xs ys
  | _, _ => false

private theorem corrListEqB_eq : ∀ {a b : List Correction}, corrListEqB a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [corrListEqB] at h
  | [], _ :: _, h => by simp [corrListEqB] at h
  | _ :: _, _ :: _, h => by
      simp only [corrListEqB, Bool.and_eq_true] at h
      rw [corrEqB_eq h.1, corrListEqB_eq h.2]

private def instrEqB : Instr → Instr → Bool
  | .X a, .X b => a == b
  | .CX a b, .CX c d => a == c && b == d
  | .CCX a b c, .CCX d e f => a == d && b == e && c == f
  | .measureX a c0 c1, .measureX b d0 d1 => a == b && corrListEqB c0 d0 && corrListEqB c1 d1
  | _, _ => false

private theorem instrEqB_eq {a b : Instr} (h : instrEqB a b = true) : a = b := by
  cases a <;> cases b <;> simp [instrEqB] at h
  · rw [h]
  · rw [h.1, h.2]
  · rw [h.1.1, h.1.2, h.2]
  · rw [h.1.1, corrListEqB_eq h.1.2, corrListEqB_eq h.2]

private def progEqB : Program → Program → Bool
  | [], [] => true
  | x :: xs, y :: ys => instrEqB x y && progEqB xs ys
  | _, _ => false

private theorem progEqB_eq : ∀ {a b : Program}, progEqB a b = true → a = b
  | [], [], _ => rfl
  | _ :: _, [], h => by simp [progEqB] at h
  | [], _ :: _, h => by simp [progEqB] at h
  | _ :: _, _ :: _, h => by
      simp only [progEqB, Bool.and_eq_true] at h
      rw [instrEqB_eq h.1, progEqB_eq h.2]

private def nodupNatB : List Nat → Bool
  | [] => true
  | x :: xs => xs.all (fun y => x != y) && nodupNatB xs

private theorem nodupNatB_nodup : ∀ {l : List Nat}, nodupNatB l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
      simp only [nodupNatB, Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h
      exact List.nodup_cons.mpr ⟨fun hx => h.1 x hx rfl, nodupNatB_nodup h.2⟩

private def takeSplit {α : Type} : Nat → List α → List α × List α
  | 0, xs => ([], xs)
  | _ + 1, [] => ([], [])
  | n + 1, x :: xs => let r := takeSplit n xs; (x :: r.1, r.2)

private theorem takeSplit_eq {α : Type} (n : Nat) (xs : List α) :
    takeSplit n xs = (xs.take n, xs.drop n) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => cases xs with | nil => rfl | cons x xs => simp [takeSplit, ih]

private theorem drop_succ_of_drop_cons {α : Type} {P rest : List α} {i : Nat} {g0 : α}
    (h : P.drop i = g0 :: rest) : P.drop (i + 1) = rest := by
  rw [← List.drop_drop, h]; rfl

private theorem slice_split2 {P : Program} {i origStart j : Nat} {g0 : Instr} {rest : Program}
    (hi : i < origStart) (hoj : origStart ≤ j)
    (hdrop : P.drop i = g0 :: rest)
    (hplen : (rest.take (origStart - (i + 1))).length = origStart - (i + 1)) :
    (P.take origStart).drop (i + 1) = rest.take (origStart - (i + 1)) ∧
    (P.take j).drop i = ([g0] ++ rest.take (origStart - (i + 1))) ++
      (rest.drop (origStart - (i + 1))).take (j - origStart) := by
  have hds : P.drop (i + 1) = rest := drop_succ_of_drop_cons hdrop
  constructor
  · rw [List.drop_take, hds]
  · rw [List.drop_take, hdrop]
    have hjm : j - i = (origStart - (i + 1) + (j - origStart)) + 1 := by omega
    rw [hjm, List.take_succ_cons, List.take_add]
    simp only [List.singleton_append, List.cons_append, List.nil_append]

def checkPortalSite (P : Program) (i j origStart : Nat) (mc0 mc1 : List Correction)
    (b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 : Wire) (ts : List (Wire × Wire × Wire)) : Bool :=
  let Q := portalOrig b0 b1 a1 aP bP aL bL cL allz f3 L u0 ts
  (i < origStart) && (origStart ≤ j) && (3 ≤ ts.length) &&
  match P.drop i with
  | [] => false
  | g0 :: rest =>
    instrEqB g0 (.measureX tmp2 mc0 mc1) &&
    match takeSplit (origStart - (i + 1)) rest with
    | (preRest, afterPre) =>
      (preRest.length == origStart - (i + 1)) &&
      match takeSplit (j - origStart) afterPre with
      | (qSlice, _) =>
        progEqB qSlice Q &&
        nodupNatB (b0 :: b1 :: a1 :: aP :: bP :: aL :: bL :: cL :: allz :: f3 :: L :: u0 :: tmp2 :: tripleWires ts) &&
        noWrite tmp2 preRest

def applyPortalSite (P : Program) (i j origStart : Nat) (mc0 mc1 : List Correction)
    (b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 : Wire) (ts : List (Wire × Wire × Wire)) : Program :=
  let preRest := (P.take origStart).drop (i + 1)
  replaceSlice i j (([.measureX tmp2 mc0 mc1] ++ preRest) ++ portalSuper b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 ts) P

theorem portal_refP_of_check {P : Program} {i j origStart : Nat} {mc0 mc1 : List Correction}
    {b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 : Wire} {ts : List (Wire × Wire × Wire)}
    (h : checkPortalSite P i j origStart mc0 mc1 b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 ts = true) :
    RefP (applyPortalSite P i j origStart mc0 mc1 b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 ts) P ts.length := by
  unfold checkPortalSite at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hi, hoj⟩, hts⟩, hrest⟩
  cases hdrop : P.drop i with
  | nil => rw [hdrop] at hrest; simp at hrest
  | cons g0 rest =>
    rw [hdrop] at hrest; simp only [takeSplit_eq, Bool.and_eq_true, beq_iff_eq] at hrest
    rcases hrest with ⟨hg0, hplen, ⟨⟨hQ, hnd⟩, hnw⟩⟩
    obtain ⟨hpreEq, hmid⟩ := slice_split2 hi hoj hdrop hplen
    rw [instrEqB_eq hg0, progEqB_eq hQ, ← hpreEq] at hmid
    rw [← hpreEq] at hnw
    exact replaceSlice_refP (by omega) hmid
      (portal_slice_refP b0 b1 a1 aP bP aL bL cL allz f3 L u0 tmp2 ts _ mc0 mc1 hts
        (nodupNatB_nodup hnd) hnw)

def checkFix2PreSite (P : Program) (i j origStart : Nat) (mc0 mc1 : List Correction)
    (isOldGlue : Bool) (a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp : Wire)
    (ts : List (Wire × Wire × Wire)) : Bool :=
  let Q := fix2Orig isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L ts
  (i < origStart) && (origStart ≤ j) && (6 ≤ ts.length) &&
  match P.drop i with
  | [] => false
  | g0 :: rest =>
    instrEqB g0 (.measureX tmp mc0 mc1) &&
    match takeSplit (origStart - (i + 1)) rest with
    | (preRest, afterPre) =>
      (preRest.length == origStart - (i + 1)) &&
      match takeSplit (j - origStart) afterPre with
      | (qSlice, _) =>
        progEqB qSlice Q &&
        nodupNatB (a0 :: b0 :: aP :: bP :: aL :: bL :: c0 :: c1 :: cL :: far :: side :: sw0 :: L :: tmp :: tripleWires ts) &&
        noWrite tmp preRest

def applyFix2PreSite (P : Program) (i j origStart : Nat) (mc0 mc1 : List Correction)
    (a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp : Wire)
    (ts : List (Wire × Wire × Wire)) : Program :=
  let preRest := (P.take origStart).drop (i + 1)
  replaceSlice i j (([.measureX tmp mc0 mc1] ++ preRest) ++ fix2Super a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp ts) P

theorem fix2_pre_refP_of_check {P : Program} {i j origStart : Nat} {mc0 mc1 : List Correction}
    {isOldGlue : Bool} {a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp : Wire}
    {ts : List (Wire × Wire × Wire)}
    (h : checkFix2PreSite P i j origStart mc0 mc1 isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp ts = true) :
    RefP (applyFix2PreSite P i j origStart mc0 mc1 a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp ts) P
      (if isOldGlue then ts.length + 1 else ts.length) := by
  unfold checkFix2PreSite at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hi, hoj⟩, hts⟩, hrest⟩
  cases hdrop : P.drop i with
  | nil => rw [hdrop] at hrest; simp at hrest
  | cons g0 rest =>
    rw [hdrop] at hrest; simp only [takeSplit_eq, Bool.and_eq_true, beq_iff_eq] at hrest
    rcases hrest with ⟨hg0, hplen, ⟨⟨hQ, hnd⟩, hnw⟩⟩
    obtain ⟨hpreEq, hmid⟩ := slice_split2 hi hoj hdrop hplen
    rw [instrEqB_eq hg0, progEqB_eq hQ, ← hpreEq] at hmid
    rw [← hpreEq] at hnw
    exact replaceSlice_refP (by omega) hmid
      (fix2_pre_slice_refP isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp ts _ mc0 mc1 hts
        (nodupNatB_nodup hnd) hnw)

def checkFix2PostSite (P : Program) (i origEnd k1 k2 : Nat) (isOldGlue : Bool)
    (a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp p q : Wire)
    (ts : List (Wire × Wire × Wire)) : Bool :=
  let Q := fix2Orig isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L ts
  (i ≤ origEnd) && (origEnd ≤ k1) && (k1 < k2) && (6 ≤ ts.length) &&
  match takeSplit (origEnd - i) (P.drop i) with
  | (qSlice, r1) =>
    (qSlice.length == origEnd - i) &&
    match takeSplit (k1 - origEnd) r1 with
    | (preCp, r2) =>
      (preCp.length == k1 - origEnd) &&
      match r2 with
      | [] => false
      | g1 :: r3 =>
        match takeSplit (k2 - (k1 + 1)) r3 with
        | (midCp, r4) =>
          (midCp.length == k2 - (k1 + 1)) &&
          match r4 with
          | [] => false
          | g2 :: _ =>
            progEqB qSlice Q &&
            instrEqB g1 (.CCX p q tmp) &&
            instrEqB g2 (.measureX tmp [] [.CZ p q]) &&
            nodupNatB (a0 :: b0 :: aP :: bP :: aL :: bL :: c0 :: c1 :: cL :: far :: side :: sw0 :: L :: tmp :: tripleWires ts) &&
            (p != tmp) && (q != tmp) &&
            noWrite tmp Q && noWrite tmp preCp &&
            noWrite p midCp && noWrite q midCp && noWrite tmp midCp

def applyFix2PostSite (P : Program) (i origEnd k1 k2 : Nat)
    (a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp p q : Wire)
    (ts : List (Wire × Wire × Wire)) : Program :=
  let preCp := (P.take k1).drop origEnd
  let midCp := (P.take k2).drop (k1 + 1)
  let post := preCp ++ [.CCX p q tmp] ++ midCp ++ [.measureX tmp [] [.CZ p q]]
  replaceSlice i (k2 + 1) (fix2Super a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp ts ++ post) P

theorem fix2_post_refP_of_check {P : Program} {i origEnd k1 k2 : Nat} {isOldGlue : Bool}
    {a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp p q : Wire}
    {ts : List (Wire × Wire × Wire)}
    (h : checkFix2PostSite P i origEnd k1 k2 isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp p q ts = true) :
    RefP (applyFix2PostSite P i origEnd k1 k2 a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp p q ts) P
      (if isOldGlue then ts.length + 1 else ts.length) := by
  unfold checkFix2PostSite at h
  simp only [takeSplit_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, hts⟩, hqLen, hpreLen, hr2⟩
  have hDropOe : P.drop origEnd = (P.drop i).drop (origEnd - i) := by
    rw [List.drop_drop]; congr 1; omega
  have hDropK1 : P.drop k1 = ((P.drop i).drop (origEnd - i)).drop (k1 - origEnd) := by
    rw [List.drop_drop, List.drop_drop]; congr 1; omega
  cases h2c : ((P.drop i).drop (origEnd - i)).drop (k1 - origEnd) with
  | nil => rw [h2c] at hr2; simp at hr2
  | cons g1 r3 =>
    rw [h2c] at hr2; dsimp only at hr2
    simp only [Bool.and_eq_true, beq_iff_eq] at hr2
    rcases hr2 with ⟨hmidLen, hr4⟩
    cases h4c : r3.drop (k2 - (k1 + 1)) with
    | nil => rw [h4c] at hr4; dsimp only at hr4; simp at hr4
    | cons g2 r5 =>
      rw [h4c] at hr4; dsimp only at hr4
      simp only [Bool.and_eq_true, bne_iff_ne] at hr4
      rcases hr4 with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hQ, hg1⟩, hg2⟩, hnd⟩, hpt⟩, hqt⟩, hnwQ⟩, hnwPre⟩, hnwp⟩, hnwq⟩, hnwt⟩
      have hpreEq : (P.take k1).drop origEnd = ((P.drop i).drop (origEnd - i)).take (k1 - origEnd) := by
        rw [List.drop_take, hDropOe]
      have hDropK1s : P.drop (k1 + 1) = r3 := by
        rw [← List.drop_drop, hDropK1, h2c]; rfl
      have hmidEq : (P.take k2).drop (k1 + 1) = r3.take (k2 - (k1 + 1)) := by
        rw [List.drop_take, hDropK1s]
      have hSlice : (P.take (k2 + 1)).drop i =
          fix2Orig isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L ts ++
            ((P.take k1).drop origEnd ++ [.CCX p q tmp] ++ (P.take k2).drop (k1 + 1) ++ [.measureX tmp [] [.CZ p q]]) := by
        rw [List.drop_take, hpreEq, hmidEq, ← progEqB_eq hQ, ← instrEqB_eq hg1, ← instrEqB_eq hg2]
        have hsum : k2 + 1 - i = (origEnd - i) + ((k1 - origEnd) + (1 + ((k2 - (k1 + 1)) + 1))) := by omega
        rw [hsum, List.take_add, List.take_add, h2c]
        change _ = _ ++ ((_ ++ [g1]) ++ r3.take (k2 - (k1 + 1)) ++ [g2])
        rw [show 1 + (k2 - (k1 + 1) + 1) = (k2 - (k1 + 1) + 1) + 1 by omega, List.take_succ_cons,
            List.take_add, h4c, List.take_succ_cons, List.take_zero]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      rw [← hpreEq] at hnwPre
      rw [← hmidEq] at hnwp hnwq hnwt
      exact replaceSlice_refP (by omega) hSlice
        (fix2_slice_refP isOldGlue a0 b0 aP bP aL bL c0 c1 cL far side sw0 L tmp p q ts _ _ hts
          (nodupNatB_nodup hnd) ⟨hpt, hqt⟩ hnwQ hnwPre ⟨hnwp, hnwq, hnwt⟩)

private def inRange (lo hi w : Wire) : Bool := lo ≤ w && w ≤ hi

private def inRevNoWrite (aLo aHi L b0 c0 aL w : Wire) : Bool :=
  (aLo ≤ w && w ≤ aHi) || w == L || w == b0 || w == c0 || w == aL

private def corrRevMidOk (bLo bHi : Wire) : Correction → Bool
  | .Z z => !inRange bLo bHi z
  | .CZ x y => !inRange bLo bHi x && !inRange bLo bHi y

private def instrRevMidOk (bLo bHi aLo aHi L b0 c0 aL : Wire) : Instr → Bool
  | .X t => !inRange bLo bHi t && !inRevNoWrite aLo aHi L b0 c0 aL t
  | .CX c t => !inRange bLo bHi c && !inRange bLo bHi t && !inRevNoWrite aLo aHi L b0 c0 aL t
  | .CCX a b t => !inRange bLo bHi a && !inRange bLo bHi b && !inRange bLo bHi t && !inRevNoWrite aLo aHi L b0 c0 aL t
  | .measureX t c0s c1s =>
      !inRange bLo bHi t && !inRevNoWrite aLo aHi L b0 c0 aL t &&
      c0s.all (corrRevMidOk bLo bHi) && c1s.all (corrRevMidOk bLo bHi)

private theorem corrHas_false_of_revMidOk {bLo bHi w : Wire} (hw : inRange bLo bHi w = true) :
    ∀ {cs : List Correction}, cs.all (corrRevMidOk bLo bHi) = true → corrHas w cs = false
  | [], _ => rfl
  | .Z z :: cs, h => by
      simp only [List.all_cons, corrRevMidOk, Bool.and_eq_true, Bool.not_eq_true'] at h
      have hne : (z == w) = false := by
        cases he : (z == w)
        · rfl
        · rw [beq_iff_eq.mp he] at h; rw [hw] at h; exact absurd h.1 (by decide)
      simp [corrHas, hne, corrHas_false_of_revMidOk hw h.2]
  | .CZ x y :: cs, h => by
      simp only [List.all_cons, corrRevMidOk, Bool.and_eq_true, Bool.not_eq_true'] at h
      have hnx : (x == w) = false := by
        cases he : (x == w); · rfl
        · rw [beq_iff_eq.mp he] at h; rw [hw] at h; exact absurd h.1.1 (by decide)
      have hny : (y == w) = false := by
        cases he : (y == w); · rfl
        · rw [beq_iff_eq.mp he] at h; rw [hw] at h; exact absurd h.1.2 (by decide)
      simp [corrHas, hnx, hny, corrHas_false_of_revMidOk hw h.2]

private theorem avoids_of_revMidOk {bLo bHi aLo aHi L b0 c0 aL w : Wire} {sMid : Program}
    (hall : sMid.all (instrRevMidOk bLo bHi aLo aHi L b0 c0 aL) = true)
    (hw : inRange bLo bHi w = true) : avoids w sMid = true := by
  refine List.all_eq_true.mpr (fun i hi => ?_)
  have h1 := List.all_eq_true.mp hall i hi
  have hne : ∀ u, (!inRange bLo bHi u) = true → (u == w) = false := by
    intro u hu; cases he : (u == w); · rfl
    · rw [beq_iff_eq.mp he] at hu; rw [hw] at hu; cases hu
  cases i with
  | X t =>
      simp only [instrRevMidOk, Bool.and_eq_true] at h1
      simp [instrHas, hne t h1.1]
  | CX c t =>
      simp only [instrRevMidOk, Bool.and_eq_true] at h1
      simp [instrHas, hne c h1.1.1, hne t h1.1.2]
  | CCX a b t =>
      simp only [instrRevMidOk, Bool.and_eq_true] at h1
      simp [instrHas, hne a h1.1.1.1, hne b h1.1.1.2, hne t h1.1.2]
  | measureX t c0s c1s =>
      simp only [instrRevMidOk, Bool.and_eq_true] at h1
      simp [instrHas, hne t h1.1.1.1, corrHas_false_of_revMidOk hw h1.1.2, corrHas_false_of_revMidOk hw h1.2]

private theorem noWrite_of_revMidOk {bLo bHi aLo aHi L b0 c0 aL w : Wire} {sMid : Program}
    (hall : sMid.all (instrRevMidOk bLo bHi aLo aHi L b0 c0 aL) = true)
    (hw : inRevNoWrite aLo aHi L b0 c0 aL w = true) : noWrite w sMid = true := by
  refine List.all_eq_true.mpr (fun i hi => ?_)
  have h1 := List.all_eq_true.mp hall i hi
  have hne : ∀ u, (!inRevNoWrite aLo aHi L b0 c0 aL u) = true → (u == w) = false := by
    intro u hu; cases he : (u == w); · rfl
    · rw [beq_iff_eq.mp he] at hu; rw [hw] at hu; cases hu
  cases i with
  | X t =>
      simp only [instrRevMidOk, Bool.and_eq_true] at h1
      simp [instrWrites, hne t h1.2]
  | CX c t =>
      simp only [instrRevMidOk, Bool.and_eq_true] at h1
      simp [instrWrites, hne t h1.2]
  | CCX a b t =>
      simp only [instrRevMidOk, Bool.and_eq_true] at h1
      simp [instrWrites, hne t h1.2]
  | measureX t c0s c1s =>
      simp only [instrRevMidOk, Bool.and_eq_true] at h1
      simp [instrWrites, hne t h1.1.1.2]

def checkRevSite (P : Program) (i j chStart lrStart : Nat) (hasLowOld : Bool)
    (a0 b0 aP bP aL bL L f4 c0 cL uEx : Wire) (ts : List (Wire × Wire × Wire)) : Bool :=
  let preLen := chStart - i
  let midLen := lrStart - chStart - 4
  let postLen := j - lrStart
  let sPreExp := seq2Inv hasLowOld b0 bP L f4 c0 cL uEx ts ++ [.X c0, .X aL]
  let sPostExp := [.X aL, .X c0] ++ lrInv a0 b0 aP bP aL bL L f4 c0 cL ts
  let bList := bWires ts ++ [bP, bL]
  let aList := a0 :: aP :: ts.map Prod.fst
  let bLo := bList.foldl min 100000
  let bHi := bList.foldl max 0
  let aLo := aList.foldl min 100000
  let aHi := aList.foldl max 0
  (i ≤ chStart) && (chStart + 4 ≤ lrStart) && (lrStart ≤ j) && (1 ≤ ts.length) &&
  match takeSplit (preLen + 2) (P.drop i) with
  | (sPre, r1) =>
    (sPre.length == preLen + 2) &&
    match takeSplit midLen r1 with
    | (sMid, r2) =>
      (sMid.length == midLen) &&
      match takeSplit (postLen + 2) r2 with
      | (sPost, _) =>
        progEqB sPre sPreExp &&
        progEqB sPost sPostExp &&
        nodupNatB (a0 :: b0 :: aP :: bP :: aL :: bL :: L :: f4 :: c0 :: cL :: uEx :: tripleWires ts) &&
        (c0 != aL) &&
        bList.all (inRange bLo bHi) &&
        aList.all (inRange aLo aHi) &&
        !inRange bLo bHi c0 && !inRange bLo bHi aL &&
        (c0 != L) && (c0 != b0) && !inRange aLo aHi c0 &&
        (aL != L) && (aL != b0) && !inRange aLo aHi aL &&
        sMid.all (instrRevMidOk bLo bHi aLo aHi L b0 c0 aL) &&
        let ch := [.X c0, .X aL] ++ sMid ++ [.X aL, .X c0]
        hasMxZero f4 ch &&
        (hasLowOld || hasCleanPair uEx ch)

def applyRevSite (P : Program) (i j chStart lrStart : Nat)
    (a0 b0 aP bP aL bL L f4 c0 cL uEx : Wire) (ts : List (Wire × Wire × Wire)) : Program :=
  let chainMid := (P.take (lrStart - 2)).drop (chStart + 2)
  let ch : Program := [.X c0, .X aL] ++ chainMid ++ [.X aL, .X c0]
  replaceSlice i j (revSuper a0 b0 aP bP aL bL L f4 c0 cL uEx ts ch) P

theorem rev_refP_of_check {P : Program} {i j chStart lrStart : Nat} {hasLowOld : Bool}
    {a0 b0 aP bP aL bL L f4 c0 cL uEx : Wire} {ts : List (Wire × Wire × Wire)}
    (h : checkRevSite P i j chStart lrStart hasLowOld a0 b0 aP bP aL bL L f4 c0 cL uEx ts = true) :
    RefP (applyRevSite P i j chStart lrStart a0 b0 aP bP aL bL L f4 c0 cL uEx ts) P ts.length := by
  unfold checkRevSite at h
  simp only [takeSplit_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
  rcases h with ⟨⟨⟨⟨h1, h2⟩, h3⟩, hts⟩, hpreLen, hmidLen,
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsPre, hsPost⟩, hnd⟩, hne⟩, hbAll⟩, haAll⟩, hbc0⟩, hbaL⟩, hcL⟩, hcb0⟩, hac0⟩, haL_L⟩, haL_b0⟩, haaL⟩, hmidOk⟩,
    ⟨hf4, huEx⟩⟩
  have hMidEq : (P.take (lrStart - 2)).drop (chStart + 2) =
      ((P.drop i).drop (chStart - i + 2)).take (lrStart - chStart - 4) := by
    rw [List.drop_take, List.drop_drop]
    have e1 : i + (chStart - i + 2) = chStart + 2 := by omega
    have e2 : lrStart - 2 - (chStart + 2) = lrStart - chStart - 4 := by omega
    rw [e1, e2]
  have hQ : (P.take j).drop i =
      revOrig hasLowOld a0 b0 aP bP aL bL L f4 c0 cL uEx ts
        ([.X c0, .X aL] ++ (P.take (lrStart - 2)).drop (chStart + 2) ++ [.X aL, .X c0]) := by
    rw [List.drop_take, hMidEq]
    have hsum : j - i = (chStart - i + 2) + ((lrStart - chStart - 4) + (j - lrStart + 2)) := by omega
    have hta1 := List.take_add (l := P.drop i) (i := chStart - i + 2) (j := (lrStart - chStart - 4) + (j - lrStart + 2))
    have hta2 := List.take_add (l := (P.drop i).drop (chStart - i + 2)) (i := lrStart - chStart - 4) (j := j - lrStart + 2)
    rw [hsum, hta1, hta2, progEqB_eq hsPre, progEqB_eq hsPost]
    unfold revOrig
    simp only [List.append_assoc]
  set sMid := ((P.drop i).drop (chStart - i + 2)).take (lrStart - chStart - 4)
  set ch := [.X c0, .X aL] ++ (P.take (lrStart - 2)).drop (chStart + 2) ++ [.X aL, .X c0]
  have hnwc : noWrite c0 ((P.take (lrStart - 2)).drop (chStart + 2)) = true := by
    rw [hMidEq]; exact noWrite_of_revMidOk hmidOk (by simp [inRevNoWrite])
  have hnwa : noWrite aL ((P.take (lrStart - 2)).drop (chStart + 2)) = true := by
    rw [hMidEq]; exact noWrite_of_revMidOk hmidOk (by simp [inRevNoWrite])
  have hav : (bWires ts ++ [bP, bL]).all (fun w => avoids w ch) = true := by
    refine List.all_eq_true.mpr (fun w hw => ?_)
    have hwr := List.all_eq_true.mp hbAll w hw
    have hnc0 : (c0 == w) = false := by
      cases he : (c0 == w)
      · rfl
      · rw [beq_iff_eq.mp he] at hbc0; rw [hwr] at hbc0; cases hbc0
    have hnaL : (aL == w) = false := by
      cases he : (aL == w)
      · rfl
      · rw [beq_iff_eq.mp he] at hbaL; rw [hwr] at hbaL; cases hbaL
    have hsm : avoids w sMid = true := avoids_of_revMidOk hmidOk hwr
    simp only [ch, hMidEq, avoids, List.all_append, List.all_cons, List.all_nil, instrHas, hnc0, hnaL, Bool.not_false, Bool.and_true]
    exact hsm
  have hnw : ([L, a0, b0, aP] ++ ts.map Prod.fst).all (fun w => noWrite w ch) = true := by
    refine List.all_eq_true.mpr (fun w hw => ?_)
    have hmem : w = L ∨ w = b0 ∨ w ∈ (a0 :: aP :: ts.map Prod.fst) := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with (rfl | rfl | rfl | rfl) | hts'
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hts')))
    have hnwW : inRevNoWrite ((a0 :: aP :: ts.map Prod.fst).foldl min 100000) ((a0 :: aP :: ts.map Prod.fst).foldl max 0) L b0 c0 aL w = true := by
      rcases hmem with rfl | rfl | ha
      · simp [inRevNoWrite]
      · simp [inRevNoWrite]
      · have har := List.all_eq_true.mp haAll w ha
        unfold inRange at har
        simp only [inRevNoWrite]; rw [har]; simp
    have hnc0 : (c0 == w) = false := by
      rcases hmem with rfl | rfl | ha
      · exact beq_false_of_ne hcL
      · exact beq_false_of_ne hcb0
      · have har := List.all_eq_true.mp haAll w ha
        cases he : (c0 == w)
        · rfl
        · rw [beq_iff_eq.mp he] at hac0; rw [har] at hac0; cases hac0
    have hnaL : (aL == w) = false := by
      rcases hmem with rfl | rfl | ha
      · exact beq_false_of_ne haL_L
      · exact beq_false_of_ne haL_b0
      · have har := List.all_eq_true.mp haAll w ha
        cases he : (aL == w)
        · rfl
        · rw [beq_iff_eq.mp he] at haaL; rw [har] at haaL; cases haaL
    have hsm : noWrite w sMid = true := noWrite_of_revMidOk hmidOk hnwW
    simp only [ch, hMidEq, noWrite, List.all_append, List.all_cons, List.all_nil, instrWrites, hnc0, hnaL, Bool.not_false, Bool.and_true]
    exact hsm
  have hf4' : hasMxZero f4 ch = true := by simpa only [ch, hMidEq] using hf4
  have huEx' : hasLowOld = false → hasCleanPair uEx ch = true := by
    intro hlo; rw [hlo, Bool.false_or] at huEx; simpa only [ch, hMidEq] using huEx
  exact replaceSlice_refP (by omega) hQ
    (rev_slice_refP hasLowOld a0 b0 aP bP aL bL L f4 c0 cL uEx ts _ hts (nodupNatB_nodup hnd) hne
      ⟨hnwc, hnwa⟩ hav hnw hf4' huEx')

theorem linkNew_split4_slice_refP (c s t out : Wire) (preA mid barrel postB : Program)
    (hnd : [c, s, t, out].Nodup)
    (hpass : hasAffinePass out false none preA = true)
    (hmid : noWrite out mid = true)
    (hbar : out ∉ wires barrel)
    (haff : hasAffineCleanPair out false none postB = true)
    (hphys : checkPhys (linkNewRev c s out) = true)
    (hwsub : checkWiresSub (linkNewRev c s out) (linkOldRev c s t out) = true) :
    RefP (linkNewRev c s out ++ (preA ++ (mid ++ (barrel ++ postB))))
         (linkOldRev c s t out ++ (preA ++ (mid ++ (barrel ++ postB)))) 1 := by
  set post : Program := preA ++ (mid ++ (barrel ++ postB))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro st hpc m
    have hpcOld : PhaseConst (linkOldRev c s t out) st := phaseConst_append_left hpc
    have hpcPost : PhaseConst post (run (linkOldRev c s t out) [] st) := phaseConst_append_right hpc []
    set s0 := run (linkOldRev c s t out) [] st
    have hpcM : PhaseConst (mid ++ (barrel ++ postB)) (run preA [] s0) := phaseConst_append_right hpcPost []
    have hpcBB : PhaseConst (barrel ++ postB) (run mid [] (run preA [] s0)) := phaseConst_append_right hpcM []
    have hpcB : PhaseConst postB (run barrel [] (run mid [] (run preA [] s0))) := phaseConst_append_right hpcBB []
    have hs1 : (run preA [] s0).basis out = s0.basis out :=
      run_basis_of_hasAffinePass false none (s0.basis out) (fun _ h => by cases h) hpass s0 [] (by simp)
    have hs2 : (run mid [] (run preA [] s0)).basis out = s0.basis out :=
      (run_preserves_of_noWrite hmid [] _).trans hs1
    have hs3 : (run barrel [] (run mid [] (run preA [] s0))).basis out = s0.basis out := by
      rw [run_preserves_outside barrel [] _ out hbar, hs2]
    have hout0 : s0.basis out = false :=
      zero_of_hasAffineCleanPair false none (s0.basis out) (fun _ h => by cases h) haff _ (by simp [hs3]) hpcB
    set m1 := m.take (measurementCount (linkNewRev c s out))
    set m2 := m.drop (measurementCount (linkNewRev c s out))
    refine ⟨List.replicate (measurementCount (linkOldRev c s t out)) false ++ m2, ?_⟩
    rw [run_append (linkNewRev c s out) post, run_append_replicate_false (linkOldRev c s t out) post m2 st,
        linkNew_sim hnd st hpcOld hout0 m1]
  · intro hq; rw [gatePhysical_append] at hq ⊢; exact ⟨gatePhysical_of_check hphys, hq.2⟩
  · change wires (linkNewRev c s out ++ post) ⊆ wires (linkOldRev c s t out ++ post)
    rw [wires_append (linkNewRev c s out) post, wires_append (linkOldRev c s t out) post]
    exact Finset.union_subset_union_left (wires_sub_of_check hwsub)
  · simp [linkNewRev, linkOldRev, toffoliCount]; omega
  · simp [linkNewRev, linkOldRev, measurementCount]
  · simp [linkNewRev, linkOldRev, gateSlots, instructionSlots]; omega

def checkLinkSplit4Site (P mid bef : Program) (jLink : Nat) (c s t out : Wire) : Bool :=
  match takeSplit jLink P with
  | (pref, rest) =>
    (pref.length == jLink) &&
    match takeSplit 4 rest with
    | (old4, after4) =>
      progEqB old4 (linkOldRev c s t out) &&
      nodupNatB [c, s, t, out] &&
      hasAffinePass out false none after4 &&
      noWrite out mid &&
      hasAffineCleanPair out false none bef &&
      checkPhys (linkNewRev c s out) &&
      checkWiresSub (linkNewRev c s out) (linkOldRev c s t out)

def applyLinkSite (P : Program) (jLink : Nat) (c s out : Wire) : Program :=
  replaceSlice jLink (jLink + 4) (linkNewRev c s out) P

theorem link_split4_refP_of_check {P mid barrel bef : Program} {jLink : Nat} {c s t out : Wire}
    (h : checkLinkSplit4Site P mid bef jLink c s t out = true)
    (hbar : out ∉ wires barrel) :
    RefP (applyLinkSite P jLink c s out ++ (mid ++ (barrel ++ bef)))
         (P ++ (mid ++ (barrel ++ bef))) 1 := by
  unfold checkLinkSplit4Site at h
  simp only [takeSplit_eq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨hplen, ⟨⟨⟨⟨⟨⟨hOld, hnd⟩, hpass⟩, hmid⟩, haff⟩, hphys⟩, hwsub⟩⟩
  have hDrop4 : (P.drop jLink).drop 4 = P.drop (jLink + 4) := by rw [List.drop_drop]
  rw [hDrop4] at hpass
  have hSub : (P.take (jLink + 4)).drop jLink = linkOldRev c s t out := by
    rw [List.drop_take, show jLink + 4 - jLink = 4 by omega, progEqB_eq hOld]
  have hP : P = P.take jLink ++ linkOldRev c s t out ++ P.drop (jLink + 4) := by
    rw [← hSub]; exact list_split_ij jLink (jLink + 4) (by omega) P
  have hL : applyLinkSite P jLink c s out = P.take jLink ++ linkNewRev c s out ++ P.drop (jLink + 4) := rfl
  have hS := linkNew_split4_slice_refP c s t out (P.drop (jLink + 4)) mid barrel bef (nodupNatB_nodup hnd) hpass hmid hbar haff hphys hwsub
  have h1 : P ++ (mid ++ (barrel ++ bef)) =
      P.take jLink ++ (linkOldRev c s t out ++ (P.drop (jLink + 4) ++ (mid ++ (barrel ++ bef)))) := by
    conv_lhs => rw [hP]
    simp only [List.append_assoc]
  have h2 : applyLinkSite P jLink c s out ++ (mid ++ (barrel ++ bef)) =
      P.take jLink ++ (linkNewRev c s out ++ (P.drop (jLink + 4) ++ (mid ++ (barrel ++ bef)))) := by
    rw [hL]; simp only [List.append_assoc]
  rw [h1, h2]
  exact RefP.appL (P.take jLink) hS

/-! ## Section 2: `NO-OB5.sig` Mid-Slice Definitions (`~0.1s` each in kernel!) -/

def shortBefMid (s : Nat) : List GateMirror.Gate :=
  let h := Shadow7.sbP s
  (DeadScan.fix0M s h).drop 50 ++ Partial.leaveFix1 s h ++
  (Shadow7.fix2P s h).take 29 ++ Clean1556.newMid s h ++ Clean1556.postMidCut s

def wideBefMid (s : Nat) : List GateMirror.Gate :=
  let h := Shadow20.sbP20 s
  [.pop (s + 35) (h + 807) (s + h + 57)] ++
  (Shadow20.fix0P20 s h).drop 67 ++ Shadow20.leaveFix1_20 s ++
  Shadow20.WideSelectorNormalized.fix2 s h

def end15BefMid (s : Nat) : List GateMirror.Gate :=
  let h := Shadow15End.sb15E s
  [.pop (s + 30) (h + 802) (s + h + 47)] ++ Shadow15End.headA1_15E s

def end15BefMidSuf (s : Nat) : List GateMirror.Gate :=
  let h := Shadow15End.sb15E s
  [.pop (s + 30) (h + 802) (s + h + 47)] ++ Shadow15End.headA1_15E s ++
  [.cx (h + 1578) 1559] ++ Shadow15End.headC0_15E s ++
  [.make (Partial.tagsP.getD 0 0) (Shadow15End.a015E s - 1 + 0) (Shadow15End.e015E s + 6),
   .cx (Shadow15End.e015E s + 6) (Shadow15End.a015E s - 1 + 0)] ++
  Shadow15End.headC1_15EPre s ++ Shadow15End.leaveAdjustCore15EShort s

def e5BefMidSuf : List GateMirror.Gate :=
  Shadow10End_h31.fix2E5 Shadow10End_h31.sE5 Shadow10End_h31.hE5 ++
  Shadow10End_h31.leaveFix3E5 Shadow10End_h31.hE5 ++
  Shadow10End_h31.leaveFix4E5 Shadow10End_h31.sE5 ++
  Shadow10End_h31.leaveFix5MoveE5 ++ Shadow10End_h31.leaveAdjustE5

def shortAftMidSuf (s : Nat) : List GateMirror.Gate :=
  DeadJoin.lowRest7 s ++ DeadJoin.storeHead7 s ++ [.cx (DeadJoin.topW7 s) 1559] ++
  DeadJoin.chainHead7 s ++ DeadJoin.linkNew7 s ++ DeadJoin.chainTail7 s ++
  [.cx (DeadJoin.topW7 s) 1559] ++ DeadJoin.afterPost7S s

def aft150MidSuf : List GateMirror.Gate :=
  let top := Shadow7.a0P 150 + Shadow20.lows150 - 2
  Shadow20.lowRest150_pub ++ Shadow20.storeHead150 ++ [.cx top 1559] ++
  Shadow20.chainMid150S ++ [.cx top 1559] ++ Shadow20.tailE1_150S

def wideAftMidSuf (s : Nat) : List GateMirror.Gate :=
  let top := Shadow20.a0P20 s + Shadow20.lowsP20 s - 2
  Shadow20.lowRest20_pub s ++ Shadow20.storeHead20 s ++ [.cx top 1559] ++
  Shadow20.WideSelectorNormalized.chainMidS s ++ [.cx top 1559] ++ Shadow20.tailE1_20S s

def end15AftMidSuf (s : Nat) : List GateMirror.Gate :=
  let top := Shadow15End.a015E s + Shadow15End.lows15E s - 2
  Shadow15End.lowRest15E s ++ Shadow15End.storeHead15E s ++ [.cx top 1559] ++
  Shadow15End.chainMid15E s ++ [.cx top 1559] ++ Shadow15End.tailE1_15E s

def end15AftPre (s : Nat) : List GateMirror.Gate :=
  Shadow15End.tailD0_15E s ++ Shadow15End.tailD1_15ESel s ++ [.cx (Shadow15End.e015E s + 4) 1559]

def e4AftMidSuf : List GateMirror.Gate :=
  let top := Shadow15End.a015E 425 + Shadow15End.E4_h31.lowsE4 - 2
  Shadow15End.E4_h31.lowRestE4 ++ Shadow15End.E4_h31.storeHeadE4 ++ [.cx top 1559] ++
  Shadow15End.E4_h31.chainMidE4 ++ [.cx top 1559] ++ Shadow15End.E4_h31.tailE1_E4

def e4AftPre : List GateMirror.Gate :=
  Shadow15End.E4_h31.tailD0_E4 ++ Shadow15End.E4_h31.tailD1_E4Sel ++ [.cx (Shadow15End.e015E 425 + 4) 1559]

def e5AftMidSuf : List GateMirror.Gate :=
  Shadow10End_h31.leaveLowStoreE5 ++ Shadow10End_h31.leaveStoreMappedE5 ++
  Shadow10End_h31.leaveLowCloseE5 ++ Shadow10End_h31.leaveCloseE5

def e5AftPre : List GateMirror.Gate :=
  Shadow10End_h31.fix8E5 ++ Shadow10End_h31.glueG3E5 ++
  (Shadow10End_h31.keptE5 ++ StairPacket.Partial.wordGM Shadow10End_h31.scrBE5 Shadow10End_h31.columnsE5) ++
  Shadow10End_h31.fix10E5 ++ Shadow10End_h31.leaveFix11E5 Shadow10End_h31.sE5 Shadow10End_h31.hE5 ++
  Shadow10End_h31.leaveFix12E5 Shadow10End_h31.sE5

/-! ## Section 3: All 2 Portals + 24 Forward + 24 Reverse + 1 `newMidE5` Zero-Barrel Pieces! -/

def zb_portalC45 : Program := readoutSwapAt 219 263 (Shadow20.MixedFredCut425.portalC 45)
def zb_portalCM450 : Program := portalCM450_S

def opt_portalC45 : Program := applyPortalSite zb_portalC45 103 265 136 [] [.CZ 1571 318] 1027 1028 303 317 1042 318 1043 1570 1571 1803 1804 1556 1572 [(304, 1029, 1557), (305, 1030, 1558), (306, 1031, 1559), (307, 1032, 1560), (308, 1033, 1561), (309, 1034, 1562), (310, 1035, 1563), (311, 1036, 1564), (312, 1037, 1565), (313, 1038, 1566), (314, 1039, 1567), (315, 1040, 1568), (316, 1041, 1569)]
theorem ok_portalC45 : checkPortalSite zb_portalC45 103 265 136 [] [.CZ 1571 318] 1027 1028 303 317 1042 318 1043 1570 1571 1803 1804 1556 1572 [(304, 1029, 1557), (305, 1030, 1558), (306, 1031, 1559), (307, 1032, 1560), (308, 1033, 1561), (309, 1034, 1562), (310, 1035, 1563), (311, 1036, 1564), (312, 1037, 1565), (313, 1038, 1566), (314, 1039, 1567), (315, 1040, 1568), (316, 1041, 1569)] = true := by decide +kernel
theorem ref_portalC45 : RefP opt_portalC45 zb_portalC45 13 := portal_refP_of_check ok_portalC45

def opt_portalCM450 : Program := applyPortalSite zb_portalCM450 147 379 194 [] [.CZ 1578 528] 825 826 506 527 847 528 848 1577 1578 1601 1602 1556 1579 [(507, 827, 1557), (508, 828, 1558), (509, 829, 1559), (510, 830, 1560), (511, 831, 1561), (512, 832, 1562), (513, 833, 1563), (514, 834, 1564), (515, 835, 1565), (516, 836, 1566), (517, 837, 1567), (518, 838, 1568), (519, 839, 1569), (520, 840, 1570), (521, 841, 1571), (522, 842, 1572), (523, 843, 1573), (524, 844, 1574), (525, 845, 1575), (526, 846, 1576)]
theorem ok_portalCM450 : checkPortalSite zb_portalCM450 147 379 194 [] [.CZ 1578 528] 825 826 506 527 847 528 848 1577 1578 1601 1602 1556 1579 [(507, 827, 1557), (508, 828, 1558), (509, 829, 1559), (510, 830, 1560), (511, 831, 1561), (512, 832, 1562), (513, 833, 1563), (514, 834, 1564), (515, 835, 1565), (516, 836, 1566), (517, 837, 1567), (518, 838, 1568), (519, 839, 1569), (520, 840, 1570), (521, 841, 1571), (522, 842, 1572), (523, 843, 1573), (524, 844, 1574), (525, 845, 1575), (526, 846, 1576)] = true := by decide +kernel
theorem ref_portalCM450 : RefP opt_portalCM450 zb_portalCM450 20 := portal_refP_of_check ok_portalCM450

def zb_fwd_short_45 : Program := readoutSwapAt (169 - 54) (210 - 54) (GateMirror.forward (shortBefMid 45))
def zb_fwd_short_60 : Program := readoutSwapAt (169 - 54) (210 - 54) (GateMirror.forward (shortBefMid 60))
def zb_fwd_short_75 : Program := readoutSwapAt (169 - 54) (210 - 54) (GateMirror.forward (shortBefMid 75))
def zb_fwd_short_90 : Program := readoutSwapAt (169 - 54) (210 - 54) (GateMirror.forward (shortBefMid 90))
def zb_fwd_short_105 : Program := readoutSwapAt (169 - 54) (210 - 54) (GateMirror.forward (shortBefMid 105))
def zb_fwd_short_120 : Program := readoutSwapAt (169 - 54) (210 - 54) (GateMirror.forward (shortBefMid 120))
def zb_fwd_short_135 : Program := readoutSwapAt (169 - 54) (210 - 54) (GateMirror.forward (shortBefMid 135))
def zb_fwd_short_150 : Program := readoutSwapAt (169 - 54) (210 - 54) (GateMirror.forward (shortBefMid 150))
def zb_fwd_wide_165 : Program := readoutSwapAt (219 - 70) (275 - 70) (GateMirror.forward (wideBefMid 165))
def zb_fwd_wide_185 : Program := readoutSwapAt (219 - 70) (275 - 70) (GateMirror.forward (wideBefMid 185))
def zb_fwd_wide_205 : Program := readoutSwapAt (219 - 70) (275 - 70) (GateMirror.forward (wideBefMid 205))
def zb_fwd_wide_225 : Program := readoutSwapAt (219 - 70) (275 - 70) (GateMirror.forward (wideBefMid 225))
def zb_fwd_wide_245 : Program := readoutSwapAt (219 - 70) (275 - 70) (GateMirror.forward (wideBefMid 245))
def zb_fwd_wide_265 : Program := readoutSwapAt (219 - 70) (275 - 70) (GateMirror.forward (wideBefMid 265))
def zb_fwd_wide_285 : Program := readoutSwapAt (219 - 70) (275 - 70) (GateMirror.forward (wideBefMid 285))
def zb_fwd_wide_305 : Program := readoutSwapAt (219 - 70) (275 - 70) (GateMirror.forward (wideBefMid 305))
def zb_fwd_wide_325 : Program := readoutSwapAt (219 - 70) (275 - 70) (GateMirror.forward (wideBefMid 325))
def zb_fwd_wide_345 : Program := readoutSwapAt (219 - 70) (275 - 70) (GateMirror.forward (wideBefMid 345))
def zb_fwd_end15_365 : Program := readoutSwapAt (169 - 55) (210 - 55) (GateMirror.forward (end15BefMid 365))
def zb_fwd_end15_380 : Program := readoutSwapAt (169 - 55) (210 - 55) (GateMirror.forward (end15BefMid 380))
def zb_fwd_end15_395 : Program := readoutSwapAt (169 - 55) (210 - 55) (GateMirror.forward (end15BefMid 395))
def zb_fwd_end15_410 : Program := readoutSwapAt (169 - 55) (210 - 55) (GateMirror.forward (end15BefMid 410))
def zb_fwd_end15_425 : Program := readoutSwapAt (169 - 55) (210 - 55) (GateMirror.forward (end15BefMid 425))
def zb_fwd_e5 : Program := readoutSwapAt (114 - 60) (140 - 60) (GateMirror.forward e5BefMidSuf)

def opt_fwd_short_45 : Program := applyFix2PreSite zb_fwd_short_45 1 159 35 [] [.CZ 75 1028] 302 1012 315 1025 316 1026 1557 1558 1571 1803 1804 1089 1556 318 [(303, 1013, 1559), (304, 1014, 1560), (305, 1015, 1561), (306, 1016, 1562), (307, 1017, 1563), (308, 1018, 1564), (309, 1019, 1565), (310, 1020, 1566), (311, 1021, 1567), (312, 1022, 1568), (313, 1023, 1569), (314, 1024, 1570)]
theorem ok_fwd_short_45 : checkFix2PreSite zb_fwd_short_45 1 159 35 [] [.CZ 75 1028] false 302 1012 315 1025 316 1026 1557 1558 1571 1803 1804 1089 1556 318 [(303, 1013, 1559), (304, 1014, 1560), (305, 1015, 1561), (306, 1016, 1562), (307, 1017, 1563), (308, 1018, 1564), (309, 1019, 1565), (310, 1020, 1566), (311, 1021, 1567), (312, 1022, 1568), (313, 1023, 1569), (314, 1024, 1570)] = true := by decide +kernel
theorem ref_fwd_short_45 : RefP opt_fwd_short_45 zb_fwd_short_45 12 := fix2_pre_refP_of_check ok_fwd_short_45

def opt_fwd_short_60 : Program := applyFix2PreSite zb_fwd_short_60 1 159 35 [] [.CZ 90 1020] 309 1004 322 1017 323 1018 1557 1558 1571 1795 1796 1104 1556 325 [(310, 1005, 1559), (311, 1006, 1560), (312, 1007, 1561), (313, 1008, 1562), (314, 1009, 1563), (315, 1010, 1564), (316, 1011, 1565), (317, 1012, 1566), (318, 1013, 1567), (319, 1014, 1568), (320, 1015, 1569), (321, 1016, 1570)]
theorem ok_fwd_short_60 : checkFix2PreSite zb_fwd_short_60 1 159 35 [] [.CZ 90 1020] false 309 1004 322 1017 323 1018 1557 1558 1571 1795 1796 1104 1556 325 [(310, 1005, 1559), (311, 1006, 1560), (312, 1007, 1561), (313, 1008, 1562), (314, 1009, 1563), (315, 1010, 1564), (316, 1011, 1565), (317, 1012, 1566), (318, 1013, 1567), (319, 1014, 1568), (320, 1015, 1569), (321, 1016, 1570)] = true := by decide +kernel
theorem ref_fwd_short_60 : RefP opt_fwd_short_60 zb_fwd_short_60 12 := fix2_pre_refP_of_check ok_fwd_short_60

def opt_fwd_short_75 : Program := applyFix2PreSite zb_fwd_short_75 1 159 35 [] [.CZ 105 1013] 317 997 330 1010 331 1011 1557 1558 1571 1788 1789 1119 1556 333 [(318, 998, 1559), (319, 999, 1560), (320, 1000, 1561), (321, 1001, 1562), (322, 1002, 1563), (323, 1003, 1564), (324, 1004, 1565), (325, 1005, 1566), (326, 1006, 1567), (327, 1007, 1568), (328, 1008, 1569), (329, 1009, 1570)]
theorem ok_fwd_short_75 : checkFix2PreSite zb_fwd_short_75 1 159 35 [] [.CZ 105 1013] false 317 997 330 1010 331 1011 1557 1558 1571 1788 1789 1119 1556 333 [(318, 998, 1559), (319, 999, 1560), (320, 1000, 1561), (321, 1001, 1562), (322, 1002, 1563), (323, 1003, 1564), (324, 1004, 1565), (325, 1005, 1566), (326, 1006, 1567), (327, 1007, 1568), (328, 1008, 1569), (329, 1009, 1570)] = true := by decide +kernel
theorem ref_fwd_short_75 : RefP opt_fwd_short_75 zb_fwd_short_75 12 := fix2_pre_refP_of_check ok_fwd_short_75

def opt_fwd_short_90 : Program := applyFix2PreSite zb_fwd_short_90 1 159 35 [] [.CZ 120 1005] 324 989 337 1002 338 1003 1557 1558 1571 1780 1781 1134 1556 340 [(325, 990, 1559), (326, 991, 1560), (327, 992, 1561), (328, 993, 1562), (329, 994, 1563), (330, 995, 1564), (331, 996, 1565), (332, 997, 1566), (333, 998, 1567), (334, 999, 1568), (335, 1000, 1569), (336, 1001, 1570)]
theorem ok_fwd_short_90 : checkFix2PreSite zb_fwd_short_90 1 159 35 [] [.CZ 120 1005] false 324 989 337 1002 338 1003 1557 1558 1571 1780 1781 1134 1556 340 [(325, 990, 1559), (326, 991, 1560), (327, 992, 1561), (328, 993, 1562), (329, 994, 1563), (330, 995, 1564), (331, 996, 1565), (332, 997, 1566), (333, 998, 1567), (334, 999, 1568), (335, 1000, 1569), (336, 1001, 1570)] = true := by decide +kernel
theorem ref_fwd_short_90 : RefP opt_fwd_short_90 zb_fwd_short_90 12 := fix2_pre_refP_of_check ok_fwd_short_90

def opt_fwd_short_105 : Program := applyFix2PreSite zb_fwd_short_105 1 159 35 [] [.CZ 135 998] 332 982 345 995 346 996 1557 1558 1571 1773 1774 1149 1556 348 [(333, 983, 1559), (334, 984, 1560), (335, 985, 1561), (336, 986, 1562), (337, 987, 1563), (338, 988, 1564), (339, 989, 1565), (340, 990, 1566), (341, 991, 1567), (342, 992, 1568), (343, 993, 1569), (344, 994, 1570)]
theorem ok_fwd_short_105 : checkFix2PreSite zb_fwd_short_105 1 159 35 [] [.CZ 135 998] false 332 982 345 995 346 996 1557 1558 1571 1773 1774 1149 1556 348 [(333, 983, 1559), (334, 984, 1560), (335, 985, 1561), (336, 986, 1562), (337, 987, 1563), (338, 988, 1564), (339, 989, 1565), (340, 990, 1566), (341, 991, 1567), (342, 992, 1568), (343, 993, 1569), (344, 994, 1570)] = true := by decide +kernel
theorem ref_fwd_short_105 : RefP opt_fwd_short_105 zb_fwd_short_105 12 := fix2_pre_refP_of_check ok_fwd_short_105

def opt_fwd_short_120 : Program := applyFix2PreSite zb_fwd_short_120 1 159 35 [] [.CZ 150 990] 339 974 352 987 353 988 1557 1558 1571 1765 1766 1164 1556 355 [(340, 975, 1559), (341, 976, 1560), (342, 977, 1561), (343, 978, 1562), (344, 979, 1563), (345, 980, 1564), (346, 981, 1565), (347, 982, 1566), (348, 983, 1567), (349, 984, 1568), (350, 985, 1569), (351, 986, 1570)]
theorem ok_fwd_short_120 : checkFix2PreSite zb_fwd_short_120 1 159 35 [] [.CZ 150 990] false 339 974 352 987 353 988 1557 1558 1571 1765 1766 1164 1556 355 [(340, 975, 1559), (341, 976, 1560), (342, 977, 1561), (343, 978, 1562), (344, 979, 1563), (345, 980, 1564), (346, 981, 1565), (347, 982, 1566), (348, 983, 1567), (349, 984, 1568), (350, 985, 1569), (351, 986, 1570)] = true := by decide +kernel
theorem ref_fwd_short_120 : RefP opt_fwd_short_120 zb_fwd_short_120 12 := fix2_pre_refP_of_check ok_fwd_short_120

def opt_fwd_short_135 : Program := applyFix2PreSite zb_fwd_short_135 1 159 35 [] [.CZ 165 983] 347 967 360 980 361 981 1557 1558 1571 1758 1759 1179 1556 363 [(348, 968, 1559), (349, 969, 1560), (350, 970, 1561), (351, 971, 1562), (352, 972, 1563), (353, 973, 1564), (354, 974, 1565), (355, 975, 1566), (356, 976, 1567), (357, 977, 1568), (358, 978, 1569), (359, 979, 1570)]
theorem ok_fwd_short_135 : checkFix2PreSite zb_fwd_short_135 1 159 35 [] [.CZ 165 983] false 347 967 360 980 361 981 1557 1558 1571 1758 1759 1179 1556 363 [(348, 968, 1559), (349, 969, 1560), (350, 970, 1561), (351, 971, 1562), (352, 972, 1563), (353, 973, 1564), (354, 974, 1565), (355, 975, 1566), (356, 976, 1567), (357, 977, 1568), (358, 978, 1569), (359, 979, 1570)] = true := by decide +kernel
theorem ref_fwd_short_135 : RefP opt_fwd_short_135 zb_fwd_short_135 12 := fix2_pre_refP_of_check ok_fwd_short_135

def opt_fwd_short_150 : Program := applyFix2PreSite zb_fwd_short_150 1 159 35 [] [.CZ 180 975] 354 959 367 972 368 973 1557 1558 1571 1750 1751 1194 1556 370 [(355, 960, 1559), (356, 961, 1560), (357, 962, 1561), (358, 963, 1562), (359, 964, 1563), (360, 965, 1564), (361, 966, 1565), (362, 967, 1566), (363, 968, 1567), (364, 969, 1568), (365, 970, 1569), (366, 971, 1570)]
theorem ok_fwd_short_150 : checkFix2PreSite zb_fwd_short_150 1 159 35 [] [.CZ 180 975] false 354 959 367 972 368 973 1557 1558 1571 1750 1751 1194 1556 370 [(355, 960, 1559), (356, 961, 1560), (357, 962, 1561), (358, 963, 1562), (359, 964, 1563), (360, 965, 1564), (361, 966, 1565), (362, 967, 1566), (363, 968, 1567), (364, 969, 1568), (365, 970, 1569), (366, 971, 1570)] = true := by decide +kernel
theorem ref_fwd_short_150 : RefP opt_fwd_short_150 zb_fwd_short_150 12 := fix2_pre_refP_of_check ok_fwd_short_150

def opt_fwd_wide_165 : Program := applyFix2PreSite zb_fwd_wide_165 0 208 44 [] [.CZ 200 970] 364 949 382 967 383 968 1557 1558 1576 1745 1746 1209 1556 385 [(365, 950, 1559), (366, 951, 1560), (367, 952, 1561), (368, 953, 1562), (369, 954, 1563), (370, 955, 1564), (371, 956, 1565), (372, 957, 1566), (373, 958, 1567), (374, 959, 1568), (375, 960, 1569), (376, 961, 1570), (377, 962, 1571), (378, 963, 1572), (379, 964, 1573), (380, 965, 1574), (381, 966, 1575)]
theorem ok_fwd_wide_165 : checkFix2PreSite zb_fwd_wide_165 0 208 44 [] [.CZ 200 970] false 364 949 382 967 383 968 1557 1558 1576 1745 1746 1209 1556 385 [(365, 950, 1559), (366, 951, 1560), (367, 952, 1561), (368, 953, 1562), (369, 954, 1563), (370, 955, 1564), (371, 956, 1565), (372, 957, 1566), (373, 958, 1567), (374, 959, 1568), (375, 960, 1569), (376, 961, 1570), (377, 962, 1571), (378, 963, 1572), (379, 964, 1573), (380, 965, 1574), (381, 966, 1575)] = true := by decide +kernel
theorem ref_fwd_wide_165 : RefP opt_fwd_wide_165 zb_fwd_wide_165 17 := fix2_pre_refP_of_check ok_fwd_wide_165

def opt_fwd_wide_185 : Program := applyFix2PreSite zb_fwd_wide_185 0 208 44 [] [.CZ 220 960] 374 939 392 957 393 958 1557 1558 1576 1735 1736 1229 1556 395 [(375, 940, 1559), (376, 941, 1560), (377, 942, 1561), (378, 943, 1562), (379, 944, 1563), (380, 945, 1564), (381, 946, 1565), (382, 947, 1566), (383, 948, 1567), (384, 949, 1568), (385, 950, 1569), (386, 951, 1570), (387, 952, 1571), (388, 953, 1572), (389, 954, 1573), (390, 955, 1574), (391, 956, 1575)]
theorem ok_fwd_wide_185 : checkFix2PreSite zb_fwd_wide_185 0 208 44 [] [.CZ 220 960] false 374 939 392 957 393 958 1557 1558 1576 1735 1736 1229 1556 395 [(375, 940, 1559), (376, 941, 1560), (377, 942, 1561), (378, 943, 1562), (379, 944, 1563), (380, 945, 1564), (381, 946, 1565), (382, 947, 1566), (383, 948, 1567), (384, 949, 1568), (385, 950, 1569), (386, 951, 1570), (387, 952, 1571), (388, 953, 1572), (389, 954, 1573), (390, 955, 1574), (391, 956, 1575)] = true := by decide +kernel
theorem ref_fwd_wide_185 : RefP opt_fwd_wide_185 zb_fwd_wide_185 17 := fix2_pre_refP_of_check ok_fwd_wide_185

def opt_fwd_wide_205 : Program := applyFix2PreSite zb_fwd_wide_205 0 208 44 [] [.CZ 240 950] 384 929 402 947 403 948 1557 1558 1576 1725 1726 1249 1556 405 [(385, 930, 1559), (386, 931, 1560), (387, 932, 1561), (388, 933, 1562), (389, 934, 1563), (390, 935, 1564), (391, 936, 1565), (392, 937, 1566), (393, 938, 1567), (394, 939, 1568), (395, 940, 1569), (396, 941, 1570), (397, 942, 1571), (398, 943, 1572), (399, 944, 1573), (400, 945, 1574), (401, 946, 1575)]
theorem ok_fwd_wide_205 : checkFix2PreSite zb_fwd_wide_205 0 208 44 [] [.CZ 240 950] false 384 929 402 947 403 948 1557 1558 1576 1725 1726 1249 1556 405 [(385, 930, 1559), (386, 931, 1560), (387, 932, 1561), (388, 933, 1562), (389, 934, 1563), (390, 935, 1564), (391, 936, 1565), (392, 937, 1566), (393, 938, 1567), (394, 939, 1568), (395, 940, 1569), (396, 941, 1570), (397, 942, 1571), (398, 943, 1572), (399, 944, 1573), (400, 945, 1574), (401, 946, 1575)] = true := by decide +kernel
theorem ref_fwd_wide_205 : RefP opt_fwd_wide_205 zb_fwd_wide_205 17 := fix2_pre_refP_of_check ok_fwd_wide_205

def opt_fwd_wide_225 : Program := applyFix2PreSite zb_fwd_wide_225 0 208 44 [] [.CZ 260 940] 394 919 412 937 413 938 1557 1558 1576 1715 1716 1269 1556 415 [(395, 920, 1559), (396, 921, 1560), (397, 922, 1561), (398, 923, 1562), (399, 924, 1563), (400, 925, 1564), (401, 926, 1565), (402, 927, 1566), (403, 928, 1567), (404, 929, 1568), (405, 930, 1569), (406, 931, 1570), (407, 932, 1571), (408, 933, 1572), (409, 934, 1573), (410, 935, 1574), (411, 936, 1575)]
theorem ok_fwd_wide_225 : checkFix2PreSite zb_fwd_wide_225 0 208 44 [] [.CZ 260 940] false 394 919 412 937 413 938 1557 1558 1576 1715 1716 1269 1556 415 [(395, 920, 1559), (396, 921, 1560), (397, 922, 1561), (398, 923, 1562), (399, 924, 1563), (400, 925, 1564), (401, 926, 1565), (402, 927, 1566), (403, 928, 1567), (404, 929, 1568), (405, 930, 1569), (406, 931, 1570), (407, 932, 1571), (408, 933, 1572), (409, 934, 1573), (410, 935, 1574), (411, 936, 1575)] = true := by decide +kernel
theorem ref_fwd_wide_225 : RefP opt_fwd_wide_225 zb_fwd_wide_225 17 := fix2_pre_refP_of_check ok_fwd_wide_225

def opt_fwd_wide_245 : Program := applyFix2PreSite zb_fwd_wide_245 0 208 44 [] [.CZ 280 930] 404 909 422 927 423 928 1557 1558 1576 1705 1706 1289 1556 425 [(405, 910, 1559), (406, 911, 1560), (407, 912, 1561), (408, 913, 1562), (409, 914, 1563), (410, 915, 1564), (411, 916, 1565), (412, 917, 1566), (413, 918, 1567), (414, 919, 1568), (415, 920, 1569), (416, 921, 1570), (417, 922, 1571), (418, 923, 1572), (419, 924, 1573), (420, 925, 1574), (421, 926, 1575)]
theorem ok_fwd_wide_245 : checkFix2PreSite zb_fwd_wide_245 0 208 44 [] [.CZ 280 930] false 404 909 422 927 423 928 1557 1558 1576 1705 1706 1289 1556 425 [(405, 910, 1559), (406, 911, 1560), (407, 912, 1561), (408, 913, 1562), (409, 914, 1563), (410, 915, 1564), (411, 916, 1565), (412, 917, 1566), (413, 918, 1567), (414, 919, 1568), (415, 920, 1569), (416, 921, 1570), (417, 922, 1571), (418, 923, 1572), (419, 924, 1573), (420, 925, 1574), (421, 926, 1575)] = true := by decide +kernel
theorem ref_fwd_wide_245 : RefP opt_fwd_wide_245 zb_fwd_wide_245 17 := fix2_pre_refP_of_check ok_fwd_wide_245

def opt_fwd_wide_265 : Program := applyFix2PreSite zb_fwd_wide_265 0 208 44 [] [.CZ 300 920] 414 899 432 917 433 918 1557 1558 1576 1695 1696 1804 1556 435 [(415, 900, 1559), (416, 901, 1560), (417, 902, 1561), (418, 903, 1562), (419, 904, 1563), (420, 905, 1564), (421, 906, 1565), (422, 907, 1566), (423, 908, 1567), (424, 909, 1568), (425, 910, 1569), (426, 911, 1570), (427, 912, 1571), (428, 913, 1572), (429, 914, 1573), (430, 915, 1574), (431, 916, 1575)]
theorem ok_fwd_wide_265 : checkFix2PreSite zb_fwd_wide_265 0 208 44 [] [.CZ 300 920] false 414 899 432 917 433 918 1557 1558 1576 1695 1696 1804 1556 435 [(415, 900, 1559), (416, 901, 1560), (417, 902, 1561), (418, 903, 1562), (419, 904, 1563), (420, 905, 1564), (421, 906, 1565), (422, 907, 1566), (423, 908, 1567), (424, 909, 1568), (425, 910, 1569), (426, 911, 1570), (427, 912, 1571), (428, 913, 1572), (429, 914, 1573), (430, 915, 1574), (431, 916, 1575)] = true := by decide +kernel
theorem ref_fwd_wide_265 : RefP opt_fwd_wide_265 zb_fwd_wide_265 17 := fix2_pre_refP_of_check ok_fwd_wide_265

def opt_fwd_wide_285 : Program := applyFix2PreSite zb_fwd_wide_285 0 208 44 [] [.CZ 320 910] 424 889 442 907 443 908 1557 1558 1576 1685 1686 1784 1556 445 [(425, 890, 1559), (426, 891, 1560), (427, 892, 1561), (428, 893, 1562), (429, 894, 1563), (430, 895, 1564), (431, 896, 1565), (432, 897, 1566), (433, 898, 1567), (434, 899, 1568), (435, 900, 1569), (436, 901, 1570), (437, 902, 1571), (438, 903, 1572), (439, 904, 1573), (440, 905, 1574), (441, 906, 1575)]
theorem ok_fwd_wide_285 : checkFix2PreSite zb_fwd_wide_285 0 208 44 [] [.CZ 320 910] false 424 889 442 907 443 908 1557 1558 1576 1685 1686 1784 1556 445 [(425, 890, 1559), (426, 891, 1560), (427, 892, 1561), (428, 893, 1562), (429, 894, 1563), (430, 895, 1564), (431, 896, 1565), (432, 897, 1566), (433, 898, 1567), (434, 899, 1568), (435, 900, 1569), (436, 901, 1570), (437, 902, 1571), (438, 903, 1572), (439, 904, 1573), (440, 905, 1574), (441, 906, 1575)] = true := by decide +kernel
theorem ref_fwd_wide_285 : RefP opt_fwd_wide_285 zb_fwd_wide_285 17 := fix2_pre_refP_of_check ok_fwd_wide_285

def opt_fwd_wide_305 : Program := applyFix2PreSite zb_fwd_wide_305 0 208 44 [] [.CZ 340 900] 434 879 452 897 453 898 1557 1558 1576 1675 1676 1764 1556 455 [(435, 880, 1559), (436, 881, 1560), (437, 882, 1561), (438, 883, 1562), (439, 884, 1563), (440, 885, 1564), (441, 886, 1565), (442, 887, 1566), (443, 888, 1567), (444, 889, 1568), (445, 890, 1569), (446, 891, 1570), (447, 892, 1571), (448, 893, 1572), (449, 894, 1573), (450, 895, 1574), (451, 896, 1575)]
theorem ok_fwd_wide_305 : checkFix2PreSite zb_fwd_wide_305 0 208 44 [] [.CZ 340 900] false 434 879 452 897 453 898 1557 1558 1576 1675 1676 1764 1556 455 [(435, 880, 1559), (436, 881, 1560), (437, 882, 1561), (438, 883, 1562), (439, 884, 1563), (440, 885, 1564), (441, 886, 1565), (442, 887, 1566), (443, 888, 1567), (444, 889, 1568), (445, 890, 1569), (446, 891, 1570), (447, 892, 1571), (448, 893, 1572), (449, 894, 1573), (450, 895, 1574), (451, 896, 1575)] = true := by decide +kernel
theorem ref_fwd_wide_305 : RefP opt_fwd_wide_305 zb_fwd_wide_305 17 := fix2_pre_refP_of_check ok_fwd_wide_305

def opt_fwd_wide_325 : Program := applyFix2PreSite zb_fwd_wide_325 0 208 44 [] [.CZ 360 890] 444 869 462 887 463 888 1557 1558 1576 1665 1666 1744 1556 465 [(445, 870, 1559), (446, 871, 1560), (447, 872, 1561), (448, 873, 1562), (449, 874, 1563), (450, 875, 1564), (451, 876, 1565), (452, 877, 1566), (453, 878, 1567), (454, 879, 1568), (455, 880, 1569), (456, 881, 1570), (457, 882, 1571), (458, 883, 1572), (459, 884, 1573), (460, 885, 1574), (461, 886, 1575)]
theorem ok_fwd_wide_325 : checkFix2PreSite zb_fwd_wide_325 0 208 44 [] [.CZ 360 890] false 444 869 462 887 463 888 1557 1558 1576 1665 1666 1744 1556 465 [(445, 870, 1559), (446, 871, 1560), (447, 872, 1561), (448, 873, 1562), (449, 874, 1563), (450, 875, 1564), (451, 876, 1565), (452, 877, 1566), (453, 878, 1567), (454, 879, 1568), (455, 880, 1569), (456, 881, 1570), (457, 882, 1571), (458, 883, 1572), (459, 884, 1573), (460, 885, 1574), (461, 886, 1575)] = true := by decide +kernel
theorem ref_fwd_wide_325 : RefP opt_fwd_wide_325 zb_fwd_wide_325 17 := fix2_pre_refP_of_check ok_fwd_wide_325

def opt_fwd_wide_345 : Program := applyFix2PreSite zb_fwd_wide_345 0 208 44 [] [.CZ 380 880] 454 859 472 877 473 878 1557 1558 1576 1655 1656 1724 1556 475 [(455, 860, 1559), (456, 861, 1560), (457, 862, 1561), (458, 863, 1562), (459, 864, 1563), (460, 865, 1564), (461, 866, 1565), (462, 867, 1566), (463, 868, 1567), (464, 869, 1568), (465, 870, 1569), (466, 871, 1570), (467, 872, 1571), (468, 873, 1572), (469, 874, 1573), (470, 875, 1574), (471, 876, 1575)]
theorem ok_fwd_wide_345 : checkFix2PreSite zb_fwd_wide_345 0 208 44 [] [.CZ 380 880] false 454 859 472 877 473 878 1557 1558 1576 1655 1656 1724 1556 475 [(455, 860, 1559), (456, 861, 1560), (457, 862, 1561), (458, 863, 1562), (459, 864, 1563), (460, 865, 1564), (461, 866, 1565), (462, 867, 1566), (463, 868, 1567), (464, 869, 1568), (465, 870, 1569), (466, 871, 1570), (467, 872, 1571), (468, 873, 1572), (469, 874, 1573), (470, 875, 1574), (471, 876, 1575)] = true := by decide +kernel
theorem ref_fwd_wide_345 : RefP opt_fwd_wide_345 zb_fwd_wide_345 17 := fix2_pre_refP_of_check ok_fwd_wide_345

def opt_fwd_end15_365 : Program := applyFix2PreSite zb_fwd_end15_365 0 158 34 [] [.CZ 395 868] 462 852 475 865 476 866 1557 1558 1571 1643 1644 1704 1556 478 [(463, 853, 1559), (464, 854, 1560), (465, 855, 1561), (466, 856, 1562), (467, 857, 1563), (468, 858, 1564), (469, 859, 1565), (470, 860, 1566), (471, 861, 1567), (472, 862, 1568), (473, 863, 1569), (474, 864, 1570)]
theorem ok_fwd_end15_365 : checkFix2PreSite zb_fwd_end15_365 0 158 34 [] [.CZ 395 868] false 462 852 475 865 476 866 1557 1558 1571 1643 1644 1704 1556 478 [(463, 853, 1559), (464, 854, 1560), (465, 855, 1561), (466, 856, 1562), (467, 857, 1563), (468, 858, 1564), (469, 859, 1565), (470, 860, 1566), (471, 861, 1567), (472, 862, 1568), (473, 863, 1569), (474, 864, 1570)] = true := by decide +kernel
theorem ref_fwd_end15_365 : RefP opt_fwd_end15_365 zb_fwd_end15_365 12 := fix2_pre_refP_of_check ok_fwd_end15_365

def opt_fwd_end15_380 : Program := applyFix2PreSite zb_fwd_end15_380 0 158 34 [] [.CZ 410 860] 469 844 482 857 483 858 1557 1558 1571 1635 1636 1689 1556 485 [(470, 845, 1559), (471, 846, 1560), (472, 847, 1561), (473, 848, 1562), (474, 849, 1563), (475, 850, 1564), (476, 851, 1565), (477, 852, 1566), (478, 853, 1567), (479, 854, 1568), (480, 855, 1569), (481, 856, 1570)]
theorem ok_fwd_end15_380 : checkFix2PreSite zb_fwd_end15_380 0 158 34 [] [.CZ 410 860] false 469 844 482 857 483 858 1557 1558 1571 1635 1636 1689 1556 485 [(470, 845, 1559), (471, 846, 1560), (472, 847, 1561), (473, 848, 1562), (474, 849, 1563), (475, 850, 1564), (476, 851, 1565), (477, 852, 1566), (478, 853, 1567), (479, 854, 1568), (480, 855, 1569), (481, 856, 1570)] = true := by decide +kernel
theorem ref_fwd_end15_380 : RefP opt_fwd_end15_380 zb_fwd_end15_380 12 := fix2_pre_refP_of_check ok_fwd_end15_380

def opt_fwd_end15_395 : Program := applyFix2PreSite zb_fwd_end15_395 0 158 34 [] [.CZ 425 853] 477 837 490 850 491 851 1557 1558 1571 1628 1629 1674 1556 493 [(478, 838, 1559), (479, 839, 1560), (480, 840, 1561), (481, 841, 1562), (482, 842, 1563), (483, 843, 1564), (484, 844, 1565), (485, 845, 1566), (486, 846, 1567), (487, 847, 1568), (488, 848, 1569), (489, 849, 1570)]
theorem ok_fwd_end15_395 : checkFix2PreSite zb_fwd_end15_395 0 158 34 [] [.CZ 425 853] false 477 837 490 850 491 851 1557 1558 1571 1628 1629 1674 1556 493 [(478, 838, 1559), (479, 839, 1560), (480, 840, 1561), (481, 841, 1562), (482, 842, 1563), (483, 843, 1564), (484, 844, 1565), (485, 845, 1566), (486, 846, 1567), (487, 847, 1568), (488, 848, 1569), (489, 849, 1570)] = true := by decide +kernel
theorem ref_fwd_end15_395 : RefP opt_fwd_end15_395 zb_fwd_end15_395 12 := fix2_pre_refP_of_check ok_fwd_end15_395

def opt_fwd_end15_410 : Program := applyFix2PreSite zb_fwd_end15_410 0 158 34 [] [.CZ 440 845] 484 829 497 842 498 843 1557 1558 1571 1620 1621 1659 1556 500 [(485, 830, 1559), (486, 831, 1560), (487, 832, 1561), (488, 833, 1562), (489, 834, 1563), (490, 835, 1564), (491, 836, 1565), (492, 837, 1566), (493, 838, 1567), (494, 839, 1568), (495, 840, 1569), (496, 841, 1570)]
theorem ok_fwd_end15_410 : checkFix2PreSite zb_fwd_end15_410 0 158 34 [] [.CZ 440 845] false 484 829 497 842 498 843 1557 1558 1571 1620 1621 1659 1556 500 [(485, 830, 1559), (486, 831, 1560), (487, 832, 1561), (488, 833, 1562), (489, 834, 1563), (490, 835, 1564), (491, 836, 1565), (492, 837, 1566), (493, 838, 1567), (494, 839, 1568), (495, 840, 1569), (496, 841, 1570)] = true := by decide +kernel
theorem ref_fwd_end15_410 : RefP opt_fwd_end15_410 zb_fwd_end15_410 12 := fix2_pre_refP_of_check ok_fwd_end15_410

def opt_fwd_end15_425 : Program := applyFix2PreSite zb_fwd_end15_425 0 158 34 [] [.CZ 455 838] 492 822 505 835 506 836 1557 1558 1571 1613 1614 1644 1556 508 [(493, 823, 1559), (494, 824, 1560), (495, 825, 1561), (496, 826, 1562), (497, 827, 1563), (498, 828, 1564), (499, 829, 1565), (500, 830, 1566), (501, 831, 1567), (502, 832, 1568), (503, 833, 1569), (504, 834, 1570)]
theorem ok_fwd_end15_425 : checkFix2PreSite zb_fwd_end15_425 0 158 34 [] [.CZ 455 838] false 492 822 505 835 506 836 1557 1558 1571 1613 1614 1644 1556 508 [(493, 823, 1559), (494, 824, 1560), (495, 825, 1561), (496, 826, 1562), (497, 827, 1563), (498, 828, 1564), (499, 829, 1565), (500, 830, 1566), (501, 831, 1567), (502, 832, 1568), (503, 833, 1569), (504, 834, 1570)] = true := by decide +kernel
theorem ref_fwd_end15_425 : RefP opt_fwd_end15_425 zb_fwd_end15_425 12 := fix2_pre_refP_of_check ok_fwd_end15_425

def opt_fwd_e5 : Program := applyFix2PostSite zb_fwd_e5 0 83 193 282 497 817 505 825 506 826 1557 1558 1566 1603 1604 1629 1556 1593 1600 1603 [(498, 818, 1559), (499, 819, 1560), (500, 820, 1561), (501, 821, 1562), (502, 822, 1563), (503, 823, 1564), (504, 824, 1565)]
theorem ok_fwd_e5 : checkFix2PostSite zb_fwd_e5 0 83 193 282 true 497 817 505 825 506 826 1557 1558 1566 1603 1604 1629 1556 1593 1600 1603 [(498, 818, 1559), (499, 819, 1560), (500, 820, 1561), (501, 821, 1562), (502, 822, 1563), (503, 823, 1564), (504, 824, 1565)] = true := by decide +kernel
theorem ref_fwd_e5 : RefP opt_fwd_e5 zb_fwd_e5 8 := fix2_post_refP_of_check ok_fwd_e5

def zb_rev_short_45 : Program := let p := (Shadow7.leaveClose 45).length; readoutSwapAt (277 - p) (294 - p) ((GateMirror.inverse (shortAftMidSuf 45)).drop (p + 6 + 21))
def zb_rev_short_60 : Program := let p := (Shadow7.leaveClose 60).length; readoutSwapAt (334 - p) (353 - p) ((GateMirror.inverse (shortAftMidSuf 60)).drop (p + 6 + 24))
def zb_rev_short_75 : Program := let p := (Shadow7.leaveClose 75).length; readoutSwapAt (382 - p) (399 - p) ((GateMirror.inverse (shortAftMidSuf 75)).drop (p + 6 + 21))
def zb_rev_short_90 : Program := let p := (Shadow7.leaveClose 90).length; readoutSwapAt (439 - p) (458 - p) ((GateMirror.inverse (shortAftMidSuf 90)).drop (p + 6 + 24))
def zb_rev_short_105 : Program := let p := (Shadow7.leaveClose 105).length; readoutSwapAt (487 - p) (504 - p) ((GateMirror.inverse (shortAftMidSuf 105)).drop (p + 6 + 21))
def zb_rev_short_120 : Program := let p := (Shadow7.leaveClose 120).length; readoutSwapAt (544 - p) (563 - p) ((GateMirror.inverse (shortAftMidSuf 120)).drop (p + 6 + 24))
def zb_rev_short_135 : Program := let p := (Shadow7.leaveClose 135).length; readoutSwapAt (592 - p) (609 - p) ((GateMirror.inverse (shortAftMidSuf 135)).drop (p + 6 + 21))
def zb_rev_short_150 : Program := let p := Shadow20.leaveClose150To20.length; readoutSwapAt (651 - p) (674 - p) ((GateMirror.inverse aft150MidSuf).drop (p + 6 + 30))
def zb_rev_wide_165 : Program := let p := (Shadow20.leaveClose20 165).length; readoutSwapAt (736 - p) (759 - p) ((GateMirror.inverse (wideAftMidSuf 165)).drop (p + 6 + 30))
def zb_rev_wide_185 : Program := let p := (Shadow20.leaveClose20 185).length; readoutSwapAt (806 - p) (829 - p) ((GateMirror.inverse (wideAftMidSuf 185)).drop (p + 6 + 30))
def zb_rev_wide_205 : Program := let p := (Shadow20.leaveClose20 205).length; readoutSwapAt (869 - p) (892 - p) ((GateMirror.inverse (wideAftMidSuf 205)).drop (p + 6 + 30))
def zb_rev_wide_225 : Program := let p := (Shadow20.leaveClose20 225).length; readoutSwapAt (939 - p) (962 - p) ((GateMirror.inverse (wideAftMidSuf 225)).drop (p + 6 + 30))
def zb_rev_wide_245 : Program := let p := (Shadow20.leaveClose20 245).length; readoutSwapAt (942 - p) (965 - p) ((GateMirror.inverse (wideAftMidSuf 245)).drop (p + 6 + 30))
def zb_rev_wide_265 : Program := let p := (Shadow20.leaveClose20 265).length; readoutSwapAt (872 - p) (895 - p) ((GateMirror.inverse (wideAftMidSuf 265)).drop (p + 6 + 30))
def zb_rev_wide_285 : Program := let p := (Shadow20.leaveClose20 285).length; readoutSwapAt (806 - p) (829 - p) ((GateMirror.inverse (wideAftMidSuf 285)).drop (p + 6 + 30))
def zb_rev_wide_305 : Program := let p := (Shadow20.leaveClose20 305).length; readoutSwapAt (736 - p) (759 - p) ((GateMirror.inverse (wideAftMidSuf 305)).drop (p + 6 + 30))
def zb_rev_wide_325 : Program := let p := (Shadow20.leaveClose20 325).length; readoutSwapAt (666 - p) (689 - p) ((GateMirror.inverse (wideAftMidSuf 325)).drop (p + 6 + 30))
def zb_rev_wide_345 : Program := let p := (Shadow20.leaveClose20 345).length; readoutSwapAt (594 - p) (613 - p) ((GateMirror.inverse (wideAftMidSuf 345)).drop (p + 6 + 24))
def zb_rev_end15_365 : Program := let p := (Shadow15End.leaveClose15E 365).length; readoutSwapAt (526 - p) (543 - p) ((GateMirror.inverse (end15AftMidSuf 365)).drop (p + 6 + 21))
def zb_rev_end15_mid_365 : Program := GateMirror.inverse (end15AftPre 365)
def zb_rev_end15_bef_365 : Program := GateMirror.inverse (end15BefMidSuf 365)
def zb_rev_end15_380 : Program := let p := (Shadow15End.leaveClose15E 380).length; readoutSwapAt (478 - p) (497 - p) ((GateMirror.inverse (end15AftMidSuf 380)).drop (p + 6 + 24))
def zb_rev_end15_mid_380 : Program := GateMirror.inverse (end15AftPre 380)
def zb_rev_end15_bef_380 : Program := GateMirror.inverse (end15BefMidSuf 380)
def zb_rev_end15_395 : Program := let p := (Shadow15End.leaveClose15E 395).length; readoutSwapAt (421 - p) (438 - p) ((GateMirror.inverse (end15AftMidSuf 395)).drop (p + 6 + 21))
def zb_rev_end15_mid_395 : Program := GateMirror.inverse (end15AftPre 395)
def zb_rev_end15_bef_395 : Program := GateMirror.inverse (end15BefMidSuf 395)
def zb_rev_end15_410 : Program := let p := (Shadow15End.leaveClose15E 410).length; readoutSwapAt (373 - p) (392 - p) ((GateMirror.inverse (end15AftMidSuf 410)).drop (p + 6 + 24))
def zb_rev_end15_mid_410 : Program := GateMirror.inverse (end15AftPre 410)
def zb_rev_end15_bef_410 : Program := GateMirror.inverse (end15BefMidSuf 410)
def zb_rev_e4_h31 : Program := let p := Shadow15End.E4_h31.KE4; readoutSwapAt (314 - p) (327 - p) ((GateMirror.inverse e4AftMidSuf).drop (p + 6 + 15))
def zb_rev_e4_mid : Program := GateMirror.inverse e4AftPre
def zb_rev_end15_bef_425 : Program := GateMirror.inverse (end15BefMidSuf 425)
def zb_rev_e5_head : Program := let p := Shadow10End_h31.leaveCloseE5.length; readoutSwapAt 264 283 (ccxToCxAt 168 false (ccxToCxAt 82 true (GateMirror.inverse Shadow10End_h31.leaveCloseE5 ++ (GateMirror.inverse e5AftMidSuf).drop (p + 6 + 24))))
def zb_rev_e5_mid : Program := GateMirror.inverse e5AftPre
def zb_rev_e5_bef : Program := GateMirror.inverse e5BefMidSuf

theorem barrel15E_not_1557 (j : Fin 5) (mir : Bool) :
    (1557 : Wire) ∉ wires (Shadow15End.barrel15E (Shadow15End.start15E j) mir) := by
  have h1 : ∀ j : Fin 5,
      ((List.range (Shadow15End.wp15E (Shadow15End.start15E j) + 15)).all
        (fun i => Shadow15End.bankW15E (Shadow15End.start15E j) i != 1557) &&
       (List.range 10).all (fun k => Shadow15End.poolW15E (Shadow15End.start15E j) (17 + k) != 1557) &&
       Partial.tagsP.all (fun w => w != 1557)) = true := by decide
  intro hq
  have hj := h1 j; simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at hj
  rcases Shadow15End.barrel15E_wires j mir 1557 hq with ⟨i, hi, eq⟩ | ⟨k, hk, eq⟩ | ht
  · exact hj.1.1 i (List.mem_range.mpr hi) eq.symm
  · exact hj.1.2 k (List.mem_range.mpr hk) eq.symm
  · exact hj.2 1557 ht rfl

theorem barrelE5_not_1557 (mir : Bool) :
    (1557 : Wire) ∉ wires (Shadow10End_h31.barrelE5 mir) := by
  have h1 :
      ((List.range Shadow10End_h31.liveWE5).all (fun i => Shadow10End_h31.bankWE5 i != 1557) &&
       (List.range 10).all (fun k => Shadow10End_h31.poolWE5 (12 + k) != 1557) &&
       Shadow10End_h31.tagsE5.all (fun w => w != 1557)) = true := by decide
  intro hq
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne] at h1
  rcases Shadow10End_h31.barrelE5_wires mir 1557 hq with ⟨i, hi, eq⟩ | ⟨k, hk, eq⟩ | ht
  · exact h1.1.1 i (List.mem_range.mpr hi) eq.symm
  · exact h1.1.2 k (List.mem_range.mpr hk) eq.symm
  · exact h1.2 1557 ht rfl

def opt_rev_short_45 : Program := applyRevSite zb_rev_short_45 24 204 59 153 302 1012 309 1019 310 1020 1556 1557 1558 1565 1566 [(303, 1013, 1559), (304, 1014, 1560), (305, 1015, 1561), (306, 1016, 1562), (307, 1017, 1563), (308, 1018, 1564)]
theorem ok_rev_short_45 : checkRevSite zb_rev_short_45 24 204 59 153 false 302 1012 309 1019 310 1020 1556 1557 1558 1565 1566 [(303, 1013, 1559), (304, 1014, 1560), (305, 1015, 1561), (306, 1016, 1562), (307, 1017, 1563), (308, 1018, 1564)] = true := by decide +kernel
theorem ref_rev_short_45 : RefP opt_rev_short_45 zb_rev_short_45 6 := rev_refP_of_check ok_rev_short_45

def opt_rev_short_60 : Program := applyRevSite zb_rev_short_60 25 243 64 186 309 1004 317 1012 318 1013 1556 1557 1558 1566 1567 [(310, 1005, 1559), (311, 1006, 1560), (312, 1007, 1561), (313, 1008, 1562), (314, 1009, 1563), (315, 1010, 1564), (316, 1011, 1565)]
theorem ok_rev_short_60 : checkRevSite zb_rev_short_60 25 243 64 186 false 309 1004 317 1012 318 1013 1556 1557 1558 1566 1567 [(310, 1005, 1559), (311, 1006, 1560), (312, 1007, 1561), (313, 1008, 1562), (314, 1009, 1563), (315, 1010, 1564), (316, 1011, 1565)] = true := by decide +kernel
theorem ref_rev_short_60 : RefP opt_rev_short_60 zb_rev_short_60 7 := rev_refP_of_check ok_rev_short_60

def opt_rev_short_75 : Program := applyRevSite zb_rev_short_75 24 264 59 213 317 997 324 1004 325 1005 1556 1557 1558 1565 1566 [(318, 998, 1559), (319, 999, 1560), (320, 1000, 1561), (321, 1001, 1562), (322, 1002, 1563), (323, 1003, 1564)]
theorem ok_rev_short_75 : checkRevSite zb_rev_short_75 24 264 59 213 false 317 997 324 1004 325 1005 1556 1557 1558 1565 1566 [(318, 998, 1559), (319, 999, 1560), (320, 1000, 1561), (321, 1001, 1562), (322, 1002, 1563), (323, 1003, 1564)] = true := by decide +kernel
theorem ref_rev_short_75 : RefP opt_rev_short_75 zb_rev_short_75 6 := rev_refP_of_check ok_rev_short_75

def opt_rev_short_90 : Program := applyRevSite zb_rev_short_90 25 303 64 246 324 989 332 997 333 998 1556 1557 1558 1566 1567 [(325, 990, 1559), (326, 991, 1560), (327, 992, 1561), (328, 993, 1562), (329, 994, 1563), (330, 995, 1564), (331, 996, 1565)]
theorem ok_rev_short_90 : checkRevSite zb_rev_short_90 25 303 64 246 false 324 989 332 997 333 998 1556 1557 1558 1566 1567 [(325, 990, 1559), (326, 991, 1560), (327, 992, 1561), (328, 993, 1562), (329, 994, 1563), (330, 995, 1564), (331, 996, 1565)] = true := by decide +kernel
theorem ref_rev_short_90 : RefP opt_rev_short_90 zb_rev_short_90 7 := rev_refP_of_check ok_rev_short_90

def opt_rev_short_105 : Program := applyRevSite zb_rev_short_105 24 324 59 273 332 982 339 989 340 990 1556 1557 1558 1565 1566 [(333, 983, 1559), (334, 984, 1560), (335, 985, 1561), (336, 986, 1562), (337, 987, 1563), (338, 988, 1564)]
theorem ok_rev_short_105 : checkRevSite zb_rev_short_105 24 324 59 273 false 332 982 339 989 340 990 1556 1557 1558 1565 1566 [(333, 983, 1559), (334, 984, 1560), (335, 985, 1561), (336, 986, 1562), (337, 987, 1563), (338, 988, 1564)] = true := by decide +kernel
theorem ref_rev_short_105 : RefP opt_rev_short_105 zb_rev_short_105 6 := rev_refP_of_check ok_rev_short_105

def opt_rev_short_120 : Program := applyRevSite zb_rev_short_120 25 363 64 306 339 974 347 982 348 983 1556 1557 1558 1566 1567 [(340, 975, 1559), (341, 976, 1560), (342, 977, 1561), (343, 978, 1562), (344, 979, 1563), (345, 980, 1564), (346, 981, 1565)]
theorem ok_rev_short_120 : checkRevSite zb_rev_short_120 25 363 64 306 false 339 974 347 982 348 983 1556 1557 1558 1566 1567 [(340, 975, 1559), (341, 976, 1560), (342, 977, 1561), (343, 978, 1562), (344, 979, 1563), (345, 980, 1564), (346, 981, 1565)] = true := by decide +kernel
theorem ref_rev_short_120 : RefP opt_rev_short_120 zb_rev_short_120 7 := rev_refP_of_check ok_rev_short_120

def opt_rev_short_135 : Program := applyRevSite zb_rev_short_135 24 384 59 333 347 967 354 974 355 975 1556 1557 1558 1565 1566 [(348, 968, 1559), (349, 969, 1560), (350, 970, 1561), (351, 971, 1562), (352, 972, 1563), (353, 973, 1564)]
theorem ok_rev_short_135 : checkRevSite zb_rev_short_135 24 384 59 333 false 347 967 354 974 355 975 1556 1557 1558 1565 1566 [(348, 968, 1559), (349, 969, 1560), (350, 970, 1561), (351, 971, 1562), (352, 972, 1563), (353, 973, 1564)] = true := by decide +kernel
theorem ref_rev_short_135 : RefP opt_rev_short_135 zb_rev_short_135 6 := rev_refP_of_check ok_rev_short_135

def opt_rev_short_150 : Program := applyRevSite zb_rev_short_150 27 437 74 368 354 959 364 969 365 970 1556 1557 1558 1568 1569 [(355, 960, 1559), (356, 961, 1560), (357, 962, 1561), (358, 963, 1562), (359, 964, 1563), (360, 965, 1564), (361, 966, 1565), (362, 967, 1566), (363, 968, 1567)]
theorem ok_rev_short_150 : checkRevSite zb_rev_short_150 27 437 74 368 false 354 959 364 969 365 970 1556 1557 1558 1568 1569 [(355, 960, 1559), (356, 961, 1560), (357, 962, 1561), (358, 963, 1562), (359, 964, 1563), (360, 965, 1564), (361, 966, 1565), (362, 967, 1566), (363, 968, 1567)] = true := by decide +kernel
theorem ref_rev_short_150 : RefP opt_rev_short_150 zb_rev_short_150 9 := rev_refP_of_check ok_rev_short_150

def opt_rev_wide_165 : Program := applyRevSite zb_rev_wide_165 32 482 79 413 364 949 374 959 375 960 1556 1557 1558 1568 1569 [(365, 950, 1559), (366, 951, 1560), (367, 952, 1561), (368, 953, 1562), (369, 954, 1563), (370, 955, 1564), (371, 956, 1565), (372, 957, 1566), (373, 958, 1567)]
theorem ok_rev_wide_165 : checkRevSite zb_rev_wide_165 32 482 79 413 false 364 949 374 959 375 960 1556 1557 1558 1568 1569 [(365, 950, 1559), (366, 951, 1560), (367, 952, 1561), (368, 953, 1562), (369, 954, 1563), (370, 955, 1564), (371, 956, 1565), (372, 957, 1566), (373, 958, 1567)] = true := by decide +kernel
theorem ref_rev_wide_165 : RefP opt_rev_wide_165 zb_rev_wide_165 9 := rev_refP_of_check ok_rev_wide_165

def opt_rev_wide_185 : Program := applyRevSite zb_rev_wide_185 32 522 79 453 374 939 384 949 385 950 1556 1557 1558 1568 1569 [(375, 940, 1559), (376, 941, 1560), (377, 942, 1561), (378, 943, 1562), (379, 944, 1563), (380, 945, 1564), (381, 946, 1565), (382, 947, 1566), (383, 948, 1567)]
theorem ok_rev_wide_185 : checkRevSite zb_rev_wide_185 32 522 79 453 false 374 939 384 949 385 950 1556 1557 1558 1568 1569 [(375, 940, 1559), (376, 941, 1560), (377, 942, 1561), (378, 943, 1562), (379, 944, 1563), (380, 945, 1564), (381, 946, 1565), (382, 947, 1566), (383, 948, 1567)] = true := by decide +kernel
theorem ref_rev_wide_185 : RefP opt_rev_wide_185 zb_rev_wide_185 9 := rev_refP_of_check ok_rev_wide_185

def opt_rev_wide_205 : Program := applyRevSite zb_rev_wide_205 32 558 79 489 384 929 394 939 395 940 1556 1557 1558 1568 1569 [(385, 930, 1559), (386, 931, 1560), (387, 932, 1561), (388, 933, 1562), (389, 934, 1563), (390, 935, 1564), (391, 936, 1565), (392, 937, 1566), (393, 938, 1567)]
theorem ok_rev_wide_205 : checkRevSite zb_rev_wide_205 32 558 79 489 false 384 929 394 939 395 940 1556 1557 1558 1568 1569 [(385, 930, 1559), (386, 931, 1560), (387, 932, 1561), (388, 933, 1562), (389, 934, 1563), (390, 935, 1564), (391, 936, 1565), (392, 937, 1566), (393, 938, 1567)] = true := by decide +kernel
theorem ref_rev_wide_205 : RefP opt_rev_wide_205 zb_rev_wide_205 9 := rev_refP_of_check ok_rev_wide_205

def opt_rev_wide_225 : Program := applyRevSite zb_rev_wide_225 32 598 79 529 394 919 404 929 405 930 1556 1557 1558 1568 1569 [(395, 920, 1559), (396, 921, 1560), (397, 922, 1561), (398, 923, 1562), (399, 924, 1563), (400, 925, 1564), (401, 926, 1565), (402, 927, 1566), (403, 928, 1567)]
theorem ok_rev_wide_225 : checkRevSite zb_rev_wide_225 32 598 79 529 false 394 919 404 929 405 930 1556 1557 1558 1568 1569 [(395, 920, 1559), (396, 921, 1560), (397, 922, 1561), (398, 923, 1562), (399, 924, 1563), (400, 925, 1564), (401, 926, 1565), (402, 927, 1566), (403, 928, 1567)] = true := by decide +kernel
theorem ref_rev_wide_225 : RefP opt_rev_wide_225 zb_rev_wide_225 9 := rev_refP_of_check ok_rev_wide_225

def opt_rev_wide_245 : Program := applyRevSite zb_rev_wide_245 32 598 79 529 404 909 414 919 415 920 1556 1557 1558 1568 1569 [(405, 910, 1559), (406, 911, 1560), (407, 912, 1561), (408, 913, 1562), (409, 914, 1563), (410, 915, 1564), (411, 916, 1565), (412, 917, 1566), (413, 918, 1567)]
theorem ok_rev_wide_245 : checkRevSite zb_rev_wide_245 32 598 79 529 false 404 909 414 919 415 920 1556 1557 1558 1568 1569 [(405, 910, 1559), (406, 911, 1560), (407, 912, 1561), (408, 913, 1562), (409, 914, 1563), (410, 915, 1564), (411, 916, 1565), (412, 917, 1566), (413, 918, 1567)] = true := by decide +kernel
theorem ref_rev_wide_245 : RefP opt_rev_wide_245 zb_rev_wide_245 9 := rev_refP_of_check ok_rev_wide_245

def opt_rev_wide_265 : Program := applyRevSite zb_rev_wide_265 32 558 79 489 414 899 424 909 425 910 1556 1557 1558 1568 1569 [(415, 900, 1559), (416, 901, 1560), (417, 902, 1561), (418, 903, 1562), (419, 904, 1563), (420, 905, 1564), (421, 906, 1565), (422, 907, 1566), (423, 908, 1567)]
theorem ok_rev_wide_265 : checkRevSite zb_rev_wide_265 32 558 79 489 false 414 899 424 909 425 910 1556 1557 1558 1568 1569 [(415, 900, 1559), (416, 901, 1560), (417, 902, 1561), (418, 903, 1562), (419, 904, 1563), (420, 905, 1564), (421, 906, 1565), (422, 907, 1566), (423, 908, 1567)] = true := by decide +kernel
theorem ref_rev_wide_265 : RefP opt_rev_wide_265 zb_rev_wide_265 9 := rev_refP_of_check ok_rev_wide_265

def opt_rev_wide_285 : Program := applyRevSite zb_rev_wide_285 32 522 79 453 424 889 434 899 435 900 1556 1557 1558 1568 1569 [(425, 890, 1559), (426, 891, 1560), (427, 892, 1561), (428, 893, 1562), (429, 894, 1563), (430, 895, 1564), (431, 896, 1565), (432, 897, 1566), (433, 898, 1567)]
theorem ok_rev_wide_285 : checkRevSite zb_rev_wide_285 32 522 79 453 false 424 889 434 899 435 900 1556 1557 1558 1568 1569 [(425, 890, 1559), (426, 891, 1560), (427, 892, 1561), (428, 893, 1562), (429, 894, 1563), (430, 895, 1564), (431, 896, 1565), (432, 897, 1566), (433, 898, 1567)] = true := by decide +kernel
theorem ref_rev_wide_285 : RefP opt_rev_wide_285 zb_rev_wide_285 9 := rev_refP_of_check ok_rev_wide_285

def opt_rev_wide_305 : Program := applyRevSite zb_rev_wide_305 32 482 79 413 434 879 444 889 445 890 1556 1557 1558 1568 1569 [(435, 880, 1559), (436, 881, 1560), (437, 882, 1561), (438, 883, 1562), (439, 884, 1563), (440, 885, 1564), (441, 886, 1565), (442, 887, 1566), (443, 888, 1567)]
theorem ok_rev_wide_305 : checkRevSite zb_rev_wide_305 32 482 79 413 false 434 879 444 889 445 890 1556 1557 1558 1568 1569 [(435, 880, 1559), (436, 881, 1560), (437, 882, 1561), (438, 883, 1562), (439, 884, 1563), (440, 885, 1564), (441, 886, 1565), (442, 887, 1566), (443, 888, 1567)] = true := by decide +kernel
theorem ref_rev_wide_305 : RefP opt_rev_wide_305 zb_rev_wide_305 9 := rev_refP_of_check ok_rev_wide_305

def opt_rev_wide_325 : Program := applyRevSite zb_rev_wide_325 32 442 79 373 444 869 454 879 455 880 1556 1557 1558 1568 1569 [(445, 870, 1559), (446, 871, 1560), (447, 872, 1561), (448, 873, 1562), (449, 874, 1563), (450, 875, 1564), (451, 876, 1565), (452, 877, 1566), (453, 878, 1567)]
theorem ok_rev_wide_325 : checkRevSite zb_rev_wide_325 32 442 79 373 false 444 869 454 879 455 880 1556 1557 1558 1568 1569 [(445, 870, 1559), (446, 871, 1560), (447, 872, 1561), (448, 873, 1562), (449, 874, 1563), (450, 875, 1564), (451, 876, 1565), (452, 877, 1566), (453, 878, 1567)] = true := by decide +kernel
theorem ref_rev_wide_325 : RefP opt_rev_wide_325 zb_rev_wide_325 9 := rev_refP_of_check ok_rev_wide_325

def opt_rev_wide_345 : Program := applyRevSite zb_rev_wide_345 30 388 69 331 454 859 462 867 463 868 1556 1557 1558 1566 1567 [(455, 860, 1559), (456, 861, 1560), (457, 862, 1561), (458, 863, 1562), (459, 864, 1563), (460, 865, 1564), (461, 866, 1565)]
theorem ok_rev_wide_345 : checkRevSite zb_rev_wide_345 30 388 69 331 false 454 859 462 867 463 868 1556 1557 1558 1566 1567 [(455, 860, 1559), (456, 861, 1560), (457, 862, 1561), (458, 863, 1562), (459, 864, 1563), (460, 865, 1564), (461, 866, 1565)] = true := by decide +kernel
theorem ref_rev_wide_345 : RefP opt_rev_wide_345 zb_rev_wide_345 7 := rev_refP_of_check ok_rev_wide_345

def lnk_rev_end15_365 : Program := applyLinkSite zb_rev_end15_365 177 1630 932 1557
theorem ok_lnk_rev_end15_365 : checkLinkSplit4Site zb_rev_end15_365 zb_rev_end15_mid_365 zb_rev_end15_bef_365 177 1630 932 1631 1557 = true := by decide +kernel
def opt_rev_end15_365 : Program := applyRevSite lnk_rev_end15_365 24 346 61 295 462 852 469 859 470 860 1556 1557 1558 1565 1566 [(463, 853, 1559), (464, 854, 1560), (465, 855, 1561), (466, 856, 1562), (467, 857, 1563), (468, 858, 1564)]
theorem ok_rev_end15_365 : checkRevSite lnk_rev_end15_365 24 346 61 295 true 462 852 469 859 470 860 1556 1557 1558 1565 1566 [(463, 853, 1559), (464, 854, 1560), (465, 855, 1561), (466, 856, 1562), (467, 857, 1563), (468, 858, 1564)] = true := by decide +kernel
theorem ref_full_rev_end15_365 : RefP (opt_rev_end15_365 ++ (zb_rev_end15_mid_365 ++ (Shadow15End.barrel15E 365 true ++ zb_rev_end15_bef_365))) (zb_rev_end15_365 ++ (zb_rev_end15_mid_365 ++ (Shadow15End.barrel15E 365 true ++ zb_rev_end15_bef_365))) 7 :=
  ((rev_refP_of_check ok_rev_end15_365).appR (zb_rev_end15_mid_365 ++ (Shadow15End.barrel15E 365 true ++ zb_rev_end15_bef_365))).trans (link_split4_refP_of_check ok_lnk_rev_end15_365 (barrel15E_not_1557 ⟨0, by decide⟩ true))

def lnk_rev_end15_380 : Program := applyLinkSite zb_rev_end15_380 166 1622 917 1557
theorem ok_lnk_rev_end15_380 : checkLinkSplit4Site zb_rev_end15_380 zb_rev_end15_mid_380 zb_rev_end15_bef_380 166 1622 917 1623 1557 = true := by decide +kernel
def opt_rev_end15_380 : Program := applyRevSite lnk_rev_end15_380 25 325 66 268 469 844 477 852 478 853 1556 1557 1558 1566 1567 [(470, 845, 1559), (471, 846, 1560), (472, 847, 1561), (473, 848, 1562), (474, 849, 1563), (475, 850, 1564), (476, 851, 1565)]
theorem ok_rev_end15_380 : checkRevSite lnk_rev_end15_380 25 325 66 268 true 469 844 477 852 478 853 1556 1557 1558 1566 1567 [(470, 845, 1559), (471, 846, 1560), (472, 847, 1561), (473, 848, 1562), (474, 849, 1563), (475, 850, 1564), (476, 851, 1565)] = true := by decide +kernel
theorem ref_full_rev_end15_380 : RefP (opt_rev_end15_380 ++ (zb_rev_end15_mid_380 ++ (Shadow15End.barrel15E 380 true ++ zb_rev_end15_bef_380))) (zb_rev_end15_380 ++ (zb_rev_end15_mid_380 ++ (Shadow15End.barrel15E 380 true ++ zb_rev_end15_bef_380))) 8 :=
  ((rev_refP_of_check ok_rev_end15_380).appR (zb_rev_end15_mid_380 ++ (Shadow15End.barrel15E 380 true ++ zb_rev_end15_bef_380))).trans (link_split4_refP_of_check ok_lnk_rev_end15_380 (barrel15E_not_1557 ⟨1, by decide⟩ true))

def lnk_rev_end15_395 : Program := applyLinkSite zb_rev_end15_395 147 1615 902 1557
theorem ok_lnk_rev_end15_395 : checkLinkSplit4Site zb_rev_end15_395 zb_rev_end15_mid_395 zb_rev_end15_bef_395 147 1615 902 1616 1557 = true := by decide +kernel
def opt_rev_end15_395 : Program := applyRevSite lnk_rev_end15_395 24 286 61 235 477 837 484 844 485 845 1556 1557 1558 1565 1566 [(478, 838, 1559), (479, 839, 1560), (480, 840, 1561), (481, 841, 1562), (482, 842, 1563), (483, 843, 1564)]
theorem ok_rev_end15_395 : checkRevSite lnk_rev_end15_395 24 286 61 235 true 477 837 484 844 485 845 1556 1557 1558 1565 1566 [(478, 838, 1559), (479, 839, 1560), (480, 840, 1561), (481, 841, 1562), (482, 842, 1563), (483, 843, 1564)] = true := by decide +kernel
theorem ref_full_rev_end15_395 : RefP (opt_rev_end15_395 ++ (zb_rev_end15_mid_395 ++ (Shadow15End.barrel15E 395 true ++ zb_rev_end15_bef_395))) (zb_rev_end15_395 ++ (zb_rev_end15_mid_395 ++ (Shadow15End.barrel15E 395 true ++ zb_rev_end15_bef_395))) 7 :=
  ((rev_refP_of_check ok_rev_end15_395).appR (zb_rev_end15_mid_395 ++ (Shadow15End.barrel15E 395 true ++ zb_rev_end15_bef_395))).trans (link_split4_refP_of_check ok_lnk_rev_end15_395 (barrel15E_not_1557 ⟨2, by decide⟩ true))

def lnk_rev_end15_410 : Program := applyLinkSite zb_rev_end15_410 136 1592 887 1557
theorem ok_lnk_rev_end15_410 : checkLinkSplit4Site zb_rev_end15_410 zb_rev_end15_mid_410 zb_rev_end15_bef_410 136 1592 887 1593 1557 = true := by decide +kernel
def opt_rev_end15_410 : Program := applyRevSite lnk_rev_end15_410 25 265 66 208 484 829 492 837 493 838 1556 1557 1558 1566 1567 [(485, 830, 1559), (486, 831, 1560), (487, 832, 1561), (488, 833, 1562), (489, 834, 1563), (490, 835, 1564), (491, 836, 1565)]
theorem ok_rev_end15_410 : checkRevSite lnk_rev_end15_410 25 265 66 208 true 484 829 492 837 493 838 1556 1557 1558 1566 1567 [(485, 830, 1559), (486, 831, 1560), (487, 832, 1561), (488, 833, 1562), (489, 834, 1563), (490, 835, 1564), (491, 836, 1565)] = true := by decide +kernel
theorem ref_full_rev_end15_410 : RefP (opt_rev_end15_410 ++ (zb_rev_end15_mid_410 ++ (Shadow15End.barrel15E 410 true ++ zb_rev_end15_bef_410))) (zb_rev_end15_410 ++ (zb_rev_end15_mid_410 ++ (Shadow15End.barrel15E 410 true ++ zb_rev_end15_bef_410))) 8 :=
  ((rev_refP_of_check ok_rev_end15_410).appR (zb_rev_end15_mid_410 ++ (Shadow15End.barrel15E 410 true ++ zb_rev_end15_bef_410))).trans (link_split4_refP_of_check ok_lnk_rev_end15_410 (barrel15E_not_1557 ⟨3, by decide⟩ true))

def lnk_rev_e4_h31 : Program := applyLinkSite zb_rev_e4_h31 111 1587 872 1557
theorem ok_lnk_rev_e4_h31 : checkLinkSplit4Site zb_rev_e4_h31 zb_rev_e4_mid zb_rev_end15_bef_425 111 1587 872 1588 1557 = true := by decide +kernel
def opt_rev_e4_h31 : Program := applyRevSite lnk_rev_e4_h31 22 212 51 173 492 822 497 827 498 828 1556 1557 1558 1563 1564 [(493, 823, 1559), (494, 824, 1560), (495, 825, 1561), (496, 826, 1562)]
theorem ok_rev_e4_h31 : checkRevSite lnk_rev_e4_h31 22 212 51 173 true 492 822 497 827 498 828 1556 1557 1558 1563 1564 [(493, 823, 1559), (494, 824, 1560), (495, 825, 1561), (496, 826, 1562)] = true := by decide +kernel
theorem ref_full_rev_e4_h31 : RefP (opt_rev_e4_h31 ++ (zb_rev_e4_mid ++ (Shadow15End.barrel15E 425 true ++ zb_rev_end15_bef_425))) (zb_rev_e4_h31 ++ (zb_rev_e4_mid ++ (Shadow15End.barrel15E 425 true ++ zb_rev_end15_bef_425))) 5 :=
  ((rev_refP_of_check ok_rev_e4_h31).appR (zb_rev_e4_mid ++ (Shadow15End.barrel15E 425 true ++ zb_rev_end15_bef_425))).trans (link_split4_refP_of_check ok_lnk_rev_e4_h31 (barrel15E_not_1557 ⟨4, by decide⟩ true))

def lnk_rev_e5_head : Program := applyLinkSite zb_rev_e5_head 189 1579 857 1557
theorem ok_lnk_rev_e5_head : checkLinkSplit4Site zb_rev_e5_head zb_rev_e5_mid zb_rev_e5_bef 189 1579 857 1580 1557 = true := by decide +kernel
def opt_rev_e5_head : Program := applyRevSite lnk_rev_e5_head 104 292 145 235 497 817 505 825 506 826 1556 1557 1558 1566 1567 [(498, 818, 1559), (499, 819, 1560), (500, 820, 1561), (501, 821, 1562), (502, 822, 1563), (503, 823, 1564), (504, 824, 1565)]
theorem ok_rev_e5_head : checkRevSite lnk_rev_e5_head 104 292 145 235 true 497 817 505 825 506 826 1556 1557 1558 1566 1567 [(498, 818, 1559), (499, 819, 1560), (500, 820, 1561), (501, 821, 1562), (502, 822, 1563), (503, 823, 1564), (504, 824, 1565)] = true := by decide +kernel
theorem ref_full_rev_e5_head : RefP (opt_rev_e5_head ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ zb_rev_e5_bef))) (zb_rev_e5_head ++ (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ zb_rev_e5_bef))) 8 :=
  ((rev_refP_of_check ok_rev_e5_head).appR (zb_rev_e5_mid ++ (Shadow10End_h31.barrelE5 true ++ zb_rev_e5_bef))).trans (link_split4_refP_of_check ok_lnk_rev_e5_head (barrelE5_not_1557 true))

def opt_rev_e5_bef : Program := replaceSlice 291 297 (newMidE5Rev 1603 1629 1604 1565 1556 1566) zb_rev_e5_bef
theorem ok_rev_e5_bef :
    decide ((zb_rev_e5_bef.take 297).drop 291 = oldMidE5Rev 1603 1629 1604 1565 1556 1566) &&
    decide ([1603, 1629, 1604, 1565, 1556, 1566].Nodup) &&
    checkPhys (newMidE5Rev 1603 1629 1604 1565 1556 1566) &&
    checkWiresSub (newMidE5Rev 1603 1629 1604 1565 1556 1566) (oldMidE5Rev 1603 1629 1604 1565 1556 1566) = true := by decide +kernel
theorem ref_rev_e5_bef : RefPS opt_rev_e5_bef zb_rev_e5_bef 1 1 := by
  have h := ok_rev_e5_bef
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hsub, hnd⟩, hphys⟩, hwsub⟩
  exact replaceSlice_refPS (by decide) hsub (newMidE5_slice_refPS 1603 1629 1604 1565 1556 1566 hnd hphys hwsub)

end ECDSAAdd.Entrant.UECBlocks
end UEC_Blocks_Inlined


