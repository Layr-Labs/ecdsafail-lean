import ECDSAAdd.Challenge.Contract
import ECDSAAdd.Framework.Semantics
import ECDSAAdd.Framework.Cost
import ECDSAAdd.Framework.Hoare

/-!
# `OptSquareCore`: Zero-Offset Held-Carry Streamed Karatsuba Squarer (`K2-Held`)

Author attribution: `cryptography.consulting`.

Standalone, kernel-verified quantum squaring engine for even register widths `m = 2 * h` (`h ≥ 3`),
computing exact `regValue dst = x * x` (zero constant offset) with phase preservation, clean pool
restoration, `GatePhysical`, exact wire support, and exact gate/measurement/slot counts.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace ECDSAAdd.Entrant.OptSquareCore

open ECDSAAdd ECDSAAdd.Challenge

/-! ## Section 1: Basic State, Bitwise, Wire, and Register Helpers -/

def AllZero (ws : List Wire) (b : BasisState) : Prop :=
  ∀ w ∈ ws, b w = false

def GatePhysical (P : Program) : Prop :=
  ∀ i ∈ P, Challenge.instructionValid i

abbrev b2n (x : Bool) : Nat := if x then 1 else 0

def maj (a b c : Bool) : Bool :=
  (a && b) ^^ (a && c) ^^ (b && c)

structure Counts where
  toffoli  : Nat
  measures : Nat
  slots    : Nat
  deriving DecidableEq, Repr

def Counts.add (x y : Counts) : Counts :=
  ⟨x.toffoli + y.toffoli, x.measures + y.measures, x.slots + y.slots⟩

def Counts.zero : Counts := ⟨0, 0, 0⟩

def progCounts (P : Program) : Counts :=
  ⟨toffoliCount P, measurementCount P, Challenge.gateSlots P⟩

theorem progCounts_append (P Q : Program) :
    progCounts (P ++ Q) = (progCounts P).add (progCounts Q) := by
  simp [progCounts, Counts.add, toffoliCount_append, measurementCount_append,
    Challenge.gateSlots_append]

theorem gatePhysical_nil : GatePhysical [] := fun _ h => nomatch h

theorem gatePhysical_cons {i : Instr} {P : Program}
    (hi : Challenge.instructionValid i) (hp : GatePhysical P) :
    GatePhysical (i :: P) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hi
  · exact hp x hx

theorem gatePhysical_append {P Q : Program}
    (hp : GatePhysical P) (hq : GatePhysical Q) : GatePhysical (P ++ Q) := by
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact hp x h
  · exact hq x h

theorem nodup2 {a b : Wire} (h : [a, b].Nodup) : a ≠ b := by
  simp_all [List.nodup_cons]

theorem nodup3 {a b c : Wire} (h : [a, b, c].Nodup) : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  simp_all [List.nodup_cons]

theorem nodup4 {a b c d : Wire} (h : [a, b, c, d].Nodup) :
    (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) ∧ c ≠ d := by
  simp_all [List.nodup_cons]

theorem state_ext {s t : State} (hp : s.phase = t.phase) (hb : ∀ w, s.basis w = t.basis w) :
    s = t := by
  cases s; cases t; simp only [State.mk.injEq] at *; exact ⟨hp, funext hb⟩

@[simp] theorem writeBit_self (b : BasisState) (w : Wire) (v : Bool) :
    writeBit b w v w = v := by
  simp [writeBit, Function.update]

@[simp] theorem writeBit_ne (b : BasisState) {w u : Wire} (h : u ≠ w) (v : Bool) :
    writeBit b w v u = b u := by
  simp [writeBit, Function.update, h]

theorem b2n_xor_maj (a b c : Bool) :
    b2n (a ^^ b ^^ c) + 2 * b2n (maj a b c) = b2n a + b2n b + b2n c := by
  cases a <;> cases b <;> cases c <;> decide

theorem b2n_not (a : Bool) : b2n (!a) + b2n a = 1 := by
  cases a <;> decide

theorem correct_agrees (cs : List Correction) (s t : State) (p : Bool)
    (hp : s.phase = (t.phase ^^ p))
    (hb : ∀ w ∈ correctionWires cs, s.basis w = t.basis w) :
    (correct cs s).phase = ((correct cs t).phase ^^ p) := by
  induction cs generalizing s t with
  | nil => exact hp
  | cons c cs ih =>
    cases c with
    | Z u =>
      have hu : s.basis u = t.basis u := hb u (by simp [correctionWires])
      simp only [correct]
      apply ih
      · dsimp only; rw [hp, hu]; cases t.phase <;> cases p <;> cases t.basis u <;> rfl
      · intro w hw; exact hb w (by simp [correctionWires, hw])
    | CZ a b =>
      have ha : s.basis a = t.basis a := hb a (by simp [correctionWires])
      have hb' : s.basis b = t.basis b := hb b (by simp [correctionWires])
      simp only [correct]
      apply ih
      · dsimp only; rw [hp, ha, hb']; cases t.phase <;> cases p <;> cases t.basis a <;> cases t.basis b <;> rfl
      · intro w hw; exact hb w (by simp [correctionWires, hw])

/-- Locality with phase offset `p`. -/
theorem run_agrees_on_wires (P : Program) (m : List Bool) (s t : State) (p : Bool)
    (hp : s.phase = (t.phase ^^ p))
    (hb : ∀ w ∈ wires P, s.basis w = t.basis w) :
    (run P m s).phase = ((run P m t).phase ^^ p) ∧
    (∀ w ∈ wires P, (run P m s).basis w = (run P m t).basis w) := by
  induction P generalizing m s t with
  | nil => exact ⟨hp, fun w hw => nomatch hw⟩
  | cons ins rest ih =>
    have hb_i : ∀ w ∈ ins.wires, s.basis w = t.basis w :=
      fun w hw => hb w (Finset.mem_union_left _ hw)
    have hb_r : ∀ w ∈ wires rest, s.basis w = t.basis w :=
      fun w hw => hb w (Finset.mem_union_right _ hw)
    cases ins with
    | X u =>
      simp only [run]
      have hu := hb_i u (by simp [Instr.wires])
      have hstep : ∀ w ∈ wires rest,
          writeBit s.basis u (!s.basis u) w = writeBit t.basis u (!t.basis u) w := by
        intro w hw
        by_cases hwu : w = u
        · subst hwu; simp [hu]
        · simp [writeBit_ne _ hwu, hb_r w hw]
      obtain ⟨hph, hbr⟩ := ih m ⟨s.phase, writeBit s.basis u (!s.basis u)⟩
        ⟨t.phase, writeBit t.basis u (!t.basis u)⟩ hp hstep
      refine ⟨hph, fun w hw => ?_⟩
      rcases Finset.mem_union.mp hw with hwi | hwr
      · simp only [Instr.wires, Finset.mem_singleton] at hwi; subst hwi
        by_cases hr : w ∈ wires rest
        · exact hbr w hr
        · rw [run_preserves_outside rest m _ w hr, run_preserves_outside rest m _ w hr]
          simp [hu]
      · exact hbr w hwr
    | CX c u =>
      simp only [run]
      have hc := hb_i c (by simp [Instr.wires])
      have hu := hb_i u (by simp [Instr.wires])
      have hstep : ∀ w ∈ wires rest,
          writeBit s.basis u (s.basis u ^^ s.basis c) w =
          writeBit t.basis u (t.basis u ^^ t.basis c) w := by
        intro w hw
        by_cases hwu : w = u
        · subst hwu; simp [hc, hu]
        · simp [writeBit_ne _ hwu, hb_r w hw]
      obtain ⟨hph, hbr⟩ := ih m ⟨s.phase, writeBit s.basis u (s.basis u ^^ s.basis c)⟩
        ⟨t.phase, writeBit t.basis u (t.basis u ^^ t.basis c)⟩ hp hstep
      refine ⟨hph, fun w hw => ?_⟩
      rcases Finset.mem_union.mp hw with hwi | hwr
      · by_cases hr : w ∈ wires rest
        · exact hbr w hr
        · rw [run_preserves_outside rest m _ w hr, run_preserves_outside rest m _ w hr]
          by_cases hwu : w = u
          · subst hwu; simp [hc, hu]
          · dsimp only; rw [writeBit_ne _ hwu, writeBit_ne _ hwu]; exact hb_i w hwi
      · exact hbr w hwr
    | CCX a b u =>
      simp only [run]
      have ha := hb_i a (by simp [Instr.wires])
      have hbb := hb_i b (by simp [Instr.wires])
      have hu := hb_i u (by simp [Instr.wires])
      have hstep : ∀ w ∈ wires rest,
          writeBit s.basis u (s.basis u ^^ (s.basis a && s.basis b)) w =
          writeBit t.basis u (t.basis u ^^ (t.basis a && t.basis b)) w := by
        intro w hw
        by_cases hwu : w = u
        · subst hwu; simp [ha, hbb, hu]
        · simp [writeBit_ne _ hwu, hb_r w hw]
      obtain ⟨hph, hbr⟩ := ih m ⟨s.phase, writeBit s.basis u (s.basis u ^^ (s.basis a && s.basis b))⟩
        ⟨t.phase, writeBit t.basis u (t.basis u ^^ (t.basis a && t.basis b))⟩ hp hstep
      refine ⟨hph, fun w hw => ?_⟩
      rcases Finset.mem_union.mp hw with hwi | hwr
      · by_cases hr : w ∈ wires rest
        · exact hbr w hr
        · rw [run_preserves_outside rest m _ w hr, run_preserves_outside rest m _ w hr]
          by_cases hwu : w = u
          · subst hwu; simp [ha, hbb, hu]
          · dsimp only; rw [writeBit_ne _ hwu, writeBit_ne _ hwu]; exact hb_i w hwi
      · exact hbr w hwr
    | measureX u c0 c1 =>
      simp only [run]
      have hu := hb_i u (by simp [Instr.wires])
      have hstep_b : ∀ w ∈ wires rest,
          (measureAndCorrect u c0 c1 (m.headD false) s).basis w =
          (measureAndCorrect u c0 c1 (m.headD false) t).basis w := by
        intro w hw
        simp only [measureAndCorrect, correct_basis]
        by_cases hwu : w = u
        · subst hwu; simp
        · rw [writeBit_ne _ hwu, writeBit_ne _ hwu]; exact hb_r w hw
      have hstep_p :
          (measureAndCorrect u c0 c1 (m.headD false) s).phase =
          ((measureAndCorrect u c0 c1 (m.headD false) t).phase ^^ p) := by
        unfold measureAndCorrect
        apply correct_agrees
        · dsimp only; rw [hp, hu]
          cases t.phase <;> cases p <;> cases m.headD false <;> cases t.basis u <;> rfl
        · intro w hw
          dsimp only
          by_cases hwu : w = u
          · subst hwu; simp
          · rw [writeBit_ne _ hwu, writeBit_ne _ hwu]
            apply hb_i w
            simp only [Instr.wires, Finset.mem_union]
            by_cases hm : m.headD false = true
            · simp only [hm, ↓reduceIte] at hw; exact Or.inr hw
            · simp only [hm, ↓reduceIte] at hw; exact Or.inl (Or.inr hw)
      obtain ⟨hph, hbr⟩ := ih m.tail
        (measureAndCorrect u c0 c1 (m.headD false) s)
        (measureAndCorrect u c0 c1 (m.headD false) t) hstep_p hstep_b
      refine ⟨hph, fun w hw => ?_⟩
      rcases Finset.mem_union.mp hw with hwi | hwr
      · by_cases hr : w ∈ wires rest
        · exact hbr w hr
        · rw [run_preserves_outside rest m.tail _ w hr, run_preserves_outside rest m.tail _ w hr]
          simp only [measureAndCorrect, correct_basis]
          by_cases hwu : w = u
          · subst hwu; simp
          · rw [writeBit_ne _ hwu, writeBit_ne _ hwu]; exact hb_i w hwi
      · exact hbr w hwr

/-- Conjugation transfer lemma: if `mk ++ cl` is the exact identity on `s0`,
    and `body` preserves phase and all wires of `cl`, then `mk ++ body ++ cl` restores all
    wires of `cl` to `s0`, preserves `body`'s effect outside `wires cl`, and restores phase. -/
theorem run_conjugate_cancel (mk body cl : Program) (s0 : State) (m : List Bool)
    (hcancel : ∀ m1 m2, run cl m2 (run mk m1 s0) = s0)
    (hbody_phase : (run body (m.drop (measurementCount mk)) (run mk (m.take (measurementCount mk)) s0)).phase =
        (run mk (m.take (measurementCount mk)) s0).phase)
    (hbody_cl : ∀ w ∈ wires cl,
        (run body (m.drop (measurementCount mk)) (run mk (m.take (measurementCount mk)) s0)).basis w =
        (run mk (m.take (measurementCount mk)) s0).basis w) :
    let m1 := m.take (measurementCount mk)
    let m2 := (m.drop (measurementCount mk)).take (measurementCount body)
    let s1 := run mk m1 s0
    let s2 := run body m2 s1
    let s3 := run (mk ++ body ++ cl) m s0
    s3.phase = s0.phase ∧
    (∀ w ∈ wires cl, s3.basis w = s0.basis w) ∧
    (∀ w, w ∉ wires cl → s3.basis w = s2.basis w) := by
  intro m1 m2 s1 s2 s3
  have hs3 : s3 = run cl (m.drop (measurementCount mk + measurementCount body)) s2 := by
    have hassoc : mk ++ body ++ cl = mk ++ (body ++ cl) := List.append_assoc mk body cl
    change run (mk ++ body ++ cl) m s0 = _
    rw [hassoc, run_append, run_append, List.drop_drop]
  have hs2_eq : s2 = run body (m.drop (measurementCount mk)) s1 := by
    dsimp only [s2, m2]
    exact run_take body (m.drop (measurementCount mk)) s1
  have hbp : s2.phase = (s1.phase ^^ false) := by
    rw [hs2_eq, hbody_phase, Bool.xor_false]
  have hbb : ∀ w ∈ wires cl, s2.basis w = s1.basis w := by
    intro w hw; rw [hs2_eq]; exact hbody_cl w hw
  have hag := run_agrees_on_wires cl (m.drop (measurementCount mk + measurementCount body)) s2 s1 false hbp hbb
  have hcan := hcancel m1 (m.drop (measurementCount mk + measurementCount body))
  refine ⟨?_, ?_, ?_⟩
  · rw [hs3, hag.1, Bool.xor_false, hcan]
  · intro w hw
    rw [hs3, hag.2 w hw, hcan]
  · intro w hw
    rw [hs3]
    exact run_preserves_outside cl _ s2 w hw

/-! ### `regValue` lemmas -/

@[simp] theorem regValue_nil (b : BasisState) : regValue [] b = 0 := rfl

@[simp] theorem regValue_cons (w : Wire) (ws : List Wire) (b : BasisState) :
    regValue (w :: ws) b = b2n (b w) + 2 * regValue ws b := rfl

theorem regValue_append (xs ys : List Wire) (b : BasisState) :
    regValue (xs ++ ys) b = regValue xs b + 2 ^ xs.length * regValue ys b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, regValue_cons, List.length_cons, ih, pow_succ]
    ring

theorem regValue_congr (r : List Wire) (b1 b2 : BasisState)
    (h : ∀ w ∈ r, b1 w = b2 w) : regValue r b1 = regValue r b2 := by
  induction r with
  | nil => rfl
  | cons w ws ih =>
    simp only [regValue_cons]
    rw [h w List.mem_cons_self, ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

theorem regValue_lt (r : List Wire) (b : BasisState) : regValue r b < 2 ^ r.length := by
  induction r with
  | nil => simp
  | cons w ws ih =>
    simp only [regValue_cons, List.length_cons, pow_succ]
    cases b w <;> simp [b2n] <;> omega

theorem regValue_zero_of_allZero {r : List Wire} {b : BasisState} (h : AllZero r b) :
    regValue r b = 0 := by
  induction r with
  | nil => rfl
  | cons w ws ih =>
    simp only [regValue_cons, h w List.mem_cons_self, b2n, Bool.false_eq_true, ↓reduceIte,
      ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]

theorem allZero_of_regValue_zero {r : List Wire} {b : BasisState} (h : regValue r b = 0) :
    AllZero r b := by
  induction r with
  | nil => intro _ hm; nomatch hm
  | cons w ws ih =>
    simp only [regValue_cons] at h
    have hw : b w = false := by cases hbw : b w <;> simp [b2n, hbw] at h ⊢
    have hws : regValue ws b = 0 := by omega
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hw
    · exact ih hws u hu

theorem regValue_not (r : List Wire) (b : BasisState) :
    regValue r (fun w => !b w) + regValue r b = 2 ^ r.length - 1 := by
  induction r with
  | nil => simp
  | cons w ws ih =>
    simp only [regValue_cons, List.length_cons, pow_succ]
    have hpos : 1 ≤ 2 ^ ws.length := Nat.one_le_pow _ _ (by decide)
    cases b w <;> simp [b2n] <;> omega

theorem regValue_allTrue (r : List Wire) (b : BasisState) (h : ∀ w ∈ r, b w = true) :
    regValue r b = 2 ^ r.length - 1 := by
  have h1 := regValue_not r (fun w => !b w)
  have h2 : regValue r (fun w => !b w) = 0 := regValue_zero_of_allZero (fun w hw => by simp [h w hw])
  have h3 : regValue r (fun w => !!b w) = regValue r b := regValue_congr r _ _ (fun w _ => Bool.not_not _)
  rw [h2, h3] at h1
  omega

theorem regValue_writeBit_not_mem (r : List Wire) (b : BasisState) (w : Wire) (v : Bool)
    (hw : w ∉ r) : regValue r (writeBit b w v) = regValue r b :=
  regValue_congr r _ _ (fun u hu => writeBit_ne b (fun he => hw (by subst he; exact hu)) v)

/-! ### Basic register gates (`notReg`, `copyReg`, `fanOut`, `xorWhenFalse`) -/

def notReg : List Wire → Program
  | [] => []
  | w :: ws => .X w :: notReg ws

def copyReg : List Wire → List Wire → Program
  | s :: ss, d :: ds => .CX s d :: copyReg ss ds
  | _, _ => []

def fanOut (c : Wire) : List Wire → Program
  | [] => []
  | y :: ys => .CX c y :: fanOut c ys

def xorWhenFalse (c : Wire) : List Wire → Program
  | [] => []
  | y :: ys => .X y :: .CX c y :: xorWhenFalse c ys

theorem notReg_counts (r : List Wire) :
    progCounts (notReg r) = ⟨0, 0, r.length⟩ := by
  induction r with
  | nil => rfl
  | cons w ws ih =>
    simp only [notReg, progCounts, toffoliCount, measurementCount, Challenge.gateSlots,
      Challenge.instructionSlots, List.map_cons, List.sum_cons, List.length_cons,
      Counts.mk.injEq] at ih ⊢
    omega

theorem notReg_wires (r : List Wire) : wires (notReg r) = r.toFinset := by
  induction r with
  | nil => simp [notReg, wires]
  | cons w ws ih => simp [notReg, wires, Instr.wires, ih]

theorem notReg_physical (r : List Wire) : GatePhysical (notReg r) := by
  induction r with
  | nil => exact gatePhysical_nil
  | cons w ws ih => exact gatePhysical_cons trivial ih

theorem notReg_spec (r : List Wire) (hnd : r.Nodup) (s : State) (m : List Bool) :
    let out := run (notReg r) m s
    out.phase = s.phase ∧
    (∀ w ∈ r, out.basis w = !s.basis w) ∧
    (∀ w, w ∉ r → out.basis w = s.basis w) := by
  induction r generalizing s with
  | nil => exact ⟨rfl, (fun _ h => nomatch h), (fun _ _ => rfl)⟩
  | cons w ws ih =>
    rcases List.nodup_cons.mp hnd with ⟨hwws, hndws⟩
    simp only [notReg, run]
    obtain ⟨hp, hmem, hout⟩ := ih hndws ⟨s.phase, writeBit s.basis w (!s.basis w)⟩
    refine ⟨hp, fun u hu => ?_, fun u hu => ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hu'
      · rw [hout u hwws]; simp
      · rw [hmem u hu']; dsimp only
        rw [writeBit_ne _ (fun he => hwws (by rw [← he]; exact hu'))]
    · have h1 : u ≠ w := fun he => hu (by subst he; exact List.mem_cons_self)
      have h2 : u ∉ ws := fun h => hu (List.mem_cons_of_mem _ h)
      rw [hout u h2]; dsimp only; rw [writeBit_ne _ h1]

theorem notReg_regValue (r : List Wire) (hnd : r.Nodup) (s : State) (m : List Bool) :
    regValue r (run (notReg r) m s).basis = 2 ^ r.length - 1 - regValue r s.basis := by
  obtain ⟨_, hmem, _⟩ := notReg_spec r hnd s m
  have h1 := regValue_congr r (run (notReg r) m s).basis (fun w => !s.basis w) hmem
  have h2 := regValue_not r s.basis
  omega

theorem notReg_inv (r : List Wire) (hnd : r.Nodup) (s : State) (m1 m2 : List Bool) :
    run (notReg r) m2 (run (notReg r) m1 s) = s := by
  obtain ⟨hp1, hm1, ho1⟩ := notReg_spec r hnd s m1
  obtain ⟨hp2, hm2, ho2⟩ := notReg_spec r hnd (run (notReg r) m1 s) m2
  apply state_ext (hp2.trans hp1)
  intro w
  by_cases hw : w ∈ r
  · rw [hm2 w hw, hm1 w hw, Bool.not_not]
  · rw [ho2 w hw, ho1 w hw]

theorem copyReg_counts (xs ys : List Wire) (hlen : xs.length = ys.length) :
    progCounts (copyReg xs ys) = ⟨0, 0, xs.length⟩ := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [copyReg, progCounts, toffoliCount, measurementCount, Challenge.gateSlots] at hlen ⊢
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have h := ih ys hlen
      simp only [copyReg, progCounts, toffoliCount, measurementCount, Challenge.gateSlots,
        Challenge.instructionSlots, List.map_cons, List.sum_cons, List.length_cons,
        Counts.mk.injEq] at h ⊢
      omega

theorem copyReg_wires (xs ys : List Wire) (hlen : xs.length = ys.length) :
    wires (copyReg xs ys) ⊆ (xs ++ ys).toFinset := by
  induction xs generalizing ys with
  | nil => simp [copyReg, wires]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      intro w hw
      simp only [copyReg, wires, Instr.wires, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hw
      simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
      rcases hw with (rfl | rfl) | hrest
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · have h := ih ys hlen hrest
        simp only [List.mem_toFinset, List.mem_append] at h
        rcases h with h1 | h2
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inr h2)

theorem copyReg_physical (xs ys : List Wire) (hnd : (xs ++ ys).Nodup) :
    GatePhysical (copyReg xs ys) := by
  induction xs generalizing ys with
  | nil => exact gatePhysical_nil
  | cons x xs ih =>
    cases ys with
    | nil => exact gatePhysical_nil
    | cons y ys =>
      have hxy : x ≠ y := by
        have hx := (List.nodup_cons.mp hnd).1
        intro he; apply hx; rw [he]; simp
      have hsub : (xs ++ ys).Nodup := by
        have h1 := (List.nodup_cons.mp hnd).2
        have h2 : (xs ++ ys).Sublist (xs ++ y :: ys) :=
          (List.Sublist.refl xs).append (List.sublist_cons_self y ys)
        exact h2.nodup h1
      exact gatePhysical_cons hxy (ih ys hsub)

theorem copyReg_spec (xs ys : List Wire) (hlen : xs.length = ys.length)
    (hnd : (xs ++ ys).Nodup) (s : State) (m : List Bool) :
    let out := run (copyReg xs ys) m s
    out.phase = s.phase ∧
    (∀ (i : Nat) (hi : i < xs.length),
      out.basis ys[i] = (s.basis ys[i] ^^ s.basis xs[i])) ∧
    (∀ w, w ∉ ys → out.basis w = s.basis w) := by
  induction xs generalizing ys s with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, (fun _ hi => nomatch hi), (fun _ _ => rfl)⟩
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hx_not : x ∉ xs ++ y :: ys := (List.nodup_cons.mp hnd).1
      have hrest_nd : (xs ++ y :: ys).Nodup := (List.nodup_cons.mp hnd).2
      have hsub_nd : (xs ++ ys).Nodup :=
        ((List.Sublist.refl xs).append (List.sublist_cons_self y ys)).nodup hrest_nd
      have hy_not_ys : y ∉ ys := (List.nodup_cons.mp (List.nodup_append.mp hrest_nd).2.1).1
      have hy_not_xs : y ∉ xs := by
        have h := (List.nodup_append.mp hrest_nd).2.2
        intro hmem; exact h y hmem y List.mem_cons_self rfl
      simp only [copyReg, run]
      obtain ⟨hp, hget, hout⟩ := ih ys hlen hsub_nd ⟨s.phase, writeBit s.basis y (s.basis y ^^ s.basis x)⟩
      refine ⟨hp, ?_, ?_⟩
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero]
          rw [hout y hy_not_ys]; simp
        | succ j =>
          simp only [List.getElem_cons_succ]
          have hj : j < xs.length := Nat.lt_of_succ_lt_succ hi
          rw [hget j hj]; dsimp only
          have hne1 : ys[j] ≠ y := fun he => hy_not_ys (by rw [← he]; exact List.getElem_mem (hlen ▸ hj))
          have hne2 : xs[j] ≠ y := fun he => hy_not_xs (by rw [← he]; exact List.getElem_mem hj)
          rw [writeBit_ne _ hne1, writeBit_ne _ hne2]
      · intro w hw
        have hwy : w ≠ y := fun he => hw (by subst he; exact List.mem_cons_self)
        have hwys : w ∉ ys := fun h => hw (List.mem_cons_of_mem _ h)
        rw [hout w hwys]; dsimp only; rw [writeBit_ne _ hwy]

theorem copyReg_allZero_regValue (xs ys : List Wire) (hlen : xs.length = ys.length)
    (hnd : (xs ++ ys).Nodup) (s : State) (m : List Bool) (hy0 : AllZero ys s.basis) :
    regValue ys (run (copyReg xs ys) m s).basis = regValue xs s.basis := by
  obtain ⟨_, hget, _⟩ := copyReg_spec xs ys hlen hnd s m
  suffices ∀ (a b : List Wire) (hl : a.length = b.length) (b1 b2 : BasisState),
      (∀ (i : Nat) (hi : i < a.length), b1 b[i] = b2 a[i]) → regValue b b1 = regValue a b2 by
    apply this xs ys hlen _ s.basis
    intro i hi
    rw [hget i hi, hy0 ys[i] (List.getElem_mem (hlen ▸ hi)), Bool.false_xor]
  intro a b hl b1 b2 h
  induction a generalizing b with
  | nil => cases b <;> simp at hl ⊢
  | cons x xs ih =>
    cases b with
    | nil => simp at hl
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [regValue_cons]
      have h0 : b1 y = b2 x := h 0 (Nat.zero_lt_succ _)
      rw [h0, ih ys hl (fun i hi => h (i + 1) (Nat.succ_lt_succ hi))]

theorem copyReg_inv (xs ys : List Wire) (hlen : xs.length = ys.length)
    (hnd : (xs ++ ys).Nodup) (s : State) (m1 m2 : List Bool) :
    run (copyReg xs ys) m2 (run (copyReg xs ys) m1 s) = s := by
  obtain ⟨hp1, hg1, ho1⟩ := copyReg_spec xs ys hlen hnd s m1
  obtain ⟨hp2, hg2, ho2⟩ := copyReg_spec xs ys hlen hnd (run (copyReg xs ys) m1 s) m2
  apply state_ext (hp2.trans hp1)
  intro w
  by_cases hw : w ∈ ys
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    have hix : i < xs.length := hlen.symm ▸ hi
    have hx_not_ys : xs[i] ∉ ys := by
      have hd := (List.nodup_append.mp hnd).2.2
      intro hm; exact hd xs[i] (List.getElem_mem hix) xs[i] hm rfl
    rw [hg2 i hix, hg1 i hix, ho1 xs[i] hx_not_ys]
    cases s.basis ys[i] <;> cases s.basis xs[i] <;> rfl
  · rw [ho2 w hw, ho1 w hw]

theorem fanOut_counts (c : Wire) (r : List Wire) :
    progCounts (fanOut c r) = ⟨0, 0, r.length⟩ := by
  induction r with
  | nil => rfl
  | cons y ys ih =>
    simp only [fanOut, progCounts, toffoliCount, measurementCount, Challenge.gateSlots,
      Challenge.instructionSlots, List.map_cons, List.sum_cons, List.length_cons,
      Counts.mk.injEq] at ih ⊢
    omega

theorem fanOut_wires (c : Wire) (r : List Wire) :
    wires (fanOut c r) ⊆ (c :: r).toFinset := by
  induction r with
  | nil => simp [fanOut, wires]
  | cons y ys ih =>
    intro w hw
    simp only [fanOut, wires, Instr.wires, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hw
    simp only [List.mem_toFinset, List.mem_cons]
    rcases hw with (rfl | rfl) | hrest
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · have h := ih hrest
      simp only [List.mem_toFinset, List.mem_cons] at h
      rcases h with rfl | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h2)

theorem fanOut_physical (c : Wire) (r : List Wire) (hc : c ∉ r) :
    GatePhysical (fanOut c r) := by
  induction r with
  | nil => exact gatePhysical_nil
  | cons y ys ih =>
    have hcy : c ≠ y := fun he => hc (by subst he; exact List.mem_cons_self)
    have hcys : c ∉ ys := fun h => hc (List.mem_cons_of_mem _ h)
    exact gatePhysical_cons hcy (ih hcys)

theorem fanOut_spec (c : Wire) (r : List Wire) (hnd : (c :: r).Nodup) (s : State) (m : List Bool) :
    let out := run (fanOut c r) m s
    out.phase = s.phase ∧
    (∀ w ∈ r, out.basis w = (s.basis w ^^ s.basis c)) ∧
    (∀ w, w ∉ r → out.basis w = s.basis w) := by
  induction r generalizing s with
  | nil => exact ⟨rfl, (fun _ h => nomatch h), (fun _ _ => rfl)⟩
  | cons y ys ih =>
    have hc_not : c ∉ y :: ys := (List.nodup_cons.mp hnd).1
    have hcy : c ≠ y := fun he => hc_not (by subst he; exact List.mem_cons_self)
    have hy_not_ys : y ∉ ys := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hnd' : (c :: ys).Nodup :=
      List.nodup_cons.mpr ⟨fun h => hc_not (List.mem_cons_of_mem _ h),
        (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2⟩
    simp only [fanOut, run]
    obtain ⟨hp, hmem, hout⟩ := ih hnd' ⟨s.phase, writeBit s.basis y (s.basis y ^^ s.basis c)⟩
    refine ⟨hp, fun u hu => ?_, fun u hu => ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hu'
      · rw [hout u hy_not_ys]; simp
      · rw [hmem u hu']; dsimp only
        rw [writeBit_ne _ (fun he => hy_not_ys (by rw [← he]; exact hu')), writeBit_ne _ hcy]
    · have huy : u ≠ y := fun he => hu (by subst he; exact List.mem_cons_self)
      have huys : u ∉ ys := fun h => hu (List.mem_cons_of_mem _ h)
      rw [hout u huys]; dsimp only; rw [writeBit_ne _ huy]

theorem fanOut_inv (c : Wire) (r : List Wire) (hnd : (c :: r).Nodup) (s : State) (m1 m2 : List Bool) :
    run (fanOut c r) m2 (run (fanOut c r) m1 s) = s := by
  obtain ⟨hp1, hm1, ho1⟩ := fanOut_spec c r hnd s m1
  obtain ⟨hp2, hm2, ho2⟩ := fanOut_spec c r hnd (run (fanOut c r) m1 s) m2
  have hc_not : c ∉ r := (List.nodup_cons.mp hnd).1
  apply state_ext (hp2.trans hp1)
  intro w
  by_cases hw : w ∈ r
  · rw [hm2 w hw, hm1 w hw, ho1 c hc_not]
    cases s.basis w <;> cases s.basis c <;> rfl
  · rw [ho2 w hw, ho1 w hw]

theorem xorWhenFalse_counts (c : Wire) (r : List Wire) :
    progCounts (xorWhenFalse c r) = ⟨0, 0, 2 * r.length⟩ := by
  induction r with
  | nil => rfl
  | cons y ys ih =>
    simp only [xorWhenFalse, progCounts, toffoliCount, measurementCount, Challenge.gateSlots,
      Challenge.instructionSlots, List.map_cons, List.sum_cons, List.length_cons,
      Counts.mk.injEq] at ih ⊢
    omega

theorem xorWhenFalse_wires (c : Wire) (r : List Wire) :
    wires (xorWhenFalse c r) ⊆ (c :: r).toFinset := by
  induction r with
  | nil => simp [xorWhenFalse, wires]
  | cons y ys ih =>
    intro w hw
    simp only [xorWhenFalse, wires, Instr.wires, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hw
    simp only [List.mem_toFinset, List.mem_cons]
    rcases hw with rfl | (rfl | rfl) | hrest
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · have h := ih hrest
      simp only [List.mem_toFinset, List.mem_cons] at h
      rcases h with rfl | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inr h2)

theorem xorWhenFalse_physical (c : Wire) (r : List Wire) (hc : c ∉ r) :
    GatePhysical (xorWhenFalse c r) := by
  induction r with
  | nil => exact gatePhysical_nil
  | cons y ys ih =>
    have hcy : c ≠ y := fun he => hc (by subst he; exact List.mem_cons_self)
    have hcys : c ∉ ys := fun h => hc (List.mem_cons_of_mem _ h)
    exact gatePhysical_cons trivial (gatePhysical_cons hcy (ih hcys))

theorem xorWhenFalse_spec (c : Wire) (r : List Wire) (hnd : (c :: r).Nodup)
    (s : State) (m : List Bool) :
    let out := run (xorWhenFalse c r) m s
    out.phase = s.phase ∧
    (∀ w ∈ r, out.basis w = (s.basis w ^^ (!s.basis c))) ∧
    (∀ w, w ∉ r → out.basis w = s.basis w) := by
  induction r generalizing s with
  | nil => exact ⟨rfl, (fun _ h => nomatch h), (fun _ _ => rfl)⟩
  | cons y ys ih =>
    have hc_not : c ∉ y :: ys := (List.nodup_cons.mp hnd).1
    have hcy : c ≠ y := fun he => hc_not (by subst he; exact List.mem_cons_self)
    have hy_not_ys : y ∉ ys := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hnd' : (c :: ys).Nodup :=
      List.nodup_cons.mpr ⟨fun h => hc_not (List.mem_cons_of_mem _ h),
        (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2⟩
    simp only [xorWhenFalse, run]
    have hwb : writeBit (writeBit s.basis y (!s.basis y)) y
        ((writeBit s.basis y (!s.basis y)) y ^^ (writeBit s.basis y (!s.basis y)) c) =
        writeBit s.basis y (s.basis y ^^ !s.basis c) := by
      funext w
      by_cases hwy : w = y
      · subst hwy; simp [writeBit_ne _ hcy]
      · simp [writeBit_ne _ hwy]
    rw [hwb]
    obtain ⟨hp, hmem, hout⟩ := ih hnd' ⟨s.phase, writeBit s.basis y (s.basis y ^^ !s.basis c)⟩
    refine ⟨hp, fun u hu => ?_, fun u hu => ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hu'
      · rw [hout u hy_not_ys]; simp
      · rw [hmem u hu']; dsimp only
        rw [writeBit_ne _ (fun he => hy_not_ys (by rw [← he]; exact hu')), writeBit_ne _ hcy]
    · have huy : u ≠ y := fun he => hu (by subst he; exact List.mem_cons_self)
      have huys : u ∉ ys := fun h => hu (List.mem_cons_of_mem _ h)
      rw [hout u huys]; dsimp only; rw [writeBit_ne _ huy]

theorem xorWhenFalse_inv (c : Wire) (r : List Wire) (hnd : (c :: r).Nodup)
    (s : State) (m1 m2 : List Bool) :
    run (xorWhenFalse c r) m2 (run (xorWhenFalse c r) m1 s) = s := by
  obtain ⟨hp1, hm1, ho1⟩ := xorWhenFalse_spec c r hnd s m1
  obtain ⟨hp2, hm2, ho2⟩ := xorWhenFalse_spec c r hnd (run (xorWhenFalse c r) m1 s) m2
  have hc_not : c ∉ r := (List.nodup_cons.mp hnd).1
  apply state_ext (hp2.trans hp1)
  intro w
  by_cases hw : w ∈ r
  · rw [hm2 w hw, hm1 w hw, ho1 c hc_not]
    cases s.basis w <;> cases s.basis c <;> rfl
  · rw [ho2 w hw, ho1 w hw]

theorem xorWhenFalse_regValue (c : Wire) (r : List Wire) (hnd : (c :: r).Nodup)
    (s : State) (m : List Bool) :
    regValue r (run (xorWhenFalse c r) m s).basis =
      if s.basis c then regValue r s.basis else 2 ^ r.length - 1 - regValue r s.basis := by
  obtain ⟨_, hm, _⟩ := xorWhenFalse_spec c r hnd s m
  cases hbc : s.basis c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 := regValue_congr r (run (xorWhenFalse c r) m s).basis (fun w => !s.basis w)
      (fun w hw => by rw [hm w hw, hbc]; dsimp only; cases s.basis w <;> rfl)
    have h2 := regValue_not r s.basis
    omega
  · simp only [↓reduceIte]
    exact regValue_congr r _ _ (fun w hw => by rw [hm w hw, hbc]; simp)

/-! ## Section 2: Gidney Adder/Subtractor & Out-of-Place Adder -/

def addGidneyStepFwd (aOpt cin : Option Wire) (b co : Wire) : Program :=
  match aOpt, cin with
  | some a, none    => [.CCX a b co]
  | some a, some ci => [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a]
  | none,   some ci => [.CCX ci b co]
  | none,   none    => []

def addGidneyStepBwd (aOpt cin : Option Wire) (b co : Wire) : Program :=
  match aOpt, cin with
  | some a, none    => [.measureX co [] [.CZ a b], .CX a b]
  | some a, some ci => [.CX ci co, .measureX co [] [.CZ a b, .CZ ci b], .CX a b]
  | none,   some ci => [.measureX co [] [.CZ ci b], .CX ci b]
  | none,   none    => []

def addGidney (A B carries : List Wire) (cin cout : Option Wire) : Program :=
  match B with
  | [] => []
  | [b] =>
      let aOpt := A.head?
      match cout with
      | none =>
          (match aOpt with | some a => [.CX a b] | none => []) ++
          (match cin with | some ci => [.CX ci b] | none => [])
      | some co =>
          match aOpt, cin with
          | some a, some ci => [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a, .CX a b]
          | some a, none    => [.CCX a b co, .CX a b]
          | none,   some ci => [.CCX ci b co, .CX ci b]
          | none,   none    => []
  | b :: b' :: bs =>
      match carries with
      | [] => []
      | co :: cs =>
          addGidneyStepFwd A.head? cin b co ++
          addGidney A.tail (b' :: bs) cs (some co) cout ++
          addGidneyStepBwd A.head? cin b co

def subGidney (A B carries : List Wire) (cin cout : Option Wire) : Program :=
  notReg B ++ addGidney A B carries cin cout ++ notReg B

def addGidneyCnt : Nat → Nat → Bool → Bool → Counts
  | _, 0, _, _ => Counts.zero
  | la, 1, hasCin, hasCout =>
      let hasA : Bool := decide (la > 0)
      if !hasCout then
        ⟨0, 0, (if hasA then 1 else 0) + (if hasCin then 1 else 0)⟩
      else
        match hasA, hasCin with
        | true,  true  => ⟨1, 0, 6⟩
        | true,  false => ⟨1, 0, 2⟩
        | false, true  => ⟨1, 0, 2⟩
        | false, false => Counts.zero
  | la, lb + 2, hasCin, hasCout =>
      let hasA : Bool := decide (la > 0)
      let step : Counts :=
        match hasA, hasCin with
        | true,  false => ⟨1, 1, 4⟩
        | true,  true  => ⟨1, 1, 10⟩
        | false, true  => ⟨1, 1, 4⟩
        | false, false => Counts.zero
      step.add (addGidneyCnt (la - 1) (lb + 1) true hasCout)

theorem addGidney_counts (A B cs : List Wire) (cin cout : Option Wire)
    (hcs : B.length - 1 ≤ cs.length) :
    progCounts (addGidney A B cs cin cout) =
      addGidneyCnt A.length B.length cin.isSome cout.isSome := by
  induction B generalizing A cs cin with
  | nil => rfl
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases A <;> cases cin <;> cases cout <;>
        simp [addGidney, addGidneyCnt, progCounts, toffoliCount, measurementCount,
          Challenge.gateSlots, Challenge.instructionSlots, Counts.zero]
    | cons b' bs' =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        simp only [List.length_cons, Nat.add_sub_cancel] at hcs
        have hih := ih A.tail cs' (some co) (by simp; omega)
        cases A with
        | nil =>
          cases cin with
          | none =>
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_nil, List.tail_nil,
              List.nil_append, List.append_nil, List.length_nil, List.length_cons, Option.isSome_none,
              Option.isSome_some, addGidneyCnt, Nat.lt_irrefl, decide_false, Counts.zero, Counts.add,
              Nat.zero_add, Nat.zero_sub] at hih ⊢
            exact hih
          | some ci =>
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_nil, List.tail_nil,
              List.length_nil, List.length_cons, Option.isSome_some, addGidneyCnt, Nat.lt_irrefl,
              decide_false, Nat.zero_sub, progCounts_append] at hih ⊢
            rw [hih]
            rcases addGidneyCnt 0 (bs'.length + 1) true cout.isSome with ⟨t, ms, sl⟩
            simp only [progCounts, toffoliCount, measurementCount, Challenge.gateSlots,
              Challenge.instructionSlots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              List.length_cons, List.length_nil, Counts.add, Counts.mk.injEq]
            omega
        | cons a as =>
          cases cin with
          | none =>
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_cons, List.tail_cons,
              List.length_cons, Option.isSome_none, Option.isSome_some, addGidneyCnt, Nat.zero_lt_succ,
              decide_true, Nat.add_sub_cancel, progCounts_append] at hih ⊢
            rw [hih]
            rcases addGidneyCnt as.length (bs'.length + 1) true cout.isSome with ⟨t, ms, sl⟩
            simp only [progCounts, toffoliCount, measurementCount, Challenge.gateSlots,
              Challenge.instructionSlots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              List.length_cons, List.length_nil, Counts.add, Counts.mk.injEq]
            omega
          | some ci =>
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_cons, List.tail_cons,
              List.length_cons, Option.isSome_some, addGidneyCnt, Nat.zero_lt_succ, decide_true,
              Nat.add_sub_cancel, progCounts_append] at hih ⊢
            rw [hih]
            rcases addGidneyCnt as.length (bs'.length + 1) true cout.isSome with ⟨t, ms, sl⟩
            simp only [progCounts, toffoliCount, measurementCount, Challenge.gateSlots,
              Challenge.instructionSlots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              List.length_cons, List.length_nil, Counts.add, Counts.mk.injEq]
            omega

theorem addGidney_wires (A B cs : List Wire) (cin cout : Option Wire) :
    wires (addGidney A B cs cin cout) ⊆
      (A ++ B ++ cs ++ cin.toList ++ cout.toList).toFinset := by
  induction B generalizing A cs cin with
  | nil => simp [addGidney, wires]
  | cons b bs ih =>
    cases bs with
    | nil =>
      intro w hw
      cases A <;> cases cin <;> cases cout <;>
        simp [addGidney, wires, Instr.wires, correctionWires] at hw ⊢ <;>
        rcases hw with rfl | rfl | rfl | rfl <;> simp
    | cons b' bs' =>
      cases cs with
      | nil => simp [addGidney, wires]
      | cons co cs' =>
        intro w hw
        cases A with
        | nil =>
          have hih := ih [] cs' (some co)
          cases cin with
          | none =>
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_nil, List.tail_nil,
              List.nil_append, List.append_nil] at hw
            have hm := hih hw
            simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList,
              Option.some.injEq] at hm ⊢
            tauto
          | some ci =>
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_nil, List.tail_nil,
              wires_append, Finset.mem_union] at hw
            rcases hw with (h1 | h2) | h3
            · simp [wires, Instr.wires] at h1
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList,
                Option.some.injEq]
              rcases h1 with rfl | rfl | rfl <;> tauto
            · have hm := hih h2
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList,
                Option.some.injEq] at hm ⊢
              tauto
            · simp [wires, Instr.wires, correctionWires] at h3
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList,
                Option.some.injEq]
              rcases h3 with rfl | rfl | rfl <;> tauto
        | cons a as =>
          have hih := ih as cs' (some co)
          cases cin with
          | none =>
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_cons, List.tail_cons,
              wires_append, Finset.mem_union] at hw
            rcases hw with (h1 | h2) | h3
            · simp [wires, Instr.wires] at h1
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList,
                Option.some.injEq]
              rcases h1 with rfl | rfl | rfl <;> tauto
            · have hm := hih h2
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList,
                Option.some.injEq] at hm ⊢
              tauto
            · simp [wires, Instr.wires, correctionWires] at h3
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList,
                Option.some.injEq]
              rcases h3 with rfl | rfl | rfl <;> tauto
          | some ci =>
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_cons, List.tail_cons,
              wires_append, Finset.mem_union] at hw
            rcases hw with (h1 | h2) | h3
            · simp [wires, Instr.wires] at h1
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList,
                Option.some.injEq]
              rcases h1 with rfl | rfl | rfl | rfl <;> tauto
            · have hm := hih h2
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList,
                Option.some.injEq] at hm ⊢
              tauto
            · simp [wires, Instr.wires, correctionWires] at h3
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, Option.mem_toList,
                Option.some.injEq]
              rcases h3 with rfl | rfl | rfl | rfl <;> tauto

theorem addGidney_physical (A B cs : List Wire) (cin cout : Option Wire)
    (hnd : (A ++ B ++ cs ++ cin.toList ++ cout.toList).Nodup) :
    GatePhysical (addGidney A B cs cin cout) := by
  induction B generalizing A cs cin with
  | nil => exact gatePhysical_nil
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases A with
      | nil =>
        cases cin with
        | none =>
          cases cout <;> simp [addGidney] <;> exact gatePhysical_nil
        | some ci =>
          have hsub2 : [b, ci].Sublist ([] ++ [b] ++ cs ++ [ci] ++ cout.toList) := by
            simp only [List.nil_append, List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.nil_sublist _)))
          have hbci : b ≠ ci := nodup2 (hsub2.nodup hnd)
          cases cout with
          | none =>
            simp only [addGidney, List.head?_nil, List.nil_append]
            exact gatePhysical_cons hbci.symm gatePhysical_nil
          | some co =>
            have hsub3 : [b, ci, co].Sublist ([] ++ [b] ++ cs ++ [ci] ++ [co]) := by
              simp only [List.nil_append, List.cons_append, List.append_assoc]
              exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right (List.Sublist.refl _))
            obtain ⟨_, hbco, hcico⟩ := nodup3 (hsub3.nodup hnd)
            simp only [addGidney, List.head?_nil]
            exact gatePhysical_cons ⟨hbci.symm, hcico, hbco⟩ (gatePhysical_cons hbci.symm gatePhysical_nil)
      | cons a as =>
        have hab : a ≠ b := by
          have h := (List.nodup_cons.mp hnd).1
          intro he; apply h; simp [he]
        cases cin with
        | none =>
          cases cout with
          | none =>
            simp only [addGidney, List.head?_cons, List.append_nil]
            exact gatePhysical_cons hab gatePhysical_nil
          | some co =>
            have hac : a ≠ co := by
              have h := (List.nodup_cons.mp hnd).1
              intro he; apply h; simp [he]
            have hbc : b ≠ co := by
              have hsub : [b, co].Sublist (a :: as ++ [b] ++ cs ++ ([] : List Wire) ++ [co]) := by
                simp only [List.cons_append, List.nil_append, List.append_assoc]
                exact List.Sublist.cons _ (List.sublist_append_of_sublist_right
                  (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right (List.Sublist.refl _))))
              exact nodup2 (hsub.nodup (by simpa using hnd))
            simp only [addGidney, List.head?_cons]
            exact gatePhysical_cons ⟨hab, hac, hbc⟩ (gatePhysical_cons hab gatePhysical_nil)
        | some ci =>
          have hsub_abci : [a, b, ci].Sublist (a :: as ++ [b] ++ cs ++ [ci] ++ cout.toList) := by
            simp only [List.cons_append, List.nil_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.nil_sublist _)))))
          obtain ⟨hab', haci, hbci⟩ := nodup3 (hsub_abci.nodup hnd)
          cases cout with
          | none =>
            simp only [addGidney, List.head?_cons]
            exact gatePhysical_cons hab' (gatePhysical_cons hbci.symm gatePhysical_nil)
          | some co =>
            have hsub4 : [a, b, ci, co].Sublist (a :: as ++ [b] ++ cs ++ [ci] ++ [co]) := by
              simp only [List.cons_append, List.nil_append, List.append_assoc]
              exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right (List.Sublist.refl _))))
            obtain ⟨⟨_, _, haco⟩, ⟨_, hbco⟩, hcico⟩ := nodup4 (hsub4.nodup hnd)
            simp only [addGidney, List.head?_cons]
            exact gatePhysical_cons haci.symm
              (gatePhysical_cons hbci.symm
                (gatePhysical_cons ⟨hab', haco, hbco⟩
                  (gatePhysical_cons hcico
                    (gatePhysical_cons haci.symm
                      (gatePhysical_cons hab' gatePhysical_nil)))))
    | cons b' bs' =>
      cases cs with
      | nil => exact gatePhysical_nil
      | cons co cs' =>
        have hnd_next : (A.tail ++ (b' :: bs') ++ cs' ++ (some co).toList ++ cout.toList).Nodup := by
          have hperm : List.Perm
              (A.tail ++ (b' :: bs') ++ cs' ++ [co] ++ cout.toList)
              (A.tail ++ (b' :: bs') ++ (co :: cs') ++ cout.toList) := by
            simp only [List.append_assoc]
            refine List.Perm.append_left A.tail (List.Perm.append_left (b' :: bs') ?_)
            have hp : List.Perm (cs' ++ [co]) (co :: cs') := List.perm_append_singleton co cs'
            simpa only [List.append_assoc] using hp.append_right cout.toList
          apply hperm.nodup_iff.mpr
          have hsub : (A.tail ++ (b' :: bs') ++ (co :: cs') ++ cout.toList).Sublist
              (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList ++ cout.toList) := by
            have hA : A.tail.Sublist A := by cases A <;> simp
            have hB : (b' :: bs').Sublist (b :: b' :: bs') := List.sublist_cons_self _ _
            have h3 : (A.tail ++ (b' :: bs') ++ (co :: cs')).Sublist
                (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList) :=
              ((hA.append hB).append (List.Sublist.refl (co :: cs'))).trans (List.sublist_append_left _ _)
            exact h3.append (List.Sublist.refl cout.toList)
          exact hsub.nodup hnd
        have hih := ih A.tail cs' (some co) hnd_next
        cases A with
        | nil =>
          cases cin with
          | none =>
            simpa [addGidney, addGidneyStepFwd, addGidneyStepBwd] using hih
          | some ci =>
            have hsub3 : [b, co, ci].Sublist
                ([] ++ (b :: b' :: bs') ++ (co :: cs') ++ [ci] ++ cout.toList) := by
              simp only [List.nil_append, List.cons_append, List.append_assoc]
              exact List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                  (List.Sublist.cons₂ _ (List.nil_sublist _))))))
            obtain ⟨hbco, hbci, hcoci⟩ := nodup3 (hsub3.nodup hnd)
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_nil, List.tail_nil]
            apply gatePhysical_append (gatePhysical_append _ hih) _
            · exact gatePhysical_cons ⟨hbci.symm, hcoci.symm, hbco⟩ gatePhysical_nil
            · exact gatePhysical_cons ⟨(fun _ h => nomatch h), (fun c hc => by
                simp only [List.mem_singleton] at hc; subst hc; exact hbci.symm)⟩
                (gatePhysical_cons hbci.symm gatePhysical_nil)
        | cons a as =>
          cases cin with
          | none =>
            have hsub3 : [a, b, co].Sublist
                ((a :: as) ++ (b :: b' :: bs') ++ (co :: cs') ++ ([] : List Wire) ++ cout.toList) := by
              simp only [List.cons_append, List.append_assoc]
              exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                  (List.Sublist.cons₂ _ (List.nil_sublist _))))))
            obtain ⟨hab, haco, hbco⟩ := nodup3 (hsub3.nodup (by simpa using hnd))
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_cons, List.tail_cons]
            apply gatePhysical_append (gatePhysical_append _ hih) _
            · exact gatePhysical_cons ⟨hab, haco, hbco⟩ gatePhysical_nil
            · exact gatePhysical_cons ⟨(fun _ h => nomatch h), (fun c hc => by
                simp only [List.mem_singleton] at hc; subst hc; exact hab)⟩
                (gatePhysical_cons hab gatePhysical_nil)
          | some ci =>
            have hsub4 : [a, b, co, ci].Sublist
                ((a :: as) ++ (b :: b' :: bs') ++ (co :: cs') ++ [ci] ++ cout.toList) := by
              simp only [List.cons_append, List.append_assoc]
              exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                  (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                    (List.Sublist.cons₂ _ (List.nil_sublist _))))))))
            obtain ⟨⟨hab, haco, haci⟩, ⟨hbco, hbci⟩, hcoci⟩ := nodup4 (hsub4.nodup hnd)
            simp only [addGidney, addGidneyStepFwd, addGidneyStepBwd, List.head?_cons, List.tail_cons]
            apply gatePhysical_append (gatePhysical_append _ hih) _
            · exact gatePhysical_cons haci.symm
                (gatePhysical_cons hbci.symm
                  (gatePhysical_cons ⟨hab, haco, hbco⟩
                    (gatePhysical_cons hcoci.symm
                      (gatePhysical_cons haci.symm gatePhysical_nil))))
            · exact gatePhysical_cons hcoci.symm
                (gatePhysical_cons ⟨(fun _ h => nomatch h), (fun c hc => by
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hc
                  rcases hc with rfl | rfl
                  · exact hab
                  · exact hbci.symm)⟩
                  (gatePhysical_cons hab gatePhysical_nil))

private theorem addGidney_step_fwd_bwd
    (aOpt cin : Option Wire) (b co : Wire)
    (hnd : (aOpt.toList ++ [b, co] ++ cin.toList).Nodup)
    (s : State) (hco0 : s.basis co = false) :
    let av := match aOpt with | some a => s.basis a | none => false
    let cv := match cin with | some ci => s.basis ci | none => false
    let s1 := run (addGidneyStepFwd aOpt cin b co) [] s
    s1.phase = s.phase ∧
    s1.basis co = maj av (s.basis b) cv ∧
    (∀ w, w ≠ b → w ≠ co → s1.basis w = s.basis w) ∧
    (∀ (s2 : State) (m : List Bool),
      s2.phase = s.phase →
      (∀ w ∈ aOpt.toList ++ [b, co] ++ cin.toList, s2.basis w = s1.basis w) →
      let s3 := run (addGidneyStepBwd aOpt cin b co) m s2
      s3.phase = s.phase ∧
      s3.basis b = (av ^^ s.basis b ^^ cv) ∧
      s3.basis co = false ∧
      (∀ w, w ≠ b → w ≠ co → s3.basis w = s2.basis w)) := by
  cases aOpt with
  | none =>
    cases cin with
    | none =>
      simp only [addGidneyStepFwd, addGidneyStepBwd, Option.toList_none, List.nil_append,
        List.append_nil, run, maj, Bool.false_and, Bool.false_xor, Bool.xor_false, Bool.and_false]
      refine ⟨trivial, hco0, (fun _ _ _ => trivial), ?_⟩
      intro s2 m hph hag
      have h1 : s2.basis b = s.basis b := hag b (by simp)
      have h2 : s2.basis co = s.basis co := hag co (by simp)
      exact ⟨hph, h1, h2.trans hco0, fun _ _ _ => trivial⟩
    | some ci =>
      obtain ⟨hbco, hbci, hcoci⟩ := nodup3 (by simpa using hnd : [b, co, ci].Nodup)
      simp only [addGidneyStepFwd, addGidneyStepBwd]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · simp [run, writeBit_self, hco0, maj, Bool.and_comm]
      · intro w hwb hwco; simp [run, writeBit_ne _ hwco]
      · intro s2 m hph hag
        have hb2 : s2.basis b = s.basis b := by
          have := hag b (by simp); simp [run, writeBit_ne _ hbco] at this; exact this
        have hci2 : s2.basis ci = s.basis ci := by
          have := hag ci (by simp); simp [run, writeBit_ne _ hcoci.symm] at this; exact this
        have hco2 : s2.basis co = (s.basis ci && s.basis b) := by
          have := hag co (by simp); simp [run, writeBit_self, hco0] at this; exact this
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [run, measureAndCorrect, correct]
          cases hm : m.headD false
          · simp [correct, hph]
          · simp only [↓reduceIte, correct, hph, hco2, writeBit_ne _ hcoci.symm,
              writeBit_ne _ hbco, hci2, hb2]
            cases s.phase <;> cases s.basis ci <;> cases s.basis b <;> rfl
        · simp only [run, measureAndCorrect, correct_basis, writeBit_self,
            writeBit_ne _ hbco, writeBit_ne _ hcoci.symm, hb2, hci2]
          cases s.basis b <;> cases s.basis ci <;> rfl
        · simp only [run, measureAndCorrect, correct_basis, writeBit_ne _ hbco.symm, writeBit_self]
        · intro w hwb hwco
          simp only [run, measureAndCorrect, correct_basis, writeBit_ne _ hwb, writeBit_ne _ hwco]
  | some a =>
    cases cin with
    | none =>
      obtain ⟨hab, haco, hbco⟩ := nodup3 (by simpa using hnd : [a, b, co].Nodup)
      simp only [addGidneyStepFwd, addGidneyStepBwd]
      refine ⟨rfl, ?_, ?_, ?_⟩
      · simp [run, writeBit_self, hco0, maj]
      · intro w hwb hwco; simp [run, writeBit_ne _ hwco]
      · intro s2 m hph hag
        have ha2 : s2.basis a = s.basis a := by
          have := hag a (by simp); simp [run, writeBit_ne _ haco] at this; exact this
        have hb2 : s2.basis b = s.basis b := by
          have := hag b (by simp); simp [run, writeBit_ne _ hbco] at this; exact this
        have hco2 : s2.basis co = (s.basis a && s.basis b) := by
          have := hag co (by simp); simp [run, writeBit_self, hco0] at this; exact this
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [run, measureAndCorrect, correct]
          cases hm : m.headD false
          · simp [correct, hph]
          · simp only [↓reduceIte, correct, hph, hco2, writeBit_ne _ haco,
              writeBit_ne _ hbco, ha2, hb2]
            cases s.phase <;> cases s.basis a <;> cases s.basis b <;> rfl
        · simp only [run, measureAndCorrect, correct_basis, writeBit_self,
            writeBit_ne _ hbco, writeBit_ne _ haco, ha2, hb2]
          cases s.basis a <;> cases s.basis b <;> rfl
        · simp only [run, measureAndCorrect, correct_basis, writeBit_ne _ hbco.symm, writeBit_self]
        · intro w hwb hwco
          simp only [run, measureAndCorrect, correct_basis, writeBit_ne _ hwb, writeBit_ne _ hwco]
    | some ci =>
      obtain ⟨⟨hab, haco, haci⟩, ⟨hbco, hbci⟩, hcoci⟩ := nodup4 (by simpa using hnd : [a, b, co, ci].Nodup)
      simp only [addGidneyStepFwd, addGidneyStepBwd]
      have hs1_co : (run [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a] [] s).basis co =
          maj (s.basis a) (s.basis b) (s.basis ci) := by
        simp only [run, writeBit_ne _ haco, writeBit_ne _ haco.symm, writeBit_self,
          writeBit_ne _ hcoci, writeBit_ne _ hcoci.symm, writeBit_ne _ hbco, writeBit_ne _ hbco.symm,
          writeBit_ne _ hab, writeBit_ne _ hab.symm, writeBit_ne _ haci, writeBit_ne _ haci.symm,
          writeBit_ne _ hbci, writeBit_ne _ hbci.symm, hco0, maj]
        cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl
      have hs1_b : (run [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a] [] s).basis b =
          (s.basis b ^^ s.basis ci) := by
        simp only [run, writeBit_ne _ hab, writeBit_ne _ hab.symm, writeBit_ne _ hbco,
          writeBit_ne _ hbco.symm, writeBit_self, writeBit_ne _ haci, writeBit_ne _ haci.symm,
          writeBit_ne _ hbci, writeBit_ne _ hbci.symm]
      have hs1_out : ∀ w, w ≠ b → w ≠ co →
          (run [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a] [] s).basis w = s.basis w := by
        intro w hwb hwco
        by_cases hwa : w = a
        · subst hwa
          simp only [run, writeBit_self, writeBit_ne _ haco, writeBit_ne _ haco.symm,
            writeBit_ne _ hab, writeBit_ne _ hab.symm, writeBit_ne _ haci, writeBit_ne _ haci.symm,
            writeBit_ne _ hbco, writeBit_ne _ hbco.symm, writeBit_ne _ hbci, writeBit_ne _ hbci.symm,
            writeBit_ne _ hcoci, writeBit_ne _ hcoci.symm]
          cases s.basis w <;> cases s.basis ci <;> rfl
        · simp only [run, writeBit_ne _ hwa, writeBit_ne _ hwco, writeBit_ne _ hwb]
      refine ⟨rfl, hs1_co, hs1_out, ?_⟩
      intro s2 m hph hag
      have ha2 : s2.basis a = s.basis a := (hag a (by simp)).trans (hs1_out a hab haco)
      have hb2 : s2.basis b = (s.basis b ^^ s.basis ci) := (hag b (by simp)).trans hs1_b
      have hci2 : s2.basis ci = s.basis ci := (hag ci (by simp)).trans (hs1_out ci hbci.symm hcoci.symm)
      have hco2 : s2.basis co = maj (s.basis a) (s.basis b) (s.basis ci) := (hag co (by simp)).trans hs1_co
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [run, measureAndCorrect, correct]
        cases hm : m.headD false
        · simp [correct, hph]
        · simp only [↓reduceIte, correct, hph, writeBit_self, writeBit_ne _ haco,
            writeBit_ne _ hbco, writeBit_ne _ hcoci.symm, ha2, hb2, hci2, hco2, maj]
          cases s.phase <;> cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl
      · simp only [run, measureAndCorrect, correct_basis, writeBit_self, writeBit_ne _ hbco,
          writeBit_ne _ haco, ha2, hb2]
        cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl
      · simp only [run, measureAndCorrect, correct_basis, writeBit_ne _ hbco.symm, writeBit_self]
      · intro w hwb hwco
        simp only [run, measureAndCorrect, correct_basis, writeBit_ne _ hwb, writeBit_ne _ hwco]

/-- Master specification for `addGidney` (`1 ≤ B.length`, `A.length ≤ B.length`,
    `B.length - 1 ≤ cs.length`, `AllZero cs`, `cout` clean if present). -/
theorem addGidney_spec (A B cs : List Wire) (cin cout : Option Wire)
    (hnd : (A ++ B ++ cs ++ cin.toList ++ cout.toList).Nodup)
    (hBne : B ≠ []) (hAB : A.length ≤ B.length) (hcs : B.length - 1 ≤ cs.length)
    (s : State) (m : List Bool)
    (hcs0 : AllZero cs s.basis)
    (hcout0 : ∀ co, cout = some co → s.basis co = false) :
    let out := run (addGidney A B cs cin cout) m s
    let cinVal := match cin with | some ci => b2n (s.basis ci) | none => 0
    out.phase = s.phase ∧
    (match cout with
     | some co =>
         regValue B out.basis + 2 ^ B.length * b2n (out.basis co) =
           regValue B s.basis + regValue A s.basis + cinVal
     | none =>
         regValue B out.basis = (regValue B s.basis + regValue A s.basis + cinVal) % 2 ^ B.length) ∧
    (∀ w, w ∉ B ++ cout.toList → out.basis w = s.basis w) := by
  dsimp only
  induction B generalizing A cs cin s m with
  | nil => exact absurd rfl hBne
  | cons b bs ih =>
    cases bs with
    | nil =>
      have hA_len : A.length ≤ 1 := by simpa using hAB
      cases A with
      | nil =>
        cases cin with
        | none =>
          cases cout with
          | none =>
            simp only [addGidney, List.head?_nil, List.append_nil, run, regValue_cons, regValue_nil,
              List.length_singleton, pow_one, Nat.mul_zero, Nat.add_zero]
            refine ⟨trivial, ?_, fun _ _ => trivial⟩
            cases s.basis b <;> decide
          | some co =>
            simp only [addGidney, List.head?_nil, run, regValue_cons, regValue_nil,
              List.length_singleton, pow_one, hcout0 co rfl, b2n, Bool.false_eq_true, ↓reduceIte,
              Nat.mul_zero, Nat.add_zero]
            exact ⟨trivial, trivial, fun _ _ => trivial⟩
        | some ci =>
          have hbci : b ≠ ci := by
            have hsub : [b, ci].Sublist ([] ++ [b] ++ cs ++ [ci] ++ cout.toList) := by
              simp only [List.nil_append, List.cons_append, List.append_assoc]
              exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.nil_sublist _)))
            exact nodup2 (hsub.nodup hnd)
          cases cout with
          | none =>
            simp only [addGidney, List.head?_nil, List.nil_append, run, regValue_cons, regValue_nil,
              List.length_singleton, pow_one, Nat.mul_zero, Nat.add_zero, writeBit_self]
            refine ⟨trivial, ?_, ?_⟩
            · cases s.basis b <;> cases s.basis ci <;> decide
            · intro w hw
              simp only [Option.toList_none, List.append_nil, List.mem_singleton] at hw
              exact writeBit_ne _ hw _
          | some co =>
            have hsub3 : [b, ci, co].Sublist ([] ++ [b] ++ cs ++ [ci] ++ [co]) := by
              simp only [List.nil_append, List.cons_append, List.append_assoc]
              exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right (List.Sublist.refl _))
            obtain ⟨_, hbco, hcico⟩ := nodup3 (hsub3.nodup hnd)
            simp only [addGidney, List.head?_nil, run, regValue_cons, regValue_nil,
              List.length_singleton, pow_one, Nat.mul_zero, Nat.add_zero, writeBit_self,
              writeBit_ne _ hbco, writeBit_ne _ hbco.symm, writeBit_ne _ hcico,
              writeBit_ne _ hcico.symm, writeBit_ne _ hbci, writeBit_ne _ hbci.symm, hcout0 co rfl]
            refine ⟨trivial, ?_, ?_⟩
            · cases s.basis b <;> cases s.basis ci <;> decide
            · intro w hw
              simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or] at hw
              rw [writeBit_ne _ hw.1, writeBit_ne _ hw.2]
      | cons a as =>
        cases as with
        | cons _ _ => simp at hA_len
        | nil =>
          have hab : a ≠ b := by
            have h := (List.nodup_cons.mp hnd).1; intro he; apply h; simp [he]
          cases cin with
          | none =>
            cases cout with
            | none =>
              simp only [addGidney, List.head?_cons, List.append_nil, run, regValue_cons, regValue_nil,
                List.length_singleton, pow_one, Nat.mul_zero, Nat.add_zero, writeBit_self]
              refine ⟨trivial, ?_, ?_⟩
              · cases s.basis a <;> cases s.basis b <;> decide
              · intro w hw
                simp only [Option.toList_none, List.append_nil, List.mem_singleton] at hw
                exact writeBit_ne _ hw _
            | some co =>
              have hsub3 : [a, b, co].Sublist ([a] ++ [b] ++ cs ++ ([] : List Wire) ++ [co]) := by
                simp only [List.cons_append, List.nil_append, List.append_assoc]
                exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _
                  (List.sublist_append_of_sublist_right (List.Sublist.refl _)))
              obtain ⟨_, haco, hbco⟩ := nodup3 (hsub3.nodup (by simpa using hnd))
              simp only [addGidney, List.head?_cons, run, regValue_cons, regValue_nil,
                List.length_singleton, pow_one, Nat.mul_zero, Nat.add_zero, writeBit_self,
                writeBit_ne _ hbco, writeBit_ne _ hbco.symm, writeBit_ne _ haco,
                writeBit_ne _ haco.symm, writeBit_ne _ hab, writeBit_ne _ hab.symm, hcout0 co rfl]
              refine ⟨trivial, ?_, ?_⟩
              · cases s.basis a <;> cases s.basis b <;> decide
              · intro w hw
                simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or] at hw
                rw [writeBit_ne _ hw.1, writeBit_ne _ hw.2]
          | some ci =>
            have hsub3 : [a, b, ci].Sublist ([a] ++ [b] ++ cs ++ [ci] ++ cout.toList) := by
              simp only [List.cons_append, List.nil_append, List.append_assoc]
              exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _
                (List.sublist_append_of_sublist_right (List.Sublist.cons₂ _ (List.nil_sublist _))))
            obtain ⟨_, haci, hbci⟩ := nodup3 (hsub3.nodup hnd)
            cases cout with
            | none =>
              simp only [addGidney, List.head?_cons, List.cons_append, List.nil_append, run,
                regValue_cons, regValue_nil, List.length_singleton, pow_one, Nat.mul_zero,
                Nat.add_zero, writeBit_self, writeBit_ne _ hbci, writeBit_ne _ hbci.symm,
                writeBit_ne _ hab, writeBit_ne _ hab.symm]
              refine ⟨trivial, ?_, ?_⟩
              · cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> decide
              · intro w hw
                simp only [Option.toList_none, List.append_nil, List.mem_singleton] at hw
                rw [writeBit_ne _ hw, writeBit_ne _ hw]
            | some co =>
              have hsub4 : [a, b, ci, co].Sublist ([a] ++ [b] ++ cs ++ [ci] ++ [co]) := by
                simp only [List.cons_append, List.nil_append, List.append_assoc]
                exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _
                  (List.sublist_append_of_sublist_right (List.Sublist.refl _)))
              obtain ⟨⟨_, _, haco⟩, ⟨_, hbco⟩, hcico⟩ := nodup4 (hsub4.nodup hnd)
              simp only [addGidney, List.head?_cons, run, regValue_cons, regValue_nil,
                List.length_singleton, pow_one, Nat.mul_zero, Nat.add_zero]
              refine ⟨trivial, ?_, ?_⟩
              · simp only [writeBit_self, writeBit_ne _ hbco, writeBit_ne _ hbco.symm,
                  writeBit_ne _ haco, writeBit_ne _ haco.symm, writeBit_ne _ hab,
                  writeBit_ne _ hab.symm, writeBit_ne _ haci, writeBit_ne _ haci.symm,
                  writeBit_ne _ hbci, writeBit_ne _ hbci.symm, writeBit_ne _ hcico,
                  writeBit_ne _ hcico.symm, hcout0 co rfl]
                cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> decide
              · intro w hw
                simp only [Option.toList_some, List.mem_append, List.mem_singleton, not_or] at hw
                by_cases hwa : w = a
                · subst hwa
                  simp only [writeBit_ne _ hw.1, writeBit_ne _ (Ne.symm hw.1), writeBit_self,
                    writeBit_ne _ hw.2, writeBit_ne _ (Ne.symm hw.2), writeBit_ne _ haci,
                    writeBit_ne _ haci.symm, writeBit_ne _ hbci, writeBit_ne _ hbci.symm,
                    writeBit_ne _ hbco, writeBit_ne _ hbco.symm, writeBit_ne _ hcico,
                    writeBit_ne _ hcico.symm]
                  cases s.basis w <;> cases s.basis ci <;> rfl
                · simp only [writeBit_ne _ hw.1, writeBit_ne _ hwa, writeBit_ne _ hw.2]
    | cons b' bs' =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        have hco0 : s.basis co = false := hcs0 co List.mem_cons_self
        have hcs'0 : AllZero cs' s.basis := fun w hw => hcs0 w (List.mem_cons_of_mem _ hw)
        have hnd_step : (A.head?.toList ++ [b, co] ++ cin.toList).Nodup := by
          have hsub : (A.head?.toList ++ [b, co] ++ cin.toList).Sublist
              (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList ++ cout.toList) := by
            have hA : A.head?.toList.Sublist A := by cases A <;> simp
            have hB : [b].Sublist (b :: b' :: bs') := List.Sublist.cons₂ _ (List.nil_sublist _)
            have hC : [co].Sublist (co :: cs') := List.Sublist.cons₂ _ (List.nil_sublist _)
            have h1 : (A.head?.toList ++ [b, co]).Sublist (A ++ (b :: b' :: bs') ++ (co :: cs')) := by
              simpa only [List.append_assoc] using ((hA.append hB).append hC)
            exact (h1.append (List.Sublist.refl cin.toList)).trans (List.sublist_append_left _ _)
          exact hsub.nodup hnd
        have hnd_next : (A.tail ++ (b' :: bs') ++ cs' ++ (some co).toList ++ cout.toList).Nodup := by
          have hperm : List.Perm
              (A.tail ++ (b' :: bs') ++ cs' ++ [co] ++ cout.toList)
              (A.tail ++ (b' :: bs') ++ (co :: cs') ++ cout.toList) := by
            simp only [List.append_assoc]
            refine List.Perm.append_left A.tail (List.Perm.append_left (b' :: bs') ?_)
            have hp : List.Perm (cs' ++ [co]) (co :: cs') := List.perm_append_singleton co cs'
            simpa only [List.append_assoc] using hp.append_right cout.toList
          apply hperm.nodup_iff.mpr
          have hsub : (A.tail ++ (b' :: bs') ++ (co :: cs') ++ cout.toList).Sublist
              (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList ++ cout.toList) := by
            have hA : A.tail.Sublist A := by cases A <;> simp
            have hB : (b' :: bs').Sublist (b :: b' :: bs') := List.sublist_cons_self _ _
            have h3 : (A.tail ++ (b' :: bs') ++ (co :: cs')).Sublist
                (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList) :=
              ((hA.append hB).append (List.Sublist.refl (co :: cs'))).trans (List.sublist_append_left _ _)
            exact h3.append (List.Sublist.refl cout.toList)
          exact hsub.nodup hnd
        have hb_not_next : b ∉ (b' :: bs') ++ cout.toList := by
          have hsub : (b :: ((b' :: bs') ++ cout.toList)).Sublist
              (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList ++ cout.toList) := by
            simp only [List.append_assoc]
            exact List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ ((List.Sublist.refl (b' :: bs')).append
                (List.sublist_append_of_sublist_right
                  (List.sublist_append_of_sublist_right (List.Sublist.refl cout.toList)))))
          exact (List.nodup_cons.mp (hsub.nodup hnd)).1
        have hco_not_next : co ∉ (b' :: bs') ++ cout.toList := by
          have hperm : List.Perm (co :: ((b' :: bs') ++ cout.toList))
              ((b' :: bs') ++ [co] ++ cout.toList) := by
            simp only [List.append_assoc]; exact List.perm_middle.symm
          have hsub : ((b' :: bs') ++ [co] ++ cout.toList).Sublist
              (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList ++ cout.toList) := by
            simp only [List.append_assoc]
            exact List.sublist_append_of_sublist_right
              (List.Sublist.cons _ ((List.Sublist.refl (b' :: bs')).append
                (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                  (List.sublist_append_of_sublist_right (List.Sublist.refl cout.toList))))))
          exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
        have hdisj_step_next : ∀ w ∈ A.head?.toList ++ [b, co] ++ cin.toList,
            w ∉ (b' :: bs') ++ cout.toList := by
          intro w hw hmem
          have hperm : List.Perm
              ((A.head?.toList ++ [b, co] ++ cin.toList) ++ ((b' :: bs') ++ cout.toList))
              (A.head?.toList ++ (b :: b' :: bs') ++ [co] ++ cin.toList ++ cout.toList) := by
            simp only [List.append_assoc]
            refine List.Perm.append_left A.head?.toList (List.Perm.cons b ?_)
            have hp1 := List.perm_append_comm_assoc (co :: cin.toList) (b' :: bs') cout.toList
            exact hp1.trans (List.Perm.append_left (b' :: bs') (by simp))
          have hsub : (A.head?.toList ++ (b :: b' :: bs') ++ [co] ++ cin.toList ++ cout.toList).Sublist
              (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList ++ cout.toList) := by
            have hA : A.head?.toList.Sublist A := by cases A <;> simp
            have hC : [co].Sublist (co :: cs') := List.Sublist.cons₂ _ (List.nil_sublist _)
            exact (((hA.append (List.Sublist.refl (b :: b' :: bs'))).append hC).append
              (List.Sublist.refl cin.toList)).append (List.Sublist.refl cout.toList)
          have hnd_all := hperm.nodup_iff.mpr (hsub.nodup hnd)
          exact (List.nodup_append.mp hnd_all).2.2 w hw w hmem rfl
        have hb_not_A_tail : b ∉ A.tail := by
          have hsub : (A.tail ++ [b]).Sublist
              (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList ++ cout.toList) := by
            have hA : A.tail.Sublist A := by cases A <;> simp
            simp only [List.append_assoc]
            exact hA.append (List.Sublist.cons₂ _ (List.nil_sublist _))
          have hd := (List.nodup_append.mp (hsub.nodup hnd)).2.2
          intro hm; exact hd b hm b List.mem_cons_self rfl
        have hco_not_A_tail : co ∉ A.tail := by
          have hsub : (A.tail ++ [co]).Sublist
              (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList ++ cout.toList) := by
            have hA : A.tail.Sublist A := by cases A <;> simp
            simp only [List.append_assoc]
            exact hA.append (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.nil_sublist _)))
          have hd := (List.nodup_append.mp (hsub.nodup hnd)).2.2
          intro hm; exact hd co hm co List.mem_cons_self rfl
        have hb_not_cs' : b ∉ cs' := by
          have hsub : (b :: cs').Sublist
              (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList ++ cout.toList) := by
            simp only [List.append_assoc]
            exact List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons _ (List.sublist_append_left _ _))))
          exact (List.nodup_cons.mp (hsub.nodup hnd)).1
        have hco_not_cs' : co ∉ cs' := by
          have hsub : (co :: cs').Sublist
              (A ++ (b :: b' :: bs') ++ (co :: cs') ++ cin.toList ++ cout.toList) := by
            simp only [List.append_assoc]
            exact List.sublist_append_of_sublist_right
              (List.sublist_append_of_sublist_right (List.sublist_append_left _ _))
          exact (List.nodup_cons.mp (hsub.nodup hnd)).1
        obtain ⟨hs1_ph, hs1_co, hs1_out, hbwd_spec⟩ := addGidney_step_fwd_bwd A.head? cin b co hnd_step s hco0
        set fwd : Program := addGidneyStepFwd A.head? cin b co
        set mid : Program := addGidney A.tail (b' :: bs') cs' (some co) cout
        set bwd : Program := addGidneyStepBwd A.head? cin b co
        have hfwd_m : measurementCount fwd = 0 := by
          dsimp only [fwd, addGidneyStepFwd]; cases A.head? <;> cases cin <;> rfl
        have hrun_split : run (addGidney A (b :: b' :: bs') (co :: cs') cin cout) m s =
            run bwd (m.drop (measurementCount mid))
              (run mid (m.take (measurementCount mid)) (run fwd [] s)) := by
          have heq : addGidney A (b :: b' :: bs') (co :: cs') cin cout = fwd ++ (mid ++ bwd) := by
            simp only [addGidney, fwd, mid, bwd, List.append_assoc]
          rw [heq, run_append, hfwd_m, List.take_zero, List.drop_zero, run_append]
        set s1 := run fwd [] s
        set m1 := m.take (measurementCount mid)
        set m2 := m.drop (measurementCount mid)
        set s2 := run mid m1 s1
        have hs1_cs'0 : AllZero cs' s1.basis := by
          intro w hw
          have h1 : w ≠ b := fun he => hb_not_cs' (by rw [← he]; exact hw)
          have h2 : w ≠ co := fun he => hco_not_cs' (by rw [← he]; exact hw)
          exact (hs1_out w h1 h2).trans (hcs'0 w hw)
        have hs1_cout0 : ∀ co', cout = some co' → s1.basis co' = false := by
          intro co' hce
          have h1 : co' ≠ b := fun he => hb_not_next (by rw [← he]; simp [hce])
          have h2 : co' ≠ co := fun he => hco_not_next (by rw [← he]; simp [hce])
          exact (hs1_out co' h1 h2).trans (hcout0 co' hce)
        obtain ⟨hs2_ph, hs2_val, hs2_out⟩ := ih A.tail cs' (some co) hnd_next
          (List.cons_ne_nil _ _) (by cases A with | nil => simp | cons _ _ => simp at hAB ⊢; omega)
          (by simp at hcs ⊢; omega) s1 m1 hs1_cs'0 hs1_cout0
        have hs2_ph' : s2.phase = s.phase := hs2_ph.trans hs1_ph
        have hs2_ag : ∀ w ∈ A.head?.toList ++ [b, co] ++ cin.toList, s2.basis w = s1.basis w :=
          fun w hw => hs2_out w (hdisj_step_next w hw)
        obtain ⟨hs3_ph, hs3_b, hs3_co, hs3_out⟩ := hbwd_spec s2 m2 hs2_ph' hs2_ag
        have hreg_s1_bs : regValue (b' :: bs') s1.basis = regValue (b' :: bs') s.basis := by
          apply regValue_congr; intro w hw
          exact hs1_out w (fun he => hb_not_next (by rw [← he]; exact List.mem_append_left _ hw))
            (fun he => hco_not_next (by rw [← he]; exact List.mem_append_left _ hw))
        have hreg_s1_Atail : regValue A.tail s1.basis = regValue A.tail s.basis := by
          apply regValue_congr; intro w hw
          exact hs1_out w (fun he => hb_not_A_tail (by rw [← he]; exact hw))
            (fun he => hco_not_A_tail (by rw [← he]; exact hw))
        have hreg_s3_bs : regValue (b' :: bs') (run bwd m2 s2).basis = regValue (b' :: bs') s2.basis := by
          apply regValue_congr; intro w hw
          exact hs3_out w (fun he => hb_not_next (by rw [← he]; exact List.mem_append_left _ hw))
            (fun he => hco_not_next (by rw [← he]; exact List.mem_append_left _ hw))
        have hA_split : regValue A s.basis =
            b2n (match A.head? with | some a => s.basis a | none => false) +
            2 * regValue A.tail s.basis := by
          cases A <;> simp [b2n]
        have hbit0 := b2n_xor_maj
          (match A.head? with | some a => s.basis a | none => false)
          (s.basis b)
          (match cin with | some ci => s.basis ci | none => false)
        rw [hrun_split]
        refine ⟨hs3_ph, ?_, ?_⟩
        · cases cin with
          | none =>
            cases cout with
            | some coTop =>
              dsimp only at hs2_val hbit0 hs1_co hs3_b ⊢
              have hcoTop_eq : (run bwd m2 s2).basis coTop = s2.basis coTop :=
                hs3_out coTop (fun he => hb_not_next (by rw [← he]; simp))
                  (fun he => hco_not_next (by rw [← he]; simp))
              rw [hreg_s1_bs, hreg_s1_Atail, hs1_co] at hs2_val
              change b2n ((run bwd m2 s2).basis b) + 2 * regValue (b' :: bs') (run bwd m2 s2).basis +
                  2 ^ (b :: b' :: bs').length * b2n ((run bwd m2 s2).basis coTop) =
                (b2n (s.basis b) + 2 * regValue (b' :: bs') s.basis) + regValue A s.basis + 0
              rw [hs3_b, hreg_s3_bs, hcoTop_eq, hA_split]
              have hpow : 2 ^ (b :: b' :: bs').length * b2n (s2.basis coTop) =
                  2 * (2 ^ (b' :: bs').length * b2n (s2.basis coTop)) := by
                simp only [List.length_cons, pow_succ]; ring
              rw [hpow]
              have h2 : regValue (b' :: bs') s2.basis + 2 ^ (b' :: bs').length * b2n (s2.basis coTop) =
                  regValue (b' :: bs') s.basis + regValue A.tail s.basis +
                  b2n (maj (match A.head? with | some a => s.basis a | none => false) (s.basis b) false) := by
                cases A <;> exact hs2_val
              cases A <;> simp only [List.head?_nil, List.head?_cons, b2n, Bool.false_eq_true,
                ↓reduceIte] at hbit0 h2 ⊢ <;> omega
            | none =>
              dsimp only at hs2_val hbit0 hs1_co hs3_b ⊢
              rw [hreg_s1_bs, hreg_s1_Atail, hs1_co] at hs2_val
              change b2n ((run bwd m2 s2).basis b) + 2 * regValue (b' :: bs') (run bwd m2 s2).basis =
                ((b2n (s.basis b) + 2 * regValue (b' :: bs') s.basis) + regValue A s.basis + 0) %
                2 ^ (b :: b' :: bs').length
              rw [hs3_b, hreg_s3_bs, hA_split]
              have h2 : regValue (b' :: bs') s2.basis =
                  (regValue (b' :: bs') s.basis + regValue A.tail s.basis +
                    b2n (maj (match A.head? with | some a => s.basis a | none => false) (s.basis b) false)) %
                  2 ^ (b' :: bs').length := by
                cases A <;> exact hs2_val
              have hmod : ∀ (x y k : Nat), x < 2 → x + 2 * (y % k) = (x + 2 * y) % (2 * k) := by
                intro x y k hx
                rcases Nat.eq_zero_or_pos k with rfl | hk
                · simp
                · have hdiv : x + 2 * y = (x + 2 * (y % k)) + (2 * k) * (y / k) := by
                    calc x + 2 * y = x + 2 * (k * (y / k) + y % k) := by rw [Nat.div_add_mod]
                      _ = (x + 2 * (y % k)) + (2 * k) * (y / k) := by ring
                  rw [hdiv, Nat.add_mul_mod_self_left]
                  have hlt : x + 2 * (y % k) < 2 * k := by have := Nat.mod_lt y hk; omega
                  exact (Nat.mod_eq_of_lt hlt).symm
              have hpow : 2 ^ (b :: b' :: bs').length = 2 * 2 ^ (b' :: bs').length := by
                simp only [List.length_cons, pow_succ]; ring
              rw [h2, hpow]
              cases A with
              | nil =>
                simp only [List.head?_nil, List.tail_nil] at hbit0 ⊢
                have hlt2 : b2n (false ^^ s.basis b ^^ false) < 2 := by cases s.basis b <;> decide
                rw [hmod _ _ _ hlt2]; congr 1
                simp only [b2n, Bool.false_eq_true, ↓reduceIte] at hbit0 ⊢; omega
              | cons a as =>
                simp only [List.head?_cons, List.tail_cons] at hbit0 ⊢
                have hlt2 : b2n (s.basis a ^^ s.basis b ^^ false) < 2 := by
                  cases s.basis a <;> cases s.basis b <;> decide
                rw [hmod _ _ _ hlt2]; congr 1
                simp only [b2n, Bool.false_eq_true, ↓reduceIte] at hbit0 ⊢; omega
          | some ci =>
            cases cout with
            | some coTop =>
              dsimp only at hs2_val hbit0 hs1_co hs3_b ⊢
              have hcoTop_eq : (run bwd m2 s2).basis coTop = s2.basis coTop :=
                hs3_out coTop (fun he => hb_not_next (by rw [← he]; simp))
                  (fun he => hco_not_next (by rw [← he]; simp))
              rw [hreg_s1_bs, hreg_s1_Atail, hs1_co] at hs2_val
              change b2n ((run bwd m2 s2).basis b) + 2 * regValue (b' :: bs') (run bwd m2 s2).basis +
                  2 ^ (b :: b' :: bs').length * b2n ((run bwd m2 s2).basis coTop) =
                (b2n (s.basis b) + 2 * regValue (b' :: bs') s.basis) + regValue A s.basis + b2n (s.basis ci)
              rw [hs3_b, hreg_s3_bs, hcoTop_eq, hA_split]
              have hpow : 2 ^ (b :: b' :: bs').length * b2n (s2.basis coTop) =
                  2 * (2 ^ (b' :: bs').length * b2n (s2.basis coTop)) := by
                simp only [List.length_cons, pow_succ]; ring
              rw [hpow]
              have h2 : regValue (b' :: bs') s2.basis + 2 ^ (b' :: bs').length * b2n (s2.basis coTop) =
                  regValue (b' :: bs') s.basis + regValue A.tail s.basis +
                  b2n (maj (match A.head? with | some a => s.basis a | none => false) (s.basis b) (s.basis ci)) := by
                cases A <;> exact hs2_val
              cases A <;> simp only [List.head?_nil, List.head?_cons, b2n] at hbit0 h2 ⊢ <;> omega
            | none =>
              dsimp only at hs2_val hbit0 hs1_co hs3_b ⊢
              rw [hreg_s1_bs, hreg_s1_Atail, hs1_co] at hs2_val
              change b2n ((run bwd m2 s2).basis b) + 2 * regValue (b' :: bs') (run bwd m2 s2).basis =
                ((b2n (s.basis b) + 2 * regValue (b' :: bs') s.basis) + regValue A s.basis + b2n (s.basis ci)) %
                2 ^ (b :: b' :: bs').length
              rw [hs3_b, hreg_s3_bs, hA_split]
              have h2 : regValue (b' :: bs') s2.basis =
                  (regValue (b' :: bs') s.basis + regValue A.tail s.basis +
                    b2n (maj (match A.head? with | some a => s.basis a | none => false) (s.basis b) (s.basis ci))) %
                  2 ^ (b' :: bs').length := by
                cases A <;> exact hs2_val
              have hmod : ∀ (x y k : Nat), x < 2 → x + 2 * (y % k) = (x + 2 * y) % (2 * k) := by
                intro x y k hx
                rcases Nat.eq_zero_or_pos k with rfl | hk
                · simp
                · have hdiv : x + 2 * y = (x + 2 * (y % k)) + (2 * k) * (y / k) := by
                    calc x + 2 * y = x + 2 * (k * (y / k) + y % k) := by rw [Nat.div_add_mod]
                      _ = (x + 2 * (y % k)) + (2 * k) * (y / k) := by ring
                  rw [hdiv, Nat.add_mul_mod_self_left]
                  have hlt : x + 2 * (y % k) < 2 * k := by have := Nat.mod_lt y hk; omega
                  exact (Nat.mod_eq_of_lt hlt).symm
              have hpow : 2 ^ (b :: b' :: bs').length = 2 * 2 ^ (b' :: bs').length := by
                simp only [List.length_cons, pow_succ]; ring
              rw [h2, hpow]
              cases A with
              | nil =>
                simp only [List.head?_nil, List.tail_nil] at hbit0 ⊢
                have hlt2 : b2n (false ^^ s.basis b ^^ s.basis ci) < 2 := by
                  cases s.basis b <;> cases s.basis ci <;> decide
                rw [hmod _ _ _ hlt2]; congr 1; simp only [b2n] at hbit0 ⊢; omega
              | cons a as =>
                simp only [List.head?_cons, List.tail_cons] at hbit0 ⊢
                have hlt2 : b2n (s.basis a ^^ s.basis b ^^ s.basis ci) < 2 := by
                  cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> decide
                rw [hmod _ _ _ hlt2]; congr 1; simp only [b2n] at hbit0 ⊢; omega
        · intro w hw
          simp only [List.mem_append, List.mem_cons, not_or] at hw
          rcases hw with ⟨⟨hwb, hwbs⟩, hwcout⟩
          by_cases hwco : w = co
          · subst hwco; exact hs3_co.trans hco0.symm
          · rw [hs3_out w hwb hwco, hs2_out w (by simp [hwbs, hwcout]), hs1_out w hwb hwco]

/-- Specification for `subGidney` (`notReg B ++ addGidney A B cs cin cout ++ notReg B`). -/
theorem subGidney_spec (A B cs : List Wire) (cin cout : Option Wire)
    (hnd : (A ++ B ++ cs ++ cin.toList ++ cout.toList).Nodup)
    (hBne : B ≠ []) (hAB : A.length ≤ B.length) (hcs : B.length - 1 ≤ cs.length)
    (s : State) (m : List Bool)
    (hcs0 : AllZero cs s.basis)
    (hcout0 : ∀ co, cout = some co → s.basis co = false) :
    let out := run (subGidney A B cs cin cout) m s
    let cinVal := match cin with | some ci => b2n (s.basis ci) | none => 0
    out.phase = s.phase ∧
    (match cout with
     | some co =>
         regValue B out.basis + regValue A s.basis + cinVal =
           regValue B s.basis + 2 ^ B.length * b2n (out.basis co)
     | none =>
         regValue B out.basis =
           (2 ^ B.length + 2 ^ B.length + regValue B s.basis - regValue A s.basis - cinVal) % 2 ^ B.length) ∧
    (∀ w, w ∉ B ++ cout.toList → out.basis w = s.basis w) := by
  dsimp only
  have hBnd : B.Nodup := by
    have hsub : B.Sublist (A ++ B ++ cs ++ cin.toList ++ cout.toList) := by
      simp only [List.append_assoc]
      exact List.sublist_append_of_sublist_right (List.sublist_append_left _ _)
    exact hsub.nodup hnd
  have hdisj_B : ∀ w ∈ A ++ cs ++ cin.toList ++ cout.toList, w ∉ B := by
    intro w hw hB
    have hperm : List.Perm ((A ++ cs ++ cin.toList ++ cout.toList) ++ B)
        (A ++ B ++ cs ++ cin.toList ++ cout.toList) := by
      simp only [List.append_assoc]
      refine List.Perm.append_left A ?_
      have hp := List.perm_append_comm (l₁ := cs ++ cin.toList ++ cout.toList) (l₂ := B)
      simpa only [List.append_assoc] using hp
    exact (List.nodup_append.mp (hperm.nodup_iff.mpr hnd)).2.2 w hw w hB rfl
  have hm_not : measurementCount (notReg B) = 0 := by
    have h := notReg_counts B; simp [progCounts] at h; exact h.2.1
  have hsplit : run (subGidney A B cs cin cout) m s =
      run (notReg B) (m.drop (measurementCount (addGidney A B cs cin cout)))
        (run (addGidney A B cs cin cout) (m.take (measurementCount (addGidney A B cs cin cout)))
          (run (notReg B) [] s)) := by
    rw [subGidney, List.append_assoc, run_append, hm_not, List.take_zero, List.drop_zero, run_append]
  rw [hsplit]
  set s1 := run (notReg B) [] s
  obtain ⟨hp1, hmem1, hout1⟩ := notReg_spec B hBnd s []
  have hs1_B : regValue B s1.basis = 2 ^ B.length - 1 - regValue B s.basis :=
    notReg_regValue B hBnd s []
  have hs1_A : regValue A s1.basis = regValue A s.basis :=
    regValue_congr A _ _ (fun w hw => hout1 w (hdisj_B w (by simp [hw])))
  have hs1_cs0 : AllZero cs s1.basis :=
    fun w hw => (hout1 w (hdisj_B w (by simp [hw]))).trans (hcs0 w hw)
  have hs1_cout0 : ∀ co, cout = some co → s1.basis co = false :=
    fun co hce => (hout1 co (hdisj_B co (by simp [hce]))).trans (hcout0 co hce)
  have hs1_cin : (match cin with | some ci => b2n (s1.basis ci) | none => 0) =
      (match cin with | some ci => b2n (s.basis ci) | none => 0) := by
    cases cin with
    | none => rfl
    | some ci => dsimp only [s1]; rw [hout1 ci (hdisj_B ci (by simp))]
  set m1 := m.take (measurementCount (addGidney A B cs cin cout))
  set m2 := m.drop (measurementCount (addGidney A B cs cin cout))
  set s2 := run (addGidney A B cs cin cout) m1 s1
  obtain ⟨hp2, hval2, hout2⟩ := addGidney_spec A B cs cin cout hnd hBne hAB hcs s1 m1 hs1_cs0 hs1_cout0
  obtain ⟨hp3, hmem3, hout3⟩ := notReg_spec B hBnd s2 m2
  have hs3_B : regValue B (run (notReg B) m2 s2).basis = 2 ^ B.length - 1 - regValue B s2.basis :=
    notReg_regValue B hBnd s2 m2
  have hltA : regValue A s.basis < 2 ^ B.length :=
    lt_of_lt_of_le (regValue_lt A s.basis) (Nat.pow_le_pow_right (by decide) hAB)
  have hltB : regValue B s.basis < 2 ^ B.length := regValue_lt B s.basis
  have hltB2 : regValue B s2.basis < 2 ^ B.length := regValue_lt B s2.basis
  have hpos : 1 ≤ 2 ^ B.length := Nat.one_le_pow _ _ (by decide)
  have hcin_le : (match cin with | some ci => b2n (s.basis ci) | none => 0) ≤ 1 := by
    cases cin with | none => simp | some ci => cases hci : s.basis ci <;> simp [b2n, hci]
  refine ⟨hp3.trans (hp2.trans hp1), ?_, ?_⟩
  · cases cout with
    | some co =>
      have hco_eq : (run (notReg B) m2 s2).basis co = s2.basis co :=
        hout3 co (hdisj_B co (by simp))
      cases cin with
      | none =>
        dsimp only at hval2 hcin_le ⊢
        rw [hs1_B, hs1_A] at hval2
        have hval2' : regValue B s2.basis + 2 ^ B.length * b2n (s2.basis co) =
            2 ^ B.length - 1 - regValue B s.basis + regValue A s.basis + 0 := hval2
        rw [hs3_B, hco_eq]
        cases hbc : s2.basis co <;> simp [b2n, hbc] at hval2' ⊢ <;> omega
      | some ci =>
        dsimp only at hval2 hs1_cin hcin_le ⊢
        rw [hs1_B, hs1_A, hs1_cin] at hval2
        have hval2' : regValue B s2.basis + 2 ^ B.length * b2n (s2.basis co) =
            2 ^ B.length - 1 - regValue B s.basis + regValue A s.basis + b2n (s.basis ci) := hval2
        rw [hs3_B, hco_eq]
        cases hbc : s2.basis co <;> simp [b2n, hbc] at hval2' ⊢ <;> omega
    | none =>
      have hsub_mod : ∀ (cV : Nat), cV ≤ 1 →
          regValue B s2.basis = (2 ^ B.length - 1 - regValue B s.basis + regValue A s.basis + cV) % 2 ^ B.length →
          2 ^ B.length - 1 - regValue B s2.basis =
            (2 ^ B.length + 2 ^ B.length + regValue B s.basis - regValue A s.basis - cV) % 2 ^ B.length := by
        intro cV hcV hval2_eq
        set N := 2 ^ B.length
        set aV := regValue A s.basis
        set bV := regValue B s.basis
        by_cases hge : N ≤ (N - 1 - bV) + aV + cV
        · have hmod1 : ((N - 1 - bV) + aV + cV) % N = (N - 1 - bV) + aV + cV - N := by
            have h1 : (N - 1 - bV) + aV + cV = ((N - 1 - bV) + aV + cV - N) + N * 1 := by omega
            nth_rw 1 [h1]
            rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [hmod1] at hval2_eq
          have hrhs : (N + N + bV - aV - cV) % N = N + bV - aV - cV := by
            have h1 : N + N + bV - aV - cV = (N + bV - aV - cV) + N * 1 := by omega
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [hrhs]; omega
        · have hmod1 : ((N - 1 - bV) + aV + cV) % N = (N - 1 - bV) + aV + cV :=
            Nat.mod_eq_of_lt (by omega)
          rw [hmod1] at hval2_eq
          have hrhs : (N + N + bV - aV - cV) % N = bV - aV - cV := by
            have h1 : N + N + bV - aV - cV = (bV - aV - cV) + N * 2 := by omega
            rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
          rw [hrhs]; omega
      cases cin with
      | none =>
        dsimp only at hval2 hcin_le ⊢
        rw [hs1_B, hs1_A] at hval2
        rw [hs3_B]
        exact hsub_mod 0 hcin_le hval2
      | some ci =>
        dsimp only at hval2 hs1_cin hcin_le ⊢
        rw [hs1_B, hs1_A, hs1_cin] at hval2
        rw [hs3_B]
        exact hsub_mod (b2n (s.basis ci)) hcin_le hval2
  · intro w hw
    simp only [List.mem_append, not_or] at hw
    rw [hout3 w hw.1, hout2 w (by simp [hw.1, hw.2]), hout1 w hw.1]

theorem subGidney_wires (A B cs : List Wire) (cin cout : Option Wire) :
    wires (subGidney A B cs cin cout) ⊆
      (A ++ B ++ cs ++ cin.toList ++ cout.toList).toFinset := by
  intro w hw
  simp only [subGidney, wires_append, Finset.mem_union, notReg_wires, List.mem_toFinset] at hw
  rcases hw with (hB | hA) | hB
  · simp [hB]
  · exact addGidney_wires A B cs cin cout hA
  · simp [hB]

theorem subGidney_physical (A B cs : List Wire) (cin cout : Option Wire)
    (hnd : (A ++ B ++ cs ++ cin.toList ++ cout.toList).Nodup) :
    GatePhysical (subGidney A B cs cin cout) :=
  gatePhysical_append (gatePhysical_append (notReg_physical B) (addGidney_physical A B cs cin cout hnd))
    (notReg_physical B)

theorem subGidney_counts (A B cs : List Wire) (cin cout : Option Wire)
    (hcs : B.length - 1 ≤ cs.length) :
    progCounts (subGidney A B cs cin cout) =
      (⟨0, 0, 2 * B.length⟩ : Counts).add (addGidneyCnt A.length B.length cin.isSome cout.isSome) := by
  simp only [subGidney, progCounts_append, notReg_counts, addGidney_counts A B cs cin cout hcs,
    Counts.add, Counts.mk.injEq]
  omega

/-! ### Out-of-Place Adder (`addOutOfPlace` / `uncomputeAddOop0T`) -/

def addOutOfPlaceLoop : List Wire → List Wire → List Wire → Program
  | a :: as, b :: bs, c :: co :: cs =>
      [.CX c a, .CX c b, .CCX a b co, .CX c co, .CX c a, .CX c b, .CX a c, .CX b c] ++
      addOutOfPlaceLoop as bs (co :: cs)
  | _, _, _ => []

def addOutOfPlace (A B out : List Wire) : Program :=
  match A, B, out with
  | a :: as, b :: bs, o0 :: o1 :: os =>
      [.CCX a b o1, .CX a o0, .CX b o0] ++ addOutOfPlaceLoop as bs (o1 :: os)
  | _, _, _ => []

def uncomputeAddOopLoop0T : List Wire → List Wire → List Wire → Program
  | a :: as, b :: bs, c :: co :: cs =>
      uncomputeAddOopLoop0T as bs (co :: cs) ++
      [.CX a c, .CX b c, .measureX co [] [.CZ a b, .CZ a c, .CZ b c]]
  | _, _, _ => []

def uncomputeAddOop0T (A B out : List Wire) : Program :=
  match A, B, out with
  | a :: as, b :: bs, o0 :: o1 :: os =>
      uncomputeAddOopLoop0T as bs (o1 :: os) ++
      [.CX b o0, .CX a o0, .measureX o1 [] [.CZ a b]]
  | _, _, _ => []

theorem addOutOfPlaceLoop_spec (A B out : List Wire)
    (hAB : A.length = B.length) (hout : out.length = A.length + 1)
    (hnd : (A ++ B ++ out).Nodup) (s : State) (m : List Bool)
    (hout0 : AllZero out.tail s.basis) :
    let res := run (addOutOfPlaceLoop A B out) m s
    res.phase = s.phase ∧
    regValue out res.basis = regValue A s.basis + regValue B s.basis + b2n (s.basis (out.headD 0)) ∧
    (∀ w, w ∉ out → res.basis w = s.basis w) := by
  induction A generalizing B out s m with
  | nil =>
    cases B with
    | cons _ _ => simp at hAB
    | nil =>
      cases out with
      | nil => simp at hout
      | cons c cs =>
        cases cs with
        | cons _ _ => simp at hout
        | nil => simp [addOutOfPlaceLoop, run]
  | cons a as ih =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      cases out with
      | nil => simp at hout
      | cons c os =>
        cases os with
        | nil => simp at hout
        | cons co cs =>
          have hsub4 : [a, b, c, co].Sublist ((a :: as) ++ (b :: bs) ++ (c :: co :: cs)) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _))))))
          obtain ⟨⟨hab, hac, haco⟩, ⟨hbc, hbco⟩, hcco⟩ := nodup4 (hsub4.nodup hnd)
          have hco0 : s.basis co = false := hout0 co List.mem_cons_self
          set step : Program :=
            [.CX c a, .CX c b, .CCX a b co, .CX c co, .CX c a, .CX c b, .CX a c, .CX b c]
          set s1 := run step [] s
          have hs1_c : s1.basis c = (s.basis a ^^ s.basis b ^^ s.basis c) := by
            simp only [s1, step, run, writeBit_self, writeBit_ne _ hbc, writeBit_ne _ hbc.symm,
              writeBit_ne _ hac, writeBit_ne _ hac.symm, writeBit_ne _ hcco, writeBit_ne _ hcco.symm,
              writeBit_ne _ hab, writeBit_ne _ hab.symm, writeBit_ne _ haco, writeBit_ne _ haco.symm,
              writeBit_ne _ hbco, writeBit_ne _ hbco.symm]
            cases s.basis a <;> cases s.basis b <;> cases s.basis c <;> rfl
          have hs1_co : s1.basis co = maj (s.basis a) (s.basis b) (s.basis c) := by
            simp only [s1, step, run, writeBit_ne _ hcco, writeBit_ne _ hcco.symm,
              writeBit_ne _ hbco, writeBit_ne _ hbco.symm, writeBit_ne _ haco, writeBit_ne _ haco.symm,
              writeBit_self, writeBit_ne _ hab, writeBit_ne _ hab.symm,
              writeBit_ne _ hac, writeBit_ne _ hac.symm, writeBit_ne _ hbc, writeBit_ne _ hbc.symm,
              hco0, maj]
            cases s.basis a <;> cases s.basis b <;> cases s.basis c <;> rfl
          have hs1_out : ∀ w, w ≠ c → w ≠ co → s1.basis w = s.basis w := by
            intro w hwc hwco
            by_cases hwa : w = a
            · subst hwa
              simp only [s1, step, run, writeBit_ne _ hwc, writeBit_ne _ hwc.symm,
                writeBit_ne _ hab, writeBit_ne _ hab.symm, writeBit_self,
                writeBit_ne _ hwco, writeBit_ne _ hwco.symm,
                writeBit_ne _ hac, writeBit_ne _ hac.symm,
                writeBit_ne _ hbc, writeBit_ne _ hbc.symm,
                writeBit_ne _ hbco, writeBit_ne _ hbco.symm,
                writeBit_ne _ hcco, writeBit_ne _ hcco.symm]
              cases s.basis w <;> cases s.basis c <;> rfl
            · by_cases hwb : w = b
              · subst hwb
                simp only [s1, step, run, writeBit_ne _ hwc, writeBit_ne _ hwc.symm,
                  writeBit_self, writeBit_ne _ hwa, writeBit_ne _ (Ne.symm hwa),
                  writeBit_ne _ hwco, writeBit_ne _ hwco.symm,
                  writeBit_ne _ hac, writeBit_ne _ hac.symm,
                  writeBit_ne _ hbc, writeBit_ne _ hbc.symm,
                  writeBit_ne _ haco, writeBit_ne _ haco.symm,
                  writeBit_ne _ hcco, writeBit_ne _ hcco.symm]
                cases s.basis w <;> cases s.basis c <;> rfl
              · simp only [s1, step, run, writeBit_ne _ hwc, writeBit_ne _ hwb, writeBit_ne _ hwa,
                  writeBit_ne _ hwco]
          have hnd_next : (as ++ bs ++ (co :: cs)).Nodup := by
            have hsub : (as ++ bs ++ (co :: cs)).Sublist ((a :: as) ++ (b :: bs) ++ (c :: co :: cs)) := by
              exact ((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append
                (List.sublist_cons_self c (co :: cs))
            exact hsub.nodup hnd
          have hc_not_next : c ∉ as ++ bs ++ (co :: cs) := by
            have hperm : List.Perm (c :: (as ++ bs ++ (co :: cs)))
                (as ++ bs ++ (c :: co :: cs)) := List.perm_middle.symm
            have hsub : (as ++ bs ++ (c :: co :: cs)).Sublist ((a :: as) ++ (b :: bs) ++ (c :: co :: cs)) :=
              ((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append (List.Sublist.refl _)
            exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
          have hco_not_asbs : co ∉ as ++ bs := by
            have hd := (List.nodup_append.mp hnd_next).2.2
            intro hm; exact hd co hm co List.mem_cons_self rfl
          have hs1_cs0 : AllZero cs s1.basis := by
            intro w hw
            have h1 : w ≠ c := fun he => hc_not_next (by rw [← he]; simp [hw])
            have h2 : w ≠ co := by
              have h := (List.nodup_cons.mp (List.nodup_append.mp hnd_next).2.1).1
              exact fun he => h (by subst he; exact hw)
            rw [hs1_out w h1 h2]; exact hout0 w (List.mem_cons_of_mem _ hw)
          have hrun_eq : run (addOutOfPlaceLoop (a :: as) (b :: bs) (c :: co :: cs)) m s =
              run (addOutOfPlaceLoop as bs (co :: cs)) m s1 := by
            change run (step ++ addOutOfPlaceLoop as bs (co :: cs)) m s = _
            rw [run_append]; rfl
          rw [hrun_eq]
          obtain ⟨hph, hval, hout'⟩ := ih bs (co :: cs) (by simp at hAB; omega)
            (by simp at hout ⊢; omega) hnd_next s1 m hs1_cs0
          have hc_eq : (run (addOutOfPlaceLoop as bs (co :: cs)) m s1).basis c = s1.basis c :=
            hout' c (fun hm => hc_not_next (by simp [hm]))
          have hAs : regValue as s1.basis = regValue as s.basis :=
            regValue_congr as _ _ (fun w hw => hs1_out w (fun he => hc_not_next (by rw [← he]; simp [hw]))
              (fun he => hco_not_asbs (by rw [← he]; simp [hw])))
          have hBs : regValue bs s1.basis = regValue bs s.basis :=
            regValue_congr bs _ _ (fun w hw => hs1_out w (fun he => hc_not_next (by rw [← he]; simp [hw]))
              (fun he => hco_not_asbs (by rw [← he]; simp [hw])))
          refine ⟨hph, ?_, ?_⟩
          · simp only [regValue_cons, List.headD_cons] at hval ⊢
            rw [hc_eq, hs1_c, hval, hAs, hBs, hs1_co]
            have hbit := b2n_xor_maj (s.basis a) (s.basis b) (s.basis c)
            omega
          · intro w hw
            simp only [List.mem_cons, not_or] at hw
            rw [hout' w (by simp [hw.2.1, hw.2.2]), hs1_out w hw.1 hw.2.1]

theorem addOutOfPlaceLoop_cancel (A B out : List Wire)
    (hAB : A.length = B.length) (hout : out.length = A.length + 1)
    (hnd : (A ++ B ++ out).Nodup) (s : State) (m1 m2 : List Bool)
    (hout0 : AllZero out.tail s.basis) :
    run (uncomputeAddOopLoop0T A B out) m2 (run (addOutOfPlaceLoop A B out) m1 s) = s := by
  induction A generalizing B out s m1 m2 with
  | nil =>
    cases B with
    | cons _ _ => simp at hAB
    | nil =>
      cases out with
      | nil => simp at hout
      | cons c cs =>
        cases cs with
        | cons _ _ => simp at hout
        | nil => rfl
  | cons a as ih =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      cases out with
      | nil => simp at hout
      | cons c os =>
        cases os with
        | nil => simp at hout
        | cons co cs =>
          have hsub4 : [a, b, c, co].Sublist ((a :: as) ++ (b :: bs) ++ (c :: co :: cs)) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _))))))
          obtain ⟨⟨hab, hac, haco⟩, ⟨hbc, hbco⟩, hcco⟩ := nodup4 (hsub4.nodup hnd)
          have hco0 : s.basis co = false := hout0 co List.mem_cons_self
          set step : Program :=
            [.CX c a, .CX c b, .CCX a b co, .CX c co, .CX c a, .CX c b, .CX a c, .CX b c]
          set invStep : Program :=
            [.CX a c, .CX b c, .measureX co [] [.CZ a b, .CZ a c, .CZ b c]]
          set s1 := run step [] s
          have hnd_next : (as ++ bs ++ (co :: cs)).Nodup := by
            have hsub : (as ++ bs ++ (co :: cs)).Sublist ((a :: as) ++ (b :: bs) ++ (c :: co :: cs)) :=
              ((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append
                (List.sublist_cons_self c (co :: cs))
            exact hsub.nodup hnd
          have hc_not_next : c ∉ as ++ bs ++ (co :: cs) := by
            have hperm : List.Perm (c :: (as ++ bs ++ (co :: cs)))
                (as ++ bs ++ (c :: co :: cs)) := List.perm_middle.symm
            have hsub : (as ++ bs ++ (c :: co :: cs)).Sublist ((a :: as) ++ (b :: bs) ++ (c :: co :: cs)) :=
              ((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append (List.Sublist.refl _)
            exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
          have hs1_out : ∀ w, w ≠ c → w ≠ co → s1.basis w = s.basis w := by
            intro w hwc hwco
            by_cases hwa : w = a
            · subst hwa
              simp only [s1, step, run, writeBit_ne _ hwc, writeBit_ne _ hwc.symm,
                writeBit_ne _ hab, writeBit_ne _ hab.symm, writeBit_self,
                writeBit_ne _ hwco, writeBit_ne _ hwco.symm,
                writeBit_ne _ hac, writeBit_ne _ hac.symm,
                writeBit_ne _ hbc, writeBit_ne _ hbc.symm,
                writeBit_ne _ hbco, writeBit_ne _ hbco.symm,
                writeBit_ne _ hcco, writeBit_ne _ hcco.symm]
              cases s.basis w <;> cases s.basis c <;> rfl
            · by_cases hwb : w = b
              · subst hwb
                simp only [s1, step, run, writeBit_ne _ hwc, writeBit_ne _ hwc.symm,
                  writeBit_self, writeBit_ne _ hwa, writeBit_ne _ (Ne.symm hwa),
                  writeBit_ne _ hwco, writeBit_ne _ hwco.symm,
                  writeBit_ne _ hac, writeBit_ne _ hac.symm,
                  writeBit_ne _ hbc, writeBit_ne _ hbc.symm,
                  writeBit_ne _ haco, writeBit_ne _ haco.symm,
                  writeBit_ne _ hcco, writeBit_ne _ hcco.symm]
                cases s.basis w <;> cases s.basis c <;> rfl
              · simp only [s1, step, run, writeBit_ne _ hwc, writeBit_ne _ hwb, writeBit_ne _ hwa,
                  writeBit_ne _ hwco]
          have hs1_cs0 : AllZero cs s1.basis := by
            intro w hw
            have h1 : w ≠ c := fun he => hc_not_next (by rw [← he]; simp [hw])
            have h2 : w ≠ co := by
              have h := (List.nodup_cons.mp (List.nodup_append.mp hnd_next).2.1).1
              exact fun he => h (by subst he; exact hw)
            rw [hs1_out w h1 h2]; exact hout0 w (List.mem_cons_of_mem _ hw)
          have hfwd : run (addOutOfPlaceLoop (a :: as) (b :: bs) (c :: co :: cs)) m1 s =
              run (addOutOfPlaceLoop as bs (co :: cs)) m1 s1 := by
            change run (step ++ addOutOfPlaceLoop as bs (co :: cs)) m1 s = _
            rw [run_append]; rfl
          change run (uncomputeAddOopLoop0T as bs (co :: cs) ++ invStep) m2 _ = s
          rw [hfwd, run_append,
            ih bs (co :: cs) (by simp at hAB; omega) (by simp at hout ⊢; omega) hnd_next s1 m1 _ hs1_cs0]
          -- Now prove `run invStep m2' s1 = s`!
          have hs1_ph : s1.phase = s.phase := rfl
          have hs1_c : s1.basis c = (s.basis a ^^ s.basis b ^^ s.basis c) := by
            simp only [s1, step, run, writeBit_self, writeBit_ne _ hbc, writeBit_ne _ hbc.symm,
              writeBit_ne _ hac, writeBit_ne _ hac.symm, writeBit_ne _ hcco, writeBit_ne _ hcco.symm,
              writeBit_ne _ hab, writeBit_ne _ hab.symm, writeBit_ne _ haco, writeBit_ne _ haco.symm,
              writeBit_ne _ hbco, writeBit_ne _ hbco.symm]
            cases s.basis a <;> cases s.basis b <;> cases s.basis c <;> rfl
          have hs1_co : s1.basis co = maj (s.basis a) (s.basis b) (s.basis c) := by
            simp only [s1, step, run, writeBit_ne _ hcco, writeBit_ne _ hcco.symm,
              writeBit_ne _ hbco, writeBit_ne _ hbco.symm, writeBit_ne _ haco, writeBit_ne _ haco.symm,
              writeBit_self, writeBit_ne _ hab, writeBit_ne _ hab.symm,
              writeBit_ne _ hac, writeBit_ne _ hac.symm, writeBit_ne _ hbc, writeBit_ne _ hbc.symm,
              hco0, maj]
            cases s.basis a <;> cases s.basis b <;> cases s.basis c <;> rfl
          have hs1_a : s1.basis a = s.basis a := hs1_out a hac haco
          have hs1_b : s1.basis b = s.basis b := hs1_out b hbc hbco
          apply state_ext
          · simp only [invStep, run, measureAndCorrect, correct]
            cases hm : (m2.drop (measurementCount (uncomputeAddOopLoop0T as bs (co :: cs)))).headD false
            · simp only [Bool.false_eq_true, ↓reduceIte, correct, Bool.false_and, Bool.xor_false, hs1_ph]
            · simp only [↓reduceIte, correct, hs1_ph, writeBit_ne _ haco, writeBit_ne _ hbco,
                writeBit_ne _ hcco, writeBit_ne _ hcco.symm, writeBit_self, writeBit_ne _ hac,
                writeBit_ne _ hbc, hs1_a, hs1_b, hs1_c, hs1_co, maj]
              cases s.phase <;> cases s.basis a <;> cases s.basis b <;> cases s.basis c <;> rfl
          · intro w
            simp only [invStep, run, measureAndCorrect, correct_basis]
            by_cases hwco : w = co
            · subst hwco; simp [hco0]
            · by_cases hwc : w = c
              · subst hwc
                simp only [writeBit_ne _ hwco, writeBit_self, writeBit_ne _ hbc, hs1_a, hs1_b, hs1_c]
                cases s.basis a <;> cases s.basis b <;> cases s.basis w <;> rfl
              · simp only [writeBit_ne _ hwco, writeBit_ne _ hwc]; exact hs1_out w hwc hwco

theorem addOutOfPlace_spec (A B out : List Wire)
    (hAB : A.length = B.length) (hout : out.length = A.length + 1)
    (hAne : A ≠ []) (hnd : (A ++ B ++ out).Nodup) (s : State) (m : List Bool)
    (hout0 : AllZero out s.basis) :
    let res := run (addOutOfPlace A B out) m s
    res.phase = s.phase ∧
    regValue out res.basis = regValue A s.basis + regValue B s.basis ∧
    (∀ w, w ∉ out → res.basis w = s.basis w) := by
  cases A with
  | nil => exact absurd rfl hAne
  | cons a as =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      cases out with
      | nil => simp at hout
      | cons o0 os =>
        cases os with
        | nil => simp at hout
        | cons o1 os' =>
          have hsub4 : [a, b, o0, o1].Sublist ((a :: as) ++ (b :: bs) ++ (o0 :: o1 :: os')) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _))))))
          obtain ⟨⟨hab, hao0, hao1⟩, ⟨hbo0, hbo1⟩, ho0o1⟩ := nodup4 (hsub4.nodup hnd)
          have ho0_0 : s.basis o0 = false := hout0 o0 List.mem_cons_self
          have ho1_0 : s.basis o1 = false := hout0 o1 (List.mem_cons_of_mem _ List.mem_cons_self)
          set step0 : Program := [.CCX a b o1, .CX a o0, .CX b o0]
          set s1 := run step0 [] s
          have hs1_o0 : s1.basis o0 = (s.basis a ^^ s.basis b) := by
            simp only [s1, step0, run, writeBit_self, writeBit_ne _ hbo0, writeBit_ne _ hao0,
              writeBit_ne _ ho0o1, writeBit_ne _ hao1, writeBit_ne _ hbo1, ho0_0]
            cases s.basis a <;> cases s.basis b <;> rfl
          have hs1_o1 : s1.basis o1 = (s.basis a && s.basis b) := by
            simp only [s1, step0, run, writeBit_ne _ ho0o1.symm, writeBit_self, ho1_0]
            cases s.basis a <;> cases s.basis b <;> rfl
          have hs1_out : ∀ w, w ≠ o0 → w ≠ o1 → s1.basis w = s.basis w := by
            intro w h1 h2; simp [s1, step0, run, writeBit_ne _ h1, writeBit_ne _ h2]
          have hnd_next : (as ++ bs ++ (o1 :: os')).Nodup := by
            have hsub : (as ++ bs ++ (o1 :: os')).Sublist ((a :: as) ++ (b :: bs) ++ (o0 :: o1 :: os')) :=
              ((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append
                (List.sublist_cons_self o0 (o1 :: os'))
            exact hsub.nodup hnd
          have ho0_not_next : o0 ∉ as ++ bs ++ (o1 :: os') := by
            have hperm : List.Perm (o0 :: (as ++ bs ++ (o1 :: os')))
                (as ++ bs ++ (o0 :: o1 :: os')) := List.perm_middle.symm
            have hsub : (as ++ bs ++ (o0 :: o1 :: os')).Sublist ((a :: as) ++ (b :: bs) ++ (o0 :: o1 :: os')) :=
              ((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append (List.Sublist.refl _)
            exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
          have ho1_not_asbs : o1 ∉ as ++ bs := by
            have hd := (List.nodup_append.mp hnd_next).2.2
            intro hm; exact hd o1 hm o1 List.mem_cons_self rfl
          have hs1_os'0 : AllZero os' s1.basis := by
            intro w hw
            have h1 : w ≠ o0 := fun he => ho0_not_next (by rw [← he]; simp [hw])
            have h2 : w ≠ o1 := by
              have h := (List.nodup_cons.mp (List.nodup_append.mp hnd_next).2.1).1
              exact fun he => h (by subst he; exact hw)
            rw [hs1_out w h1 h2]; exact hout0 w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
          have hrun_eq : run (addOutOfPlace (a :: as) (b :: bs) (o0 :: o1 :: os')) m s =
              run (addOutOfPlaceLoop as bs (o1 :: os')) m s1 := by
            change run (step0 ++ addOutOfPlaceLoop as bs (o1 :: os')) m s = _
            rw [run_append]; rfl
          rw [hrun_eq]
          obtain ⟨hph, hval, hout'⟩ := addOutOfPlaceLoop_spec as bs (o1 :: os')
            (by simp at hAB; omega) (by simp at hout ⊢; omega) hnd_next s1 m hs1_os'0
          have ho0_eq : (run (addOutOfPlaceLoop as bs (o1 :: os')) m s1).basis o0 = s1.basis o0 :=
            hout' o0 (fun hm => ho0_not_next (by simp [hm]))
          have hAs : regValue as s1.basis = regValue as s.basis :=
            regValue_congr as _ _ (fun w hw => hs1_out w (fun he => ho0_not_next (by rw [← he]; simp [hw]))
              (fun he => ho1_not_asbs (by rw [← he]; simp [hw])))
          have hBs : regValue bs s1.basis = regValue bs s.basis :=
            regValue_congr bs _ _ (fun w hw => hs1_out w (fun he => ho0_not_next (by rw [← he]; simp [hw]))
              (fun he => ho1_not_asbs (by rw [← he]; simp [hw])))
          refine ⟨hph, ?_, ?_⟩
          · simp only [regValue_cons, List.headD_cons] at hval ⊢
            rw [ho0_eq, hs1_o0, hval, hAs, hBs, hs1_o1]
            cases s.basis a <;> cases s.basis b <;> simp [b2n] <;> omega
          · intro w hw
            simp only [List.mem_cons, not_or] at hw
            rw [hout' w (by simp [hw.2.1, hw.2.2]), hs1_out w hw.1 hw.2.1]

theorem addOutOfPlace_cancel (A B out : List Wire)
    (hAB : A.length = B.length) (hout : out.length = A.length + 1)
    (hAne : A ≠ []) (hnd : (A ++ B ++ out).Nodup) (s : State) (m1 m2 : List Bool)
    (hout0 : AllZero out s.basis) :
    run (uncomputeAddOop0T A B out) m2 (run (addOutOfPlace A B out) m1 s) = s := by
  cases A with
  | nil => exact absurd rfl hAne
  | cons a as =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      cases out with
      | nil => simp at hout
      | cons o0 os =>
        cases os with
        | nil => simp at hout
        | cons o1 os' =>
          have hsub4 : [a, b, o0, o1].Sublist ((a :: as) ++ (b :: bs) ++ (o0 :: o1 :: os')) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _))))))
          obtain ⟨⟨hab, hao0, hao1⟩, ⟨hbo0, hbo1⟩, ho0o1⟩ := nodup4 (hsub4.nodup hnd)
          have ho0_0 : s.basis o0 = false := hout0 o0 List.mem_cons_self
          have ho1_0 : s.basis o1 = false := hout0 o1 (List.mem_cons_of_mem _ List.mem_cons_self)
          set step0 : Program := [.CCX a b o1, .CX a o0, .CX b o0]
          set inv0 : Program := [.CX b o0, .CX a o0, .measureX o1 [] [.CZ a b]]
          set s1 := run step0 [] s
          have hnd_next : (as ++ bs ++ (o1 :: os')).Nodup := by
            have hsub : (as ++ bs ++ (o1 :: os')).Sublist ((a :: as) ++ (b :: bs) ++ (o0 :: o1 :: os')) :=
              ((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append
                (List.sublist_cons_self o0 (o1 :: os'))
            exact hsub.nodup hnd
          have ho0_not_next : o0 ∉ as ++ bs ++ (o1 :: os') := by
            have hperm : List.Perm (o0 :: (as ++ bs ++ (o1 :: os')))
                (as ++ bs ++ (o0 :: o1 :: os')) := List.perm_middle.symm
            have hsub : (as ++ bs ++ (o0 :: o1 :: os')).Sublist ((a :: as) ++ (b :: bs) ++ (o0 :: o1 :: os')) :=
              ((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append (List.Sublist.refl _)
            exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
          have hs1_out : ∀ w, w ≠ o0 → w ≠ o1 → s1.basis w = s.basis w := by
            intro w h1 h2; simp [s1, step0, run, writeBit_ne _ h1, writeBit_ne _ h2]
          have hs1_os'0 : AllZero os' s1.basis := by
            intro w hw
            have h1 : w ≠ o0 := fun he => ho0_not_next (by rw [← he]; simp [hw])
            have h2 : w ≠ o1 := by
              have h := (List.nodup_cons.mp (List.nodup_append.mp hnd_next).2.1).1
              exact fun he => h (by subst he; exact hw)
            rw [hs1_out w h1 h2]; exact hout0 w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
          have hfwd : run (addOutOfPlace (a :: as) (b :: bs) (o0 :: o1 :: os')) m1 s =
              run (addOutOfPlaceLoop as bs (o1 :: os')) m1 s1 := by
            change run (step0 ++ addOutOfPlaceLoop as bs (o1 :: os')) m1 s = _
            rw [run_append]; rfl
          change run (uncomputeAddOopLoop0T as bs (o1 :: os') ++ inv0) m2 _ = s
          rw [hfwd, run_append,
            addOutOfPlaceLoop_cancel as bs (o1 :: os') (by simp at hAB; omega)
              (by simp at hout ⊢; omega) hnd_next s1 m1 _ hs1_os'0]
          have hs1_ph : s1.phase = s.phase := rfl
          have hs1_o0 : s1.basis o0 = (s.basis a ^^ s.basis b) := by
            simp only [s1, step0, run, writeBit_self, writeBit_ne _ hbo0, writeBit_ne _ hao0,
              writeBit_ne _ ho0o1, writeBit_ne _ hao1, writeBit_ne _ hbo1, ho0_0]
            cases s.basis a <;> cases s.basis b <;> rfl
          have hs1_o1 : s1.basis o1 = (s.basis a && s.basis b) := by
            simp only [s1, step0, run, writeBit_ne _ ho0o1.symm, writeBit_self, ho1_0]
            cases s.basis a <;> cases s.basis b <;> rfl
          have hs1_a : s1.basis a = s.basis a := hs1_out a hao0 hao1
          have hs1_b : s1.basis b = s.basis b := hs1_out b hbo0 hbo1
          apply state_ext
          · simp only [inv0, run, measureAndCorrect, correct]
            cases hm : (m2.drop (measurementCount (uncomputeAddOopLoop0T as bs (o1 :: os')))).headD false
            · simp only [Bool.false_eq_true, ↓reduceIte, correct, Bool.false_and, Bool.xor_false, hs1_ph]
            · simp only [↓reduceIte, correct, hs1_ph, writeBit_ne _ hao1, writeBit_ne _ hbo1,
                writeBit_ne _ hao0, writeBit_ne _ hbo0, writeBit_ne _ ho0o1.symm,
                hs1_a, hs1_b, hs1_o1]
              cases s.phase <;> cases s.basis a <;> cases s.basis b <;> rfl
          · intro w
            simp only [inv0, run, measureAndCorrect, correct_basis]
            by_cases hw1 : w = o1
            · subst hw1; simp [ho1_0]
            · by_cases hw0 : w = o0
              · subst hw0
                simp only [writeBit_ne _ hw1, writeBit_self, writeBit_ne _ hao0,
                  writeBit_ne _ hbo0, hs1_a, hs1_b, hs1_o0, ho0_0]
                cases s.basis a <;> cases s.basis b <;> rfl
              · simp only [writeBit_ne _ hw1, writeBit_ne _ hw0]; exact hs1_out w hw0 hw1

theorem addOutOfPlaceLoop_wires (A B out : List Wire) :
    wires (addOutOfPlaceLoop A B out) ⊆ (A ++ B ++ out).toFinset := by
  induction A generalizing B out with
  | nil => simp [addOutOfPlaceLoop, wires]
  | cons a as ih =>
    cases B with
    | nil => simp [addOutOfPlaceLoop, wires]
    | cons b bs =>
      cases out with
      | nil => simp [addOutOfPlaceLoop, wires]
      | cons c os =>
        cases os with
        | nil => simp [addOutOfPlaceLoop, wires]
        | cons co cs =>
          intro w hw
          simp only [addOutOfPlaceLoop, wires_append, Finset.mem_union] at hw
          rcases hw with h1 | h2
          · simp [wires, Instr.wires] at h1
            simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
            rcases h1 with rfl | rfl | rfl | rfl <;> tauto
          · have hm := ih bs (co :: cs) h2
            simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢
            tauto

theorem uncomputeAddOopLoop0T_wires (A B out : List Wire) :
    wires (uncomputeAddOopLoop0T A B out) ⊆ (A ++ B ++ out).toFinset := by
  induction A generalizing B out with
  | nil => simp [uncomputeAddOopLoop0T, wires]
  | cons a as ih =>
    cases B with
    | nil => simp [uncomputeAddOopLoop0T, wires]
    | cons b bs =>
      cases out with
      | nil => simp [uncomputeAddOopLoop0T, wires]
      | cons c os =>
        cases os with
        | nil => simp [uncomputeAddOopLoop0T, wires]
        | cons co cs =>
          intro w hw
          simp only [uncomputeAddOopLoop0T, wires_append, Finset.mem_union] at hw
          rcases hw with h2 | h1
          · have hm := ih bs (co :: cs) h2
            simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢
            tauto
          · simp [wires, Instr.wires, correctionWires] at h1
            simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
            rcases h1 with rfl | rfl | rfl | rfl <;> tauto

theorem addOutOfPlace_wires (A B out : List Wire) :
    wires (addOutOfPlace A B out) ⊆ (A ++ B ++ out).toFinset := by
  cases A with
  | nil => simp [addOutOfPlace, wires]
  | cons a as =>
    cases B with
    | nil => simp [addOutOfPlace, wires]
    | cons b bs =>
      cases out with
      | nil => simp [addOutOfPlace, wires]
      | cons o0 os =>
        cases os with
        | nil => simp [addOutOfPlace, wires]
        | cons o1 os' =>
          intro w hw
          simp only [addOutOfPlace, wires_append, Finset.mem_union] at hw
          rcases hw with h1 | h2
          · simp [wires, Instr.wires] at h1
            simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
            rcases h1 with rfl | rfl | rfl | rfl <;> tauto
          · have hm := addOutOfPlaceLoop_wires as bs (o1 :: os') h2
            simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢
            tauto

theorem uncomputeAddOop0T_wires (A B out : List Wire) :
    wires (uncomputeAddOop0T A B out) ⊆ (A ++ B ++ out).toFinset := by
  cases A with
  | nil => simp [uncomputeAddOop0T, wires]
  | cons a as =>
    cases B with
    | nil => simp [uncomputeAddOop0T, wires]
    | cons b bs =>
      cases out with
      | nil => simp [uncomputeAddOop0T, wires]
      | cons o0 os =>
        cases os with
        | nil => simp [uncomputeAddOop0T, wires]
        | cons o1 os' =>
          intro w hw
          simp only [uncomputeAddOop0T, wires_append, Finset.mem_union] at hw
          rcases hw with h2 | h1
          · have hm := uncomputeAddOopLoop0T_wires as bs (o1 :: os') h2
            simp only [List.mem_toFinset, List.mem_append, List.mem_cons] at hm ⊢
            tauto
          · simp [wires, Instr.wires, correctionWires] at h1
            simp only [List.mem_toFinset, List.mem_append, List.mem_cons]
            rcases h1 with rfl | rfl | rfl | rfl <;> tauto

theorem addOutOfPlaceLoop_physical (A B out : List Wire) (hnd : (A ++ B ++ out).Nodup) :
    GatePhysical (addOutOfPlaceLoop A B out) := by
  induction A generalizing B out with
  | nil => exact gatePhysical_nil
  | cons a as ih =>
    cases B with
    | nil => exact gatePhysical_nil
    | cons b bs =>
      cases out with
      | nil => exact gatePhysical_nil
      | cons c os =>
        cases os with
        | nil => exact gatePhysical_nil
        | cons co cs =>
          have hsub4 : [a, b, c, co].Sublist ((a :: as) ++ (b :: bs) ++ (c :: co :: cs)) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _))))))
          obtain ⟨⟨hab, hac, haco⟩, ⟨hbc, hbco⟩, hcco⟩ := nodup4 (hsub4.nodup hnd)
          have hnd_next : (as ++ bs ++ (co :: cs)).Nodup :=
            (((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append
              (List.sublist_cons_self c (co :: cs))).nodup hnd
          simp only [addOutOfPlaceLoop]
          apply gatePhysical_append _ (ih bs (co :: cs) hnd_next)
          exact gatePhysical_cons hac.symm (gatePhysical_cons hbc.symm
            (gatePhysical_cons ⟨hab, haco, hbco⟩ (gatePhysical_cons hcco
              (gatePhysical_cons hac.symm (gatePhysical_cons hbc.symm
                (gatePhysical_cons hac (gatePhysical_cons hbc gatePhysical_nil)))))))

theorem uncomputeAddOopLoop0T_physical (A B out : List Wire) (hnd : (A ++ B ++ out).Nodup) :
    GatePhysical (uncomputeAddOopLoop0T A B out) := by
  induction A generalizing B out with
  | nil => exact gatePhysical_nil
  | cons a as ih =>
    cases B with
    | nil => exact gatePhysical_nil
    | cons b bs =>
      cases out with
      | nil => exact gatePhysical_nil
      | cons c os =>
        cases os with
        | nil => exact gatePhysical_nil
        | cons co cs =>
          have hsub4 : [a, b, c, co].Sublist ((a :: as) ++ (b :: bs) ++ (c :: co :: cs)) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _))))))
          obtain ⟨⟨hab, hac, haco⟩, ⟨hbc, hbco⟩, hcco⟩ := nodup4 (hsub4.nodup hnd)
          have hnd_next : (as ++ bs ++ (co :: cs)).Nodup :=
            (((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append
              (List.sublist_cons_self c (co :: cs))).nodup hnd
          simp only [uncomputeAddOopLoop0T]
          apply gatePhysical_append (ih bs (co :: cs) hnd_next)
          exact gatePhysical_cons hac (gatePhysical_cons hbc
            (gatePhysical_cons ⟨(fun _ h => nomatch h), (fun x hx => by
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · exact hab
              · exact hac
              · exact hbc)⟩ gatePhysical_nil))

theorem addOutOfPlace_physical (A B out : List Wire) (hnd : (A ++ B ++ out).Nodup) :
    GatePhysical (addOutOfPlace A B out) := by
  cases A with
  | nil => exact gatePhysical_nil
  | cons a as =>
    cases B with
    | nil => exact gatePhysical_nil
    | cons b bs =>
      cases out with
      | nil => exact gatePhysical_nil
      | cons o0 os =>
        cases os with
        | nil => exact gatePhysical_nil
        | cons o1 os' =>
          have hsub4 : [a, b, o0, o1].Sublist ((a :: as) ++ (b :: bs) ++ (o0 :: o1 :: os')) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _))))))
          obtain ⟨⟨hab, hao0, hao1⟩, ⟨hbo0, hbo1⟩, ho0o1⟩ := nodup4 (hsub4.nodup hnd)
          have hnd_next : (as ++ bs ++ (o1 :: os')).Nodup :=
            (((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append
              (List.sublist_cons_self o0 (o1 :: os'))).nodup hnd
          simp only [addOutOfPlace]
          exact gatePhysical_append
            (gatePhysical_cons ⟨hab, hao1, hbo1⟩ (gatePhysical_cons hao0 (gatePhysical_cons hbo0 gatePhysical_nil)))
            (addOutOfPlaceLoop_physical as bs (o1 :: os') hnd_next)

theorem uncomputeAddOop0T_physical (A B out : List Wire) (hnd : (A ++ B ++ out).Nodup) :
    GatePhysical (uncomputeAddOop0T A B out) := by
  cases A with
  | nil => exact gatePhysical_nil
  | cons a as =>
    cases B with
    | nil => exact gatePhysical_nil
    | cons b bs =>
      cases out with
      | nil => exact gatePhysical_nil
      | cons o0 os =>
        cases os with
        | nil => exact gatePhysical_nil
        | cons o1 os' =>
          have hsub4 : [a, b, o0, o1].Sublist ((a :: as) ++ (b :: bs) ++ (o0 :: o1 :: os')) := by
            simp only [List.cons_append, List.append_assoc]
            exact List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
              (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                (List.Sublist.cons₂ _ (List.Sublist.cons₂ _ (List.nil_sublist _))))))
          obtain ⟨⟨hab, hao0, hao1⟩, ⟨hbo0, hbo1⟩, ho0o1⟩ := nodup4 (hsub4.nodup hnd)
          have hnd_next : (as ++ bs ++ (o1 :: os')).Nodup :=
            (((List.sublist_cons_self a as).append (List.sublist_cons_self b bs)).append
              (List.sublist_cons_self o0 (o1 :: os'))).nodup hnd
          simp only [uncomputeAddOop0T]
          exact gatePhysical_append (uncomputeAddOopLoop0T_physical as bs (o1 :: os') hnd_next)
            (gatePhysical_cons hbo0 (gatePhysical_cons hao0
              (gatePhysical_cons ⟨(fun _ h => nomatch h), (fun x hx => by
                simp only [List.mem_singleton] at hx; subst hx; exact hab)⟩ gatePhysical_nil)))

theorem addOutOfPlaceLoop_counts (A B out : List Wire)
    (hAB : A.length = B.length) (hout : out.length = A.length + 1) :
    progCounts (addOutOfPlaceLoop A B out) = ⟨A.length, 0, 8 * A.length⟩ := by
  induction A generalizing B out with
  | nil => cases B <;> cases out <;> simp [addOutOfPlaceLoop, progCounts, toffoliCount,
      measurementCount, Challenge.gateSlots] at hAB hout ⊢
  | cons a as ih =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      cases out with
      | nil => simp at hout
      | cons c os =>
        cases os with
        | nil => simp at hout
        | cons co cs =>
          have h := ih bs (co :: cs) (by simp at hAB; omega) (by simp at hout ⊢; omega)
          have hstep : progCounts [.CX c a, .CX c b, .CCX a b co, .CX c co,
              .CX c a, .CX c b, .CX a c, .CX b c] = ⟨1, 0, 8⟩ := rfl
          rw [addOutOfPlaceLoop, progCounts_append, h, hstep]
          simp only [Counts.add, List.length_cons]
          congr 1 <;> omega

theorem uncomputeAddOopLoop0T_counts (A B out : List Wire)
    (hAB : A.length = B.length) (hout : out.length = A.length + 1) :
    progCounts (uncomputeAddOopLoop0T A B out) = ⟨0, A.length, 6 * A.length⟩ := by
  induction A generalizing B out with
  | nil => cases B <;> cases out <;> simp [uncomputeAddOopLoop0T, progCounts, toffoliCount,
      measurementCount, Challenge.gateSlots] at hAB hout ⊢
  | cons a as ih =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      cases out with
      | nil => simp at hout
      | cons c os =>
        cases os with
        | nil => simp at hout
        | cons co cs =>
          have h := ih bs (co :: cs) (by simp at hAB; omega) (by simp at hout ⊢; omega)
          have hstep : progCounts [.CX a c, .CX b c, .measureX co [] [.CZ a b, .CZ a c, .CZ b c]] =
              ⟨0, 1, 6⟩ := rfl
          rw [uncomputeAddOopLoop0T, progCounts_append, h, hstep]
          simp only [Counts.add, List.length_cons]
          congr 1

theorem addOutOfPlace_counts (A B out : List Wire)
    (hAB : A.length = B.length) (hout : out.length = A.length + 1) (hAne : A ≠ []) :
    progCounts (addOutOfPlace A B out) = ⟨A.length, 0, 8 * A.length - 5⟩ := by
  cases A with
  | nil => exact absurd rfl hAne
  | cons a as =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      cases out with
      | nil => simp at hout
      | cons o0 os =>
        cases os with
        | nil => simp at hout
        | cons o1 os' =>
          have h := addOutOfPlaceLoop_counts as bs (o1 :: os') (by simp at hAB; omega)
            (by simp at hout ⊢; omega)
          have hstep : progCounts [.CCX a b o1, .CX a o0, .CX b o0] = ⟨1, 0, 3⟩ := rfl
          rw [addOutOfPlace, progCounts_append, h, hstep]
          simp only [Counts.add, List.length_cons]
          congr 1 <;> omega

theorem uncomputeAddOop0T_counts (A B out : List Wire)
    (hAB : A.length = B.length) (hout : out.length = A.length + 1) (hAne : A ≠ []) :
    progCounts (uncomputeAddOop0T A B out) = ⟨0, A.length, 6 * A.length - 2⟩ := by
  cases A with
  | nil => exact absurd rfl hAne
  | cons a as =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      cases out with
      | nil => simp at hout
      | cons o0 os =>
        cases os with
        | nil => simp at hout
        | cons o1 os' =>
          have h := uncomputeAddOopLoop0T_counts as bs (o1 :: os') (by simp at hAB; omega)
            (by simp at hout ⊢; omega)
          have hstep : progCounts [.CX b o0, .CX a o0, .measureX o1 [] [.CZ a b]] = ⟨0, 1, 4⟩ := rfl
          rw [uncomputeAddOop0T, progCounts_append, h, hstep]
          simp only [Counts.add, List.length_cons]
          congr 1

/-! ## Section 3: Held-Carry Row Adder (`addGidneyKeep`/`subGidneyKept0T`) & `0-T` Row 1 (`sqRow1Inv0T`) -/

def faStep (a b ci co : Wire) : Program :=
  [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a, .CX a b]

def faStepInv0T (a b ci co : Wire) : Program :=
  [.CX a b, .CX ci b, .measureX co [] [.CZ a b, .CZ a ci, .CZ b ci]]

def addGidneyKeep : List Wire → List Wire → List Wire → Wire → Wire → Program
  | [a], [b], _, ci, co => faStep a b ci co
  | a :: a' :: as, b :: b' :: bs, c :: cs, ci, co =>
      faStep a b ci c ++ addGidneyKeep (a' :: as) (b' :: bs) cs c co
  | _, _, _, _, _ => []

def subGidneyKept0T : List Wire → List Wire → List Wire → Wire → Wire → Program
  | [a], [b], _, ci, co => faStepInv0T a b ci co
  | a :: a' :: as, b :: b' :: bs, c :: cs, ci, co =>
      subGidneyKept0T (a' :: as) (b' :: bs) cs c co ++ faStepInv0T a b ci c
  | _, _, _, _, _ => []

theorem faStep_spec (a b ci co : Wire) (hnd : [a, b, ci, co].Nodup)
    (s : State) (hco0 : s.basis co = false) :
    let s1 := run (faStep a b ci co) [] s
    s1.phase = s.phase ∧
    s1.basis b = (s.basis a ^^ s.basis b ^^ s.basis ci) ∧
    s1.basis co = maj (s.basis a) (s.basis b) (s.basis ci) ∧
    (∀ w, w ≠ b → w ≠ co → s1.basis w = s.basis w) := by
  obtain ⟨⟨hab, haci, haco⟩, ⟨hbci, hbco⟩, hcico⟩ := nodup4 hnd
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp only [faStep, run, writeBit_self, writeBit_ne _ hbco, writeBit_ne _ hbco.symm,
      writeBit_ne _ hab, writeBit_ne _ hab.symm, writeBit_ne _ haci, writeBit_ne _ haci.symm,
      writeBit_ne _ haco, writeBit_ne _ haco.symm, writeBit_ne _ hbci, writeBit_ne _ hbci.symm,
      writeBit_ne _ hcico, writeBit_ne _ hcico.symm]
    cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl
  · simp only [faStep, run, writeBit_ne _ hbco, writeBit_ne _ hbco.symm,
      writeBit_ne _ haco, writeBit_ne _ haco.symm, writeBit_self,
      writeBit_ne _ hcico, writeBit_ne _ hcico.symm, writeBit_ne _ hab, writeBit_ne _ hab.symm,
      writeBit_ne _ haci, writeBit_ne _ haci.symm, writeBit_ne _ hbci, writeBit_ne _ hbci.symm,
      hco0, maj]
    cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl
  · intro w hwb hwco
    by_cases hwa : w = a
    · subst hwa
      simp only [faStep, run, writeBit_ne _ hwb, writeBit_ne _ hwb.symm, writeBit_self,
        writeBit_ne _ hwco, writeBit_ne _ hwco.symm, writeBit_ne _ haci, writeBit_ne _ haci.symm,
        writeBit_ne _ hbci, writeBit_ne _ hbci.symm, writeBit_ne _ hcico, writeBit_ne _ hcico.symm]
      cases s.basis w <;> cases s.basis ci <;> rfl
    · simp only [faStep, run, writeBit_ne _ hwb, writeBit_ne _ hwa, writeBit_ne _ hwco]

theorem faStep_cancel (a b ci co : Wire) (hnd : [a, b, ci, co].Nodup)
    (s : State) (hco0 : s.basis co = false) (m2 : List Bool) :
    run (faStepInv0T a b ci co) m2 (run (faStep a b ci co) [] s) = s := by
  obtain ⟨hph, hb1, hco1, hout1⟩ := faStep_spec a b ci co hnd s hco0
  obtain ⟨⟨hab, haci, haco⟩, ⟨hbci, hbco⟩, hcico⟩ := nodup4 hnd
  set s1 := run (faStep a b ci co) [] s
  have ha1 : s1.basis a = s.basis a := hout1 a hab haco
  have hci1 : s1.basis ci = s.basis ci := hout1 ci hbci.symm hcico
  apply state_ext
  · simp only [faStepInv0T, run, measureAndCorrect, correct]
    cases hm : m2.headD false
    · simp only [Bool.false_eq_true, ↓reduceIte, correct, Bool.false_and, Bool.xor_false, hph]
    · simp only [↓reduceIte, correct, hph, writeBit_ne _ haco, writeBit_ne _ haco.symm,
        writeBit_ne _ hbco, writeBit_ne _ hbco.symm, writeBit_ne _ hcico, writeBit_ne _ hcico.symm,
        writeBit_self, writeBit_ne _ hab, writeBit_ne _ haci,
        writeBit_ne _ hbci, writeBit_ne _ hbci.symm, ha1, hb1, hci1, hco1, maj]
      cases s.phase <;> cases s.basis a <;> cases s.basis b <;> cases s.basis ci <;> rfl
  · intro w
    simp only [faStepInv0T, run, measureAndCorrect, correct_basis]
    by_cases hwco : w = co
    · subst hwco; simp [hco0]
    · by_cases hwb : w = b
      · subst hwb
        simp only [writeBit_ne _ hwco, writeBit_self, writeBit_ne _ hbci, writeBit_ne _ hbci.symm, ha1, hb1, hci1]
        cases s.basis a <;> cases s.basis w <;> cases s.basis ci <;> rfl
      · simp only [writeBit_ne _ hwco, writeBit_ne _ hwb]; exact hout1 w hwb hwco

theorem addGidneyKeep_spec (A B cs : List Wire) (ci co : Wire)
    (hAB : A.length = B.length) (hAne : A ≠ []) (hcs : cs.length = A.length - 1)
    (hnd : (A ++ B ++ cs ++ [ci, co]).Nodup)
    (s : State) (m : List Bool)
    (hcs0 : AllZero cs s.basis) (hco0 : s.basis co = false) :
    let out := run (addGidneyKeep A B cs ci co) m s
    out.phase = s.phase ∧
    regValue B out.basis + 2 ^ B.length * b2n (out.basis co) =
      regValue B s.basis + regValue A s.basis + b2n (s.basis ci) ∧
    (∀ w, w ∉ B ++ cs ++ [co] → out.basis w = s.basis w) := by
  induction A generalizing B cs ci s m with
  | nil => exact absurd rfl hAne
  | cons a as ih =>
    cases as with
    | nil =>
      cases B with
      | nil => simp at hAB
      | cons b bs =>
        cases bs with
        | cons _ _ => simp at hAB
        | nil =>
          have hcs_nil : cs = [] := List.eq_nil_of_length_eq_zero (by simpa using hcs)
          subst hcs_nil
          have h4 : [a, b, ci, co].Nodup := by simpa using hnd
          obtain ⟨hph, hb1, hco1, hout1⟩ := faStep_spec a b ci co h4 s hco0
          have hrun : run (addGidneyKeep [a] [b] [] ci co) m s = run (faStep a b ci co) [] s := rfl
          rw [hrun]
          refine ⟨hph, ?_, ?_⟩
          · simp only [regValue_cons, regValue_nil, List.length_singleton, pow_one,
              Nat.mul_zero, Nat.add_zero, hb1, hco1]
            have hbit := b2n_xor_maj (s.basis a) (s.basis b) (s.basis ci)
            omega
          · intro w hw
            simp only [List.append_nil, List.mem_append, List.mem_singleton, not_or] at hw
            exact hout1 w hw.1 hw.2
    | cons a' as' =>
      cases B with
      | nil => simp at hAB
      | cons b bs =>
        cases bs with
        | nil => simp at hAB
        | cons b' bs' =>
          cases cs with
          | nil => simp at hcs
          | cons c cs' =>
            have h4 : [a, b, ci, c].Nodup := by
              have hperm : List.Perm [a, b, ci, c] [a, b, c, ci] :=
                List.Perm.cons a (List.Perm.cons b (List.Perm.swap c ci []))
              apply hperm.nodup_iff.mpr
              have hsub : [a, b, c, ci].Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) := by
                simp only [List.cons_append, List.append_assoc]
                exact List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                  (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                    (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                      (List.Sublist.cons₂ _ (List.nil_sublist _)))))))))
              exact hsub.nodup hnd
            have hnd_next : ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co]).Nodup := by
              have hperm : List.Perm
                  ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co])
                  ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]) := by
                simp only [List.append_assoc]
                refine List.Perm.append_left (a' :: as') (List.Perm.append_left (b' :: bs') ?_)
                simpa only [List.append_assoc] using (List.perm_append_singleton c cs').append_right [co]
              apply hperm.nodup_iff.mpr
              have hsub : ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]).Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) := by
                exact (((List.sublist_cons_self a (a' :: as')).append
                  (List.sublist_cons_self b (b' :: bs'))).append
                  (List.Sublist.refl (c :: cs'))).append (List.sublist_cons_self ci [co])
              exact hsub.nodup hnd
            have hb_not_next : b ∉ (a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co] := by
              have hperm : List.Perm (b :: ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co]))
                  ((a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [co]) := by
                have h1 : List.Perm (b :: ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co]))
                    ((a' :: as') ++ (b :: b' :: bs') ++ cs' ++ [c, co]) := by
                  simpa only [List.append_assoc] using
                    (List.perm_middle (a := b) (l₁ := a' :: as') (l₂ := (b' :: bs') ++ cs' ++ [c, co])).symm
                have h2 : List.Perm ((a' :: as') ++ (b :: b' :: bs') ++ cs' ++ [c, co])
                    ((a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [co]) := by
                  simp only [List.append_assoc]
                  refine List.Perm.append_left (a' :: as') (List.Perm.append_left (b :: b' :: bs') ?_)
                  simpa only [List.append_assoc] using (List.perm_append_singleton c cs').append_right [co]
                exact h1.trans h2
              have hsub : ((a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [co]).Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) :=
                (((List.sublist_cons_self a _).append (List.Sublist.refl _)).append
                  (List.Sublist.refl _)).append (List.sublist_cons_self ci [co])
              exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
            have hc_not_rest : c ∉ (a' :: as') ++ (b' :: bs') ++ cs' ++ [co] := by
              have hperm : List.Perm (c :: ((a' :: as') ++ (b' :: bs') ++ cs' ++ [co]))
                  ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]) := by
                simpa only [List.append_assoc] using
                  (List.perm_middle (a := c) (l₁ := (a' :: as') ++ (b' :: bs')) (l₂ := cs' ++ [co])).symm
              have hsub : ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]).Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) :=
                (((List.sublist_cons_self a _).append (List.sublist_cons_self b _)).append
                  (List.Sublist.refl _)).append (List.sublist_cons_self ci [co])
              exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
            have hc0 : s.basis c = false := hcs0 c List.mem_cons_self
            obtain ⟨hph1, hb1, hc1, hout1⟩ := faStep_spec a b ci c h4 s hc0
            set s1 := run (faStep a b ci c) [] s
            have hrun_eq : run (addGidneyKeep (a :: a' :: as') (b :: b' :: bs') (c :: cs') ci co) m s =
                run (addGidneyKeep (a' :: as') (b' :: bs') cs' c co) m s1 := by
              change run (faStep a b ci c ++ addGidneyKeep (a' :: as') (b' :: bs') cs' c co) m s = _
              rw [run_append]; rfl
            rw [hrun_eq]
            have hs1_cs'0 : AllZero cs' s1.basis := by
              intro w hw
              rw [hout1 w (fun he => hb_not_next (by rw [← he]; simp [hw]))
                (fun he => hc_not_rest (by rw [← he]; simp [hw]))]
              exact hcs0 w (List.mem_cons_of_mem _ hw)
            have hs1_co0 : s1.basis co = false := by
              rw [hout1 co (fun he => hb_not_next (by rw [← he]; simp))
                (fun he => hc_not_rest (by rw [← he]; simp))]
              exact hco0
            obtain ⟨hph2, hval2, hout2⟩ := ih (b' :: bs') cs' c
              (by simp at hAB ⊢; omega) (List.cons_ne_nil _ _) (by simp at hcs ⊢; omega) hnd_next
              s1 m hs1_cs'0 hs1_co0
            have hb_eq : (run (addGidneyKeep (a' :: as') (b' :: bs') cs' c co) m s1).basis b = s1.basis b :=
              hout2 b (fun hm => hb_not_next (by simp only [List.mem_append, List.mem_cons, List.mem_singleton] at hm ⊢; tauto))
            have hAs : regValue (a' :: as') s1.basis = regValue (a' :: as') s.basis :=
              regValue_congr (a' :: as') _ _ (fun w hw => hout1 w
                (fun he => hb_not_next (by rw [← he]; simp only [List.mem_append]; tauto))
                (fun he => hc_not_rest (by rw [← he]; simp only [List.mem_append]; tauto)))
            have hBs : regValue (b' :: bs') s1.basis = regValue (b' :: bs') s.basis :=
              regValue_congr (b' :: bs') _ _ (fun w hw => hout1 w
                (fun he => hb_not_next (by rw [← he]; simp only [List.mem_append]; tauto))
                (fun he => hc_not_rest (by rw [← he]; simp only [List.mem_append]; tauto)))
            refine ⟨hph2.trans hph1, ?_, ?_⟩
            · rw [hAs, hBs, hc1] at hval2
              set out2 := run (addGidneyKeep (a' :: as') (b' :: bs') cs' c co) m s1
              change b2n (out2.basis b) + 2 * regValue (b' :: bs') out2.basis +
                  2 ^ (b :: b' :: bs').length * b2n (out2.basis co) =
                (b2n (s.basis b) + 2 * regValue (b' :: bs') s.basis) +
                  (b2n (s.basis a) + 2 * regValue (a' :: as') s.basis) + b2n (s.basis ci)
              rw [hb_eq, hb1]
              have hpow : 2 ^ (b :: b' :: bs').length * b2n (out2.basis co) =
                  2 * (2 ^ (b' :: bs').length * b2n (out2.basis co)) := by
                simp only [List.length_cons, pow_succ]; ring
              rw [hpow]
              have hbit := b2n_xor_maj (s.basis a) (s.basis b) (s.basis ci)
              omega
            · intro w hw
              simp only [List.mem_append, List.mem_cons, List.mem_singleton, not_or] at hw
              rcases hw with ⟨⟨⟨hwb, hwbs⟩, ⟨hwc, hwcs⟩⟩, hwco⟩
              rw [hout2 w (by simp [hwbs, hwcs, hwco]), hout1 w hwb hwc]

theorem addGidneyKeep_cancel (A B cs : List Wire) (ci co : Wire)
    (hAB : A.length = B.length) (hAne : A ≠ []) (hcs : cs.length = A.length - 1)
    (hnd : (A ++ B ++ cs ++ [ci, co]).Nodup)
    (s : State) (m1 m2 : List Bool)
    (hcs0 : AllZero cs s.basis) (hco0 : s.basis co = false) :
    run (subGidneyKept0T A B cs ci co) m2 (run (addGidneyKeep A B cs ci co) m1 s) = s := by
  induction A generalizing B cs ci s m1 m2 with
  | nil => exact absurd rfl hAne
  | cons a as ih =>
    cases as with
    | nil =>
      cases B with
      | nil => simp at hAB
      | cons b bs =>
        cases bs with
        | cons _ _ => simp at hAB
        | nil =>
          have hcs_nil : cs = [] := List.eq_nil_of_length_eq_zero (by simpa using hcs)
          subst hcs_nil
          exact faStep_cancel a b ci co (by simpa using hnd) s hco0 m2
    | cons a' as' =>
      cases B with
      | nil => simp at hAB
      | cons b bs =>
        cases bs with
        | nil => simp at hAB
        | cons b' bs' =>
          cases cs with
          | nil => simp at hcs
          | cons c cs' =>
            have h4 : [a, b, ci, c].Nodup := by
              have hperm : List.Perm [a, b, ci, c] [a, b, c, ci] :=
                List.Perm.cons a (List.Perm.cons b (List.Perm.swap c ci []))
              apply hperm.nodup_iff.mpr
              have hsub : [a, b, c, ci].Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) := by
                simp only [List.cons_append, List.append_assoc]
                exact List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                  (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                    (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                      (List.Sublist.cons₂ _ (List.nil_sublist _)))))))))
              exact hsub.nodup hnd
            have hnd_next : ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co]).Nodup := by
              have hperm : List.Perm
                  ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co])
                  ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]) := by
                simp only [List.append_assoc]
                refine List.Perm.append_left (a' :: as') (List.Perm.append_left (b' :: bs') ?_)
                simpa only [List.append_assoc] using (List.perm_append_singleton c cs').append_right [co]
              apply hperm.nodup_iff.mpr
              have hsub : ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]).Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) :=
                (((List.sublist_cons_self a _).append (List.sublist_cons_self b _)).append
                  (List.Sublist.refl _)).append (List.sublist_cons_self ci [co])
              exact hsub.nodup hnd
            have hb_not_next : b ∉ (a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co] := by
              have hperm : List.Perm (b :: ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co]))
                  ((a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [co]) := by
                have h1 : List.Perm (b :: ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co]))
                    ((a' :: as') ++ (b :: b' :: bs') ++ cs' ++ [c, co]) := by
                  simpa only [List.append_assoc] using
                    (List.perm_middle (a := b) (l₁ := a' :: as') (l₂ := (b' :: bs') ++ cs' ++ [c, co])).symm
                have h2 : List.Perm ((a' :: as') ++ (b :: b' :: bs') ++ cs' ++ [c, co])
                    ((a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [co]) := by
                  simp only [List.append_assoc]
                  refine List.Perm.append_left (a' :: as') (List.Perm.append_left (b :: b' :: bs') ?_)
                  simpa only [List.append_assoc] using (List.perm_append_singleton c cs').append_right [co]
                exact h1.trans h2
              have hsub : ((a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [co]).Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) :=
                (((List.sublist_cons_self a _).append (List.Sublist.refl _)).append
                  (List.Sublist.refl _)).append (List.sublist_cons_self ci [co])
              exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
            have hc_not_rest : c ∉ (a' :: as') ++ (b' :: bs') ++ cs' ++ [co] := by
              have hperm : List.Perm (c :: ((a' :: as') ++ (b' :: bs') ++ cs' ++ [co]))
                  ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]) := by
                simpa only [List.append_assoc] using
                  (List.perm_middle (a := c) (l₁ := (a' :: as') ++ (b' :: bs')) (l₂ := cs' ++ [co])).symm
              have hsub : ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]).Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) :=
                (((List.sublist_cons_self a _).append (List.sublist_cons_self b _)).append
                  (List.Sublist.refl _)).append (List.sublist_cons_self ci [co])
              exact (List.nodup_cons.mp (hperm.nodup_iff.mpr (hsub.nodup hnd))).1
            have hc0 : s.basis c = false := hcs0 c List.mem_cons_self
            obtain ⟨_, _, _, hout1⟩ := faStep_spec a b ci c h4 s hc0
            set s1 := run (faStep a b ci c) [] s
            have hs1_cs'0 : AllZero cs' s1.basis := by
              intro w hw
              rw [hout1 w (fun he => hb_not_next (by rw [← he]; simp [hw]))
                (fun he => hc_not_rest (by rw [← he]; simp [hw]))]
              exact hcs0 w (List.mem_cons_of_mem _ hw)
            have hs1_co0 : s1.basis co = false := by
              rw [hout1 co (fun he => hb_not_next (by rw [← he]; simp))
                (fun he => hc_not_rest (by rw [← he]; simp))]
              exact hco0
            have hfwd : run (addGidneyKeep (a :: a' :: as') (b :: b' :: bs') (c :: cs') ci co) m1 s =
                run (addGidneyKeep (a' :: as') (b' :: bs') cs' c co) m1 s1 := by
              change run (faStep a b ci c ++ addGidneyKeep (a' :: as') (b' :: bs') cs' c co) m1 s = _
              rw [run_append]; rfl
            change run (subGidneyKept0T (a' :: as') (b' :: bs') cs' c co ++ faStepInv0T a b ci c) m2 _ = s
            rw [hfwd, run_append,
              ih (b' :: bs') cs' c (by simp at hAB ⊢; omega) (List.cons_ne_nil _ _)
                (by simp at hcs ⊢; omega) hnd_next s1 m1 _ hs1_cs'0 hs1_co0]
            exact faStep_cancel a b ci c h4 s hc0 _

theorem addGidneyKeep_wires (A B cs : List Wire) (ci co : Wire) :
    wires (addGidneyKeep A B cs ci co) ⊆ (A ++ B ++ cs ++ [ci, co]).toFinset := by
  induction A generalizing B cs ci with
  | nil => simp [addGidneyKeep, wires]
  | cons a as ih =>
    cases as with
    | nil =>
      cases B with
      | nil => simp [addGidneyKeep, wires]
      | cons b bs =>
        cases bs with
        | cons _ _ => simp [addGidneyKeep, wires]
        | nil =>
          intro w hw
          simp [addGidneyKeep, faStep, wires, Instr.wires] at hw ⊢
          rcases hw with rfl | rfl | rfl | rfl <;> tauto
    | cons a' as' =>
      cases B with
      | nil => simp [addGidneyKeep, wires]
      | cons b bs =>
        cases bs with
        | nil => simp [addGidneyKeep, wires]
        | cons b' bs' =>
          cases cs with
          | nil => simp [addGidneyKeep, wires]
          | cons c cs' =>
            intro w hw
            simp only [addGidneyKeep, wires_append, Finset.mem_union] at hw
            rcases hw with h1 | h2
            · simp [faStep, wires, Instr.wires] at h1
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_singleton]
              rcases h1 with rfl | rfl | rfl | rfl <;> tauto
            · have hm := ih (b' :: bs') cs' c h2
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_singleton] at hm ⊢
              tauto

theorem subGidneyKept0T_wires (A B cs : List Wire) (ci co : Wire) :
    wires (subGidneyKept0T A B cs ci co) ⊆ (A ++ B ++ cs ++ [ci, co]).toFinset := by
  induction A generalizing B cs ci with
  | nil => simp [subGidneyKept0T, wires]
  | cons a as ih =>
    cases as with
    | nil =>
      cases B with
      | nil => simp [subGidneyKept0T, wires]
      | cons b bs =>
        cases bs with
        | cons _ _ => simp [subGidneyKept0T, wires]
        | nil =>
          intro w hw
          simp [subGidneyKept0T, faStepInv0T, wires, Instr.wires, correctionWires] at hw ⊢
          rcases hw with rfl | rfl | rfl | rfl <;> tauto
    | cons a' as' =>
      cases B with
      | nil => simp [subGidneyKept0T, wires]
      | cons b bs =>
        cases bs with
        | nil => simp [subGidneyKept0T, wires]
        | cons b' bs' =>
          cases cs with
          | nil => simp [subGidneyKept0T, wires]
          | cons c cs' =>
            intro w hw
            simp only [subGidneyKept0T, wires_append, Finset.mem_union] at hw
            rcases hw with h2 | h1
            · have hm := ih (b' :: bs') cs' c h2
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_singleton] at hm ⊢
              tauto
            · simp [faStepInv0T, wires, Instr.wires, correctionWires] at h1
              simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.mem_singleton]
              rcases h1 with rfl | rfl | rfl | rfl <;> tauto

theorem addGidneyKeep_physical (A B cs : List Wire) (ci co : Wire)
    (hnd : (A ++ B ++ cs ++ [ci, co]).Nodup) :
    GatePhysical (addGidneyKeep A B cs ci co) := by
  induction A generalizing B cs ci with
  | nil => exact gatePhysical_nil
  | cons a as ih =>
    cases as with
    | nil =>
      cases B with
      | nil => exact gatePhysical_nil
      | cons b bs =>
        cases bs with
        | cons _ _ => exact gatePhysical_nil
        | nil =>
          have h4 : [a, b, ci, co].Nodup := by
            have hsub : [a, b, ci, co].Sublist ([a] ++ [b] ++ cs ++ [ci, co]) := by
              simp only [List.cons_append, List.nil_append, List.append_assoc]
              exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _
                (List.sublist_append_of_sublist_right (List.Sublist.refl _)))
            exact hsub.nodup hnd
          obtain ⟨⟨hab, haci, haco⟩, ⟨hbci, hbco⟩, hcico⟩ := nodup4 h4
          exact gatePhysical_cons haci.symm (gatePhysical_cons hbci.symm
            (gatePhysical_cons ⟨hab, haco, hbco⟩ (gatePhysical_cons hcico
              (gatePhysical_cons haci.symm (gatePhysical_cons hab gatePhysical_nil)))))
    | cons a' as' =>
      cases B with
      | nil => exact gatePhysical_nil
      | cons b bs =>
        cases bs with
        | nil => exact gatePhysical_nil
        | cons b' bs' =>
          cases cs with
          | nil => exact gatePhysical_nil
          | cons c cs' =>
            have h4 : [a, b, ci, c].Nodup := by
              have hperm : List.Perm [a, b, ci, c] [a, b, c, ci] :=
                List.Perm.cons a (List.Perm.cons b (List.Perm.swap c ci []))
              apply hperm.nodup_iff.mpr
              have hsub : [a, b, c, ci].Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) := by
                simp only [List.cons_append, List.append_assoc]
                exact List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                  (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                    (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                      (List.Sublist.cons₂ _ (List.nil_sublist _)))))))))
              exact hsub.nodup hnd
            have hnd_next : ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co]).Nodup := by
              have hperm : List.Perm
                  ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co])
                  ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]) := by
                simp only [List.append_assoc]
                refine List.Perm.append_left (a' :: as') (List.Perm.append_left (b' :: bs') ?_)
                simpa only [List.append_assoc] using (List.perm_append_singleton c cs').append_right [co]
              apply hperm.nodup_iff.mpr
              have hsub : ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]).Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) :=
                (((List.sublist_cons_self a _).append (List.sublist_cons_self b _)).append
                  (List.Sublist.refl _)).append (List.sublist_cons_self ci [co])
              exact hsub.nodup hnd
            obtain ⟨⟨hab, haci, hac⟩, ⟨hbci, hbc⟩, hcic⟩ := nodup4 h4
            exact gatePhysical_append
              (gatePhysical_cons haci.symm (gatePhysical_cons hbci.symm
                (gatePhysical_cons ⟨hab, hac, hbc⟩ (gatePhysical_cons hcic
                  (gatePhysical_cons haci.symm (gatePhysical_cons hab gatePhysical_nil))))))
              (ih (b' :: bs') cs' c hnd_next)

theorem subGidneyKept0T_physical (A B cs : List Wire) (ci co : Wire)
    (hnd : (A ++ B ++ cs ++ [ci, co]).Nodup) :
    GatePhysical (subGidneyKept0T A B cs ci co) := by
  induction A generalizing B cs ci with
  | nil => exact gatePhysical_nil
  | cons a as ih =>
    cases as with
    | nil =>
      cases B with
      | nil => exact gatePhysical_nil
      | cons b bs =>
        cases bs with
        | cons _ _ => exact gatePhysical_nil
        | nil =>
          have h4 : [a, b, ci, co].Nodup := by
            have hsub : [a, b, ci, co].Sublist ([a] ++ [b] ++ cs ++ [ci, co]) := by
              simp only [List.cons_append, List.nil_append, List.append_assoc]
              exact List.Sublist.cons₂ _ (List.Sublist.cons₂ _
                (List.sublist_append_of_sublist_right (List.Sublist.refl _)))
            exact hsub.nodup hnd
          obtain ⟨⟨hab, haci, _⟩, ⟨hbci, _⟩, _⟩ := nodup4 h4
          exact gatePhysical_cons hab (gatePhysical_cons hbci.symm
            (gatePhysical_cons ⟨(fun _ h => nomatch h), (fun x hx => by
              simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl | rfl
              · exact hab
              · exact haci
              · exact hbci)⟩ gatePhysical_nil))
    | cons a' as' =>
      cases B with
      | nil => exact gatePhysical_nil
      | cons b bs =>
        cases bs with
        | nil => exact gatePhysical_nil
        | cons b' bs' =>
          cases cs with
          | nil => exact gatePhysical_nil
          | cons c cs' =>
            have h4 : [a, b, ci, c].Nodup := by
              have hperm : List.Perm [a, b, ci, c] [a, b, c, ci] :=
                List.Perm.cons a (List.Perm.cons b (List.Perm.swap c ci []))
              apply hperm.nodup_iff.mpr
              have hsub : [a, b, c, ci].Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) := by
                simp only [List.cons_append, List.append_assoc]
                exact List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                  (List.Sublist.cons₂ _ (List.Sublist.cons _ (List.sublist_append_of_sublist_right
                    (List.Sublist.cons₂ _ (List.sublist_append_of_sublist_right
                      (List.Sublist.cons₂ _ (List.nil_sublist _)))))))))
              exact hsub.nodup hnd
            have hnd_next : ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co]).Nodup := by
              have hperm : List.Perm
                  ((a' :: as') ++ (b' :: bs') ++ cs' ++ [c, co])
                  ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]) := by
                simp only [List.append_assoc]
                refine List.Perm.append_left (a' :: as') (List.Perm.append_left (b' :: bs') ?_)
                simpa only [List.append_assoc] using (List.perm_append_singleton c cs').append_right [co]
              apply hperm.nodup_iff.mpr
              have hsub : ((a' :: as') ++ (b' :: bs') ++ (c :: cs') ++ [co]).Sublist
                  ((a :: a' :: as') ++ (b :: b' :: bs') ++ (c :: cs') ++ [ci, co]) :=
                (((List.sublist_cons_self a _).append (List.sublist_cons_self b _)).append
                  (List.Sublist.refl _)).append (List.sublist_cons_self ci [co])
              exact hsub.nodup hnd
            obtain ⟨⟨hab, haci, _⟩, ⟨hbci, _⟩, _⟩ := nodup4 h4
            exact gatePhysical_append (ih (b' :: bs') cs' c hnd_next)
              (gatePhysical_cons hab (gatePhysical_cons hbci.symm
                (gatePhysical_cons ⟨(fun _ h => nomatch h), (fun x hx => by
                  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hx
                  rcases hx with rfl | rfl | rfl
                  · exact hab
                  · exact haci
                  · exact hbci)⟩ gatePhysical_nil)))

theorem addGidneyKeep_counts (A B cs : List Wire) (ci co : Wire)
    (hAB : A.length = B.length) (hAne : A ≠ []) (hcs : cs.length = A.length - 1) :
    progCounts (addGidneyKeep A B cs ci co) = ⟨A.length, 0, 6 * A.length⟩ := by
  induction A generalizing B cs ci with
  | nil => exact absurd rfl hAne
  | cons a as ih =>
    cases as with
    | nil =>
      cases B with
      | nil => simp at hAB
      | cons b bs =>
        cases bs with
        | cons _ _ => simp at hAB
        | nil => rfl
    | cons a' as' =>
      cases B with
      | nil => simp at hAB
      | cons b bs =>
        cases bs with
        | nil => simp at hAB
        | cons b' bs' =>
          cases cs with
          | nil => simp at hcs
          | cons c cs' =>
            have h := ih (b' :: bs') cs' c (by simp at hAB ⊢; omega) (List.cons_ne_nil _ _)
              (by simp at hcs ⊢; omega)
            have hstep : progCounts (faStep a b ci c) = ⟨1, 0, 6⟩ := rfl
            rw [addGidneyKeep, progCounts_append, h, hstep]
            simp only [Counts.add, List.length_cons]
            congr 1 <;> omega

theorem subGidneyKept0T_counts (A B cs : List Wire) (ci co : Wire)
    (hAB : A.length = B.length) (hAne : A ≠ []) (hcs : cs.length = A.length - 1) :
    progCounts (subGidneyKept0T A B cs ci co) = ⟨0, A.length, 6 * A.length⟩ := by
  induction A generalizing B cs ci with
  | nil => exact absurd rfl hAne
  | cons a as ih =>
    cases as with
    | nil =>
      cases B with
      | nil => simp at hAB
      | cons b bs =>
        cases bs with
        | cons _ _ => simp at hAB
        | nil => rfl
    | cons a' as' =>
      cases B with
      | nil => simp at hAB
      | cons b bs =>
        cases bs with
        | nil => simp at hAB
        | cons b' bs' =>
          cases cs with
          | nil => simp at hcs
          | cons c cs' =>
            have h := ih (b' :: bs') cs' c (by simp at hAB ⊢; omega) (List.cons_ne_nil _ _)
              (by simp at hcs ⊢; omega)
            have hstep : progCounts (faStepInv0T a b ci c) = ⟨0, 1, 6⟩ := rfl
            rw [subGidneyKept0T, progCounts_append, h, hstep]
            simp only [Counts.add, List.length_cons]
            congr 1

/-! ### Row 0 (`row0InitLoop` / `row0AndChain` / `row0ClearMeasAcc`), `0-T` Row 1 (`sqRow1Inv0T`), and Unheld `clearRowInner` -/

def row0InitLoop (c0 : Wire) : List Wire → List Wire → Program
  | r :: rs, w :: ws => .CX r w :: .X w :: .CX c0 w :: row0InitLoop c0 rs ws
  | _, _ => []

def row0AndChain (kin : Wire) (rowMid : List Wire) (rLast : Wire) (cs : List Wire) : Program :=
  match rowMid with
  | [] => []
  | [rj] => [.CCX kin rj rLast, .CX kin rj]
  | rj :: rs =>
      match cs with
      | [] => []
      | co :: cs' =>
          [.CCX kin rj co] ++ row0AndChain co rs rLast cs' ++
            [.measureX co [] [.CZ kin rj], .CX kin rj]

def row0ClearMeasAcc (c0 : Wire) : List Wire → List Wire → List Wire → Program → Program
  | r :: rs, w :: ws, wNext :: wns, acc =>
      row0ClearMeasAcc c0 rs ws wns (.measureX wNext [] [.Z w, .CZ w r, .CZ w c0] :: acc)
  | _, _, _, acc => acc

def sqRow1InvAux (c0 c1 : Wire) (rest row : List Wire) (isFirst : Bool) : Program :=
  match rest, row with
  | [a], [w, wTop] =>
      if isFirst then
        [.CX a w, .X w, .CX c1 w, .measureX wTop [] [.Z a]]
      else
        [.CX a w, .X w, .CX c1 w,
         .measureX wTop [] [.Z a, .Z w, .CZ a c1, .CZ a w, .CZ c1 w]]
  | a :: r' :: rs, w :: w' :: ws =>
      let pre : Program := [.CX a w, .CX r' w, .CX c0 w, .CX c1 w]
      let measW' : Program :=
        if isFirst then
          [.measureX w' [] [.Z c1, .CZ a r', .CZ a c0, .CZ c1 r', .CZ c1 c0]]
        else
          [.measureX w' [] [.CZ a w, .CZ a r', .CZ a c0, .CZ a c1,
                            .CZ w r', .CZ w c0, .CZ w c1]]
      pre ++ sqRow1InvAux c0 c1 (r' :: rs) (w' :: ws) false ++ measW'
  | _, _ => []

def sqRow1Inv0T (c0 c1 : Wire) (rest row : List Wire) : Program :=
  match row with
  | [] => []
  | w0 :: _ =>
      xorWhenFalse c1 row ++
      sqRow1InvAux c0 c1 rest row true ++
      [.CX c1 w0] ++
      row0InitLoop c0 (rest.drop 1) (row.take (rest.length - 1))

def clearRowInner (rest row cs : List Wire) (cin : Wire) : Program :=
  match rest, row with
  | [r], w :: wTop :: _ =>
      [.X w, .CX r w, .CX cin w, .measureX wTop [] [.CZ r w, .CZ r cin, .CZ w cin]]
  | r :: rs, w :: w' :: ws =>
      match cs with
      | [] => []
      | co :: cs' =>
          [.CX cin r, .CX cin w, .CCX r w co, .CX cin co, .CX cin r] ++
          clearRowInner rs (w' :: ws) cs' co ++
          [.CX cin co, .measureX co [] [.CZ r w, .CZ cin w], .CX r w, .X w]
  | _, _ => []

end ECDSAAdd.Entrant.OptSquareCore
