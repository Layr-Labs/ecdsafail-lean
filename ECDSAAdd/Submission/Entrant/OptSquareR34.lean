import ECDSAAdd.Submission.Entrant.MainT4
import ECDSAAdd.Submission.Entrant.OptSquareR34a


section Consolidated_OptSquareCFull_Opt0T

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareCFull

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic
open W4_Toom4_Square hiding count_cons_eq count_drop_headD_split count_drop_le count_headD_add_tail count_slice_le count_take_le count_take_add_drop optL optL_none optL_some slice_length_of_le v33OptWires_mem
open W4_Toom4_Sem
open W4_Toom4_Sem7b hiding mem_of_mem_slice run_append2 run_append3 run_append5

/-! ### 3B.0 Core `RunSub`, `PhaseIndep`, `targetNot`, `blindTo` Infrastructure -/

private theorem state_ext {s1 s2 : State} (hp : s1.phase = s2.phase) (hb : s1.basis = s2.basis) :
    s1 = s2 := by
  cases s1; cases s2; congr

private theorem bool_xor_right_comm (a b c : Bool) : ((a ^^ b) ^^ c) = ((a ^^ c) ^^ b) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem fn_update_comm {β : Type} {a b : Wire} (hab : a ≠ b) (v1 v2 : β) (f : Wire → β) :
    Function.update (Function.update f a v1) b v2 = Function.update (Function.update f b v2) a v1 := by
  funext x
  by_cases h1 : x = b
  · subst h1; simp [Function.update_self, Function.update_of_ne hab.symm]
  · by_cases h2 : x = a
    · subst h2; simp [Function.update_self, Function.update_of_ne hab]
    · simp [Function.update_of_ne h1, Function.update_of_ne h2]

private theorem mem_of_head?_eq {α : Type} {l : List α} {x : α} (h : l.head? = some x) : x ∈ l := by
  cases l with
  | nil => simp at h
  | cons a as => simp at h; subst h; simp

/-- Padding a measurement tape with trailing `false` bits does not change `run`. -/
theorem run_pad_false (P : Program) (m : List Bool) (k : Nat) (s : State) :
    run P (m ++ List.replicate k false) s = run P m s := by
  induction P generalizing m k s with
  | nil => rfl
  | cons i p ih =>
    cases i with
    | X _ | CX _ _ | CCX _ _ _ => exact ih m k _
    | measureX t c0 c1 =>
      simp only [run]
      cases m with
      | nil =>
        cases k with
        | zero => rfl
        | succ k' =>
          simp only [List.nil_append, List.replicate_succ, List.headD_cons, List.headD_nil,
            List.tail_cons, List.tail_nil]
          simpa only [List.nil_append] using ih [] k' (measureAndCorrect t c0 c1 false s)
      | cons b bs =>
        simp only [List.cons_append, List.headD_cons, List.tail_cons]
        exact ih bs k _

private theorem correct_phase_xor (cs : List Correction) (s : State) (d : Bool) :
    correct cs ⟨s.phase ^^ d, s.basis⟩ = ⟨(correct cs s).phase ^^ d, (correct cs s).basis⟩ := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs' ih =>
    cases c with
    | Z w =>
      simp only [correct]
      rw [bool_xor_right_comm s.phase d (s.basis w)]
      exact ih ⟨s.phase ^^ s.basis w, s.basis⟩
    | CZ a b =>
      simp only [correct]
      rw [bool_xor_right_comm s.phase d (s.basis a && s.basis b)]
      exact ih ⟨s.phase ^^ (s.basis a && s.basis b), s.basis⟩

/-- Shifting the input phase by `d` shifts the output phase by `d` and preserves the basis. -/
theorem run_phase_xor (P : Program) (m : List Bool) (s : State) (d : Bool) :
    run P m ⟨s.phase ^^ d, s.basis⟩ = ⟨(run P m s).phase ^^ d, (run P m s).basis⟩ := by
  induction P generalizing m s with
  | nil => rfl
  | cons i p ih =>
    cases i with
    | X t => exact ih m ⟨s.phase, writeBit s.basis t (!s.basis t)⟩
    | CX c t => exact ih m ⟨s.phase, writeBit s.basis t (s.basis t ^^ s.basis c)⟩
    | CCX a b t => exact ih m ⟨s.phase, writeBit s.basis t (s.basis t ^^ (s.basis a && s.basis b))⟩
    | measureX t c0 c1 =>
      simp only [run, measureAndCorrect]
      rw [bool_xor_right_comm s.phase d (m.headD false && s.basis t),
        correct_phase_xor _ ⟨s.phase ^^ (m.headD false && s.basis t), writeBit s.basis t false⟩ d]
      exact ih m.tail _

/-- Wire `w` is never the write target of any instruction in `P`. -/
def targetNot (w : Wire) (P : Program) : Prop :=
  ∀ i ∈ P, match i with
    | .X t => t ≠ w
    | .CX _ t => t ≠ w
    | .CCX _ _ t => t ≠ w
    | .measureX t _ _ => t ≠ w

theorem targetNot_nil (w : Wire) : targetNot w [] := fun _ h => nomatch h

theorem targetNot_append {w : Wire} {P Q : Program}
    (hP : targetNot w P) (hQ : targetNot w Q) : targetNot w (P ++ Q) := fun i hi => by
  rcases List.mem_append.mp hi with h | h
  · exact hP i h
  · exact hQ i h

theorem run_preserves_of_targetNot {w : Wire} {P : Program} (h : targetNot w P)
    (m : List Bool) (s : State) : (run P m s).basis w = s.basis w := by
  induction P generalizing m s with
  | nil => rfl
  | cons i p ih =>
    have hi := h i (by simp)
    have hp : targetNot w p := fun j hj => h j (by simp [hj])
    cases i with
    | X t =>
      dsimp only at hi; simp only [run]
      rw [ih hp m _]; exact writeBit_of_ne _ _ hi.symm
    | CX c t =>
      dsimp only at hi; simp only [run]
      rw [ih hp m _]; exact writeBit_of_ne _ _ hi.symm
    | CCX a b t =>
      dsimp only at hi; simp only [run]
      rw [ih hp m _]; exact writeBit_of_ne _ _ hi.symm
    | measureX t c0 c1 =>
      dsimp only at hi; simp only [run]
      rw [ih hp m.tail _, measureAndCorrect, correct_basis]; exact writeBit_of_ne _ _ hi.symm

/-- Wire `t` is never read as a control or phase/measurement wire in `P` (may only be XOR-targeted). -/
def blindTo (t : Wire) (P : Program) : Prop :=
  ∀ i ∈ P, match i with
    | .X _ => True
    | .CX c _ => c ≠ t
    | .CCX a b _ => a ≠ t ∧ b ≠ t
    | .measureX u c0 c1 => u ≠ t ∧ t ∉ correctionWires c0 ∧ t ∉ correctionWires c1

theorem blindTo_nil (t : Wire) : blindTo t [] := fun _ h => nomatch h

theorem blindTo_append {t : Wire} {P Q : Program}
    (hP : blindTo t P) (hQ : blindTo t Q) : blindTo t (P ++ Q) := fun i hi => by
  rcases List.mem_append.mp hi with h | h
  · exact hP i h
  · exact hQ i h

private theorem correct_flip_not_mem (t : Wire) (cs : List Correction) (ht : t ∉ correctionWires cs)
    (v : Bool) (s : State) :
    correct cs ⟨s.phase, writeBit s.basis t (s.basis t ^^ v)⟩ =
      ⟨(correct cs s).phase, writeBit (correct cs s).basis t ((correct cs s).basis t ^^ v)⟩ := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs' ih =>
    cases c with
    | Z w =>
      simp only [correctionWires, Finset.mem_union, Finset.mem_singleton, not_or] at ht
      have hwt : w ≠ t := Ne.symm ht.1
      simp only [correct, writeBit_of_ne _ _ hwt]
      exact ih ht.2 ⟨s.phase ^^ s.basis w, s.basis⟩
    | CZ a b =>
      simp only [correctionWires, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or] at ht
      have hat : a ≠ t := Ne.symm ht.1.1
      have hbt : b ≠ t := Ne.symm ht.1.2
      simp only [correct, writeBit_of_ne _ _ hat, writeBit_of_ne _ _ hbt]
      exact ih ht.2 ⟨s.phase ^^ (s.basis a && s.basis b), s.basis⟩

/-- Flipping a wire `t` to which `P` is blind commutes cleanly past `P`. -/
theorem run_flip_blindTo (t : Wire) (P : Program) (hb : blindTo t P) (v : Bool)
    (m : List Bool) (s : State) :
    run P m ⟨s.phase, writeBit s.basis t (s.basis t ^^ v)⟩ =
      ⟨(run P m s).phase, writeBit (run P m s).basis t ((run P m s).basis t ^^ v)⟩ := by
  induction P generalizing m s with
  | nil => rfl
  | cons i p ih =>
    have hi := hb i (by simp)
    have hp : blindTo t p := fun j hj => hb j (by simp [hj])
    cases i with
    | X u =>
      simp only [run]
      by_cases hut : u = t
      · subst hut
        have heq : writeBit (writeBit s.basis u (s.basis u ^^ v)) u (!(writeBit s.basis u (s.basis u ^^ v) u)) =
            writeBit (writeBit s.basis u (!s.basis u)) u ((writeBit s.basis u (!s.basis u) u) ^^ v) := by
          simp only [writeBit, Function.update_self, Function.update_idem]
          congr 1; cases s.basis u <;> cases v <;> rfl
        rw [heq]; exact ih hp m ⟨s.phase, writeBit s.basis u (!s.basis u)⟩
      · have heq : writeBit (writeBit s.basis t (s.basis t ^^ v)) u (!(writeBit s.basis t (s.basis t ^^ v) u)) =
            writeBit (writeBit s.basis u (!s.basis u)) t ((writeBit s.basis u (!s.basis u) t) ^^ v) := by
          simp only [writeBit, Function.update_of_ne hut, Function.update_of_ne (Ne.symm hut)]
          exact fn_update_comm (Ne.symm hut) _ _ s.basis
        rw [heq]; exact ih hp m ⟨s.phase, writeBit s.basis u (!s.basis u)⟩
    | CX c u =>
      dsimp only at hi; simp only [run]
      by_cases hut : u = t
      · subst hut
        have heq : writeBit (writeBit s.basis u (s.basis u ^^ v)) u
            (writeBit s.basis u (s.basis u ^^ v) u ^^ writeBit s.basis u (s.basis u ^^ v) c) =
            writeBit (writeBit s.basis u (s.basis u ^^ s.basis c)) u
            (writeBit s.basis u (s.basis u ^^ s.basis c) u ^^ v) := by
          simp only [writeBit, Function.update_self, Function.update_of_ne hi, Function.update_idem]
          rw [bool_xor_right_comm]
        rw [heq]; exact ih hp m ⟨s.phase, writeBit s.basis u (s.basis u ^^ s.basis c)⟩
      · have heq : writeBit (writeBit s.basis t (s.basis t ^^ v)) u
            (writeBit s.basis t (s.basis t ^^ v) u ^^ writeBit s.basis t (s.basis t ^^ v) c) =
            writeBit (writeBit s.basis u (s.basis u ^^ s.basis c)) t
            (writeBit s.basis u (s.basis u ^^ s.basis c) t ^^ v) := by
          simp only [writeBit, Function.update_of_ne hut, Function.update_of_ne hi, Function.update_of_ne (Ne.symm hut)]
          exact fn_update_comm (Ne.symm hut) _ _ s.basis
        rw [heq]; exact ih hp m ⟨s.phase, writeBit s.basis u (s.basis u ^^ s.basis c)⟩
    | CCX a b u =>
      dsimp only at hi; simp only [run]
      by_cases hut : u = t
      · subst hut
        have heq : writeBit (writeBit s.basis u (s.basis u ^^ v)) u
            (writeBit s.basis u (s.basis u ^^ v) u ^^
              (writeBit s.basis u (s.basis u ^^ v) a && writeBit s.basis u (s.basis u ^^ v) b)) =
            writeBit (writeBit s.basis u (s.basis u ^^ (s.basis a && s.basis b))) u
            (writeBit s.basis u (s.basis u ^^ (s.basis a && s.basis b)) u ^^ v) := by
          simp only [writeBit, Function.update_self, Function.update_of_ne hi.1, Function.update_of_ne hi.2, Function.update_idem]
          rw [bool_xor_right_comm]
        rw [heq]; exact ih hp m ⟨s.phase, writeBit s.basis u (s.basis u ^^ (s.basis a && s.basis b))⟩
      · have heq : writeBit (writeBit s.basis t (s.basis t ^^ v)) u
            (writeBit s.basis t (s.basis t ^^ v) u ^^
              (writeBit s.basis t (s.basis t ^^ v) a && writeBit s.basis t (s.basis t ^^ v) b)) =
            writeBit (writeBit s.basis u (s.basis u ^^ (s.basis a && s.basis b))) t
            (writeBit s.basis u (s.basis u ^^ (s.basis a && s.basis b)) t ^^ v) := by
          simp only [writeBit, Function.update_of_ne hut, Function.update_of_ne hi.1, Function.update_of_ne hi.2,
            Function.update_of_ne (Ne.symm hut)]
          exact fn_update_comm (Ne.symm hut) _ _ s.basis
        rw [heq]; exact ih hp m ⟨s.phase, writeBit s.basis u (s.basis u ^^ (s.basis a && s.basis b))⟩
    | measureX u c0 c1 =>
      dsimp only at hi; simp only [run, measureAndCorrect]
      have hbu : writeBit s.basis t (s.basis t ^^ v) u = s.basis u := writeBit_of_ne _ _ hi.1
      have hcomm : writeBit (writeBit s.basis t (s.basis t ^^ v)) u false =
          writeBit (writeBit s.basis u false) t (writeBit s.basis u false t ^^ v) := by
        simp only [writeBit, Function.update_of_ne (Ne.symm hi.1)]
        exact fn_update_comm (Ne.symm hi.1) _ _ s.basis
      rw [hbu, hcomm]
      have ht_if : t ∉ correctionWires (if m.headD false then c1 else c0) := by
        cases m.headD false <;> simp [hi.2.1, hi.2.2]
      rw [correct_flip_not_mem t _ ht_if v ⟨s.phase ^^ (m.headD false && s.basis u), writeBit s.basis u false⟩]
      exact ih hp m.tail _

/-- Commuting `[.CX c t]` past any program `P` that is blind to `t` and preserves `c`. -/
theorem run_cx_comm_of_blindTo (c t : Wire) (P : Program) (hct : c ≠ t)
    (hb : blindTo t P) (hc : ∀ m s, (run P m s).basis c = s.basis c)
    (m : List Bool) (s : State) :
    run ([.CX c t] ++ P) m s = run (P ++ [.CX c t]) m s := by
  rw [run_append, run_append, show measurementCount [.CX c t] = 0 from rfl,
      List.take_zero, List.drop_zero, run_take]
  simp only [run]
  rw [run_flip_blindTo t P hb (s.basis c) m s, hc m s]

/-- Phase independence across all measurement outcomes. -/
def PhaseIndep (P : Program) (s : State) : Prop :=
  ∀ mA mB, (run P mA s).phase = (run P mB s).phase

theorem PhaseIndep.of_const {P : Program} {s : State} {ph : Bool}
    (h : ∀ m, (run P m s).phase = ph) : PhaseIndep P s :=
  fun mA mB => (h mA).trans (h mB).symm

theorem PhaseIndep.drop_left {P1 P2 : Program} {s : State}
    (h : PhaseIndep (P1 ++ P2) s) (m1 : List Bool) : PhaseIndep P2 (run P1 m1 s) := by
  intro mA mB
  let n := measurementCount P1
  let m1p := (m1 ++ List.replicate n false).take n
  have hm1p_len : m1p.length = n := by simp [m1p]
  have h1 := h (m1p ++ mA) (m1p ++ mB)
  have hr : run P1 m1p s = run P1 m1 s := by
    rw [show m1p = (m1 ++ List.replicate n false).take (measurementCount P1) from rfl, run_take, run_pad_false]
  rw [run_append, run_append, List.take_left' hm1p_len, List.drop_left' hm1p_len,
      List.take_left' hm1p_len, List.drop_left' hm1p_len, hr] at h1
  exact h1

/-- Phase invariance across a `[.CCX a b t] ++ B ++ [.measureX t [] [.CZ a b]]` block proves `t = false` at entry! -/
theorem zero_of_phase_inv_ccx_cz (P1 B C : Program) (a b t : Wire) (s : State)
    (hat : a ≠ t) (hbt : b ≠ t)
    (hBa : targetNot a B) (hBb : targetNot b B) (hBt : targetNot t B)
    (hPI : PhaseIndep (P1 ++ [.CCX a b t] ++ B ++ [.measureX t [] [.CZ a b]] ++ C) s) :
    ∀ m1, (run P1 m1 s).basis t = false := by
  intro m1
  have hPI1 : PhaseIndep ([.CCX a b t] ++ B ++ [.measureX t [] [.CZ a b]] ++ C) (run P1 m1 s) := by
    have hEq : P1 ++ [.CCX a b t] ++ B ++ [.measureX t [] [.CZ a b]] ++ C =
        P1 ++ ([.CCX a b t] ++ B ++ [.measureX t [] [.CZ a b]] ++ C) := by simp [List.append_assoc]
    rw [hEq] at hPI
    exact hPI.drop_left m1
  set s1 := run P1 m1 s
  set s2 := run [.CCX a b t] [] s1
  let nB := measurementCount B
  let mB := List.replicate nB false
  have hmB_len : mB.length = nB := List.length_replicate
  set sB := run B mB s2
  have h01 := hPI1 (mB ++ [false]) (mB ++ [true])
  have hsplit : ∀ bit : Bool,
      run ([.CCX a b t] ++ B ++ [.measureX t [] [.CZ a b]] ++ C) (mB ++ [bit]) s1 =
        run C [] (run [.measureX t [] [.CZ a b]] [bit] sB) := fun bit => by
    have hEq : ([.CCX a b t] ++ B ++ [.measureX t [] [.CZ a b]] ++ C : Program) =
        ([.CCX a b t] ++ B) ++ ([.measureX t [] [.CZ a b]] ++ C) := by simp [List.append_assoc]
    rw [hEq, run_append, show measurementCount ([.CCX a b t] ++ B) = nB by simp [measurementCount, nB],
        List.take_left' hmB_len, List.drop_left' hmB_len, run_append, run_append,
        show measurementCount [.CCX a b t] = 0 from rfl, List.take_zero, List.drop_zero,
        show measurementCount [.measureX t [] [.CZ a b]] = 1 from rfl,
        show [bit].take 1 = [bit] from rfl, show [bit].drop 1 = [] from rfl]
  rw [hsplit false, hsplit true] at h01
  have hmF : run [.measureX t [] [.CZ a b]] [false] sB = ⟨sB.phase, writeBit sB.basis t false⟩ := by
    simp [run, measureAndCorrect, correct]
  have hmT : run [.measureX t [] [.CZ a b]] [true] sB =
      ⟨sB.phase ^^ (sB.basis t ^^ (sB.basis a && sB.basis b)), writeBit sB.basis t false⟩ := by
    simp only [run, measureAndCorrect, List.headD_cons, ↓reduceIte, Bool.true_and, correct,
      writeBit_of_ne _ _ hat, writeBit_of_ne _ _ hbt, Bool.xor_assoc]
  rw [hmF, hmT, run_phase_xor C [] ⟨sB.phase, writeBit sB.basis t false⟩] at h01
  dsimp only at h01
  have hxor0 : (sB.basis t ^^ (sB.basis a && sB.basis b)) = false := by
    cases hd : (sB.basis t ^^ (sB.basis a && sB.basis b))
    · rfl
    · rw [hd] at h01
      cases hph : (run C [] ⟨sB.phase, writeBit sB.basis t false⟩).phase <;> simp [hph] at h01
  have hsBa : sB.basis a = s1.basis a := by
    rw [run_preserves_of_targetNot hBa]; simp [s2, run, writeBit_of_ne _ _ hat]
  have hsBb : sB.basis b = s1.basis b := by
    rw [run_preserves_of_targetNot hBb]; simp [s2, run, writeBit_of_ne _ _ hbt]
  have hsBt : sB.basis t = (s1.basis t ^^ (s1.basis a && s1.basis b)) := by
    rw [run_preserves_of_targetNot hBt]; simp [s2, run, writeBit_self]
  rw [hsBa, hsBb, hsBt] at hxor0
  cases ht : s1.basis t <;> cases ha : s1.basis a <;> cases hb : s1.basis b <;> simp [ht, ha, hb] at hxor0 ⊢

/-- Phase invariance across a `c9Fwd false r ci t ++ B ++ c9Bwd false r ci t` block proves `t = false` at entry! -/
theorem zero_of_phase_inv_c9_or (P1 B C : Program) (r ci t : Wire) (s : State)
    (hrt : r ≠ t) (hcit : ci ≠ t)
    (hBr : targetNot r B) (hBci : targetNot ci B) (hBt : targetNot t B)
    (hPI : PhaseIndep (P1 ++ [.CX r t, .CX ci t, .CCX r ci t] ++ B ++ [.measureX t [] [.Z r, .Z ci, .CZ r ci]] ++ C) s) :
    ∀ m1, (run P1 m1 s).basis t = false := by
  intro m1
  have hPI1 : PhaseIndep ([.CX r t, .CX ci t, .CCX r ci t] ++ B ++ [.measureX t [] [.Z r, .Z ci, .CZ r ci]] ++ C) (run P1 m1 s) := by
    have hEq : P1 ++ [.CX r t, .CX ci t, .CCX r ci t] ++ B ++ [.measureX t [] [.Z r, .Z ci, .CZ r ci]] ++ C =
        P1 ++ ([.CX r t, .CX ci t, .CCX r ci t] ++ B ++ [.measureX t [] [.Z r, .Z ci, .CZ r ci]] ++ C) := by simp [List.append_assoc]
    rw [hEq] at hPI
    exact hPI.drop_left m1
  set s1 := run P1 m1 s
  set s2 := run [.CX r t, .CX ci t, .CCX r ci t] [] s1
  let nB := measurementCount B
  let mB := List.replicate nB false
  have hmB_len : mB.length = nB := List.length_replicate
  set sB := run B mB s2
  have h01 := hPI1 (mB ++ [false]) (mB ++ [true])
  have hsplit : ∀ bit : Bool,
      run ([.CX r t, .CX ci t, .CCX r ci t] ++ B ++ [.measureX t [] [.Z r, .Z ci, .CZ r ci]] ++ C) (mB ++ [bit]) s1 =
        run C [] (run [.measureX t [] [.Z r, .Z ci, .CZ r ci]] [bit] sB) := fun bit => by
    have hEq : ([.CX r t, .CX ci t, .CCX r ci t] ++ B ++ [.measureX t [] [.Z r, .Z ci, .CZ r ci]] ++ C : Program) =
        ([.CX r t, .CX ci t, .CCX r ci t] ++ B) ++ ([.measureX t [] [.Z r, .Z ci, .CZ r ci]] ++ C) := by simp [List.append_assoc]
    rw [hEq, run_append, show measurementCount ([.CX r t, .CX ci t, .CCX r ci t] ++ B) = nB by simp [measurementCount, nB],
        List.take_left' hmB_len, List.drop_left' hmB_len, run_append, run_append,
        show measurementCount [.CX r t, .CX ci t, .CCX r ci t] = 0 from rfl, List.take_zero, List.drop_zero,
        show measurementCount [.measureX t [] [.Z r, .Z ci, .CZ r ci]] = 1 from rfl,
        show [bit].take 1 = [bit] from rfl, show [bit].drop 1 = [] from rfl]
  rw [hsplit false, hsplit true] at h01
  have hmF : run [.measureX t [] [.Z r, .Z ci, .CZ r ci]] [false] sB = ⟨sB.phase, writeBit sB.basis t false⟩ := by
    simp [run, measureAndCorrect, correct]
  have hmT : run [.measureX t [] [.Z r, .Z ci, .CZ r ci]] [true] sB =
      ⟨sB.phase ^^ (sB.basis t ^^ sB.basis r ^^ sB.basis ci ^^ (sB.basis r && sB.basis ci)), writeBit sB.basis t false⟩ := by
    simp only [run, measureAndCorrect, List.headD_cons, ↓reduceIte, Bool.true_and, correct,
      writeBit_of_ne _ _ hrt, writeBit_of_ne _ _ hcit]
    apply state_ext
    · cases sB.phase <;> cases sB.basis t <;> cases sB.basis r <;> cases sB.basis ci <;> rfl
    · rfl
  rw [hmF, hmT, run_phase_xor C [] ⟨sB.phase, writeBit sB.basis t false⟩] at h01
  dsimp only at h01
  have hxor0 : (sB.basis t ^^ sB.basis r ^^ sB.basis ci ^^ (sB.basis r && sB.basis ci)) = false := by
    cases hd : (sB.basis t ^^ sB.basis r ^^ sB.basis ci ^^ (sB.basis r && sB.basis ci))
    · rfl
    · rw [hd] at h01
      cases hph : (run C [] ⟨sB.phase, writeBit sB.basis t false⟩).phase <;> simp [hph] at h01
  have hs2_eq : s2 = ⟨s1.phase, writeBit s1.basis t
      (s1.basis t ^^ s1.basis r ^^ s1.basis ci ^^ (s1.basis r && s1.basis ci))⟩ := by
    simp only [s2, run, writeBit, Function.update_self, Function.update_of_ne hrt,
      Function.update_of_ne hcit, Function.update_idem]
  have hsBr : sB.basis r = s1.basis r := by
    rw [run_preserves_of_targetNot hBr, hs2_eq]; exact writeBit_of_ne _ _ hrt
  have hsBci : sB.basis ci = s1.basis ci := by
    rw [run_preserves_of_targetNot hBci, hs2_eq]; exact writeBit_of_ne _ _ hcit
  have hsBt : sB.basis t = (s1.basis t ^^ s1.basis r ^^ s1.basis ci ^^ (s1.basis r && s1.basis ci)) := by
    rw [run_preserves_of_targetNot hBt, hs2_eq]; exact writeBit_self _ _ _
  rw [hsBr, hsBci, hsBt] at hxor0
  cases ht : s1.basis t <;> cases hr : s1.basis r <;> cases hci : s1.basis ci <;> simp [ht, hr, hci] at hxor0 ⊢

/-- Refinement relation: every measurement branch of `P'` equals some measurement branch of `P`. -/
def RunSub (P' P : Program) (s : State) : Prop :=
  ∀ m', ∃ m, run P' m' s = run P m s

theorem RunSub.refl (P : Program) (s : State) : RunSub P P s := fun m' => ⟨m', rfl⟩

theorem RunSub.trans {P1 P2 P3 : Program} {s : State}
    (h1 : RunSub P1 P2 s) (h2 : RunSub P2 P3 s) : RunSub P1 P3 s := fun m' => by
  obtain ⟨m2, hm2⟩ := h1 m'
  obtain ⟨m3, hm3⟩ := h2 m2
  exact ⟨m3, hm2.trans hm3⟩

theorem RunSub.of_eq {P1 P2 : Program} {s : State}
    (h : ∀ m, run P1 m s = run P2 m s) : RunSub P1 P2 s := fun m' => ⟨m', h m'⟩

theorem RunSub.append {P1' P1 P2' P2 : Program} {s : State}
    (h1 : RunSub P1' P1 s) (h2 : ∀ m1, RunSub P2' P2 (run P1 m1 s)) :
    RunSub (P1' ++ P2') (P1 ++ P2) s := fun m' => by
  rw [run_append]
  obtain ⟨m1, hm1⟩ := h1 (m'.take (measurementCount P1'))
  rw [hm1]
  obtain ⟨m2, hm2⟩ := h2 m1 (m'.drop (measurementCount P1'))
  let n := measurementCount P1
  let m1p := (m1 ++ List.replicate n false).take n
  have hm1p_len : m1p.length = n := by simp [m1p]
  refine ⟨m1p ++ m2, ?_⟩
  rw [run_append, List.take_left' hm1p_len, List.drop_left' hm1p_len,
      show run P1 m1p s = run P1 m1 s by
        rw [show m1p = (m1 ++ List.replicate n false).take (measurementCount P1) from rfl, run_take, run_pad_false]]
  exact hm2

theorem ccx_eq_measureX_cz (a b t : Wire) (s : State) (m : List Bool)
    (hat : a ≠ t) (hbt : b ≠ t) (h0 : (run [.CCX a b t] [] s).basis t = false) :
    run [.measureX t [] [.CZ a b]] m s = run [.CCX a b t] [] s := by
  have hst : s.basis t = (s.basis a && s.basis b) := by
    simp only [run, writeBit, Function.update_self] at h0
    cases h1 : s.basis t <;> cases h2 : (s.basis a && s.basis b) <;> simp [h1, h2] at h0 ⊢
  simp only [run, measureAndCorrect]
  cases hm : m.headD false
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.xor_false, correct]
    apply state_ext
    · rfl
    · simp only [writeBit]; rw [hst, Bool.xor_self]
  · simp only [↓reduceIte, Bool.true_and, correct, writeBit, Function.update_of_ne hat, Function.update_of_ne hbt]
    apply state_ext
    · simp only [hst]; cases s.phase <;> cases (s.basis a && s.basis b) <;> rfl
    · rw [hst, Bool.xor_self]

theorem RunSub.ccx_to_measureX (a b t : Wire) (s : State)
    (hat : a ≠ t) (hbt : b ≠ t) (h0 : (run [.CCX a b t] [] s).basis t = false) :
    RunSub [.measureX t [] [.CZ a b]] [.CCX a b t] s := fun m' =>
  ⟨[], ccx_eq_measureX_cz a b t s m' hat hbt h0⟩

theorem run_ccx_cx_commute (a b c t : Wire) (hat : a ≠ t) (hbt : b ≠ t) (hct : c ≠ t)
    (m : List Bool) (s : State) :
    run [.CX c t, .CCX a b t] m s = run [.CCX a b t, .CX c t] m s := by
  simp only [run, writeBit, Function.update_self, Function.update_of_ne hat,
    Function.update_of_ne hbt, Function.update_of_ne hct, Function.update_idem]
  apply state_ext
  · rfl
  · rw [bool_xor_right_comm]

theorem RunSub.replace_ccx_mid (A B : Program) (a b t : Wire) (s : State)
    (hat : a ≠ t) (hbt : b ≠ t) (htB : targetNot t B)
    (hzero : ∀ m, (run (A ++ [.CCX a b t] ++ B) m s).basis t = false) :
    RunSub (A ++ [.measureX t [] [.CZ a b]] ++ B) (A ++ [.CCX a b t] ++ B) s := by
  simp only [List.append_assoc]
  apply RunSub.append (RunSub.refl A s)
  intro mA
  apply RunSub.append
  · apply RunSub.ccx_to_measureX a b t _ hat hbt
    let nA := measurementCount A
    let mAp := (mA ++ List.replicate nA false).take nA
    have hmAp_len : mAp.length = nA := by simp [mAp]
    have h1 := hzero (mAp ++ [])
    rw [List.append_assoc, run_append, List.take_left' hmAp_len, List.drop_left' hmAp_len,
        show run A mAp s = run A mA s by
          rw [show mAp = (mA ++ List.replicate nA false).take (measurementCount A) from rfl, run_take, run_pad_false],
        run_append, show measurementCount [.CCX a b t] = 0 from rfl, List.take_zero, List.drop_zero,
        run_preserves_of_targetNot htB] at h1
    exact h1
  · intro _; exact RunSub.refl B _

theorem addGidney_base_0T_eq (a b ci co : Wire) (s : State) (m : List Bool)
    (hac : a ≠ co) (hbc : b ≠ co) (hcic : ci ≠ co) (hab : a ≠ b) (hcib : ci ≠ b) (hcia : ci ≠ a)
    (h0 : (run [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a, .CX a b] [] s).basis co = false) :
    run [.CX ci b, .CX ci co, .measureX co [] [.CZ a b, .CZ ci b], .CX a b] m s =
      run [.CX ci a, .CX ci b, .CCX a b co, .CX ci co, .CX ci a, .CX a b] [] s := by
  simp only [run, measureAndCorrect, writeBit] at h0 ⊢
  simp only [Function.update_self, Function.update_of_ne hac, Function.update_of_ne hac.symm,
    Function.update_of_ne hbc, Function.update_of_ne hbc.symm,
    Function.update_of_ne hcic, Function.update_of_ne hcic.symm,
    Function.update_of_ne hab, Function.update_of_ne hab.symm,
    Function.update_of_ne hcib, Function.update_of_ne hcib.symm,
    Function.update_of_ne hcia, Function.update_of_ne hcia.symm] at h0 ⊢
  cases hm : m.headD false
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.xor_false, correct]
    apply state_ext
    · rfl
    · funext w
      by_cases hwco : w = co
      · subst hwco
        simp only [Function.update_of_ne hbc.symm, Function.update_of_ne hac.symm, Function.update_self]
        exact h0.symm
      · by_cases hwb : w = b
        · subst hwb
          simp only [Function.update_self, Function.update_of_ne hbc, Function.update_of_ne hbc.symm,
            Function.update_of_ne hab, Function.update_of_ne hab.symm, Function.update_of_ne hac]
          cases s.basis a <;> cases s.basis w <;> cases s.basis ci <;> rfl
        · by_cases hwa : w = a
          · subst hwa
            simp only [Function.update_of_ne hab, Function.update_of_ne hac, Function.update_self]
            cases s.basis w <;> cases s.basis ci <;> rfl
          · simp only [Function.update_of_ne hwb, Function.update_of_ne hwco, Function.update_of_ne hwa]
  · simp only [↓reduceIte, Bool.true_and, correct, Function.update_self,
      Function.update_of_ne hac, Function.update_of_ne hbc, Function.update_of_ne hcic,
      Function.update_of_ne hab, Function.update_of_ne hcib, Function.update_of_ne hcia,
      Function.update_of_ne hac.symm, Function.update_of_ne hbc.symm, Function.update_of_ne hcic.symm,
      Function.update_of_ne hab.symm, Function.update_of_ne hcib.symm, Function.update_of_ne hcia.symm]
    apply state_ext
    · cases s.phase <;> cases ha : s.basis a <;> cases hb : s.basis b <;> cases hci : s.basis ci <;> cases hco : s.basis co <;> simp [ha, hb, hci, hco] at h0 ⊢
    · funext w
      by_cases hwco : w = co
      · subst hwco
        simp only [Function.update_of_ne hbc.symm, Function.update_of_ne hac.symm, Function.update_self]
        exact h0.symm
      · by_cases hwb : w = b
        · subst hwb
          simp only [Function.update_self, Function.update_of_ne hbc, Function.update_of_ne hbc.symm,
            Function.update_of_ne hab, Function.update_of_ne hab.symm, Function.update_of_ne hac]
          cases s.basis a <;> cases s.basis w <;> cases s.basis ci <;> rfl
        · by_cases hwa : w = a
          · subst hwa
            simp only [Function.update_of_ne hab, Function.update_of_ne hac, Function.update_self]
            cases s.basis w <;> cases s.basis ci <;> rfl
          · simp only [Function.update_of_ne hwb, Function.update_of_ne hwco, Function.update_of_ne hwa]

/-! ### 3B.1 Syntactic `targetNot` and `blindTo` Lemmas for Existing Subroutines -/

theorem targetNot_notReg (w : Wire) (B : List Wire) (h : w ∉ B) : targetNot w (notReg B) := by
  induction B with
  | nil => exact targetNot_nil w
  | cons b bs ih =>
    simp only [List.mem_cons, not_or] at h
    intro i hi; simp only [notReg, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact Ne.symm h.1
    · exact ih h.2 i hi

theorem targetNot_fanOut (w f : Wire) (B : List Wire) (h : w ∉ B) : targetNot w (fanOut f B) := by
  induction B with
  | nil => exact targetNot_nil w
  | cons b bs ih =>
    simp only [List.mem_cons, not_or] at h
    intro i hi; simp only [fanOut, List.mem_cons] at hi
    rcases hi with rfl | hi
    · exact Ne.symm h.1
    · exact ih h.2 i hi

theorem targetNot_addGidney (w : Wire) (A B carries : List Wire) (cin cout : Option Wire)
    (hA : w ∉ A) (hB : w ∉ B) (hC : w ∉ carries) (hCo : w ∉ optL cout) :
    targetNot w (addGidney A B carries cin cout) := by
  induction B generalizing A carries cin with
  | nil => exact targetNot_nil w
  | cons b bs ih =>
    simp only [List.mem_cons, not_or] at hB
    cases bs with
    | nil =>
      unfold addGidney
      cases cout with
      | none =>
        apply targetNot_append
        · cases hAh : A.head? with
          | none => exact targetNot_nil w
          | some a => intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact Ne.symm hB.1
        · cases cin with
          | none => exact targetNot_nil w
          | some ci => intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact Ne.symm hB.1
      | some co =>
        simp only [optL_some, W4_Toom4_Square.optL_some, List.mem_singleton] at hCo
        cases hAh : A.head? with
        | none =>
          cases cin with
          | none => exact targetNot_nil w
          | some ci =>
            intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl; exact Ne.symm hCo; exact Ne.symm hB.1
        | some a =>
          have haA : a ∈ A := mem_of_head?_eq hAh
          have hwa : a ≠ w := fun h => hA (h ▸ haA)
          cases cin with
          | none =>
            intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl; exact Ne.symm hCo; exact Ne.symm hB.1
          | some ci =>
            intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
            · exact hwa
            · exact Ne.symm hB.1
            · exact Ne.symm hCo
            · exact Ne.symm hCo
            · exact hwa
            · exact Ne.symm hB.1
    | cons b' bs' =>
      cases carries with
      | nil => exact targetNot_nil w
      | cons c0 cs =>
        simp only [List.mem_cons, not_or] at hC
        unfold addGidney
        apply targetNot_append
        · apply targetNot_append
          · cases hAh : A.head? with
            | none =>
              cases cin with
              | none => exact targetNot_nil w
              | some ci => intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact Ne.symm hC.1
            | some a =>
              have haA : a ∈ A := mem_of_head?_eq hAh
              have hwa : a ≠ w := fun h => hA (h ▸ haA)
              cases cin with
              | none => intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact Ne.symm hC.1
              | some ci =>
                intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                rcases hi with rfl | rfl | rfl | rfl | rfl
                · exact hwa
                · exact Ne.symm hB.1
                · exact Ne.symm hC.1
                · exact Ne.symm hC.1
                · exact hwa
          · exact ih A.tail cs (some c0) (fun hm => hA (List.mem_of_mem_tail hm)) hB.2 hC.2
        · cases hAh : A.head? with
          | none =>
            cases cin with
            | none => exact targetNot_nil w
            | some ci =>
              intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl; exact Ne.symm hC.1; exact Ne.symm hB.1
          | some a =>
            cases cin with
            | none =>
              intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl; exact Ne.symm hC.1; exact Ne.symm hB.1
            | some ci =>
              intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl; exact Ne.symm hC.1; exact Ne.symm hC.1; exact Ne.symm hB.1

theorem targetNot_subGidney (w : Wire) (A B carries : List Wire) (cin cout : Option Wire)
    (hA : w ∉ A) (hB : w ∉ B) (hC : w ∉ carries) (hCo : w ∉ optL cout) :
    targetNot w (subGidney A B carries cin cout) :=
  targetNot_append (targetNot_append (targetNot_notReg w B hB)
    (targetNot_addGidney w A B carries cin cout hA hB hC hCo)) (targetNot_notReg w B hB)

theorem targetNot_addFlagConstKAux (w flag : Wire) (cv : Nat) (B cs : List Wire) (cin cout : Option Wire)
    (hf : w ≠ flag) (hB : w ∉ B) (hC : w ∉ cs) (hCo : w ∉ optL cout) :
    targetNot w (addFlagConstKAux flag cv B cs cin cout) := by
  induction B generalizing cv cs cin with
  | nil => exact targetNot_nil w
  | cons b bs ih =>
    simp only [List.mem_cons, not_or] at hB
    cases bs with
    | nil =>
      unfold addFlagConstKAux; dsimp only
      cases cout with
      | none =>
        apply targetNot_append
        · split_ifs
          · intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact Ne.symm hB.1
          · exact targetNot_nil w
        · cases cin with
          | none => exact targetNot_nil w
          | some ci => intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact Ne.symm hB.1
      | some co =>
        simp only [optL_some, W4_Toom4_Square.optL_some, List.mem_singleton] at hCo
        split_ifs
        · cases cin with
          | none =>
            intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl; exact Ne.symm hCo; exact Ne.symm hB.1
          | some ci =>
            intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Ne.symm hf
            · exact Ne.symm hB.1
            · exact Ne.symm hCo
            · exact Ne.symm hCo
            · exact Ne.symm hf
            · exact Ne.symm hB.1
        · cases cin with
          | none => exact targetNot_nil w
          | some ci =>
            intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl; exact Ne.symm hCo; exact Ne.symm hB.1
    | cons b' bs' =>
      cases cs with
      | nil => exact targetNot_nil w
      | cons co cs' =>
        simp only [List.mem_cons, not_or] at hC
        unfold addFlagConstKAux; dsimp only
        apply targetNot_append
        · apply targetNot_append
          · split_ifs
            · cases cin with
              | none => intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact Ne.symm hC.1
              | some ci =>
                intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                rcases hi with rfl | rfl | rfl | rfl | rfl
                · exact Ne.symm hf
                · exact Ne.symm hB.1
                · exact Ne.symm hC.1
                · exact Ne.symm hC.1
                · exact Ne.symm hf
            · cases cin with
              | none => exact targetNot_nil w
              | some ci => intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact Ne.symm hC.1
          · exact ih (cv / 2) cs' (some co) hB.2 hC.2
        · split_ifs
          · cases cin with
            | none =>
              intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl; exact Ne.symm hC.1; exact Ne.symm hB.1
            | some ci =>
              intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl; exact Ne.symm hC.1; exact Ne.symm hC.1; exact Ne.symm hB.1
          · cases cin with
            | none => exact targetNot_nil w
            | some ci =>
              intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl; exact Ne.symm hC.1; exact Ne.symm hB.1

theorem targetNot_subFlagConstK (w flag : Wire) (cv : Nat) (B cs : List Wire) (cout : Option Wire)
    (hf : w ≠ flag) (hB : w ∉ B) (hC : w ∉ cs) (hCo : w ∉ optL cout) :
    targetNot w (subFlagConstK flag cv B cs cout) :=
  targetNot_append (targetNot_append (targetNot_notReg w B hB)
    (targetNot_addFlagConstKAux w flag cv B cs none cout hf hB hC hCo)) (targetNot_notReg w B hB)

theorem targetNot_andChainFlatAux (w prev : Wire) (rest ts : List Wire) (target : Wire)
    (ht : w ≠ target) (hts : w ∉ ts) : targetNot w (andChainFlatAux prev rest ts target) := by
  induction rest generalizing prev ts with
  | nil => exact targetNot_nil w
  | cons b bs ih =>
    cases bs with
    | nil => intro i hi; simp only [andChainFlatAux, List.mem_singleton] at hi; subst hi; exact Ne.symm ht
    | cons b' bs' =>
      cases ts with
      | nil => exact targetNot_nil w
      | cons co ts' =>
        simp only [List.mem_cons, not_or] at hts
        unfold andChainFlatAux
        apply targetNot_append
        · apply targetNot_append
          · intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact Ne.symm hts.1
          · exact ih co ts' hts.2
        · intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact Ne.symm hts.1

theorem targetNot_andChainFlat (w : Wire) (bits : List Wire) (target : Wire) (pool : Pool)
    (ht : w ≠ target) (hp : w ∉ pool) : targetNot w (andChainFlat bits target pool).1 := by
  cases bits with
  | nil => intro i hi; simp only [andChainFlat, List.mem_singleton] at hi; subst hi; exact Ne.symm ht
  | cons b0 rest =>
    cases rest with
    | nil => intro i hi; simp only [andChainFlat, List.mem_singleton] at hi; subst hi; exact Ne.symm ht
    | cons b1 rest' =>
      dsimp only [andChainFlat, alloc]
      exact targetNot_andChainFlatAux w b0 (b1 :: rest') _ target ht (fun h => hp (List.mem_of_mem_take h))

theorem targetNot_andChainUnblocksLoop (w : Wire) (blks : List (List Wire × Wire)) (pool : Pool)
    (houts : w ∉ blks.map Prod.snd) (hp : w ∉ pool) :
    targetNot w (andChainUnblocksLoop blks pool).1 := by
  induction blks generalizing pool with
  | nil => exact targetNot_nil w
  | cons bk rest ih =>
    obtain ⟨blk, outW⟩ := bk
    simp only [List.map_cons, List.mem_cons, not_or] at houts
    dsimp only [andChainUnblocksLoop]
    have hp1_sub : ∀ x ∈ (andChainFlat blk outW pool).2, x ∈ pool := fun x hx => by
      cases blk with
      | nil => exact hx
      | cons b0 r =>
        cases r with
        | nil => exact hx
        | cons b1 r' =>
          dsimp only [andChainFlat, alloc, release] at hx
          rcases List.mem_append.mp hx with h | h
          · exact List.mem_of_mem_take (List.mem_reverse.mp h)
          · exact List.mem_of_mem_drop h
    apply targetNot_append
    · exact targetNot_andChainFlat w blk outW pool houts.1 hp
    · exact ih (release1 outW (andChainFlat blk outW pool).2) houts.2 (by
        simp only [release1, List.mem_cons, not_or]; exact ⟨houts.1, fun h => hp (hp1_sub w h)⟩)

theorem targetNot_c9Fwd (w : Wire) (z : Bool) (r ci co : Wire) (h : w ≠ co) :
    targetNot w (c9Fwd z r ci co) := by
  cases z <;> (intro i hi; simp only [c9Fwd, ↓reduceIte, Bool.false_eq_true, List.mem_cons,
    List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl | rfl <;> exact Ne.symm h)

theorem targetNot_c9Bwd (w : Wire) (z : Bool) (r ci co : Wire) (h : w ≠ co) :
    targetNot w (c9Bwd z r ci co) := by
  cases z <;> (intro i hi; simp only [c9Bwd, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hi; subst hi; exact Ne.symm h)

theorem targetNot_carry977Peak (w : Wire) (cv : Nat) (regTail csTail : List Wire) (cin c10 : Wire)
    (body : Program) (hc10 : w ≠ c10) (hcs : w ∉ csTail) (hb : targetNot w body) :
    targetNot w (carry977Peak cv regTail csTail cin c10 body) := by
  induction regTail generalizing cv csTail cin with
  | nil => exact hb
  | cons r rs ih =>
    cases rs with
    | nil =>
      exact targetNot_append (targetNot_append (targetNot_c9Fwd w _ r cin c10 hc10) hb)
        (targetNot_c9Bwd w _ r cin c10 hc10)
    | cons r' rs' =>
      cases csTail with
      | nil => exact targetNot_nil w
      | cons co cs' =>
        simp only [List.mem_cons, not_or] at hcs
        exact targetNot_append (targetNot_append (targetNot_c9Fwd w _ r cin co hcs.1)
          (ih (cv / 2) cs' co hcs.2)) (targetNot_c9Bwd w _ r cin co hcs.1)

theorem targetNot_toggleLoGeBody (w : Wire) (Wlo : List Wire) (loGe : Wire) (pool : Pool)
    (hpool : 1 ≤ pool.length)
    (hw32 : w ≠ (Wlo.drop 32).headD 0) (hg : w ≠ loGe) (hp : w ∉ pool) :
    targetNot w (toggleLoGeBody Wlo loGe pool).1 := by
  unfold toggleLoGeBody; dsimp only
  cases pool with
  | nil => simp at hpool
  | cons c10 p1 =>
    simp only [List.mem_cons, not_or] at hp
    dsimp only [alloc1, alloc]
    exact targetNot_carry977Peak w _ _ _ _ c10 _ hp.1 (fun h => hp.2 (List.mem_of_mem_take h))
      (targetNot_append (targetNot_append (fun i hi => by simp only [List.mem_singleton] at hi; subst hi; exact Ne.symm hw32)
        (targetNot_andChainFlat w _ loGe (p1.drop 8) hg (fun h => hp.2 (List.mem_of_mem_drop h))))
        (fun i hi => by simp only [List.mem_singleton] at hi; subst hi; exact Ne.symm hw32))

theorem blindTo_andChainFlatAux (t prev : Wire) (rest ts : List Wire) (target : Wire)
    (hp : t ≠ prev) (hr : t ∉ rest) (hts : t ∉ ts) :
    blindTo t (andChainFlatAux prev rest ts target) := by
  induction rest generalizing prev ts with
  | nil => exact blindTo_nil t
  | cons b bs ih =>
    simp only [List.mem_cons, not_or] at hr
    cases bs with
    | nil =>
      intro i hi; simp only [andChainFlatAux, List.mem_singleton] at hi; subst hi
      exact ⟨Ne.symm hp, Ne.symm hr.1⟩
    | cons b' bs' =>
      cases ts with
      | nil => exact blindTo_nil t
      | cons co ts' =>
        simp only [List.mem_cons, not_or] at hts
        unfold andChainFlatAux
        apply blindTo_append
        · apply blindTo_append
          · intro i hi; simp only [List.mem_singleton] at hi; subst hi; exact ⟨Ne.symm hp, Ne.symm hr.1⟩
          · exact ih co ts' hts.1 hr.2 hts.2
        · intro i hi; simp only [List.mem_singleton] at hi; subst hi
          refine ⟨Ne.symm hts.1, by simp [correctionWires], by simp [correctionWires, hp, hr.1]⟩

theorem blindTo_andChainFlat (t : Wire) (bits : List Wire) (target : Wire) (pool : Pool)
    (hb : t ∉ bits) (hp : t ∉ pool) : blindTo t (andChainFlat bits target pool).1 := by
  cases bits with
  | nil => intro i hi; simp only [andChainFlat, List.mem_singleton] at hi; subst hi; trivial
  | cons b0 rest =>
    simp only [List.mem_cons, not_or] at hb
    cases rest with
    | nil => intro i hi; simp only [andChainFlat, List.mem_singleton] at hi; subst hi; exact Ne.symm hb.1
    | cons b1 rest' =>
      dsimp only [andChainFlat, alloc]
      exact blindTo_andChainFlatAux t b0 (b1 :: rest') _ target hb.1 hb.2 (fun h => hp (List.mem_of_mem_take h))

theorem blindTo_carry977Peak (t : Wire) (cv : Nat) (regTail csTail : List Wire) (cin c10 : Wire)
    (body : Program) (hr : t ∉ regTail) (hcs : t ∉ csTail) (hci : t ≠ cin) (hc10 : t ≠ c10)
    (hb : blindTo t body) :
    blindTo t (carry977Peak cv regTail csTail cin c10 body) := by
  induction regTail generalizing cv csTail cin with
  | nil => exact hb
  | cons r rs ih =>
    simp only [List.mem_cons, not_or] at hr
    cases rs with
    | nil =>
      apply blindTo_append
      · apply blindTo_append
        · cases (cv % 2 == 0) <;>
            (intro i hi; simp only [c9Fwd, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hi
             rcases hi with rfl | rfl | rfl <;> first | exact Ne.symm hr.1 | exact Ne.symm hci | exact ⟨Ne.symm hr.1, Ne.symm hci⟩)
        · exact hb
      · cases (cv % 2 == 0) <;>
          (intro i hi; simp only [c9Bwd, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hi; subst hi
           exact ⟨Ne.symm hc10, by simp [correctionWires], by simp [correctionWires, hr.1, hci]⟩)
    | cons r' rs' =>
      cases csTail with
      | nil => exact blindTo_nil t
      | cons co cs' =>
        simp only [List.mem_cons, not_or] at hcs
        apply blindTo_append
        · apply blindTo_append
          · cases (cv % 2 == 0) <;>
              (intro i hi; simp only [c9Fwd, ↓reduceIte, Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hi
               rcases hi with rfl | rfl | rfl <;> first | exact Ne.symm hr.1 | exact Ne.symm hci | exact ⟨Ne.symm hr.1, Ne.symm hci⟩)
          · exact ih (cv / 2) cs' co hr.2 hcs.2 hcs.1
        · cases (cv % 2 == 0) <;>
            (intro i hi; simp only [c9Bwd, ↓reduceIte, Bool.false_eq_true, List.mem_singleton] at hi; subst hi
             exact ⟨Ne.symm hcs.1, by simp [correctionWires], by simp [correctionWires, hr.1, hci]⟩)

/-! ### 3B.2 `subGidneyCout0T` `RunSub` (connects existing `subGidneyCout0T` to `subGidney`) -/

theorem addGidneyCout0T_runSub (A B carries : List Wire) (cin : Option Wire) (co : Wire)
    (hnd : (A ++ B ++ carries ++ optL cin ++ [co]).Nodup)
    (hC : B.length - 1 ≤ carries.length) (s : State)
    (hzero : ∀ m, (run (addGidney A B carries cin (some co)) m s).basis co = false) :
    RunSub (addGidneyCout0T A B carries cin co) (addGidney A B carries cin (some co)) s := by
  induction B generalizing A carries cin s with
  | nil => exact RunSub.refl [] s
  | cons b bs ih =>
    cases bs with
    | nil =>
      unfold addGidneyCout0T addGidney
      unfold addGidney at hzero
      have hbc : b ≠ co := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
      cases hAh : A.head? with
      | none =>
        cases cin with
        | none => exact RunSub.refl [] s
        | some ci =>
          have hcic : ci ≠ co := ne_of_nodup_count hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          have h1 := RunSub.replace_ccx_mid [] [.CX ci b] ci b co s hcic hbc
            (fun i hi => by simp at hi; subst hi; exact hbc) (by simpa [hAh] using hzero)
          simpa using h1
      | some a =>
        have haA : a ∈ A := mem_of_head?_eq hAh
        have ha_cnt : ∀ w, [a].count w ≤ A.count w := fun w => by
          by_cases h : w = a
          · subst h; have := List.count_pos_iff.mpr haA; simp; omega
          · simp [h, Ne.symm h]
        have hac : a ≠ co := ne_of_nodup_count hnd (fun w => by have _o1 := ha_cnt w; simp [List.count_append, count_cons_eq] at _o1 ⊢; clear * - _o1; omega)
        have hab : a ≠ b := ne_of_nodup_count hnd (fun w => by have _o1 := ha_cnt w; simp [List.count_append, count_cons_eq] at _o1 ⊢; clear * - _o1; omega)
        cases cin with
        | none =>
          have h1 := RunSub.replace_ccx_mid [] [.CX a b] a b co s hac hbc
            (fun i hi => by simp at hi; subst hi; exact hbc) (by simpa [hAh] using hzero)
          simpa using h1
        | some ci =>
          have hcic : ci ≠ co := ne_of_nodup_count hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          have hcib : ci ≠ b := ne_of_nodup_count hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          have hcia : ci ≠ a := ne_of_nodup_count hnd (fun w => by have _o1 := ha_cnt w; simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq] at _o1 ⊢; clear * - _o1; omega)
          intro m'
          exact ⟨[], addGidney_base_0T_eq a b ci co s m' hac hbc hcic hab hcib hcia (by simpa [hAh] using hzero [])⟩
    | cons b' bs' =>
      cases carries with
      | nil => simp at hC
      | cons c0 cs =>
        have hco_ne_c0 : c0 ≠ co := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hco_ne_b : b ≠ co := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        set fwd : Program := match A.head?, cin with
          | some a, none => [.CCX a b c0]
          | some a, some ci => [.CX ci a, .CX ci b, .CCX a b c0, .CX ci c0, .CX ci a]
          | none, some ci => [.CCX ci b c0]
          | none, none => []
        set bwd : Program := match A.head?, cin with
          | some a, none => [.measureX c0 [] [.CZ a b], .CX a b]
          | some a, some ci => [.CX ci c0, .measureX c0 [] [.CZ a b, .CZ ci b], .CX a b]
          | none, some ci => [.measureX c0 [] [.CZ ci b], .CX ci b]
          | none, none => []
        have hbwd_tn : targetNot co bwd := by
          dsimp only [bwd]
          cases A.head? <;> cases cin
          · exact targetNot_nil co
          · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl; exact hco_ne_c0; exact hco_ne_b
          · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl; exact hco_ne_c0; exact hco_ne_b
          · intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl | rfl; exact hco_ne_c0; exact hco_ne_c0; exact hco_ne_b
        have hnd' : (A.tail ++ (b' :: bs') ++ cs ++ optL (some c0) ++ [co]).Nodup :=
          nodup_of_count_le hnd (fun w => by
            have ht : A.tail.count w ≤ A.count w := by cases A <;> simp [count_cons_eq]
            simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil]; omega)
        have hEqL : addGidneyCout0T A (b :: b' :: bs') (c0 :: cs) cin co =
            fwd ++ (addGidneyCout0T A.tail (b' :: bs') cs (some c0) co ++ bwd) := by
          conv_lhs => unfold addGidneyCout0T
          cases hAh : A.head? <;> cases cin <;> simp [fwd, bwd, hAh, List.append_assoc]
        have hEqR : addGidney A (b :: b' :: bs') (c0 :: cs) cin (some co) =
            fwd ++ (addGidney A.tail (b' :: bs') cs (some c0) (some co) ++ bwd) := by
          conv_lhs => unfold addGidney
          cases hAh : A.head? <;> cases cin <;> simp [fwd, bwd, hAh, List.append_assoc]
        rw [hEqL, hEqR]
        apply RunSub.append (RunSub.refl fwd s)
        intro mF
        apply RunSub.append
        · apply ih A.tail cs (some c0) hnd' (by simp at hC ⊢; omega)
          intro mRec
          let nF := measurementCount fwd
          let mFp := (mF ++ List.replicate nF false).take nF
          let nR := measurementCount (addGidney A.tail (b' :: bs') cs (some c0) (some co))
          let mRp := (mRec ++ List.replicate nR false).take nR
          have hmFp_len : mFp.length = nF := by simp [mFp]
          have hmRp_len : mRp.length = nR := by simp [mRp]
          have hz := hzero (mFp ++ (mRp ++ []))
          rw [hEqR,
              run_append, List.take_left' hmFp_len, List.drop_left' hmFp_len,
              show run fwd mFp s = run fwd mF s by
                rw [show mFp = (mF ++ List.replicate nF false).take (measurementCount fwd) from rfl, run_take, run_pad_false],
              run_append, List.take_left' hmRp_len, List.drop_left' hmRp_len,
              show run (addGidney A.tail (b' :: bs') cs (some c0) (some co)) mRp (run fwd mF s) =
                run (addGidney A.tail (b' :: bs') cs (some c0) (some co)) mRec (run fwd mF s) by
                rw [show mRp = (mRec ++ List.replicate nR false).take _ from rfl, run_take, run_pad_false],
              run_preserves_of_targetNot hbwd_tn] at hz
          exact hz
        · intro _; exact RunSub.refl bwd _

theorem subGidneyCout0T_runSub (A B carries : List Wire) (cin : Option Wire) (co : Wire)
    (hnd : (A ++ B ++ carries ++ optL cin ++ [co]).Nodup)
    (hC : B.length - 1 ≤ carries.length) (s : State)
    (hzero : ∀ m, (run (subGidney A B carries cin (some co)) m s).basis co = false) :
    RunSub (subGidneyCout0T A B carries cin co) (subGidney A B carries cin (some co)) s := by
  unfold subGidneyCout0T subGidney
  have hcoB : co ∉ B := not_mem_of_nodup_count_two hnd (a := [co])
    (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp)
  have htnB : targetNot co (notReg B) := targetNot_notReg co B hcoB
  simp only [List.append_assoc]
  apply RunSub.append (RunSub.refl (notReg B) s)
  intro m1
  apply RunSub.append
  · apply addGidneyCout0T_runSub A B carries cin co hnd hC
    intro m2
    have hmc0 : measurementCount (notReg B) = 0 := by
      have h : ∀ l : List Wire, measurementCount (notReg l) = 0 := fun l => by
        induction l with | nil => rfl | cons _ _ ih => exact ih
      exact h B
    let n2 := measurementCount (addGidney A B carries cin (some co))
    let m2p := (m2 ++ List.replicate n2 false).take n2
    have hm2p_len : m2p.length = n2 := by simp [m2p]
    have hz := hzero (m2p ++ [])
    unfold subGidney at hz
    rw [List.append_assoc, run_append, hmc0, List.take_zero, List.drop_zero,
        show run (notReg B) [] s = run (notReg B) m1 s by rw [← run_take (notReg B) m1 s, hmc0, List.take_zero],
        run_append, List.take_left' hm2p_len, List.drop_left' hm2p_len,
        show run (addGidney A B carries cin (some co)) m2p _ =
          run (addGidney A B carries cin (some co)) m2 _ by
          rw [show m2p = (m2 ++ List.replicate n2 false).take _ from rfl, run_take, run_pad_false],
        run_preserves_of_targetNot htnB] at hz
    exact hz
  · intro _; exact RunSub.refl (notReg B) _

/-! ### 3B.3 `subFlagConstKCout0T` (`-1 T, +1 M`) -/

def addFlagConstKAux0T (flag : Wire) (constVal : Nat) (B cs : List Wire)
    (cin : Option Wire) (co : Wire) : Program :=
  match B with
  | [] => []
  | [b] =>
      let bit := constVal % 2 == 1
      if bit then
        match cin with
        | none    => [.measureX co [] [.CZ flag b], .CX flag b]
        | some ci => [.CX ci b, .CX ci co, .measureX co [] [.CZ flag b, .CZ ci b], .CX flag b]
      else
        match cin with
        | none    => []
        | some ci => [.measureX co [] [.CZ ci b], .CX ci b]
  | b :: b' :: bs =>
      match cs with
      | [] => []
      | c0 :: cs' =>
          let bit := constVal % 2 == 1
          let fwd : Program :=
            if bit then
              match cin with
              | none    => [.CCX flag b c0]
              | some ci => [.CX ci flag, .CX ci b, .CCX flag b c0, .CX ci c0, .CX ci flag]
            else
              match cin with
              | none    => []
              | some ci => [.CCX ci b c0]
          let bwd : Program :=
            if bit then
              match cin with
              | none    => [.measureX c0 [] [.CZ flag b], .CX flag b]
              | some ci => [.CX ci c0, .measureX c0 [] [.CZ flag b, .CZ ci b], .CX flag b]
            else
              match cin with
              | none    => []
              | some ci => [.measureX c0 [] [.CZ ci b], .CX ci b]
          fwd ++ addFlagConstKAux0T flag (constVal / 2) (b' :: bs) cs' (some c0) co ++ bwd

def addFlagConstK0T (flag : Wire) (constVal : Nat) (B cs : List Wire) (co : Wire) : Program :=
  addFlagConstKAux0T flag constVal B cs none co

def subFlagConstKCout0T (flag : Wire) (constVal : Nat) (B cs : List Wire) (co : Wire) : Program :=
  notReg B ++ addFlagConstK0T flag constVal B cs co ++ notReg B

def addFlagConstKAux0TCnt (constVal : Nat) : Nat → Bool → Counts
  | 0, _ => Counts.zero
  | 1, hasCin =>
      match (constVal % 2 == 1), hasCin with
      | true,  false => ⟨0, 1, 3⟩
      | true,  true  => ⟨0, 1, 6⟩
      | false, false => Counts.zero
      | false, true  => ⟨0, 1, 3⟩
  | n + 2, hasCin =>
      let bit := constVal % 2 == 1
      let cF : Counts := match bit, hasCin with
        | true, false => ⟨1, 0, 1⟩ | true, true => ⟨1, 0, 5⟩
        | false, true => ⟨1, 0, 1⟩ | false, false => Counts.zero
      let cB : Counts := match bit, hasCin with
        | true, false => ⟨0, 1, 3⟩ | true, true => ⟨0, 1, 5⟩
        | false, true => ⟨0, 1, 3⟩ | false, false => Counts.zero
      (cF.add (addFlagConstKAux0TCnt (constVal / 2) (n + 1) true)).add cB

def subFlagConstKCout0TCnt (constVal bLen : Nat) : Counts :=
  ((⟨0, 0, bLen⟩ : Counts).add (addFlagConstKAux0TCnt constVal bLen false)).add ⟨0, 0, bLen⟩

theorem addFlagConstKAux0T_runSub (flag : Wire) (constVal : Nat) (B cs : List Wire)
    (cin : Option Wire) (co : Wire)
    (hnd : ([flag] ++ B ++ cs ++ optL cin ++ [co]).Nodup)
    (hC : B.length - 1 ≤ cs.length) (s : State)
    (hzero : ∀ m, (run (addFlagConstKAux flag constVal B cs cin (some co)) m s).basis co = false) :
    RunSub (addFlagConstKAux0T flag constVal B cs cin co)
      (addFlagConstKAux flag constVal B cs cin (some co)) s := by
  induction B generalizing constVal cs cin s with
  | nil => exact RunSub.refl [] s
  | cons b bs ih =>
    cases bs with
    | nil =>
      unfold addFlagConstKAux0T addFlagConstKAux
      unfold addFlagConstKAux at hzero; dsimp only at hzero ⊢
      have hfc : flag ≠ co := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
      have hbc : b ≠ co := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
      have hfb : flag ≠ b := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq])
      cases hbit : (constVal % 2 == 1)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases cin with
        | none => exact RunSub.refl [] s
        | some ci =>
          have hcic : ci ≠ co := ne_of_nodup_count hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          have h1 := RunSub.replace_ccx_mid [] [.CX ci b] ci b co s hcic hbc
            (fun i hi => by simp at hi; subst hi; exact hbc) (by simpa [hbit] using hzero)
          simpa using h1
      · simp only [↓reduceIte]
        cases cin with
        | none =>
          have h1 := RunSub.replace_ccx_mid [] [.CX flag b] flag b co s hfc hbc
            (fun i hi => by simp at hi; subst hi; exact hbc) (by simpa [hbit] using hzero)
          simpa using h1
        | some ci =>
          have hcic : ci ≠ co := ne_of_nodup_count hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          have hcib : ci ≠ b := ne_of_nodup_count hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          have hcif : ci ≠ flag := ne_of_nodup_count hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          intro m'
          exact ⟨[], addGidney_base_0T_eq flag b ci co s m' hfc hbc hcic hfb hcib hcif (by simpa [hbit] using hzero [])⟩
    | cons b' bs' =>
      cases cs with
      | nil => simp at hC
      | cons c0 cs' =>
        have hc0c : c0 ≠ co := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hbc : b ≠ co := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        set bit := (constVal % 2 == 1)
        set fwd : Program := if bit then
          match cin with | none => [.CCX flag b c0] | some ci => [.CX ci flag, .CX ci b, .CCX flag b c0, .CX ci c0, .CX ci flag]
          else match cin with | none => [] | some ci => [.CCX ci b c0]
        set bwd : Program := if bit then
          match cin with | none => [.measureX c0 [] [.CZ flag b], .CX flag b] | some ci => [.CX ci c0, .measureX c0 [] [.CZ flag b, .CZ ci b], .CX flag b]
          else match cin with | none => [] | some ci => [.measureX c0 [] [.CZ ci b], .CX ci b]
        have hbwd_tn : targetNot co bwd := by
          dsimp only [bwd]; cases bit <;> cases cin
          · exact targetNot_nil co
          · intro i hi; simp at hi; rcases hi with rfl | rfl; exact hc0c; exact hbc
          · intro i hi; simp at hi; rcases hi with rfl | rfl; exact hc0c; exact hbc
          · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl; exact hc0c; exact hc0c; exact hbc
        have hnd' : ([flag] ++ (b' :: bs') ++ cs' ++ optL (some c0) ++ [co]).Nodup :=
          nodup_of_count_le hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
        have hEqL : addFlagConstKAux0T flag constVal (b :: b' :: bs') (c0 :: cs') cin co =
            fwd ++ (addFlagConstKAux0T flag (constVal / 2) (b' :: bs') cs' (some c0) co ++ bwd) := by
          conv_lhs => unfold addFlagConstKAux0T
          dsimp only; cases hbt : (constVal % 2 == 1) <;> cases cin <;> simp [fwd, bwd, bit, hbt, List.append_assoc]
        have hEqR : addFlagConstKAux flag constVal (b :: b' :: bs') (c0 :: cs') cin (some co) =
            fwd ++ (addFlagConstKAux flag (constVal / 2) (b' :: bs') cs' (some c0) (some co) ++ bwd) := by
          conv_lhs => unfold addFlagConstKAux
          dsimp only; cases hbt : (constVal % 2 == 1) <;> cases cin <;> simp [fwd, bwd, bit, hbt, List.append_assoc]
        rw [hEqL, hEqR]
        apply RunSub.append (RunSub.refl fwd s)
        intro mF
        apply RunSub.append
        · apply ih (constVal / 2) cs' (some c0) hnd' (by simp at hC ⊢; omega)
          intro mRec
          let nF := measurementCount fwd
          let mFp := (mF ++ List.replicate nF false).take nF
          let nR := measurementCount (addFlagConstKAux flag (constVal / 2) (b' :: bs') cs' (some c0) (some co))
          let mRp := (mRec ++ List.replicate nR false).take nR
          have hmFp_len : mFp.length = nF := by simp [mFp]
          have hmRp_len : mRp.length = nR := by simp [mRp]
          have hz := hzero (mFp ++ (mRp ++ []))
          rw [hEqR,
              run_append, List.take_left' hmFp_len, List.drop_left' hmFp_len,
              show run fwd mFp s = run fwd mF s by
                rw [show mFp = (mF ++ List.replicate nF false).take (measurementCount fwd) from rfl, run_take, run_pad_false],
              run_append, List.take_left' hmRp_len, List.drop_left' hmRp_len,
              show run (addFlagConstKAux flag (constVal / 2) (b' :: bs') cs' (some c0) (some co)) mRp (run fwd mF s) =
                run (addFlagConstKAux flag (constVal / 2) (b' :: bs') cs' (some c0) (some co)) mRec (run fwd mF s) by
                rw [show mRp = (mRec ++ List.replicate nR false).take _ from rfl, run_take, run_pad_false],
              run_preserves_of_targetNot hbwd_tn] at hz
          exact hz
        · intro _; exact RunSub.refl bwd _

theorem subFlagConstKCout0T_runSub (flag : Wire) (constVal : Nat) (B cs : List Wire) (co : Wire)
    (hnd : ([flag] ++ B ++ cs ++ [co]).Nodup) (hC : B.length - 1 ≤ cs.length) (s : State)
    (hzero : ∀ m, (run (subFlagConstK flag constVal B cs (some co)) m s).basis co = false) :
    RunSub (subFlagConstKCout0T flag constVal B cs co) (subFlagConstK flag constVal B cs (some co)) s := by
  unfold subFlagConstKCout0T subFlagConstK addFlagConstK0T addFlagConstK
  have hcoB : co ∉ B := not_mem_of_nodup_count_two hnd (a := [co])
    (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp)
  have htnB : targetNot co (notReg B) := targetNot_notReg co B hcoB
  have hmc0 : measurementCount (notReg B) = 0 := by
    have h : ∀ l : List Wire, measurementCount (notReg l) = 0 := fun l => by
      induction l with | nil => rfl | cons _ _ ih => exact ih
    exact h B
  simp only [List.append_assoc]
  apply RunSub.append (RunSub.refl (notReg B) s)
  intro m1
  apply RunSub.append
  · apply addFlagConstKAux0T_runSub flag constVal B cs none co
      (by simpa [optL_none, W4_Toom4_Square.optL_none] using hnd) hC
    intro m2
    let n2 := measurementCount (addFlagConstKAux flag constVal B cs none (some co))
    let m2p := (m2 ++ List.replicate n2 false).take n2
    have hm2p_len : m2p.length = n2 := by simp [m2p]
    have hz := hzero (m2p ++ [])
    unfold subFlagConstK addFlagConstK at hz
    rw [List.append_assoc, run_append, hmc0, List.take_zero, List.drop_zero,
        show run (notReg B) [] s = run (notReg B) m1 s by rw [← run_take (notReg B) m1 s, hmc0, List.take_zero],
        run_append, List.take_left' hm2p_len, List.drop_left' hm2p_len,
        show run (addFlagConstKAux flag constVal B cs none (some co)) m2p _ =
          run (addFlagConstKAux flag constVal B cs none (some co)) m2 _ by
          rw [show m2p = (m2 ++ List.replicate n2 false).take _ from rfl, run_take, run_pad_false],
        run_preserves_of_targetNot htnB] at hz
    exact hz
  · intro _; exact RunSub.refl (notReg B) _

theorem addFlagConstKAux0T_stat {U : List Wire} (flag : Wire) (constVal : Nat) (B cs : List Wire)
    (cin : Option Wire) (co : Wire)
    (hctx : CtxOK U ([flag] ++ B ++ cs ++ optL cin ++ [co]))
    (hc : B.length - 1 ≤ cs.length) :
    ProgStat U (addFlagConstKAux0T flag constVal B cs cin co)
      (addFlagConstKAux0TCnt constVal B.length cin.isSome) := by
  induction B generalizing constVal cs cin with
  | nil => exact ProgStat.nil U
  | cons b bs ih =>
    have hfU : flag ∈ U := hctx.sub flag (by simp)
    have hbU : b ∈ U := hctx.sub b (by simp)
    have hcoU : co ∈ U := hctx.sub co (by simp)
    have hfb : flag ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [List.count_append, count_cons_eq])
    cases bs with
    | nil =>
      unfold addFlagConstKAux0T addFlagConstKAux0TCnt
      cases hbit : (constVal % 2 == 1)
      · cases cin with
        | none => exact (ProgStat.nil U).of_eq (by simp [hbit])
        | some ci =>
          have hciU : ci ∈ U := hctx.sub ci (by simp)
          have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          exact (ProgStat.append (ProgStat.measureX_CZ hcoU hciU hbU hcb) (ProgStat.CX hciU hbU hcb)).of_eq (by simp [hbit, Counts.add])
      · cases cin with
        | none =>
          exact (ProgStat.append (ProgStat.measureX_CZ hcoU hfU hbU hfb) (ProgStat.CX hfU hbU hfb)).of_eq (by simp [hbit, Counts.add])
        | some ci =>
          have hciU : ci ∈ U := hctx.sub ci (by simp)
          have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          have hcco : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          exact (ProgStat.append (ProgStat.CX hciU hbU hcb)
            (ProgStat.append (ProgStat.CX hciU hcoU hcco)
              (ProgStat.append (ProgStat.measureX_CZ2 hcoU hfU hbU hciU hfb hcb)
                (ProgStat.CX hfU hbU hfb)))).of_eq (by simp [hbit, Counts.add])
    | cons b' bs' =>
      cases cs with
      | nil => simp at hc
      | cons c0 cs' =>
        have hc0U : c0 ∈ U := hctx.sub c0 (by simp)
        have hfc0 : flag ≠ c0 := CtxOK.ne_of_count_le hctx (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hbc0 : b ≠ c0 := CtxOK.ne_of_count_le hctx (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hctxNext : CtxOK U ([flag] ++ (b' :: bs') ++ cs' ++ optL (some c0) ++ [co]) :=
          CtxOK.of_count_le hctx (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
        have hrec := ih (constVal / 2) cs' (some c0) hctxNext (by simp at hc ⊢; omega)
        unfold addFlagConstKAux0T
        cases hbit : (constVal % 2 == 1)
        · cases cin with
          | none =>
            simpa only [hbit, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
              List.length_cons, addFlagConstKAux0TCnt, Option.isSome_none, Option.isSome_some,
              Counts.zero_add, Counts.add_zero] using hrec
          | some ci =>
            have hciU : ci ∈ U := hctx.sub ci (by simp)
            have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
            have hcc0 : ci ≠ c0 := CtxOK.ne_of_count_le hctx (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
            exact (ProgStat.append (ProgStat.CCX hciU hbU hc0U hcb hcc0 hbc0)
              (ProgStat.append hrec (ProgStat.append (ProgStat.measureX_CZ hc0U hciU hbU hcb) (ProgStat.CX hciU hbU hcb)))).of_eq (by
                simp only [List.length_cons, addFlagConstKAux0TCnt, hbit, Option.isSome_some, Counts.add, Nat.add_assoc, Nat.add_zero, Nat.zero_add])
        · cases cin with
          | none =>
            exact (ProgStat.append (ProgStat.CCX hfU hbU hc0U hfb hfc0 hbc0)
              (ProgStat.append hrec (ProgStat.append (ProgStat.measureX_CZ hc0U hfU hbU hfb) (ProgStat.CX hfU hbU hfb)))).of_eq (by
                simp only [List.length_cons, addFlagConstKAux0TCnt, hbit, Option.isSome_none, Option.isSome_some, Counts.add, Nat.add_assoc, Nat.add_zero, Nat.zero_add])
          | some ci =>
            have hciU : ci ∈ U := hctx.sub ci (by simp)
            have hcf : ci ≠ flag := CtxOK.ne_of_count_le hctx (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
            have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
            have hcc0 : ci ≠ c0 := CtxOK.ne_of_count_le hctx (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
            have hfwd : ProgStat U [.CX ci flag, .CX ci b, .CCX flag b c0, .CX ci c0, .CX ci flag] ⟨1, 0, 5⟩ :=
              (ProgStat.append (ProgStat.CX hciU hfU hcf)
                (ProgStat.append (ProgStat.CX hciU hbU hcb)
                  (ProgStat.append (ProgStat.CCX hfU hbU hc0U hfb hfc0 hbc0)
                    (ProgStat.append (ProgStat.CX hciU hc0U hcc0) (ProgStat.CX hciU hfU hcf))))).of_eq rfl
            have hbwd : ProgStat U [.CX ci c0, .measureX c0 [] [.CZ flag b, .CZ ci b], .CX flag b] ⟨0, 1, 5⟩ :=
              (ProgStat.append (ProgStat.CX hciU hc0U hcc0)
                (ProgStat.append (ProgStat.measureX_CZ2 hc0U hfU hbU hciU hfb hcb)
                  (ProgStat.CX hfU hbU hfb))).of_eq rfl
            exact (ProgStat.append hfwd (ProgStat.append hrec hbwd)).of_eq (by
              simp only [List.length_cons, addFlagConstKAux0TCnt, hbit, Option.isSome_some, Counts.add, Nat.add_assoc, Nat.add_zero, Nat.zero_add])

theorem subFlagConstKCout0T_stat {U : List Wire} (flag : Wire) (constVal : Nat) (B cs : List Wire)
    (co : Wire) (hctx : CtxOK U ([flag] ++ B ++ cs ++ [co]))
    (hc : B.length - 1 ≤ cs.length) :
    ProgStat U (subFlagConstKCout0T flag constVal B cs co)
      (subFlagConstKCout0TCnt constVal B.length) := by
  have hB : ∀ w ∈ B, w ∈ U := fun w hw => hctx.sub w (by simp [hw])
  unfold subFlagConstKCout0T subFlagConstKCout0TCnt addFlagConstK0T
  exact ProgStat.append (ProgStat.append (notReg_stat B hB)
    (addFlagConstKAux0T_stat flag constVal B cs none co
      (CtxOK.of_count_le hctx (fun w => by simp [optL_none, W4_Toom4_Square.optL_none, List.count_append])) hc))
    (notReg_stat B hB)

/-! ### 3B.4 `andChainFlat0T`, `andChainUnblocksLoop0T`, `toggleLoGeBody0T`, and `fusedBhiNormRev0T` (`-11 T, +11 M`) -/

def andChainFlatAux0T (prev : Wire) (rest ts : List Wire) (target : Wire) : Program :=
  match rest with
  | [] => []
  | [b] => [.measureX target [] [.CZ prev b]]
  | b :: bs =>
      match ts with
      | [] => []
      | co :: ts' =>
          [.CCX prev b co] ++ andChainFlatAux0T co bs ts' target ++ [.measureX co [] [.CZ prev b]]

def andChainFlat0T (bits : List Wire) (target : Wire) (pool : Pool) : Program × Pool :=
  match bits with
  | [] => ([.X target], pool)
  | [b0] => ([.CX b0 target], pool)
  | b0 :: rest =>
      let (ts, p1) := alloc (bits.length - 2) pool
      let prg := andChainFlatAux0T b0 rest ts target
      (prg, release ts p1)

def andChainUnblocksLoop0T : List (List Wire × Wire) → Pool → Program × Pool
  | [], pool => ([], pool)
  | (blk, outW) :: rest, pool =>
      let (p1, pool1) := andChainFlat0T blk outW pool
      let pool2 := release1 outW pool1
      let (p2, pool3) := andChainUnblocksLoop0T rest pool2
      (p1 ++ p2, pool3)

def andChainFlatAux0TCnt : Nat → Counts
  | 0 => Counts.zero
  | 1 => ⟨0, 1, 2⟩
  | n + 2 => (⟨1, 1, 3⟩ : Counts).add (andChainFlatAux0TCnt (n + 1))

def andChainFlat0TCnt : Nat → Counts
  | 0 => ⟨0, 0, 1⟩
  | 1 => ⟨0, 0, 1⟩
  | n + 2 => andChainFlatAux0TCnt (n + 1)

def andChainUnblocksLoop0TCnt : List Nat → Nat → Bool × Counts × Nat
  | [], av => (true, Counts.zero, av)
  | b :: bs, av =>
      let ok1 := decide (b - 2 ≤ av)
      let c1 := andChainFlat0TCnt b
      let (ok2, c2, av') := andChainUnblocksLoop0TCnt bs (av + 1)
      (ok1 && ok2, c1.add c2, av')

theorem andChainFlat0T_snd (bits : List Wire) (target : Wire) (pool : Pool) :
    (andChainFlat0T bits target pool).2 = (andChainFlat bits target pool).2 := by
  cases bits with
  | nil => rfl
  | cons b0 rest => cases rest <;> rfl

theorem andChainUnblocksLoop0T_snd (blks : List (List Wire × Wire)) (pool : Pool) :
    (andChainUnblocksLoop0T blks pool).2 = (andChainUnblocksLoop blks pool).2 := by
  induction blks generalizing pool with
  | nil => rfl
  | cons bk rest ih =>
    obtain ⟨blk, outW⟩ := bk
    dsimp only [andChainUnblocksLoop0T, andChainUnblocksLoop]
    rw [andChainFlat0T_snd]
    exact ih _

theorem andChainFlatAux0T_runSub (prev : Wire) (rest ts : List Wire) (target : Wire)
    (hnd : ([prev, target] ++ rest ++ ts).Nodup)
    (hts : rest.length - 1 ≤ ts.length) (s : State)
    (hzero : ∀ m, (run (andChainFlatAux prev rest ts target) m s).basis target = false) :
    RunSub (andChainFlatAux0T prev rest ts target) (andChainFlatAux prev rest ts target) s := by
  induction rest generalizing prev ts s with
  | nil => exact RunSub.refl [] s
  | cons b bs ih =>
    cases bs with
    | nil =>
      unfold andChainFlatAux0T andChainFlatAux
      have hpt : prev ≠ target := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq])
      have hbt : b ≠ target := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
      exact RunSub.ccx_to_measureX prev b target s hpt hbt (hzero [])
    | cons b' bs' =>
      cases ts with
      | nil => simp at hts
      | cons co ts' =>
        unfold andChainFlatAux0T andChainFlatAux
        have hcot : co ≠ target := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have htn : targetNot target [.measureX co [] [.CZ prev b]] := fun i hi => by
          simp at hi; subst hi; exact hcot
        have hnd' : ([co, target] ++ (b' :: bs') ++ ts').Nodup :=
          nodup_of_count_le hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        simp only [List.append_assoc]
        apply RunSub.append (RunSub.refl [.CCX prev b co] s)
        intro m1
        apply RunSub.append
        · apply ih co ts' hnd' (by simp at hts ⊢; omega)
          intro mRec
          let nR := measurementCount (andChainFlatAux co (b' :: bs') ts' target)
          let mRp := (mRec ++ List.replicate nR false).take nR
          have hmRp_len : mRp.length = nR := by simp [mRp]
          have hz := hzero (mRp ++ [])
          unfold andChainFlatAux at hz; dsimp only at hz
          rw [show [.CCX prev b co] ++ andChainFlatAux co (b' :: bs') ts' target ++ [.measureX co [] [.CZ prev b]] =
              [.CCX prev b co] ++ (andChainFlatAux co (b' :: bs') ts' target ++ [.measureX co [] [.CZ prev b]]) by simp [List.append_assoc],
              run_append, show measurementCount [.CCX prev b co] = 0 from rfl, List.take_zero, List.drop_zero,
              show run [.CCX prev b co] [] s = run [.CCX prev b co] m1 s by rfl,
              run_append, List.take_left' hmRp_len, List.drop_left' hmRp_len,
              show run (andChainFlatAux co (b' :: bs') ts' target) mRp _ =
                run (andChainFlatAux co (b' :: bs') ts' target) mRec _ by
                rw [show mRp = (mRec ++ List.replicate nR false).take _ from rfl, run_take, run_pad_false],
              run_preserves_of_targetNot htn] at hz
          exact hz
        · intro _; exact RunSub.refl [.measureX co [] [.CZ prev b]] _

theorem andChainFlat0T_runSub (bits : List Wire) (target : Wire) (pool : Pool)
    (hnd : (bits ++ [target] ++ pool).Nodup) (hp : bits.length - 2 ≤ pool.length) (s : State)
    (hzero : ∀ m, (run (andChainFlat bits target pool).1 m s).basis target = false) :
    RunSub (andChainFlat0T bits target pool).1 (andChainFlat bits target pool).1 s := by
  cases bits with
  | nil => exact RunSub.refl _ s
  | cons b0 rest =>
    cases rest with
    | nil => exact RunSub.refl _ s
    | cons b1 rest' =>
      dsimp only [andChainFlat0T, andChainFlat, alloc] at hzero ⊢
      have hnd' : ([b0, target] ++ (b1 :: rest') ++ pool.take ((b0 :: b1 :: rest').length - 2)).Nodup :=
        nodup_of_count_le hnd (fun w => by
          have ht := count_take_le pool ((b0 :: b1 :: rest').length - 2) w
          simp only [List.count_append, count_cons_eq, List.count_nil]; omega)
      exact andChainFlatAux0T_runSub b0 (b1 :: rest') _ target hnd' (by simp at hp ⊢; omega) s hzero

theorem andChainFlatAux0T_stat {U : List Wire} (prev : Wire) (rest ts : List Wire) (target : Wire)
    (hctx : CtxOK U ([prev, target] ++ rest ++ ts)) (hts : rest.length - 1 ≤ ts.length) :
    ProgStat U (andChainFlatAux0T prev rest ts target) (andChainFlatAux0TCnt rest.length) := by
  induction rest generalizing prev ts with
  | nil => exact ProgStat.nil U
  | cons b bs ih =>
    have hpU : prev ∈ U := hctx.sub prev (by simp)
    have hbU : b ∈ U := hctx.sub b (by simp)
    have htU : target ∈ U := hctx.sub target (by simp)
    have hpb : prev ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
    cases bs with
    | nil => exact ProgStat.measureX_CZ htU hpU hbU hpb
    | cons b' bs' =>
      cases ts with
      | nil => simp at hts
      | cons co cs' =>
        have hcoU : co ∈ U := hctx.sub co (by simp)
        have hpco : prev ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hbco : b ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hctxN : CtxOK U ([co, target] ++ (b' :: bs') ++ cs') :=
          CtxOK.of_count_le hctx (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hrec := ih co cs' hctxN (by simp at hts ⊢; omega)
        unfold andChainFlatAux0T
        exact (ProgStat.append (ProgStat.CCX hpU hbU hcoU hpb hpco hbco)
          (ProgStat.append hrec (ProgStat.measureX_CZ hcoU hpU hbU hpb))).of_eq (by
            simp only [List.length_cons, andChainFlatAux0TCnt, Counts.add]; congr 1 <;> omega)

theorem andChainFlat0T_stat {U : List Wire} (bits : List Wire) (target : Wire) (pool : Pool)
    (hctx : CtxOK U (bits ++ [target] ++ pool)) (hp : bits.length - 2 ≤ pool.length) :
    ProgStat U (andChainFlat0T bits target pool).1 (andChainFlat0TCnt bits.length) ∧
    (andChainFlat0T bits target pool).2.length = pool.length ∧
    ∀ w, (andChainFlat0T bits target pool).2.count w = pool.count w := by
  cases bits with
  | nil => exact ⟨ProgStat.X (hctx.sub target (by simp)), rfl, fun _ => rfl⟩
  | cons b0 rest =>
    cases rest with
    | nil =>
      have hb0 : b0 ∈ U := hctx.sub b0 (by simp)
      have ht : target ∈ U := hctx.sub target (by simp)
      have hne : b0 ≠ target := CtxOK.ne_of_count_le hctx (fun w => by simp [List.count_append, count_cons_eq])
      exact ⟨ProgStat.CX hb0 ht hne, rfl, fun _ => rfl⟩
    | cons b1 rest' =>
      have ha := alloc_spec ((b0 :: b1 :: rest').length - 2) pool hp
      set ts := (alloc ((b0 :: b1 :: rest').length - 2) pool).1
      set p1 := (alloc ((b0 :: b1 :: rest').length - 2) pool).2
      have hrel := release_spec ts p1
      have hctxA : CtxOK U ([b0, target] ++ (b1 :: rest') ++ ts) :=
        CtxOK.of_count_le hctx (fun w => by have _o1 := ha.2.2 w; simp [List.count_append, count_cons_eq] at _o1 ⊢; clear * - _o1; omega)
      have hA := andChainFlatAux0T_stat b0 (b1 :: rest') ts target hctxA (by simp [ha.1])
      unfold andChainFlat0T
      exact ⟨hA, by rw [hrel.1, ha.1, ha.2.1]; omega, fun w => by rw [hrel.2 w, ha.2.2 w]⟩

theorem andChainUnblocksLoop0T_stat {U : List Wire} (bits : List Wire)
    (blks : List (List Wire × Wire)) (pool : Pool)
    (hctx : CtxOK U (bits ++ blks.map Prod.snd ++ pool))
    (hInv : ∀ p ∈ blks, ∀ w, p.1.count w ≤ bits.count w)
    (hok : (andChainUnblocksLoop0TCnt (blks.map fun p => p.1.length) pool.length).1 = true) :
    ProgStat U (andChainUnblocksLoop0T blks pool).1
      (andChainUnblocksLoop0TCnt (blks.map fun p => p.1.length) pool.length).2.1 ∧
    (andChainUnblocksLoop0T blks pool).2.length =
      (andChainUnblocksLoop0TCnt (blks.map fun p => p.1.length) pool.length).2.2 ∧
    ∀ w, (andChainUnblocksLoop0T blks pool).2.count w = (blks.map Prod.snd).count w + pool.count w := by
  induction blks generalizing pool with
  | nil => exact ⟨ProgStat.nil U, rfl, fun _ => by simp [andChainUnblocksLoop0T]⟩
  | cons bk rest ih =>
    obtain ⟨blk, outW⟩ := bk
    simp only [List.map_cons, andChainUnblocksLoop0TCnt] at hok ⊢
    obtain ⟨_r, hsr⟩ : ∃ z, andChainUnblocksLoop0TCnt (rest.map fun p => p.1.length) (pool.length + 1) = z := ⟨_, rfl⟩
    rw [hsr] at hok ⊢; rcases _r with ⟨ok2, c2, av'⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨ok1, ok2⟩ := hok
    unfold andChainUnblocksLoop0T; dsimp (config := { etaStruct := .none }) only
    have h1 := andChainFlat0T_stat blk outW pool
      (hctx.of_count_le fun w => by have := hInv (blk, outW) (by simp) w; simp [List.count_append, count_cons_eq] at *; omega) ok1
    rcases he1 : andChainFlat0T blk outW pool with ⟨p1, pool1⟩
    rw [he1] at h1; dsimp (config := { etaStruct := .none }) only at h1 ⊢
    have hr := release1_spec outW pool1
    have hctx2 : CtxOK U (bits ++ rest.map Prod.snd ++ release1 outW pool1) :=
      hctx.of_count_le fun w => by
        simp only [List.count_append, List.map_cons, count_cons_eq]
        rw [hr.2 w, h1.2.2 w]; simp [count_cons_eq]; omega
    have h2 := ih (release1 outW pool1) hctx2 (fun p hp => hInv p (by simp [hp]))
      (by rw [hr.1, h1.2.1, hsr]; exact ok2)
    rw [hr.1, h1.2.1, hsr] at h2; dsimp (config := { etaStruct := .none }) only at h2 ⊢
    exact ⟨h1.1.append h2.1, h2.2.1, fun w => by rw [h2.2.2 w, hr.2 w, h1.2.2 w]; simp [count_cons_eq]; omega⟩

def toggleLoGeBody0T (Wlo : List Wire) (loGe : Wire) (pool : Pool) : Program × Pool :=
  let w32 := (Wlo.drop 32).headD 0
  let r0 := (slice Wlo 0 10).headD 0
  let (c10, p1) := alloc1 pool
  let (cs8, p2) := alloc 8 p1
  let (pAnd, p3) := andChainFlat0T (w32 :: c10 :: slice Wlo 10 32) loGe p2
  let body := [.X w32] ++ pAnd ++ [.X w32]
  let prg := carry977Peak (977 / 2) (slice Wlo 0 10).tail cs8 r0 c10 body
  (prg, release1 c10 (release cs8 p3))

def toggleLoGeBody0TCnt (av : Nat) : Bool × Counts :=
  if av < 9 then (false, Counts.zero)
  else
    (decide (22 ≤ av - 9),
      carry977PeakCnt (977 / 2) 9 (((⟨0, 0, 1⟩ : Counts).add (andChainFlat0TCnt 24)).add ⟨0, 0, 1⟩))

theorem toggleLoGeBody0T_snd (Wlo : List Wire) (loGe : Wire) (pool : Pool) :
    (toggleLoGeBody0T Wlo loGe pool).2 = (toggleLoGeBody Wlo loGe pool).2 := by
  unfold toggleLoGeBody0T toggleLoGeBody; dsimp only; rw [andChainFlat0T_snd]

theorem carry977Peak_runSub (cv : Nat) (regTail csTail : List Wire) (cin c10 target : Wire)
    (b1 b2 : Program) (hc10 : target ≠ c10) (hcs : target ∉ csTail) (s : State)
    (hb : ∀ s0, (∀ m, (run b2 m s0).basis target = false) → RunSub b1 b2 s0)
    (hzero : ∀ m, (run (carry977Peak cv regTail csTail cin c10 b2) m s).basis target = false) :
    RunSub (carry977Peak cv regTail csTail cin c10 b1) (carry977Peak cv regTail csTail cin c10 b2) s := by
  induction regTail generalizing cv csTail cin s with
  | nil => exact hb s hzero
  | cons r rs ih =>
    cases rs with
    | nil =>
      unfold carry977Peak
      have htn := targetNot_c9Bwd target (cv % 2 == 0) r cin c10 hc10
      simp only [List.append_assoc]
      apply RunSub.append (RunSub.refl (c9Fwd (cv % 2 == 0) r cin c10) s)
      intro m1
      apply RunSub.append
      · apply hb
        intro m2
        have hmc0 : measurementCount (c9Fwd (cv % 2 == 0) r cin c10) = 0 := by cases (cv % 2 == 0) <;> rfl
        let n2 := measurementCount b2
        let m2p := (m2 ++ List.replicate n2 false).take n2
        have hm2p_len : m2p.length = n2 := by simp [m2p]
        have hz := hzero (m2p ++ [])
        unfold carry977Peak at hz
        rw [List.append_assoc, run_append, hmc0, List.take_zero, List.drop_zero,
            show run (c9Fwd (cv % 2 == 0) r cin c10) [] s = run (c9Fwd (cv % 2 == 0) r cin c10) m1 s by
              rw [← run_take _ m1 s, hmc0, List.take_zero],
            run_append, List.take_left' hm2p_len, List.drop_left' hm2p_len,
            show run b2 m2p _ = run b2 m2 _ by
              rw [show m2p = (m2 ++ List.replicate n2 false).take _ from rfl, run_take, run_pad_false],
            run_preserves_of_targetNot htn] at hz
        exact hz
      · intro _; exact RunSub.refl _ _
    | cons r' rs' =>
      cases csTail with
      | nil => exact RunSub.refl [] s
      | cons co cs' =>
        simp only [List.mem_cons, not_or] at hcs
        unfold carry977Peak
        have htn := targetNot_c9Bwd target (cv % 2 == 0) r cin co hcs.1
        simp only [List.append_assoc]
        apply RunSub.append (RunSub.refl (c9Fwd (cv % 2 == 0) r cin co) s)
        intro m1
        apply RunSub.append
        · apply ih (cv / 2) cs' co hcs.2
          intro m2
          have hmc0 : measurementCount (c9Fwd (cv % 2 == 0) r cin co) = 0 := by cases (cv % 2 == 0) <;> rfl
          let n2 := measurementCount (carry977Peak (cv / 2) (r' :: rs') cs' co c10 b2)
          let m2p := (m2 ++ List.replicate n2 false).take n2
          have hm2p_len : m2p.length = n2 := by simp [m2p]
          have hz := hzero (m2p ++ [])
          unfold carry977Peak at hz; dsimp only at hz
          rw [List.append_assoc, run_append, hmc0, List.take_zero, List.drop_zero,
              show run (c9Fwd (cv % 2 == 0) r cin co) [] s = run (c9Fwd (cv % 2 == 0) r cin co) m1 s by
                rw [← run_take _ m1 s, hmc0, List.take_zero],
              run_append, List.take_left' hm2p_len, List.drop_left' hm2p_len,
              show run (carry977Peak (cv / 2) (r' :: rs') cs' co c10 b2) m2p _ =
                run (carry977Peak (cv / 2) (r' :: rs') cs' co c10 b2) m2 _ by
                rw [show m2p = (m2 ++ List.replicate n2 false).take _ from rfl, run_take, run_pad_false],
              run_preserves_of_targetNot htn] at hz
          exact hz
        · intro _; exact RunSub.refl _ _

theorem toggleLoGeBody0T_runSub (Wlo : List Wire) (loGe : Wire) (pool : Pool)
    (hW : Wlo.length = 256) (hp : 31 ≤ pool.length)
    (hnd : (loGe :: (Wlo ++ pool)).Nodup) (s : State)
    (hzero : ∀ m, (run (toggleLoGeBody Wlo loGe pool).1 m s).basis loGe = false) :
    RunSub (toggleLoGeBody0T Wlo loGe pool).1 (toggleLoGeBody Wlo loGe pool).1 s := by
  unfold toggleLoGeBody0T
  unfold toggleLoGeBody at hzero ⊢
  dsimp only at hzero ⊢
  cases pool with
  | nil => simp at hp
  | cons c10 p1 =>
    dsimp only [alloc1, alloc] at hzero ⊢
    have hnd_lo : loGe ∉ Wlo ++ (c10 :: p1) := (List.nodup_cons.mp hnd).1
    have hlg_c10 : loGe ≠ c10 := fun h => hnd_lo (by simp [h])
    have hlg_cs8 : loGe ∉ p1.take 8 := fun h => hnd_lo (by simp [List.mem_of_mem_take h])
    set w32 := (Wlo.drop 32).headD 0
    have hw32_cnt : ∀ w, [w32].count w + (slice Wlo 10 32).count w ≤ Wlo.count w := fun w => by
      have h1 := count_drop_headD_split (l := Wlo) (k := 32) (by omega) w
      change (Wlo.take 32).count w + [w32].count w + (Wlo.drop 33).count w = Wlo.count w at h1
      have h2 := count_slice_eq_split Wlo 0 10 32 (by omega) (by omega) w
      have h3 : slice Wlo 0 32 = Wlo.take 32 := by simp [slice]
      rw [h3] at h2; omega
    have hw32_ne : w32 ≠ loGe := fun h => hnd_lo (by
      have := hw32_cnt w32; simp only [count_cons_eq, beq_self_eq_true, ↓reduceIte, List.count_nil] at this
      have : 0 < Wlo.count w32 := by omega
      simp [← h, List.count_pos_iff.mp this])
    apply carry977Peak_runSub _ _ _ _ c10 loGe _ _ hlg_c10 hlg_cs8 s
    · intro s0 hz0
      simp only [List.append_assoc]
      apply RunSub.append (RunSub.refl [.X w32] s0)
      intro m1
      apply RunSub.append
      · apply andChainFlat0T_runSub (w32 :: c10 :: slice Wlo 10 32) loGe (p1.drop 8)
          (nodup_of_count_le hnd (fun w => by
            have h1 := hw32_cnt w; have h2 := count_drop_le p1 8 w
            simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h2 ⊢; omega))
          (by simp [slice_length_of_le Wlo 10 32 (by omega)]; simp at hp; omega)
        intro m2
        let n2 := measurementCount (andChainFlat (w32 :: c10 :: slice Wlo 10 32) loGe (p1.drop 8)).1
        let m2p := (m2 ++ List.replicate n2 false).take n2
        have hm2p_len : m2p.length = n2 := by simp [m2p]
        have hz := hz0 (m2p ++ [])
        rw [List.append_assoc, run_append, show measurementCount [.X w32] = 0 from rfl, List.take_zero, List.drop_zero,
            show run [.X w32] [] s0 = run [.X w32] m1 s0 from rfl,
            run_append, List.take_left' hm2p_len, List.drop_left' hm2p_len,
            show run (andChainFlat (w32 :: c10 :: slice Wlo 10 32) loGe (p1.drop 8)).1 m2p _ =
              run (andChainFlat (w32 :: c10 :: slice Wlo 10 32) loGe (p1.drop 8)).1 m2 _ by
              rw [show m2p = (m2 ++ List.replicate n2 false).take _ from rfl, run_take, run_pad_false],
            run_preserves_of_targetNot (fun i hi => by simp at hi; subst hi; exact hw32_ne)] at hz
        exact hz
      · intro _; exact RunSub.refl [.X w32] _
    · exact hzero

theorem toggleLoGeBody_cx_comm (Wlo : List Wire) (loGe : Wire) (pool : Pool)
    (hW : Wlo.length = 256) (hnd : (loGe :: (Wlo ++ pool)).Nodup) (m : List Bool) (s : State) :
    let w32 := (Wlo.drop 32).headD 0
    run ([.CX w32 loGe] ++ (toggleLoGeBody Wlo loGe pool).1) m s =
      run ((toggleLoGeBody Wlo loGe pool).1 ++ [.CX w32 loGe]) m s := by
  set w32 := (Wlo.drop 32).headD 0
  have hnd_lo : loGe ∉ Wlo ++ pool := (List.nodup_cons.mp hnd).1
  have hw32_in_W : w32 ∈ Wlo := by
    have h1 := count_drop_headD_le (l := Wlo) (k := 32) (by omega) w32
    change [w32].count w32 ≤ Wlo.count w32 at h1
    simp only [count_cons_eq, beq_self_eq_true, ↓reduceIte, List.count_nil] at h1
    exact List.count_pos_iff.mp (by omega)
  have hw32_ne : w32 ≠ loGe := fun h => hnd_lo (by simp [← h, hw32_in_W])
  have hw32_cnt : ∀ w, [w32].count w + (slice Wlo 0 10).count w + (slice Wlo 10 32).count w ≤ Wlo.count w := fun w => by
    have h1 := count_drop_headD_split (l := Wlo) (k := 32) (by omega) w
    change (Wlo.take 32).count w + [w32].count w + (Wlo.drop 33).count w = Wlo.count w at h1
    have h2 := count_slice_eq_split Wlo 0 10 32 (by omega) (by omega) w
    have h3 : slice Wlo 0 32 = Wlo.take 32 := by simp [slice]
    rw [h3] at h2; omega
  have hr0_in_W : (slice Wlo 0 10).headD 0 ∈ Wlo := by
    have hS : (slice Wlo 0 10).length = 10 := slice_length_of_le Wlo 0 10 (by omega)
    have h1 := count_headD_add_tail (l := slice Wlo 0 10) (by omega) ((slice Wlo 0 10).headD 0)
    have h2 := count_slice_le Wlo 0 10 ((slice Wlo 0 10).headD 0)
    simp only [count_cons_eq, beq_self_eq_true, ↓reduceIte, List.count_nil] at h1
    exact List.count_pos_iff.mp (by omega)
  apply run_cx_comm_of_blindTo w32 loGe (toggleLoGeBody Wlo loGe pool).1 hw32_ne
  · unfold toggleLoGeBody; dsimp only
    cases pool with
    | nil =>
      dsimp only [alloc1, alloc]
      -- degenerate empty pool: carry977Peak hits csTail=[] => []
      have hS10 : (slice Wlo 0 10).tail.length = 9 := by simp [slice_length_of_le Wlo 0 10 (by omega)]
      rcases htl : (slice Wlo 0 10).tail with _ | ⟨a, _ | ⟨b, bs⟩⟩
      · rw [htl] at hS10; simp at hS10
      · rw [htl] at hS10; simp at hS10
      · exact blindTo_nil loGe
    | cons c10 p1 =>
      dsimp only [alloc1, alloc]
      have hlg_p : loGe ∉ c10 :: p1 := fun h => hnd_lo (List.mem_append_right _ h)
      simp only [List.mem_cons, not_or] at hlg_p
      apply blindTo_carry977Peak loGe _ _ _ _ c10 _
        (fun h => hnd_lo (List.mem_append_left _ (mem_of_mem_slice (List.mem_of_mem_tail h))))
        (fun h => hlg_p.2 (List.mem_of_mem_take h))
        (fun h => hnd_lo (List.mem_append_left _ (h ▸ hr0_in_W)))
        hlg_p.1
      apply blindTo_append (blindTo_append (fun i hi => by simp at hi; subst hi; trivial) _)
        (fun i hi => by simp at hi; subst hi; trivial)
      exact blindTo_andChainFlat loGe _ loGe (p1.drop 8)
        (by simp only [List.mem_cons, not_or]; exact ⟨hw32_ne.symm, hlg_p.1, fun h => hnd_lo (List.mem_append_left _ (mem_of_mem_slice h))⟩)
        (fun h => hlg_p.2 (List.mem_of_mem_drop h))
  · intro m0 s0
    unfold toggleLoGeBody; dsimp only
    cases pool with
    | nil =>
      dsimp only [alloc1, alloc]
      have hS10 : (slice Wlo 0 10).tail.length = 9 := by simp [slice_length_of_le Wlo 0 10 (by omega)]
      rcases htl : (slice Wlo 0 10).tail with _ | ⟨a, _ | ⟨b, bs⟩⟩
      · rw [htl] at hS10; simp at hS10
      · rw [htl] at hS10; simp at hS10
      · rfl
    | cons c10 p1 =>
      dsimp only [alloc1, alloc]
      have hw32_not_p : w32 ∉ c10 :: p1 := not_mem_of_nodup_count_two hnd (a := [w32])
        (fun w => by
          have h1 := count_drop_headD_le (l := Wlo) (k := 32) (by omega) w
          change [w32].count w ≤ Wlo.count w at h1
          simp [List.count_append, count_cons_eq] at h1 ⊢; omega) (by simp)
      simp only [List.mem_cons, not_or] at hw32_not_p
      have hbody_eq : ∀ (mB : List Bool) (sB : State),
          (run ([.X w32] ++ (andChainFlat (w32 :: c10 :: slice Wlo 10 32) loGe (p1.drop 8)).1 ++ [.X w32]) mB sB).basis w32 = sB.basis w32 := by
        intro mB sB
        obtain ⟨m1, m2, m3, hr⟩ := run_append3 [.X w32] (andChainFlat (w32 :: c10 :: slice Wlo 10 32) loGe (p1.drop 8)).1 [.X w32] mB sB
        rw [hr]
        simp only [run, writeBit_self]
        rw [run_preserves_of_targetNot (targetNot_andChainFlat w32 _ loGe (p1.drop 8) hw32_ne (fun h => hw32_not_p.2 (List.mem_of_mem_drop h)))]
        simp only [run, writeBit_self, Bool.not_not]
      have hpeak_pres : ∀ (cv : Nat) (rt ct : List Wire) (ci : Wire) (mP : List Bool) (sP : State),
          w32 ∉ ct → (run (carry977Peak cv rt ct ci c10
            ([.X w32] ++ (andChainFlat (w32 :: c10 :: slice Wlo 10 32) loGe (p1.drop 8)).1 ++ [.X w32])) mP sP).basis w32 = sP.basis w32 := by
        intro cv rt; induction rt generalizing cv with
        | nil => intro _ _ mP sP _; exact hbody_eq mP sP
        | cons r rs ihr =>
          intro ct ci mP sP hct
          cases rs with
          | nil =>
            unfold carry977Peak
            obtain ⟨ma, mb, mc, hr⟩ := run_append3 (c9Fwd (cv % 2 == 0) r ci c10) _ (c9Bwd (cv % 2 == 0) r ci c10) mP sP
            rw [hr, run_preserves_of_targetNot (targetNot_c9Bwd w32 _ r ci c10 hw32_not_p.1),
                hbody_eq, run_preserves_of_targetNot (targetNot_c9Fwd w32 _ r ci c10 hw32_not_p.1)]
          | cons r' rs' =>
            cases ct with
            | nil => rfl
            | cons co ct' =>
              simp only [List.mem_cons, not_or] at hct
              unfold carry977Peak
              obtain ⟨ma, mb, mc, hr⟩ := run_append3 (c9Fwd (cv % 2 == 0) r ci co) _ (c9Bwd (cv % 2 == 0) r ci co) mP sP
              rw [hr, run_preserves_of_targetNot (targetNot_c9Bwd w32 _ r ci co hct.1),
                  ihr (cv / 2) ct' co mb _ hct.2,
                  run_preserves_of_targetNot (targetNot_c9Fwd w32 _ r ci co hct.1)]
      exact hpeak_pres _ _ _ _ m0 s0 (fun h => hw32_not_p.2 (List.mem_of_mem_take h))

theorem toggleLoGeBody0T_stat {U : List Wire} (Wlo : List Wire) (loGe : Wire) (pool : Pool)
    (hctx : CtxOK U (Wlo ++ [loGe] ++ pool)) (hW : Wlo.length = 256)
    (hok : (toggleLoGeBody0TCnt pool.length).1 = true) :
    ProgStat U (toggleLoGeBody0T Wlo loGe pool).1 (toggleLoGeBody0TCnt pool.length).2 ∧
    (toggleLoGeBody0T Wlo loGe pool).2.length = pool.length ∧
    ∀ w, (toggleLoGeBody0T Wlo loGe pool).2.count w = pool.count w := by
  unfold toggleLoGeBody0TCnt at hok ⊢
  unfold toggleLoGeBody0T
  have hav9 : ¬ pool.length < 9 := by intro h; simp [h] at hok
  simp only [hav9, ↓reduceIte, decide_eq_true_eq] at hok ⊢
  set w32 := (Wlo.drop 32).headD 0
  set r0 := (slice Wlo 0 10).headD 0
  have hS010 : (slice Wlo 0 10).length = 10 := slice_length_of_le Wlo 0 10 (by omega)
  have hS1032 : (slice Wlo 10 32).length = 22 := slice_length_of_le Wlo 10 32 (by omega)
  have hw32U : w32 ∈ U := CtxOK.mem_of_count_le hctx (fun w => by
    have h1 := count_drop_headD_split (l := Wlo) (k := 32) (by omega) w
    change (Wlo.take 32).count w + [w32].count w + (Wlo.drop 33).count w = Wlo.count w at h1
    simp only [List.count_append]; omega)
  have ha1 := alloc1_spec pool (by omega)
  set c10 := (alloc1 pool).1; set p1 := (alloc1 pool).2
  have ha8 := alloc_spec 8 p1 (by rw [ha1.1]; omega)
  set cs8 := (alloc 8 p1).1; set p2 := (alloc 8 p1).2
  have hWloSplit : ∀ w, [w32].count w + (slice Wlo 0 10).count w + (slice Wlo 10 32).count w ≤ Wlo.count w := fun w => by
    have h1 := count_drop_headD_split (l := Wlo) (k := 32) (by omega) w
    change (Wlo.take 32).count w + [w32].count w + (Wlo.drop 33).count w = Wlo.count w at h1
    have h3 := count_slice_eq_split Wlo 0 10 32 (by omega) (by omega) w
    have h4 : slice Wlo 0 32 = Wlo.take 32 := by simp [slice]
    rw [h4] at h3; omega
  have hr0 := count_headD_add_tail (l := slice Wlo 0 10) (by omega)
  have hAnd := andChainFlat0T_stat (w32 :: c10 :: slice Wlo 10 32) loGe p2
    (hctx.of_count_le fun w => by
      have h1 := hWloSplit w; have h2 := ha1.2 w; have h3 := ha8.2.2 w
      simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h2 h3 ⊢; omega)
    (by have := ha1.1; have := ha8.2.1; simp [hS1032]; omega)
  have hLen24 : (w32 :: c10 :: slice Wlo 10 32).length = 24 := by simp [hS1032]
  rw [hLen24] at hAnd
  have hBody := (ProgStat.X hw32U).append hAnd.1 |>.append (ProgStat.X hw32U)
  have hPeak := carry977Peak_stat (977 / 2) (slice Wlo 0 10).tail cs8 r0 c10 _ _ hBody
    (hctx.of_count_le fun w => by
      have h1 := hWloSplit w; have h2 := hr0 w; have h3 := ha1.2 w; have h4 := ha8.2.2 w
      change [r0].count w + (slice Wlo 0 10).tail.count w = (slice Wlo 0 10).count w at h2
      simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h2 h3 h4 ⊢; omega)
    (by simp [hS010, ha8.1])
  rw [show (slice Wlo 0 10).tail.length = 9 by simp [hS010]] at hPeak
  have hr1 := release_spec cs8 (andChainFlat0T (w32 :: c10 :: slice Wlo 10 32) loGe p2).2
  have hr2 := release1_spec c10 (release cs8 (andChainFlat0T (w32 :: c10 :: slice Wlo 10 32) loGe p2).2)
  refine ⟨hPeak, ?_, fun w => ?_⟩
  · rw [hr2.1, hr1.1, ha8.1, hAnd.2.1, ha8.2.1, ha1.1]; omega
  · have h1 := hr2.2 w; have h2 := hr1.2 w; have h3 := hAnd.2.2 w; have h4 := ha8.2.2 w; have h5 := ha1.2 w; omega

def andChainUnblocksFits : List Nat → Nat → Bool
  | [], _ => true
  | b :: bs, av => decide (3 ≤ b ∧ b - 2 ≤ av) && andChainUnblocksFits bs (av + 1)

def fused0TOk (sh : AndChainShape) (av : Nat) : Bool :=
  match sh with
  | .oneLvl blks curLen =>
      decide (22 ≤ av) && decide (4 ≤ curLen) && decide (curLen - 2 ≤ av + 3) &&
      andChainUnblocksFits blks.reverse (av + 3) && decide (31 ≤ av + 3 + blks.length)
  | _ => false

def andChainKbankRev0T (st : AndChainState) (target : Wire) (pool : Pool) : Program × Pool :=
  match st with
  | .flat bits => andChainFlat0T bits target pool
  | .oneLvl blocks newCur =>
      let (p1, p1Pool) := andChainFlat0T newCur target pool
      let (p2, p2Pool) := andChainUnblocksLoop0T blocks.reverse p1Pool
      (p1 ++ p2, p2Pool)
  | .clean bits =>
      let (p1, st1, p1Pool) := andChainKbank bits target pool
      let (p2, p2Pool) := andChainKbankUnblocks st1 p1Pool
      (p1 ++ p2, p2Pool)

def andChainKbankRev0TCnt (sh : AndChainShape) (av : Nat) : Bool × Counts × Nat :=
  match sh with
  | .flat n => (decide (n - 2 ≤ av), andChainFlat0TCnt n, av)
  | .oneLvl blks curLen =>
      let ok1 := decide (curLen - 2 ≤ av)
      let c1 := andChainFlat0TCnt curLen
      let (ok2, c2, av') := andChainUnblocksLoop0TCnt blks.reverse av
      (ok1 && ok2, c1.add c2, av')
  | .clean n =>
      let (ok1, c1, st1, av1) := andChainKbankCnt n av
      let (ok2, c2, av2) := andChainKbankUnblocksCnt st1 av1
      (ok1 && ok2, c1.add c2, av2)

def fusedBhiNormRev0T (Wlo : List Wire) (bHi : Wire) (st : FusedNormState) (pool : Pool) :
    Program × Pool :=
  if fused0TOk (andChainStateShape st.stHi) pool.length then
    let w32 := (Wlo.drop 32).headD 0
    let (c32b, p0a) := alloc1 pool
    let (cs15, p0b) := alloc 15 p0a
    let pHiBR := subGidney [] (slice Wlo 49 65) cs15 (some st.kc) none
    let p0c := release cs15 p0b
    let (cs16, p0d) := alloc 16 p0c
    let pHiAR := subGidneyCout0T [bHi] (slice Wlo 32 49) cs16 (some c32b) st.kc
    let p0e := release cs16 p0d
    let pHi33R : Program :=
      [.CCX bHi st.c32 c32b] ++ (pHiBR ++ pHiAR) ++
      [.CX c32b st.c32, .CX st.c32 w32, .CX c32b st.c32,
       .measureX c32b [] [.CZ bHi st.c32]]
    let p1 := release1 st.kc (release1 c32b p0e)
    let (cs21, p1a) := alloc 21 p1
    let pLo22R := subGidneyCout0T [] (slice Wlo 10 32) cs21 (some st.c10) st.c32
    let p1b := release cs21 p1a
    let (cs9, p1c) := alloc 9 p1b
    let pLo10R := subFlagConstKCout0T st.f 977 (slice Wlo 0 10) cs9 st.c10
    let p1d := release cs9 p1c
    let pLo977R : Program := [.CX bHi st.f] ++ (pLo22R ++ pLo10R) ++ [.CX bHi st.f]
    let p2 := release1 st.c32 (release1 st.c10 p1d)
    let pAddTop : Program := [.CX st.f w32] ++ fanOut st.f (slice Wlo 33 256)
    let (pHiR, p3) := andChainKbankRev0T st.stHi st.f p2
    let (pLoR, p4) := toggleLoGeBody0T Wlo st.loGe p3
    (pHi33R ++ pLo977R ++ pAddTop ++ pHiR ++ [.CX w32 st.loGe] ++ pLoR,
      release [st.f, st.loGe] p4)
  else
    fusedBhiNormRev Wlo bHi st pool

def fusedBhiNormRev0TCnt (sh : AndChainShape) (av : Nat) : Bool × Counts × Nat :=
  if fused0TOk sh av then
    let (okR, cR, avR) := andChainKbankRev0TCnt sh (av + 3)
    let (okLo, cLo) := toggleLoGeBody0TCnt avR
    let ok := decide (20 ≤ av) && okR && okLo
    let cnt :=
      ((⟨1, 0, 1⟩ : Counts).add ((subGidneyCnt 0 16 true false).add (subGidneyCout0TCnt 1 17 true)) |>.add
        (⟨0, 1, 5⟩ : Counts)).add
      ((⟨0, 0, 1⟩ : Counts).add ((subGidneyCout0TCnt 0 22 true).add (subFlagConstKCout0TCnt 977 10)) |>.add
        (⟨0, 0, 1⟩ : Counts)) |>.add
      (⟨0, 0, 224⟩ : Counts) |>.add cR |>.add (⟨0, 0, 1⟩ : Counts) |>.add cLo
    (ok, cnt, avR + 2)
  else
    fusedBhiNormRevCnt sh av

theorem andChainKbankRev0T_snd (st : AndChainState) (target : Wire) (pool : Pool) :
    (andChainKbankRev0T st target pool).2 = (andChainKbankRev st target pool).2 := by
  cases st with
  | flat bits => exact andChainFlat0T_snd bits target pool
  | oneLvl blocks newCur =>
    dsimp only [andChainKbankRev0T, andChainKbankRev]
    rw [andChainFlat0T_snd, andChainUnblocksLoop0T_snd]
  | clean bits => rfl

theorem fusedBhiNormRev0T_snd (Wlo : List Wire) (bHi : Wire) (st : FusedNormState) (pool : Pool) :
    (fusedBhiNormRev0T Wlo bHi st pool).2 = (fusedBhiNormRev Wlo bHi st pool).2 := by
  unfold fusedBhiNormRev0T
  split_ifs
  · unfold fusedBhiNormRev; dsimp only
    rw [andChainKbankRev0T_snd, toggleLoGeBody0T_snd]
  · rfl

private theorem carry977Peak_split_last (cv : Nat) (regTail csTail : List Wire) (cin c10 : Wire)
    (body : Program) (hlen : regTail.length = csTail.length + 1) (hc10 : c10 ∉ csTail) :
    ∃ pre suf rLast cinLast,
      carry977Peak cv regTail csTail cin c10 body =
        pre ++ c9Fwd ((cv / 2 ^ csTail.length) % 2 == 0) rLast cinLast c10 ++ body ++
          c9Bwd ((cv / 2 ^ csTail.length) % 2 == 0) rLast cinLast c10 ++ suf ∧
      rLast ∈ regTail ∧ (cinLast = cin ∨ cinLast ∈ csTail) ∧ targetNot c10 pre := by
  induction csTail generalizing cv regTail cin with
  | nil =>
    cases regTail with
    | nil => simp at hlen
    | cons r rs =>
      cases rs with
      | cons _ _ => simp at hlen
      | nil =>
        refine ⟨[], [], r, cin, by simp [carry977Peak], by simp, Or.inl rfl, targetNot_nil c10⟩
  | cons co cs' ih =>
    simp only [List.mem_cons, not_or] at hc10
    cases regTail with
    | nil => simp at hlen
    | cons r rs =>
      cases rs with
      | nil => simp at hlen
      | cons r' rs' =>
        obtain ⟨pre, suf, rLast, cinLast, heq, hrL, hciL, htn⟩ :=
          ih (cv / 2) (r' :: rs') co (by simp at hlen ⊢; omega) hc10.2
        have hdiv : (cv / 2) / 2 ^ cs'.length = cv / 2 ^ (co :: cs').length := by
          rw [Nat.div_div_eq_div_mul, List.length_cons, Nat.pow_succ']
        rw [hdiv] at heq
        refine ⟨c9Fwd (cv % 2 == 0) r cin co ++ pre, suf ++ c9Bwd (cv % 2 == 0) r cin co, rLast, cinLast,
          ?_, by simp [hrL], ?_, targetNot_append (targetNot_c9Fwd c10 _ r cin co hc10.1) htn⟩
        · unfold carry977Peak; dsimp only; rw [heq]; simp only [List.append_assoc]
        · rcases hciL with rfl | h
          · exact Or.inr (by simp)
          · exact Or.inr (by simp [h])

private theorem toggleLoGeBody_zero_c10 (P1 C : Program) (Wlo : List Wire) (loGe c10 : Wire) (p1 : Pool) (s : State)
    (hW : Wlo.length = 256) (hp1 : 30 ≤ p1.length)
    (hnd : (loGe :: (Wlo ++ (c10 :: p1))).Nodup)
    (hPI : PhaseIndep (P1 ++ (toggleLoGeBody Wlo loGe (c10 :: p1)).1 ++ C) s) :
    ∀ m1, (run P1 m1 s).basis c10 = false := by
  unfold toggleLoGeBody at hPI
  dsimp only [alloc1, alloc] at hPI
  set w32 := (Wlo.drop 32).headD 0
  set r0 := (slice Wlo 0 10).headD 0
  set cs8 := p1.take 8
  set p2 := p1.drop 8
  have hS10 : (slice Wlo 0 10).length = 10 := slice_length_of_le Wlo 0 10 (by omega)
  have hcs8_len : cs8.length = 8 := by simp [cs8]; omega
  have hnd_c10 : c10 ∉ cs8 := fun h =>
    (List.nodup_cons.mp (nodup_of_count_le hnd (l2 := c10 :: p1) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega))).1
      (List.mem_of_mem_take h)
  obtain ⟨pre, suf, rLast, cinLast, heq, hrL, hciL, htnPre⟩ :=
    carry977Peak_split_last (977 / 2) (slice Wlo 0 10).tail cs8 r0 c10
      ([.X w32] ++ (andChainFlat (w32 :: c10 :: slice Wlo 10 32) loGe p2).1 ++ [.X w32])
      (by simp [hS10, hcs8_len]) hnd_c10
  have hbitF : ((977 / 2 / 2 ^ cs8.length) % 2 == 0) = false := by rw [hcs8_len]; decide
  rw [hbitF] at heq
  simp only [c9Fwd, c9Bwd, Bool.false_eq_true, ↓reduceIte] at heq
  rw [heq] at hPI
  have hEqPI : P1 ++ (pre ++ [.CX rLast c10, .CX cinLast c10, .CCX rLast cinLast c10] ++
      ([.X w32] ++ (andChainFlat (w32 :: c10 :: slice Wlo 10 32) loGe p2).1 ++ [.X w32]) ++
      [.measureX c10 [] [.Z rLast, .Z cinLast, .CZ rLast cinLast]] ++ suf) ++ C =
      (P1 ++ pre) ++ [.CX rLast c10, .CX cinLast c10, .CCX rLast cinLast c10] ++
      ([.X w32] ++ (andChainFlat (w32 :: c10 :: slice Wlo 10 32) loGe p2).1 ++ [.X w32]) ++
      [.measureX c10 [] [.Z rLast, .Z cinLast, .CZ rLast cinLast]] ++ (suf ++ C) := by
    simp only [List.append_assoc]
  rw [hEqPI] at hPI
  have hw32_cnt : ∀ w, [w32].count w + (slice Wlo 0 10).count w + (slice Wlo 10 32).count w ≤ Wlo.count w := fun w => by
    have h1 := count_drop_headD_split (l := Wlo) (k := 32) (by omega) w
    change (Wlo.take 32).count w + [w32].count w + (Wlo.drop 33).count w = Wlo.count w at h1
    have h2 := count_slice_eq_split Wlo 0 10 32 (by omega) (by omega) w
    have h3 : slice Wlo 0 32 = Wlo.take 32 := by simp [slice]
    rw [h3] at h2; omega
  have hrL_in_S10 : rLast ∈ slice Wlo 0 10 := List.mem_of_mem_tail hrL
  have hr0_in_S10 : r0 ∈ slice Wlo 0 10 := by
    have h1 := count_headD_add_tail (l := slice Wlo 0 10) (by omega) r0
    change [r0].count r0 + (slice Wlo 0 10).tail.count r0 = (slice Wlo 0 10).count r0 at h1
    simp only [count_cons_eq, beq_self_eq_true, ↓reduceIte, List.count_nil] at h1
    exact List.count_pos_iff.mp (by omega)
  have hcs8_disj_p2 : ∀ w ∈ cs8, w ∉ p2 := fun w hw hp2 => by
    have hnd_p1 : (cs8 ++ p2).Nodup := by
      rw [show cs8 ++ p2 = p1 from List.take_append_drop 8 p1]
      exact nodup_of_count_le hnd (fun x => by simp [List.count_append, count_cons_eq]; omega)
    exact (List.nodup_append.mp hnd_p1).2.2 w hw w hp2 rfl
  have hrL_ne_c10 : rLast ≠ c10 := fun h =>
    not_mem_of_nodup_count_two hnd (a := slice Wlo 0 10) (b := [c10])
      (fun w => by have h1 := count_slice_le Wlo 0 10 w; simp [List.count_append, count_cons_eq] at h1 ⊢; omega) hrL_in_S10 (by simp [h])
  have hrL_ne_w32 : rLast ≠ w32 := fun h =>
    not_mem_of_nodup_count_two hnd (a := slice Wlo 0 10) (b := [w32])
      (fun w => by have h1 := hw32_cnt w; simp [List.count_append, count_cons_eq] at h1 ⊢; omega) hrL_in_S10 (by simp [h])
  have hrL_ne_lg : rLast ≠ loGe := fun h =>
    (List.nodup_cons.mp hnd).1 (by rw [← h]; exact List.mem_append_left _ (mem_of_mem_slice hrL_in_S10))
  have hrL_not_p2 : rLast ∉ p2 := fun hp2 =>
    not_mem_of_nodup_count_two hnd (a := slice Wlo 0 10) (b := p2)
      (fun w => by have h1 := count_slice_le Wlo 0 10 w; have h2 : p2.count w ≤ p1.count w := count_drop_le p1 8 w; simp [List.count_append, count_cons_eq] at h1 h2 ⊢; omega)
      hrL_in_S10 hp2
  have hciL_ne_c10 : cinLast ≠ c10 := by
    rcases hciL with rfl | h
    · exact fun h => not_mem_of_nodup_count_two hnd (a := slice Wlo 0 10) (b := [c10])
        (fun w => by have h1 := count_slice_le Wlo 0 10 w; simp [List.count_append, count_cons_eq] at h1 ⊢; omega) hr0_in_S10 (by simp [h])
    · exact fun h' => hnd_c10 (h' ▸ h)
  have hciL_ne_w32 : cinLast ≠ w32 := by
    rcases hciL with rfl | h
    · exact fun h => not_mem_of_nodup_count_two hnd (a := slice Wlo 0 10) (b := [w32])
        (fun w => by have h1 := hw32_cnt w; simp [List.count_append, count_cons_eq] at h1 ⊢; omega) hr0_in_S10 (by simp [h])
    · exact fun h' => not_mem_of_nodup_count_two hnd (a := cs8) (b := [w32])
        (fun w => by have h1 := hw32_cnt w; have h2 : cs8.count w ≤ p1.count w := count_take_le p1 8 w; simp [List.count_append, count_cons_eq] at h1 h2 ⊢; omega) h (by simp [h'])
  have hciL_ne_lg : cinLast ≠ loGe := by
    rcases hciL with rfl | h
    · exact fun h => (List.nodup_cons.mp hnd).1 (by rw [← h]; exact List.mem_append_left _ (mem_of_mem_slice hr0_in_S10))
    · exact fun h' => (List.nodup_cons.mp hnd).1 (by rw [← h']; exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_of_mem_take h)))
  have hciL_not_p2 : cinLast ∉ p2 := by
    rcases hciL with rfl | h
    · exact fun hp2 => not_mem_of_nodup_count_two hnd (a := slice Wlo 0 10) (b := p2)
        (fun w => by have h1 := count_slice_le Wlo 0 10 w; have h2 : p2.count w ≤ p1.count w := count_drop_le p1 8 w; simp [List.count_append, count_cons_eq] at h1 h2 ⊢; omega)
        hr0_in_S10 hp2
    · exact hcs8_disj_p2 cinLast h
  have hc10_ne_w32 : c10 ≠ w32 := fun h =>
    not_mem_of_nodup_count_two hnd (a := [c10]) (b := [w32])
      (fun w => by have h1 := hw32_cnt w; simp [List.count_append, count_cons_eq] at h1 ⊢; omega) (by simp : c10 ∈ [c10]) (by simp [h])
  have hc10_ne_lg : c10 ≠ loGe := fun h => (List.nodup_cons.mp hnd).1 (by simp [← h])
  have hc10_not_p2 : c10 ∉ p2 := fun h =>
    (List.nodup_cons.mp (nodup_of_count_le hnd (l2 := c10 :: p1) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega))).1
      (List.mem_of_mem_drop h)
  have htnBody : ∀ w, w ≠ w32 → w ≠ loGe → w ∉ p2 →
      targetNot w ([.X w32] ++ (andChainFlat (w32 :: c10 :: slice Wlo 10 32) loGe p2).1 ++ [.X w32]) := fun w h1 h2 h3 =>
    targetNot_append (targetNot_append (fun i hi => by simp at hi; subst hi; exact h1.symm)
      (targetNot_andChainFlat w _ loGe p2 h2 h3)) (fun i hi => by simp at hi; subst hi; exact h1.symm)
  have hz := zero_of_phase_inv_c9_or (P1 ++ pre) _ (suf ++ C) rLast cinLast c10 s
    hrL_ne_c10 hciL_ne_c10 (htnBody rLast hrL_ne_w32 hrL_ne_lg hrL_not_p2)
    (htnBody cinLast hciL_ne_w32 hciL_ne_lg hciL_not_p2)
    (htnBody c10 hc10_ne_w32 hc10_ne_lg hc10_not_p2) hPI
  intro m1
  let n1 := measurementCount P1
  let m1p := (m1 ++ List.replicate n1 false).take n1
  have hm1p_len : m1p.length = n1 := by simp [m1p]
  have h0 := hz (m1p ++ [])
  rw [run_append, List.take_left' hm1p_len, List.drop_left' hm1p_len,
      show run P1 m1p s = run P1 m1 s by
        rw [show m1p = (m1 ++ List.replicate n1 false).take (measurementCount P1) from rfl, run_take, run_pad_false],
      run_preserves_of_targetNot htnPre] at h0
  exact h0

private theorem subGidney_zero_c0 (P1 C : Program) (B : List Wire) (c0 : Wire) (cs : List Wire)
    (ci co : Wire) (s : State) (hB : 2 ≤ B.length)
    (hnd : (B ++ (c0 :: cs) ++ [ci, co]).Nodup)
    (hPI : PhaseIndep (P1 ++ subGidney [] B (c0 :: cs) (some ci) (some co) ++ C) s) :
    ∀ m1, (run P1 m1 s).basis c0 = false := by
  rcases B with _ | ⟨b0, _ | ⟨b1, bs⟩⟩
  · simp at hB
  · simp at hB
  · unfold subGidney at hPI
    simp only [addGidney, List.head?_nil, List.tail_nil] at hPI
    have hEqPI : P1 ++ (notReg (b0 :: b1 :: bs) ++ ([.CCX ci b0 c0] ++
        addGidney [] (b1 :: bs) cs (some c0) (some co) ++ [.measureX c0 [] [.CZ ci b0], .CX ci b0]) ++
        notReg (b0 :: b1 :: bs)) ++ C =
        (P1 ++ notReg (b0 :: b1 :: bs)) ++ [.CCX ci b0 c0] ++
        addGidney [] (b1 :: bs) cs (some c0) (some co) ++ [.measureX c0 [] [.CZ ci b0]] ++
        ([.CX ci b0] ++ notReg (b0 :: b1 :: bs) ++ C) := by
      simp only [List.append_assoc, List.cons_append, List.nil_append]
    rw [hEqPI] at hPI
    have hci_c0 : ci ≠ c0 := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
    have hb0_c0 : b0 ≠ c0 := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
    have htn_ci : targetNot ci (addGidney [] (b1 :: bs) cs (some c0) (some co)) :=
      targetNot_addGidney ci [] (b1 :: bs) cs (some c0) (some co) (by simp)
        (not_mem_of_nodup_count_two hnd (a := [ci]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp))
        (not_mem_of_nodup_count_two hnd (a := [ci]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp))
        (by simp only [optL_some, W4_Toom4_Square.optL_some, List.mem_singleton]; exact ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega))
    have htn_b0 : targetNot b0 (addGidney [] (b1 :: bs) cs (some c0) (some co)) :=
      targetNot_addGidney b0 [] (b1 :: bs) cs (some c0) (some co) (by simp)
        (not_mem_of_nodup_count_two hnd (a := [b0]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp))
        (not_mem_of_nodup_count_two hnd (a := [b0]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp))
        (by simp only [optL_some, W4_Toom4_Square.optL_some, List.mem_singleton]; exact ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega))
    have htn_c0 : targetNot c0 (addGidney [] (b1 :: bs) cs (some c0) (some co)) :=
      targetNot_addGidney c0 [] (b1 :: bs) cs (some c0) (some co) (by simp)
        (not_mem_of_nodup_count_two hnd (a := [c0]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp))
        (not_mem_of_nodup_count_two hnd (a := [c0]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp))
        (by simp only [optL_some, W4_Toom4_Square.optL_some, List.mem_singleton]; exact ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega))
    have htnNR : targetNot c0 (notReg (b0 :: b1 :: bs)) :=
      targetNot_notReg c0 (b0 :: b1 :: bs)
        (not_mem_of_nodup_count_two hnd (a := [c0]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp))
    have hz := zero_of_phase_inv_ccx_cz (P1 ++ notReg (b0 :: b1 :: bs)) _ _ ci b0 c0 s hci_c0 hb0_c0 htn_ci htn_b0 htn_c0 hPI
    intro m1
    let n1 := measurementCount P1
    let m1p := (m1 ++ List.replicate n1 false).take n1
    have hm1p_len : m1p.length = n1 := by simp [m1p]
    have h0 := hz (m1p ++ [])
    rw [run_append, List.take_left' hm1p_len, List.drop_left' hm1p_len,
        show run P1 m1p s = run P1 m1 s by
          rw [show m1p = (m1 ++ List.replicate n1 false).take (measurementCount P1) from rfl, run_take, run_pad_false],
        run_preserves_of_targetNot htnNR] at h0
    exact h0

private theorem andChainFlat_zero_ts0 (P1 C : Program) (bits : List Wire) (target t0 : Wire) (pRest : Pool) (s : State)
    (hbits : 3 ≤ bits.length) (hcap : bits.length - 2 ≤ (t0 :: pRest).length)
    (hnd : (bits ++ [target] ++ (t0 :: pRest)).Nodup)
    (hPI : PhaseIndep (P1 ++ (andChainFlat bits target (t0 :: pRest)).1 ++ C) s) :
    ∀ m1, (run P1 m1 s).basis t0 = false := by
  rcases bits with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, bs⟩⟩⟩
  · simp at hbits
  · simp at hbits
  · simp at hbits
  · dsimp only [andChainFlat, alloc] at hPI
    have htk : (t0 :: pRest).take ((b0 :: b1 :: b2 :: bs).length - 2) = t0 :: pRest.take (bs.length) := by
      simp only [List.length_cons, Nat.add_sub_cancel]; rfl
    rw [htk] at hPI
    unfold andChainFlatAux at hPI
    have hEqPI : P1 ++ ([.CCX b0 b1 t0] ++ andChainFlatAux t0 (b2 :: bs) (pRest.take bs.length) target ++
        [.measureX t0 [] [.CZ b0 b1]]) ++ C =
        P1 ++ [.CCX b0 b1 t0] ++ andChainFlatAux t0 (b2 :: bs) (pRest.take bs.length) target ++
        [.measureX t0 [] [.CZ b0 b1]] ++ C := by simp only [List.append_assoc]
    rw [hEqPI] at hPI
    have hb0_t0 : b0 ≠ t0 := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
    have hb1_t0 : b1 ≠ t0 := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
    have hb0_tg : b0 ≠ target := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
    have hb1_tg : b1 ≠ target := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
    have ht0_tg : t0 ≠ target := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
    have hb0_p : b0 ∉ pRest.take bs.length := fun h =>
      not_mem_of_nodup_count_two hnd (a := [b0]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp) (List.mem_of_mem_take h)
    have hb1_p : b1 ∉ pRest.take bs.length := fun h =>
      not_mem_of_nodup_count_two hnd (a := [b1]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp) (List.mem_of_mem_take h)
    have ht0_p : t0 ∉ pRest.take bs.length := fun h =>
      not_mem_of_nodup_count_two hnd (a := [t0]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp) (List.mem_of_mem_take h)
    exact zero_of_phase_inv_ccx_cz P1 _ C b0 b1 t0 s hb0_t0 hb1_t0
      (targetNot_andChainFlatAux b0 t0 _ _ target hb0_tg hb0_p)
      (targetNot_andChainFlatAux b1 t0 _ _ target hb1_tg hb1_p)
      (targetNot_andChainFlatAux t0 t0 _ _ target ht0_tg ht0_p) hPI

private theorem andChainFlat_zero_ts1 (P1 C : Program) (bits : List Wire) (target t0 t1 : Wire) (pRest : Pool) (s : State)
    (hbits : 4 ≤ bits.length) (hcap : bits.length - 2 ≤ (t0 :: t1 :: pRest).length)
    (hnd : (bits ++ [target] ++ (t0 :: t1 :: pRest)).Nodup)
    (hPI : PhaseIndep (P1 ++ (andChainFlat bits target (t0 :: t1 :: pRest)).1 ++ C) s) :
    ∀ m1, (run P1 m1 s).basis t1 = false := by
  rcases bits with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, bs⟩⟩⟩⟩
  · simp at hbits
  · simp at hbits
  · simp at hbits
  · simp at hbits
  · dsimp only [andChainFlat, alloc] at hPI
    have htk : (t0 :: t1 :: pRest).take ((b0 :: b1 :: b2 :: b3 :: bs).length - 2) = t0 :: t1 :: pRest.take bs.length := by
      simp only [List.length_cons, Nat.add_sub_cancel]; rfl
    rw [htk] at hPI
    unfold andChainFlatAux at hPI
    unfold andChainFlatAux at hPI
    have hEqPI : P1 ++ ([.CCX b0 b1 t0] ++ ([.CCX t0 b2 t1] ++
        andChainFlatAux t1 (b3 :: bs) (pRest.take bs.length) target ++ [.measureX t1 [] [.CZ t0 b2]]) ++
        [.measureX t0 [] [.CZ b0 b1]]) ++ C =
        (P1 ++ [.CCX b0 b1 t0]) ++ [.CCX t0 b2 t1] ++
        andChainFlatAux t1 (b3 :: bs) (pRest.take bs.length) target ++ [.measureX t1 [] [.CZ t0 b2]] ++
        ([.measureX t0 [] [.CZ b0 b1]] ++ C) := by simp only [List.append_assoc]
    rw [hEqPI] at hPI
    have ht0_t1 : t0 ≠ t1 := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
    have hb2_t1 : b2 ≠ t1 := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
    have ht0_tg : t0 ≠ target := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
    have hb2_tg : b2 ≠ target := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
    have ht1_tg : t1 ≠ target := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
    have ht0_p : t0 ∉ pRest.take bs.length := fun h =>
      not_mem_of_nodup_count_two hnd (a := [t0]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp) (List.mem_of_mem_take h)
    have hb2_p : b2 ∉ pRest.take bs.length := fun h =>
      not_mem_of_nodup_count_two hnd (a := [b2]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp) (List.mem_of_mem_take h)
    have ht1_p : t1 ∉ pRest.take bs.length := fun h =>
      not_mem_of_nodup_count_two hnd (a := [t1]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp) (List.mem_of_mem_take h)
    have hz := zero_of_phase_inv_ccx_cz (P1 ++ [.CCX b0 b1 t0]) _ _ t0 b2 t1 s ht0_t1 hb2_t1
      (targetNot_andChainFlatAux t0 t1 _ _ target ht0_tg ht0_p)
      (targetNot_andChainFlatAux b2 t1 _ _ target hb2_tg hb2_p)
      (targetNot_andChainFlatAux t1 t1 _ _ target ht1_tg ht1_p) hPI
    intro m1
    let n1 := measurementCount P1
    let m1p := (m1 ++ List.replicate n1 false).take n1
    have hm1p_len : m1p.length = n1 := by simp [m1p]
    have h0 := hz (m1p ++ [])
    rw [run_append, List.take_left' hm1p_len, List.drop_left' hm1p_len,
        show run P1 m1p s = run P1 m1 s by
          rw [show m1p = (m1 ++ List.replicate n1 false).take (measurementCount P1) from rfl, run_take, run_pad_false],
        run_preserves_of_targetNot (fun i hi => by simp at hi; subst hi; exact ht0_t1)] at h0
    exact h0

private theorem andChainFlat_perm (bits : List Wire) (target : Wire) (pool : Pool) :
    List.Perm (andChainFlat bits target pool).2 pool := by
  cases bits with
  | nil => exact List.Perm.refl _
  | cons b0 rest =>
    cases rest with
    | nil => exact List.Perm.refl _
    | cons b1 rest' =>
      dsimp only [andChainFlat, alloc, release]
      exact (List.perm_append_comm.trans (List.perm_append_comm.trans (List.Perm.append_right _ (List.reverse_perm _)))).trans
        (by rw [List.take_append_drop])

private theorem andChainUnblocksLoop_perm (blks : List (List Wire × Wire)) (pool : Pool) :
    List.Perm (andChainUnblocksLoop blks pool).2 (blks.map Prod.snd ++ pool) := by
  induction blks generalizing pool with
  | nil => exact List.Perm.refl _
  | cons bk rest ih =>
    obtain ⟨blk, outW⟩ := bk
    dsimp only [andChainUnblocksLoop, List.map_cons]
    have h1 := ih (release1 outW (andChainFlat blk outW pool).2)
    have h2 : List.Perm (release1 outW (andChainFlat blk outW pool).2) (outW :: pool) :=
      (andChainFlat_perm blk outW pool).cons outW
    have h3 : List.Perm (rest.map Prod.snd ++ (outW :: pool)) (outW :: (rest.map Prod.snd ++ pool)) :=
      List.perm_middle
    exact (h1.trans (h2.append_left _)).trans h3

private theorem andChainUnblocksLoop0T_runSub
    (Wlo : List Wire) (loGe : Wire) (blks : List (List Wire × Wire)) (pool : Pool) (s : State)
    (hW : Wlo.length = 256)
    (hfits : andChainUnblocksFits (blks.map fun p => p.1.length) pool.length = true)
    (hpool31 : 31 ≤ pool.length + blks.length)
    (hnd : (loGe :: (Wlo ++ blks.map Prod.snd ++ pool)).Nodup)
    (hsub : ∀ p ∈ blks, p.1.Nodup ∧ ∀ w ∈ p.1, w = loGe ∨ w ∈ Wlo)
    (hPI : PhaseIndep ((andChainUnblocksLoop blks pool).1 ++
        (toggleLoGeBody Wlo loGe (andChainUnblocksLoop blks pool).2).1 ++ [.CX ((Wlo.drop 32).headD 0) loGe]) s) :
    RunSub (andChainUnblocksLoop0T blks pool).1 (andChainUnblocksLoop blks pool).1 s := by
  induction blks generalizing pool s with
  | nil => exact RunSub.refl [] s
  | cons bk rest ih =>
    obtain ⟨blk, outW⟩ := bk
    simp only [List.map_cons, andChainUnblocksFits, Bool.and_eq_true, decide_eq_true_eq] at hfits
    obtain ⟨⟨hblk3, hblkCap⟩, hrestFits⟩ := hfits
    dsimp only [andChainUnblocksLoop0T, andChainUnblocksLoop] at hPI ⊢
    rw [andChainFlat0T_snd]
    have hp1_perm : List.Perm (andChainFlat blk outW pool).2 pool := andChainFlat_perm blk outW pool
    have hp1_len : (andChainFlat blk outW pool).2.length = pool.length := hp1_perm.length_eq
    have hblk_nd_sub := hsub (blk, outW) (by simp)
    have hnd_blk : (blk ++ [outW] ++ pool).Nodup := by
      have hsubL : ∀ w ∈ blk, w ∈ loGe :: Wlo := fun w hw => by
        rcases hblk_nd_sub.2 w hw with rfl | h
        · simp
        · simp [h]
      exact nodup_of_count_le hnd (fun w => by
        have hc := count_le_of_nodup_subset hblk_nd_sub.1 hsubL w
        simp only [List.count_append, List.map_cons, count_cons_eq, List.count_nil] at hc ⊢; omega)
    have hPI_split : PhaseIndep ((andChainFlat blk outW pool).1 ++
        ((andChainUnblocksLoop rest (release1 outW (andChainFlat blk outW pool).2)).1 ++
          (toggleLoGeBody Wlo loGe (andChainUnblocksLoop rest (release1 outW (andChainFlat blk outW pool).2)).2).1 ++
          [.CX ((Wlo.drop 32).headD 0) loGe])) s := by
      simpa only [List.append_assoc] using hPI
    have hz_outW : ∀ m1, (run (andChainFlat blk outW pool).1 m1 s).basis outW = false := by
      cases rest with
      | nil =>
        dsimp only [andChainUnblocksLoop, List.nil_append, release1] at hPI_split
        have hnd_tl : (loGe :: (Wlo ++ (outW :: (andChainFlat blk outW pool).2))).Nodup := by
          have hp : List.Perm (loGe :: (Wlo ++ (outW :: (andChainFlat blk outW pool).2)))
              (loGe :: (Wlo ++ [outW] ++ pool)) := by
            simpa only [List.append_assoc, List.singleton_append] using ((hp1_perm.cons outW).append_left Wlo).cons loGe
          exact hp.nodup_iff.mpr hnd
        exact toggleLoGeBody_zero_c10 (andChainFlat blk outW pool).1 [.CX ((Wlo.drop 32).headD 0) loGe]
          Wlo loGe outW (andChainFlat blk outW pool).2 s hW (by simp at hpool31; omega) hnd_tl
          (by simpa only [List.append_assoc] using hPI_split)
      | cons bk2 rest2 =>
        obtain ⟨blk2, outW2⟩ := bk2
        simp only [List.map_cons, andChainUnblocksFits, Bool.and_eq_true, decide_eq_true_eq] at hrestFits
        dsimp only [andChainUnblocksLoop, release1] at hPI_split
        have hblk2_ns := hsub (blk2, outW2) (by simp)
        have hnd_b2 : (blk2 ++ [outW2] ++ (outW :: (andChainFlat blk outW pool).2)).Nodup := by
          have hp : List.Perm (loGe :: (Wlo ++ (outW :: outW2 :: rest2.map Prod.snd) ++ (andChainFlat blk outW pool).2))
              (loGe :: (Wlo ++ (outW :: outW2 :: rest2.map Prod.snd) ++ pool)) :=
            (hp1_perm.append_left _).cons loGe
          have hnd' := hp.nodup_iff.mpr (by simpa only [List.map_cons] using hnd)
          have hsubL : ∀ w ∈ blk2, w ∈ loGe :: Wlo := fun w hw => by
            rcases hblk2_ns.2 w hw with rfl | h
            · simp
            · simp [h]
          exact nodup_of_count_le hnd' (fun w => by
            have hc := count_le_of_nodup_subset hblk2_ns.1 hsubL w
            simp only [List.count_append, count_cons_eq, List.count_nil] at hc ⊢; omega)
        exact andChainFlat_zero_ts0 (andChainFlat blk outW pool).1 _ blk2 outW2 outW (andChainFlat blk outW pool).2 s
          hrestFits.1.1 (by simp [hp1_len]; omega) hnd_b2
          (by simpa only [List.append_assoc] using hPI_split)
    apply RunSub.append (andChainFlat0T_runSub blk outW pool hnd_blk hblkCap s hz_outW)
    intro m1
    apply ih (release1 outW (andChainFlat blk outW pool).2) (run (andChainFlat blk outW pool).1 m1 s)
      (by simp [release1, hp1_len]; exact hrestFits)
      (by simp [release1, hp1_len] at hpool31 ⊢; omega)
      (by
        have hp : List.Perm (loGe :: (Wlo ++ rest.map Prod.snd ++ (outW :: (andChainFlat blk outW pool).2)))
            (loGe :: (Wlo ++ (outW :: rest.map Prod.snd) ++ pool)) := by
          have h1 : List.Perm (rest.map Prod.snd ++ (outW :: (andChainFlat blk outW pool).2))
              (outW :: (rest.map Prod.snd ++ (andChainFlat blk outW pool).2)) := List.perm_middle
          have h2 : List.Perm (outW :: (rest.map Prod.snd ++ (andChainFlat blk outW pool).2))
              ((outW :: rest.map Prod.snd) ++ pool) := (hp1_perm.append_left _).cons outW
          simpa only [List.append_assoc] using ((h1.trans h2).append_left Wlo).cons loGe
        exact hp.nodup_iff.mpr hnd)
      (fun p hp => hsub p (by simp [hp]))
      (hPI_split.drop_left m1)

theorem fusedBhiNormRev0T_runSub (Wlo : List Wire) (bHi : Wire) (st : FusedNormState) (pool : Pool)
    (hW : Wlo.length = 256)
    (hnd : (bHi :: (Wlo ++ fusedNormStWires st ++ pool)).Nodup)
    (hStSub : match st.stHi with
      | .oneLvl blocks newCur =>
          newCur.Nodup ∧ (∀ w ∈ newCur, w = st.loGe ∨ w ∈ Wlo ∨ w ∈ blocks.map Prod.snd) ∧
          (∀ p ∈ blocks, p.1.Nodup ∧ ∀ w ∈ p.1, w = st.loGe ∨ w ∈ Wlo)
      | _ => True)
    (s : State)
    (hPI : PhaseIndep (fusedBhiNormRev Wlo bHi st pool).1 s)
    (hOut0 : ∀ m, AllZero (fusedBhiNormRev Wlo bHi st pool).2 (run (fusedBhiNormRev Wlo bHi st pool).1 m s).basis) :
    RunSub (fusedBhiNormRev0T Wlo bHi st pool).1 (fusedBhiNormRev Wlo bHi st pool).1 s := by
  unfold fusedBhiNormRev0T
  split_ifs with hok
  · cases hst : st.stHi with
    | flat _ => simp [hst, andChainStateShape, fused0TOk] at hok
    | clean _ => simp [hst, andChainStateShape, fused0TOk] at hok
    | oneLvl blocks newCur =>
      simp only [hst, andChainStateShape, fused0TOk, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨hav22, hcur4⟩, hcurCap⟩, hblksFits⟩, h31⟩ := hok
      rw [hst] at hStSub; obtain ⟨hcnd, hcsub, hbsub⟩ := hStSub
      have hndB : (bHi :: (Wlo ++ [st.f, st.loGe, st.c32, st.c10, st.kc] ++ blocks.map Prod.snd ++ pool)).Nodup := by
        simpa only [fusedNormStWires, hst, andChainStateWires, List.append_assoc] using hnd
      unfold fusedBhiNormRev at hPI hOut0 ⊢
      dsimp only at hPI hOut0 ⊢
      rw [hst] at hPI hOut0 ⊢
      dsimp only [alloc, andChainKbankRev0T, andChainKbankRev] at hPI hOut0 ⊢
      set w32 := (Wlo.drop 32).headD 0
      obtain ⟨c32b, p0a, ha0a⟩ : ∃ c p, alloc1 pool = (c, p) := ⟨_, _, rfl⟩
      have hperm0a := alloc1_perm pool (by omega)
      rw [ha0a] at hperm0a ⊢ hPI hOut0; dsimp only at hperm0a ⊢ hPI hOut0
      set cs15 := p0a.take 15; set p0b := p0a.drop 15; set p0c := release cs15 p0b
      set cs16 := p0c.take 16; set p0d := p0c.drop 16; set p0e := release cs16 p0d
      set p1 := release1 st.kc (release1 c32b p0e)
      have hperm0e : List.Perm p0e p0a :=
        ((release_perm cs16 p0d).2.trans (by rw [List.take_append_drop])).trans
          ((release_perm cs15 p0b).2.trans (by rw [List.take_append_drop]))
      have hp1_perm : List.Perm p1 (st.kc :: pool) := ((hperm0e.cons c32b).trans hperm0a.2).cons st.kc
      have hp1_len : p1.length = pool.length + 1 := by rw [hp1_perm.length_eq]; simp
      set cs21 := p1.take 21; set p1a := p1.drop 21; set p1b := release cs21 p1a
      set cs9 := p1b.take 9; set p1c := p1b.drop 9; set p1d := release cs9 p1c
      set p2 := release1 st.c32 (release1 st.c10 p1d)
      have hperm1d : List.Perm p1d p1 :=
        ((release_perm cs9 p1c).2.trans (by rw [List.take_append_drop])).trans
          ((release_perm cs21 p1a).2.trans (by rw [List.take_append_drop]))
      have hp2_perm : List.Perm p2 (st.c32 :: st.c10 :: st.kc :: pool) :=
        ((hperm1d.trans hp1_perm).cons st.c10).cons st.c32
      have hp2_len : p2.length = pool.length + 3 := by rw [hp2_perm.length_eq]; simp
      have hcs21_head : cs21 = st.kc :: (release1 c32b p0e).take 20 := rfl
      set pHi1 := andChainFlat newCur st.f p2
      set pHi2 := andChainUnblocksLoop blocks.reverse pHi1.2
      set pLo := toggleLoGeBody Wlo st.loGe pHi2.2
      have hpHi1_perm : List.Perm pHi1.2 p2 := andChainFlat_perm newCur st.f p2
      have hpHi2_perm : List.Perm pHi2.2 (blocks.reverse.map Prod.snd ++ pHi1.2) := andChainUnblocksLoop_perm blocks.reverse pHi1.2
      have hp3_perm : List.Perm pHi2.2 (blocks.map Prod.snd ++ (st.c32 :: st.c10 :: st.kc :: pool)) :=
        hpHi2_perm.trans (((List.reverse_perm blocks).map Prod.snd).append (hpHi1_perm.trans hp2_perm))
      have hp3_len : pHi2.2.length = pool.length + 3 + blocks.length := by
        rw [hp3_perm.length_eq]; simp; omega
      have hS17 : (slice Wlo 32 49).length = 17 := slice_length_of_le Wlo 32 49 (by omega)
      have hS22 : (slice Wlo 10 32).length = 22 := slice_length_of_le Wlo 10 32 (by omega)
      have hS10 : (slice Wlo 0 10).length = 10 := slice_length_of_le Wlo 0 10 (by omega)
      have hcs16_len : cs16.length = 16 := by
        have h0c : p0c.length = p0a.length := ((release_perm cs15 p0b).2.trans (by rw [List.take_append_drop])).length_eq
        simp [cs16, h0c, hperm0a.1]; omega
      have hcs21_len : cs21.length = 21 := by simp [cs21, hp1_len]; omega
      have hcs9_len : cs9.length = 9 := by
        have h1b : p1b.length = p1.length := ((release_perm cs21 p1a).2.trans (by rw [List.take_append_drop])).length_eq
        simp [cs9, h1b, hp1_len]; omega
      -- Helper nodup views
      have hnd_p0e : (bHi :: (Wlo ++ [st.f, st.loGe, st.c32, st.c10, st.kc] ++ blocks.map Prod.snd ++ (c32b :: p0e))).Nodup :=
        (((hperm0e.cons c32b).trans hperm0a.2).append_left _ |>.cons bHi).nodup_iff.mpr hndB
      have hnd_p1 : (bHi :: (Wlo ++ [st.f, st.loGe, st.c32, st.c10] ++ blocks.map Prod.snd ++ p1)).Nodup := by
        have hp : List.Perm (bHi :: (Wlo ++ [st.f, st.loGe, st.c32, st.c10] ++ blocks.map Prod.snd ++ p1))
            (bHi :: (Wlo ++ [st.f, st.loGe, st.c32, st.c10, st.kc] ++ blocks.map Prod.snd ++ pool)) := by
          refine List.Perm.cons bHi (List.perm_iff_count.mpr fun w => ?_)
          have h := hp1_perm.count_eq (a := w)
          simp only [List.count_append, count_cons_eq, List.count_nil] at h ⊢; omega
        exact hp.nodup_iff.mpr hndB
      have hnd_p1d : (bHi :: (Wlo ++ [st.f, st.loGe, st.c32, st.c10] ++ blocks.map Prod.snd ++ p1d)).Nodup :=
        ((hperm1d.append_left _).cons bHi).nodup_iff.mpr hnd_p1
      have hnd_p2 : (bHi :: (Wlo ++ [st.f, st.loGe] ++ blocks.map Prod.snd ++ p2)).Nodup := by
        have hp : List.Perm (bHi :: (Wlo ++ [st.f, st.loGe] ++ blocks.map Prod.snd ++ p2))
            (bHi :: (Wlo ++ [st.f, st.loGe, st.c32, st.c10, st.kc] ++ blocks.map Prod.snd ++ pool)) := by
          refine List.Perm.cons bHi (List.perm_iff_count.mpr fun w => ?_)
          have h := hp2_perm.count_eq (a := w)
          simp only [List.count_append, count_cons_eq, List.count_nil] at h ⊢; omega
        exact hp.nodup_iff.mpr hndB
      have hnd_p3 : (bHi :: (Wlo ++ [st.f, st.loGe] ++ pHi2.2)).Nodup := by
        have hp : List.Perm (bHi :: (Wlo ++ [st.f, st.loGe] ++ pHi2.2))
            (bHi :: (Wlo ++ [st.f, st.loGe, st.c32, st.c10, st.kc] ++ blocks.map Prod.snd ++ pool)) := by
          refine List.Perm.cons bHi (List.perm_iff_count.mpr fun w => ?_)
          have h := hp3_perm.count_eq (a := w)
          simp only [List.count_append, count_cons_eq, List.count_nil] at h ⊢; omega
        exact hp.nodup_iff.mpr hndB
      -- Step-by-step RunSub decomposition matching fusedBhiNormRev!
      set pHiPre : Program := [.CCX bHi st.c32 c32b] ++ subGidney [] (slice Wlo 49 65) cs15 (some st.kc) none
      set pHiPost : Program := [.CX c32b st.c32, .CX st.c32 w32, .CX c32b st.c32, .measureX c32b [] [.CZ bHi st.c32]]
      set pMid2 : Program := pHiPost ++ [.CX bHi st.f]
      set pAddTop : Program := [.CX st.f w32] ++ fanOut st.f (slice Wlo 33 256)
      set pMid5 : Program := [.CX bHi st.f] ++ pAddTop
      have hEqOrig : (([.CCX bHi st.c32 c32b] ++
          (subGidney [] (slice Wlo 49 65) cs15 (some st.kc) none ++
            subGidney [bHi] (slice Wlo 32 49) cs16 (some c32b) (some st.kc)) ++ pHiPost) ++
          ([.CX bHi st.f] ++ (subGidney [] (slice Wlo 10 32) cs21 (some st.c10) (some st.c32) ++
            subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10)) ++ [.CX bHi st.f]) ++
          pAddTop ++ (pHi1.1 ++ pHi2.1) ++ pLo.1 ++ [.CX w32 st.loGe]) =
          pHiPre ++ (subGidney [bHi] (slice Wlo 32 49) cs16 (some c32b) (some st.kc) ++
            (pMid2 ++ (subGidney [] (slice Wlo 10 32) cs21 (some st.c10) (some st.c32) ++
              (subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10) ++
                (pMid5 ++ (pHi1.1 ++ (pHi2.1 ++ (pLo.1 ++ [.CX w32 st.loGe])))))))) := by
        simp only [pHiPre, pMid2, pMid5, List.append_assoc]
      have hEqNew : (([.CCX bHi st.c32 c32b] ++
          (subGidney [] (slice Wlo 49 65) cs15 (some st.kc) none ++
            subGidneyCout0T [bHi] (slice Wlo 32 49) cs16 (some c32b) st.kc) ++
          [.CX c32b st.c32, .CX st.c32 w32, .CX c32b st.c32, .measureX c32b [] [.CZ bHi st.c32]]) ++
          ([.CX bHi st.f] ++ (subGidneyCout0T [] (slice Wlo 10 32) cs21 (some st.c10) st.c32 ++
            subFlagConstKCout0T st.f 977 (slice Wlo 0 10) cs9 st.c10) ++ [.CX bHi st.f]) ++
          ([.CX st.f w32] ++ fanOut st.f (slice Wlo 33 256)) ++
          ((andChainFlat0T newCur st.f p2).1 ++ (andChainUnblocksLoop0T blocks.reverse (andChainFlat0T newCur st.f p2).2).1) ++
          [.CX w32 st.loGe] ++ (toggleLoGeBody0T Wlo st.loGe (andChainUnblocksLoop0T blocks.reverse (andChainFlat0T newCur st.f p2).2).2).1) =
          pHiPre ++ (subGidneyCout0T [bHi] (slice Wlo 32 49) cs16 (some c32b) st.kc ++
            (pMid2 ++ (subGidneyCout0T [] (slice Wlo 10 32) cs21 (some st.c10) st.c32 ++
              (subFlagConstKCout0T st.f 977 (slice Wlo 0 10) cs9 st.c10 ++
                (pMid5 ++ ((andChainFlat0T newCur st.f p2).1 ++
                  ((andChainUnblocksLoop0T blocks.reverse pHi1.2).1 ++
                    ([.CX w32 st.loGe] ++ (toggleLoGeBody0T Wlo st.loGe pHi2.2).1)))))))) := by
        rw [andChainFlat0T_snd, andChainUnblocksLoop0T_snd]
        simp only [pHiPre, pMid2, pMid5, pHiPost, pAddTop, pHi1, pHi2, List.append_assoc]
      rw [hEqNew, hEqOrig]
      rw [hEqOrig] at hPI hOut0
      set tail1 := subGidney [bHi] (slice Wlo 32 49) cs16 (some c32b) (some st.kc) ++
        (pMid2 ++ (subGidney [] (slice Wlo 10 32) cs21 (some st.c10) (some st.c32) ++
          (subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10) ++
            (pMid5 ++ (pHi1.1 ++ (pHi2.1 ++ (pLo.1 ++ [.CX w32 st.loGe])))))))
      set tail2 := pMid2 ++ (subGidney [] (slice Wlo 10 32) cs21 (some st.c10) (some st.c32) ++
        (subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10) ++
          (pMid5 ++ (pHi1.1 ++ (pHi2.1 ++ (pLo.1 ++ [.CX w32 st.loGe]))))))
      set tail3 := subGidney [] (slice Wlo 10 32) cs21 (some st.c10) (some st.c32) ++
        (subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10) ++
          (pMid5 ++ (pHi1.1 ++ (pHi2.1 ++ (pLo.1 ++ [.CX w32 st.loGe])))))
      set tail4 := subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10) ++
        (pMid5 ++ (pHi1.1 ++ (pHi2.1 ++ (pLo.1 ++ [.CX w32 st.loGe]))))
      set tail5 := pMid5 ++ (pHi1.1 ++ (pHi2.1 ++ (pLo.1 ++ [.CX w32 st.loGe])))
      set tail6 := pHi1.1 ++ (pHi2.1 ++ (pLo.1 ++ [.CX w32 st.loGe]))
      set tail7 := pHi2.1 ++ (pLo.1 ++ [.CX w32 st.loGe])
      set tail8 := pLo.1 ++ [.CX w32 st.loGe]
      -- Piece 0: pHiPre (refl)
      apply RunSub.append (RunSub.refl pHiPre s)
      intro mPre
      have hPI1 : PhaseIndep tail1 (run pHiPre mPre s) := hPI.drop_left mPre
      have hOut1 : ∀ m, AllZero (release [st.f, st.loGe] pLo.2) (run tail1 m (run pHiPre mPre s)).basis := by
        intro m
        let n0 := measurementCount pHiPre
        let m0p := (mPre ++ List.replicate n0 false).take n0
        have hm0p : m0p.length = n0 := by simp [m0p]
        have h := hOut0 (m0p ++ m)
        rw [run_append, List.take_left' hm0p, List.drop_left' hm0p,
            show run pHiPre m0p s = run pHiPre mPre s by
              rw [show m0p = (mPre ++ List.replicate n0 false).take (measurementCount pHiPre) from rfl, run_take, run_pad_false]] at h
        exact h
      set s1 := run pHiPre mPre s
      -- Piece 1: pHiAR (`subGidney` -> `subGidneyCout0T` on `st.kc`)
      have hkc_tn_post : targetNot st.kc pMid2 := by
        have h1 : st.c32 ≠ st.kc := ne_of_nodup_count hndB (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have h2 : c32b ≠ st.kc := ne_of_nodup_count hnd_p0e (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have h3 : w32 ≠ st.kc := ne_of_nodup_count hndB (fun w => by
          have hw := count_drop_headD_le (l := Wlo) (k := 32) (by omega) w
          change [w32].count w ≤ Wlo.count w at hw
          simp [List.count_append, count_cons_eq] at hw ⊢; omega)
        have h4 : st.f ≠ st.kc := ne_of_nodup_count hndB (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        intro i hi; simp only [pMid2, pHiPost, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with (rfl | rfl | rfl | rfl) | rfl <;> assumption
      have hnd_hiAR : ([bHi] ++ slice Wlo 32 49 ++ cs16 ++ optL (some c32b) ++ [st.kc]).Nodup :=
        nodup_of_count_le hnd_p0e (fun w => by
          have h1 := count_slice_le Wlo 32 49 w
          have h2 : cs16.count w ≤ p0e.count w := by
            have hp := ((release_perm cs16 p0d).2).count_eq (a := w)
            change p0e.count w = (cs16 ++ p0d).count w at hp
            rw [List.count_append] at hp; omega
          simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil]; omega)
      have hz_kc : ∀ m, (run (subGidney [bHi] (slice Wlo 32 49) cs16 (some c32b) (some st.kc)) m s1).basis st.kc = false := by
        have hnd_lo22 : (slice Wlo 10 32 ++ (st.kc :: (release1 c32b p0e).take 20) ++ [st.c10, st.c32]).Nodup :=
          nodup_of_count_le hnd_p1 (fun w => by
            have h1 := count_slice_le Wlo 10 32 w
            have h2 : (st.kc :: (release1 c32b p0e).take 20).count w ≤ p1.count w := by
              rw [← hcs21_head]; exact count_take_le p1 21 w
            simp only [List.count_append, count_cons_eq, List.count_nil] at h2 ⊢; omega)
        have hz_pre := subGidney_zero_c0
          (subGidney [bHi] (slice Wlo 32 49) cs16 (some c32b) (some st.kc) ++ pMid2) _
          (slice Wlo 10 32) st.kc ((release1 c32b p0e).take 20) st.c10 st.c32 s1 (by omega) hnd_lo22
          (by rw [← hcs21_head]; simpa only [tail1, List.append_assoc] using hPI1)
        intro m
        let n1 := measurementCount (subGidney [bHi] (slice Wlo 32 49) cs16 (some c32b) (some st.kc))
        let m1p := (m ++ List.replicate n1 false).take n1
        have hm1p : m1p.length = n1 := by simp [m1p]
        have h0 := hz_pre (m1p ++ [])
        rw [run_append, List.take_left' hm1p, List.drop_left' hm1p,
            show run (subGidney [bHi] (slice Wlo 32 49) cs16 (some c32b) (some st.kc)) m1p s1 =
              run (subGidney [bHi] (slice Wlo 32 49) cs16 (some c32b) (some st.kc)) m s1 by
              rw [show m1p = (m ++ List.replicate n1 false).take _ from rfl, run_take, run_pad_false],
            run_preserves_of_targetNot hkc_tn_post] at h0
        exact h0
      apply RunSub.append (subGidneyCout0T_runSub [bHi] (slice Wlo 32 49) cs16 (some c32b) st.kc hnd_hiAR (by omega) s1 hz_kc)
      intro mHiAR
      have hPI2 : PhaseIndep tail2 (run (subGidney [bHi] (slice Wlo 32 49) cs16 (some c32b) (some st.kc)) mHiAR s1) :=
        hPI1.drop_left mHiAR
      have hOut2 : ∀ m, AllZero (release [st.f, st.loGe] pLo.2)
          (run tail2 m (run (subGidney [bHi] (slice Wlo 32 49) cs16 (some c32b) (some st.kc)) mHiAR s1)).basis := by
        intro m
        let n1 := measurementCount (subGidney [bHi] (slice Wlo 32 49) cs16 (some c32b) (some st.kc))
        let m1p := (mHiAR ++ List.replicate n1 false).take n1
        have hm1p : m1p.length = n1 := by simp [m1p]
        have h := hOut1 (m1p ++ m)
        rw [show tail1 = subGidney [bHi] (slice Wlo 32 49) cs16 (some c32b) (some st.kc) ++ tail2 from rfl,
            run_append, List.take_left' hm1p, List.drop_left' hm1p,
            show run (subGidney [bHi] (slice Wlo 32 49) cs16 (some c32b) (some st.kc)) m1p s1 =
              run (subGidney [bHi] (slice Wlo 32 49) cs16 (some c32b) (some st.kc)) mHiAR s1 by
              rw [show m1p = (mHiAR ++ List.replicate n1 false).take _ from rfl, run_take, run_pad_false]] at h
        exact h
      set s2 := run (subGidney [bHi] (slice Wlo 32 49) cs16 (some c32b) (some st.kc)) mHiAR s1
      -- Piece 2: pMid2 (refl)
      apply RunSub.append (RunSub.refl pMid2 s2)
      intro mPost
      have hPI3 : PhaseIndep tail3 (run pMid2 mPost s2) := hPI2.drop_left mPost
      have hOut3 : ∀ m, AllZero (release [st.f, st.loGe] pLo.2)
          (run tail3 m (run pMid2 mPost s2)).basis := by
        intro m
        let n1 := measurementCount pMid2
        let m1p := (mPost ++ List.replicate n1 false).take n1
        have hm1p : m1p.length = n1 := by simp [m1p]
        have h := hOut2 (m1p ++ m)
        rw [show tail2 = pMid2 ++ tail3 from rfl,
            run_append, List.take_left' hm1p, List.drop_left' hm1p,
            show run pMid2 m1p s2 = run pMid2 mPost s2 by
              rw [show m1p = (mPost ++ List.replicate n1 false).take _ from rfl, run_take, run_pad_false]] at h
        exact h
      set s3 := run pMid2 mPost s2
      -- Piece 3: pLo22R (`subGidney` -> `subGidneyCout0T` on `st.c32`)
      have hnd_nc_p2 : (newCur ++ [st.f] ++ p2).Nodup := by
        have hsubL : ∀ w ∈ newCur, w ∈ Wlo ++ [st.loGe] ++ blocks.map Prod.snd := fun w hw => by
          rcases hcsub w hw with rfl | h | h
          · simp
          · simp [h]
          · simp [h]
        exact nodup_of_count_le hnd_p2 (fun w => by
          have hc := count_le_of_nodup_subset hcnd hsubL w
          simp only [List.count_append, count_cons_eq, List.count_nil] at hc ⊢; omega)
      have hnd_lo22R : ([] ++ slice Wlo 10 32 ++ cs21 ++ optL (some st.c10) ++ [st.c32]).Nodup :=
        nodup_of_count_le hnd_p1 (fun w => by
          have h1 := count_slice_le Wlo 10 32 w; have h2 : cs21.count w ≤ p1.count w := count_take_le p1 21 w
          simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil]; omega)
      have hc32_tn_mid : targetNot st.c32 (subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10) ++ pMid5) := by
        have hf_ne : st.c32 ≠ st.f := ne_of_nodup_count hndB (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hW_not : st.c32 ∉ Wlo := not_mem_of_nodup_count_two hndB (a := [st.c32]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp)
        have hcs9_not : st.c32 ∉ cs9 := fun h =>
          not_mem_of_nodup_count_two hnd_p1d (a := [st.c32]) (b := p1d) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp)
            ((release_perm cs9 p1c).2.symm.subset (List.mem_append_left _ h))
        have hc10_ne : st.c32 ≠ st.c10 := ne_of_nodup_count hndB (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hw32_ne : w32 ≠ st.c32 := ne_of_nodup_count hndB (fun w => by
          have hw := count_drop_headD_le (l := Wlo) (k := 32) (by omega) w
          change [w32].count w ≤ Wlo.count w at hw
          simp [List.count_append, count_cons_eq] at hw ⊢; omega)
        apply targetNot_append
        · exact targetNot_subFlagConstK st.c32 st.f 977 (slice Wlo 0 10) cs9 (some st.c10) hf_ne
            (fun h => hW_not (mem_of_mem_slice h)) hcs9_not (by simp [optL_some, W4_Toom4_Square.optL_some, hc10_ne])
        · apply targetNot_append (fun i hi => by simp at hi; subst hi; exact hf_ne.symm)
          exact targetNot_append (fun i hi => by simp at hi; subst hi; exact hw32_ne)
            (targetNot_fanOut st.c32 st.f (slice Wlo 33 256) (fun h => hW_not (mem_of_mem_slice h)))
      have hz_c32 : ∀ m, (run (subGidney [] (slice Wlo 10 32) cs21 (some st.c10) (some st.c32)) m s3).basis st.c32 = false := by
        have hz_pre := andChainFlat_zero_ts0
          (subGidney [] (slice Wlo 10 32) cs21 (some st.c10) (some st.c32) ++
            (subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10) ++ pMid5)) _
          newCur st.f st.c32 (release1 st.c10 p1d) s3 (by omega) (by rw [← show p2 = st.c32 :: release1 st.c10 p1d from rfl, hp2_len]; omega)
          hnd_nc_p2 (by simpa only [tail3, List.append_assoc] using hPI3)
        intro m
        let n1 := measurementCount (subGidney [] (slice Wlo 10 32) cs21 (some st.c10) (some st.c32))
        let m1p := (m ++ List.replicate n1 false).take n1
        have hm1p : m1p.length = n1 := by simp [m1p]
        have h0 := hz_pre (m1p ++ [])
        rw [run_append, List.take_left' hm1p, List.drop_left' hm1p,
            show run (subGidney [] (slice Wlo 10 32) cs21 (some st.c10) (some st.c32)) m1p s3 =
              run (subGidney [] (slice Wlo 10 32) cs21 (some st.c10) (some st.c32)) m s3 by
              rw [show m1p = (m ++ List.replicate n1 false).take _ from rfl, run_take, run_pad_false],
            run_preserves_of_targetNot hc32_tn_mid] at h0
        exact h0
      apply RunSub.append (subGidneyCout0T_runSub [] (slice Wlo 10 32) cs21 (some st.c10) st.c32 hnd_lo22R (by omega) s3 hz_c32)
      intro mLo22
      have hPI4 : PhaseIndep tail4 (run (subGidney [] (slice Wlo 10 32) cs21 (some st.c10) (some st.c32)) mLo22 s3) :=
        hPI3.drop_left mLo22
      have hOut4 : ∀ m, AllZero (release [st.f, st.loGe] pLo.2)
          (run tail4 m (run (subGidney [] (slice Wlo 10 32) cs21 (some st.c10) (some st.c32)) mLo22 s3)).basis := by
        intro m
        let n1 := measurementCount (subGidney [] (slice Wlo 10 32) cs21 (some st.c10) (some st.c32))
        let m1p := (mLo22 ++ List.replicate n1 false).take n1
        have hm1p : m1p.length = n1 := by simp [m1p]
        have h := hOut3 (m1p ++ m)
        rw [show tail3 = subGidney [] (slice Wlo 10 32) cs21 (some st.c10) (some st.c32) ++ tail4 from rfl,
            run_append, List.take_left' hm1p, List.drop_left' hm1p,
            show run (subGidney [] (slice Wlo 10 32) cs21 (some st.c10) (some st.c32)) m1p s3 =
              run (subGidney [] (slice Wlo 10 32) cs21 (some st.c10) (some st.c32)) mLo22 s3 by
              rw [show m1p = (mLo22 ++ List.replicate n1 false).take _ from rfl, run_take, run_pad_false]] at h
        exact h
      set s4 := run (subGidney [] (slice Wlo 10 32) cs21 (some st.c10) (some st.c32)) mLo22 s3
      -- Piece 4: pLo10R (`subFlagConstK` -> `subFlagConstKCout0T` on `st.c10`)
      have hnd_lo10R : ([st.f] ++ slice Wlo 0 10 ++ cs9 ++ [st.c10]).Nodup :=
        nodup_of_count_le hnd_p1d (fun w => by
          have h1 := count_slice_le Wlo 0 10 w
          have h2 : cs9.count w ≤ p1d.count w := by
            have hp := ((release_perm cs9 p1c).2).count_eq (a := w)
            change p1d.count w = (cs9 ++ p1c).count w at hp
            rw [List.count_append] at hp; omega
          simp only [List.count_append, count_cons_eq, List.count_nil]; omega)
      have hc10_tn_mid : targetNot st.c10 pMid5 := by
        have hf_ne : st.c10 ≠ st.f := ne_of_nodup_count hndB (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hW_not : st.c10 ∉ Wlo := not_mem_of_nodup_count_two hndB (a := [st.c10]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp)
        have hw32_ne : w32 ≠ st.c10 := ne_of_nodup_count hndB (fun w => by
          have hw := count_drop_headD_le (l := Wlo) (k := 32) (by omega) w
          change [w32].count w ≤ Wlo.count w at hw
          simp [List.count_append, count_cons_eq] at hw ⊢; omega)
        exact targetNot_append (fun i hi => by simp at hi; subst hi; exact hf_ne.symm)
          (targetNot_append (fun i hi => by simp at hi; subst hi; exact hw32_ne)
            (targetNot_fanOut st.c10 st.f (slice Wlo 33 256) (fun h => hW_not (mem_of_mem_slice h))))
      have hz_c10 : ∀ m, (run (subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10)) m s4).basis st.c10 = false := by
        have hz_pre := andChainFlat_zero_ts1
          (subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10) ++ pMid5) _
          newCur st.f st.c32 st.c10 p1d s4 hcur4 (by rw [← show p2 = st.c32 :: st.c10 :: p1d from rfl, hp2_len]; omega)
          hnd_nc_p2 (by simpa only [tail4, List.append_assoc] using hPI4)
        intro m
        let n1 := measurementCount (subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10))
        let m1p := (m ++ List.replicate n1 false).take n1
        have hm1p : m1p.length = n1 := by simp [m1p]
        have h0 := hz_pre (m1p ++ [])
        rw [run_append, List.take_left' hm1p, List.drop_left' hm1p,
            show run (subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10)) m1p s4 =
              run (subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10)) m s4 by
              rw [show m1p = (m ++ List.replicate n1 false).take _ from rfl, run_take, run_pad_false],
            run_preserves_of_targetNot hc10_tn_mid] at h0
        exact h0
      apply RunSub.append (subFlagConstKCout0T_runSub st.f 977 (slice Wlo 0 10) cs9 st.c10 hnd_lo10R (by omega) s4 hz_c10)
      intro mLo10
      have hPI5 : PhaseIndep tail5 (run (subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10)) mLo10 s4) :=
        hPI4.drop_left mLo10
      have hOut5 : ∀ m, AllZero (release [st.f, st.loGe] pLo.2)
          (run tail5 m (run (subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10)) mLo10 s4)).basis := by
        intro m
        let n1 := measurementCount (subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10))
        let m1p := (mLo10 ++ List.replicate n1 false).take n1
        have hm1p : m1p.length = n1 := by simp [m1p]
        have h := hOut4 (m1p ++ m)
        rw [show tail4 = subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10) ++ tail5 from rfl,
            run_append, List.take_left' hm1p, List.drop_left' hm1p,
            show run (subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10)) m1p s4 =
              run (subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10)) mLo10 s4 by
              rw [show m1p = (mLo10 ++ List.replicate n1 false).take _ from rfl, run_take, run_pad_false]] at h
        exact h
      set s5 := run (subFlagConstK st.f 977 (slice Wlo 0 10) cs9 (some st.c10)) mLo10 s4
      -- Piece 5: `pMid5` (refl)
      apply RunSub.append (RunSub.refl pMid5 s5)
      intro mTop
      have hPI6 : PhaseIndep tail6 (run pMid5 mTop s5) := hPI5.drop_left mTop
      have hOut6 : ∀ m, AllZero (release [st.f, st.loGe] pLo.2)
          (run tail6 m (run pMid5 mTop s5)).basis := by
        intro m
        let n1 := measurementCount pMid5
        let m1p := (mTop ++ List.replicate n1 false).take n1
        have hm1p : m1p.length = n1 := by simp [m1p]
        have h := hOut5 (m1p ++ m)
        rw [show tail5 = pMid5 ++ tail6 from rfl,
            run_append, List.take_left' hm1p, List.drop_left' hm1p,
            show run pMid5 m1p s5 = run pMid5 mTop s5 by
              rw [show m1p = (mTop ++ List.replicate n1 false).take _ from rfl, run_take, run_pad_false]] at h
        exact h
      set s6 := run pMid5 mTop s5
      -- Piece 6: `andChainFlat0T newCur st.f p2` (`st.f = false` at exit!)
      have hf_tn_tail : targetNot st.f tail7 := by
        have hf_not_outs : st.f ∉ blocks.reverse.map Prod.snd := fun h =>
          not_mem_of_nodup_count_two hndB (a := [st.f]) (b := blocks.map Prod.snd) (w := st.f)
            (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (List.mem_singleton_self st.f)
            (by simpa [List.map_reverse] using h)
        have hf_not_p1 : st.f ∉ pHi1.2 := fun h =>
          not_mem_of_nodup_count_two hnd_p2 (a := [st.f]) (b := p2) (w := st.f)
            (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (List.mem_singleton_self st.f) (hpHi1_perm.subset h)
        have hf_not_p2 : st.f ∉ pHi2.2 := fun h =>
          not_mem_of_nodup_count_two hnd_p3 (a := [st.f]) (b := pHi2.2) (w := st.f)
            (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (List.mem_singleton_self st.f) h
        have hf_ne_w32 : st.f ≠ w32 := ne_of_nodup_count hndB (fun w => by
          have hw := count_drop_headD_le (l := Wlo) (k := 32) (by omega) w
          change [w32].count w ≤ Wlo.count w at hw
          simp [List.count_append, count_cons_eq] at hw ⊢; omega)
        have hf_ne_lg : st.f ≠ st.loGe := ne_of_nodup_count hndB (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        exact targetNot_append (targetNot_andChainUnblocksLoop st.f blocks.reverse pHi1.2 hf_not_outs hf_not_p1)
          (targetNot_append (targetNot_toggleLoGeBody st.f Wlo st.loGe pHi2.2 (by omega) hf_ne_w32 hf_ne_lg hf_not_p2)
            (fun i hi => by simp at hi; subst hi; exact hf_ne_lg.symm))
      have hz_f : ∀ m, (run pHi1.1 m s6).basis st.f = false := by
        intro m
        let n1 := measurementCount pHi1.1
        let m1p := (m ++ List.replicate n1 false).take n1
        have hm1p : m1p.length = n1 := by simp [m1p]
        have h := hOut6 (m1p ++ []) st.f (by simp [release])
        rw [show tail6 = pHi1.1 ++ tail7 from rfl,
            run_append, List.take_left' hm1p, List.drop_left' hm1p,
            show run pHi1.1 m1p s6 = run pHi1.1 m s6 by
              rw [show m1p = (m ++ List.replicate n1 false).take _ from rfl, run_take, run_pad_false],
            run_preserves_of_targetNot hf_tn_tail] at h
        exact h
      apply RunSub.append (andChainFlat0T_runSub newCur st.f p2 hnd_nc_p2 (by rw [hp2_len]; omega) s6 hz_f)
      intro mHi1
      have hPI7 : PhaseIndep tail7 (run pHi1.1 mHi1 s6) := hPI6.drop_left mHi1
      have hOut7 : ∀ m, AllZero (release [st.f, st.loGe] pLo.2) (run tail7 m (run pHi1.1 mHi1 s6)).basis := by
        intro m
        let n1 := measurementCount pHi1.1
        let m1p := (mHi1 ++ List.replicate n1 false).take n1
        have hm1p : m1p.length = n1 := by simp [m1p]
        have h := hOut6 (m1p ++ m)
        rw [show tail6 = pHi1.1 ++ tail7 from rfl,
            run_append, List.take_left' hm1p, List.drop_left' hm1p,
            show run pHi1.1 m1p s6 = run pHi1.1 mHi1 s6 by
              rw [show m1p = (mHi1 ++ List.replicate n1 false).take _ from rfl, run_take, run_pad_false]] at h
        exact h
      set s7 := run pHi1.1 mHi1 s6
      -- Piece 7: `andChainUnblocksLoop0T blocks.reverse pHi1.2`
      have hnd_unb : (st.loGe :: (Wlo ++ blocks.reverse.map Prod.snd ++ pHi1.2)).Nodup := by
        have hp : List.Perm (st.loGe :: (Wlo ++ blocks.reverse.map Prod.snd ++ pHi1.2))
            (st.loGe :: (Wlo ++ blocks.map Prod.snd ++ p2)) := by
          refine List.Perm.cons st.loGe (List.perm_iff_count.mpr fun w => ?_)
          have h1 := ((List.reverse_perm blocks).map Prod.snd).count_eq (a := w)
          have h2 := hpHi1_perm.count_eq (a := w)
          simp only [List.count_append] at h1 h2 ⊢; omega
        exact hp.nodup_iff.mpr (nodup_of_count_le hnd_p2 (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega))
      have hmap_rev : blocks.reverse.map (fun p => p.1.length) = (blocks.map fun p => p.1.length).reverse := List.map_reverse
      apply RunSub.append (andChainUnblocksLoop0T_runSub Wlo st.loGe blocks.reverse pHi1.2 s7 hW
        (by rw [hmap_rev, hpHi1_perm.length_eq, hp2_len]; exact hblksFits)
        (by rw [hpHi1_perm.length_eq, hp2_len, List.length_reverse]; simp only [List.length_map] at h31; exact h31)
        hnd_unb (fun p hp => hbsub p (List.mem_reverse.mp hp))
        (by simpa only [tail7, List.append_assoc] using hPI7))
      intro mHi2
      have hOut8 : ∀ m, AllZero (release [st.f, st.loGe] pLo.2) (run tail8 m (run pHi2.1 mHi2 s7)).basis := by
        intro m
        let n1 := measurementCount pHi2.1
        let m1p := (mHi2 ++ List.replicate n1 false).take n1
        have hm1p : m1p.length = n1 := by simp [m1p]
        have h := hOut7 (m1p ++ m)
        rw [show tail7 = pHi2.1 ++ tail8 from rfl,
            run_append, List.take_left' hm1p, List.drop_left' hm1p,
            show run pHi2.1 m1p s7 = run pHi2.1 mHi2 s7 by
              rw [show m1p = (mHi2 ++ List.replicate n1 false).take _ from rfl, run_take, run_pad_false]] at h
        exact h
      set s8 := run pHi2.1 mHi2 s7
      -- Piece 8: `[.CX w32 st.loGe] ++ toggleLoGeBody0T` (commute CX before toggleLoGeBody!)
      have hnd_lo : (st.loGe :: (Wlo ++ pHi2.2)).Nodup :=
        nodup_of_count_le hnd_p3 (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
      apply RunSub.trans (P2 := [.CX w32 st.loGe] ++ pLo.1)
      · apply RunSub.append (RunSub.refl [.CX w32 st.loGe] s8)
        intro mCx
        apply toggleLoGeBody0T_runSub Wlo st.loGe pHi2.2 hW (by rw [hp3_len]; simp only [List.length_map] at h31; omega) hnd_lo
        intro mLo
        have hc := toggleLoGeBody_cx_comm Wlo st.loGe pHi2.2 hW hnd_lo mLo s8
        have h0 := hOut8 mLo st.loGe (by simp [release])
        rw [← hc, run_append, show measurementCount [.CX w32 st.loGe] = 0 from rfl,
            List.take_zero, List.drop_zero,
            show run [.CX w32 st.loGe] [] s8 = run [.CX w32 st.loGe] mCx s8 from rfl] at h0
        exact h0
      · exact RunSub.of_eq (fun m => toggleLoGeBody_cx_comm Wlo st.loGe pHi2.2 hW hnd_lo m s8)
  · exact RunSub.refl _ s

theorem fusedBhiNormRev0T_stat {U : List Wire} (Wlo : List Wire) (bHi : Wire) (st : FusedNormState)
    (pool : Pool)
    (hctx : CtxOK U (Wlo ++ [bHi] ++ fusedNormStWires st ++ pool)) (hW : Wlo.length = 256)
    (hInv : AndChainInv (st.loGe :: slice Wlo 33 256) st.stHi)
    (hok : (fusedBhiNormRev0TCnt (andChainStateShape st.stHi) pool.length).1 = true) :
    ProgStat U (fusedBhiNormRev0T Wlo bHi st pool).1
      (fusedBhiNormRev0TCnt (andChainStateShape st.stHi) pool.length).2.1 ∧
    (fusedBhiNormRev0T Wlo bHi st pool).2.length =
      (fusedBhiNormRev0TCnt (andChainStateShape st.stHi) pool.length).2.2 ∧
    ∀ w, (fusedBhiNormRev0T Wlo bHi st pool).2.count w =
      (fusedNormStWires st).count w + pool.count w := by
  unfold fusedBhiNormRev0T
  unfold fusedBhiNormRev0TCnt at hok ⊢
  split_ifs at hok ⊢ with h0t
  · obtain ⟨f, loGe, stHi, c32, c10, kc⟩ := st
    dsimp only at hInv hok h0t ⊢
    obtain ⟨_r, hsR⟩ : ∃ z, andChainKbankRev0TCnt (andChainStateShape stHi) (pool.length + 3) = z := ⟨_, rfl⟩
    rw [hsR] at hok ⊢; rcases _r with ⟨okR, cR, avR⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
    obtain ⟨_r, hsLo⟩ : ∃ z, toggleLoGeBody0TCnt avR = z := ⟨_, rfl⟩
    rw [hsLo] at hok ⊢; rcases _r with ⟨okLo, cLo⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hav, okR⟩, okLo⟩ := hok
    have hFW : ∀ w, (fusedNormStWires ⟨f, loGe, stHi, c32, c10, kc⟩).count w =
        [f].count w + [loGe].count w + [c32].count w + [c10].count w + [kc].count w +
        (andChainStateWires stHi).count w := fun w => by
      simp only [fusedNormStWires, List.count_append, List.count_cons, List.count_nil]; clear * -; omega
    have hctxB : CtxOK U (Wlo ++ [bHi] ++ [f, loGe, c32, c10, kc] ++ andChainStateWires stHi ++ pool) :=
      hctx.of_count_le fun w => by have _o1 := hFW w; simp only [List.count_append, List.count_cons, List.count_nil] at _o1 ⊢; clear * - _o1; omega
    set w32 := (Wlo.drop 32).headD 0
    have hw32 : ∀ w, [w32].count w ≤ Wlo.count w := fun w => count_drop_headD_le (l := Wlo) (k := 32) (by omega) w
    have hS010 : (slice Wlo 0 10).length = 10 := slice_length_of_le Wlo 0 10 (by omega)
    have hS1032 : (slice Wlo 10 32).length = 22 := slice_length_of_le Wlo 10 32 (by omega)
    have hS33 : (slice Wlo 33 256).length = 223 := slice_length_of_le Wlo 33 256 (by omega)
    have hS3249 : (slice Wlo 32 49).length = 17 := slice_length_of_le Wlo 32 49 (by omega)
    have hS4965 : (slice Wlo 49 65).length = 16 := slice_length_of_le Wlo 49 65 (by omega)
    -- Step 1: pHi33R
    have ha0 := alloc1_spec pool (by omega)
    rcases he : alloc1 pool with ⟨c32b, p0a⟩; rw [he] at ha0; dsimp (config := { etaStruct := .none }) only at ha0 ⊢; clear he
    have ha15 := alloc_spec 15 p0a (by rw [ha0.1]; omega)
    rcases he : alloc 15 p0a with ⟨cs15, p0b⟩; rw [he] at ha15; dsimp (config := { etaStruct := .none }) only at ha15 ⊢; clear he
    have hHB := subGidney_stat [] (slice Wlo 49 65) cs15 (some kc) none
      (hctxB.of_count_le fun w => by have h0 := ha0.2 w; have h15 := ha15.2.2 w; have hs := count_slice_le Wlo 49 65 w; simp [optL_some, W4_Toom4_Square.optL_some, optL_none, W4_Toom4_Square.optL_none, List.count_append, count_cons_eq] at h0 h15 ⊢; omega)
      (by rw [hS4965, ha15.1])
    rw [List.length_nil, hS4965, Option.isSome_some, Option.isSome_none] at hHB
    have hr0c := release_spec cs15 p0b
    obtain ⟨p0c, he⟩ : ∃ z, release cs15 p0b = z := ⟨_, rfl⟩; rw [he] at hr0c ⊢; clear he
    have hp0c_l : p0c.length = pool.length - 1 := by rw [hr0c.1, ha15.1, ha15.2.1, ha0.1]; omega
    have hp0c_c : ∀ w, p0c.count w = p0a.count w := fun w => by rw [hr0c.2 w, ha15.2.2 w]
    have ha16 := alloc_spec 16 p0c (by rw [hp0c_l]; omega)
    rcases he : alloc 16 p0c with ⟨cs16, p0d⟩; rw [he] at ha16; dsimp (config := { etaStruct := .none }) only at ha16 ⊢; clear he
    have hHA := subGidneyCout0T_stat [bHi] (slice Wlo 32 49) cs16 (some c32b) kc
      (hctxB.of_count_le fun w => by have h0 := ha0.2 w; have hc := hp0c_c w; have h16 := ha16.2.2 w; have hs := count_slice_le Wlo 32 49 w; simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq] at h0 hc h16 ⊢; omega)
      (by rw [hS3249, ha16.1])
    rw [List.length_singleton, hS3249, Option.isSome_some] at hHA
    have hr0e := release_spec cs16 p0d
    obtain ⟨p0e, he⟩ : ∃ z, release cs16 p0d = z := ⟨_, rfl⟩; rw [he] at hr0e ⊢; clear he
    have hr1a := release1_spec c32b p0e
    obtain ⟨p1a0, he⟩ : ∃ z, release1 c32b p0e = z := ⟨_, rfl⟩; rw [he] at hr1a ⊢; clear he
    have hr1 := release1_spec kc p1a0
    obtain ⟨p1, he⟩ : ∃ z, release1 kc p1a0 = z := ⟨_, rfl⟩; rw [he] at hr1 ⊢; clear he
    have hp1_l : p1.length = pool.length + 1 := by rw [hr1.1, hr1a.1, hr0e.1, ha16.1, ha16.2.1, hp0c_l]; omega
    have hp1_c : ∀ w, p1.count w = [kc].count w + pool.count w := fun w => by
      have _o1 := hr1.2 w; have _o2 := hr1a.2 w; have _o3 := hr0e.2 w; have _o4 := ha16.2.2 w; have _o5 := hp0c_c w; have _o6 := ha0.2 w; clear * - _o1 _o2 _o3 _o4 _o5 _o6; omega
    -- Step 2: pLo977R
    have ha21 := alloc_spec 21 p1 (by rw [hp1_l]; omega)
    rcases he : alloc 21 p1 with ⟨cs21, p1a⟩; rw [he] at ha21; dsimp (config := { etaStruct := .none }) only at ha21 ⊢; clear he
    have hL22 := subGidneyCout0T_stat [] (slice Wlo 10 32) cs21 (some c10) c32
      (hctxB.of_count_le fun w => by have hp := hp1_c w; have h21 := ha21.2.2 w; have hs := count_slice_le Wlo 10 32 w; simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq] at hp h21 ⊢; omega)
      (by rw [hS1032, ha21.1])
    rw [List.length_nil, hS1032, Option.isSome_some] at hL22
    have hr1b := release_spec cs21 p1a
    obtain ⟨p1b, he⟩ : ∃ z, release cs21 p1a = z := ⟨_, rfl⟩; rw [he] at hr1b ⊢; clear he
    have hp1b_l : p1b.length = pool.length + 1 := by rw [hr1b.1, ha21.1, ha21.2.1, hp1_l]; omega
    have hp1b_c : ∀ w, p1b.count w = p1.count w := fun w => by rw [hr1b.2 w, ha21.2.2 w]
    have ha9 := alloc_spec 9 p1b (by rw [hp1b_l]; omega)
    rcases he : alloc 9 p1b with ⟨cs9, p1c⟩; rw [he] at ha9; dsimp (config := { etaStruct := .none }) only at ha9 ⊢; clear he
    have hL10 := subFlagConstKCout0T_stat f 977 (slice Wlo 0 10) cs9 c10
      (hctxB.of_count_le fun w => by have hp1 := hp1_c w; have hp1b := hp1b_c w; have h9 := ha9.2.2 w; have hs := count_slice_le Wlo 0 10 w; simp [List.count_append, count_cons_eq] at hp1 hp1b h9 ⊢; omega)
      (by rw [hS010, ha9.1])
    rw [hS010] at hL10
    have hr1d := release_spec cs9 p1c
    obtain ⟨p1d, he⟩ : ∃ z, release cs9 p1c = z := ⟨_, rfl⟩; rw [he] at hr1d ⊢; clear he
    have hr2a := release1_spec c10 p1d
    obtain ⟨p2a, he⟩ : ∃ z, release1 c10 p1d = z := ⟨_, rfl⟩; rw [he] at hr2a ⊢; clear he
    have hr2 := release1_spec c32 p2a
    obtain ⟨p2, he⟩ : ∃ z, release1 c32 p2a = z := ⟨_, rfl⟩; rw [he] at hr2 ⊢; clear he
    have hp2_l : p2.length = pool.length + 3 := by rw [hr2.1, hr2a.1, hr1d.1, ha9.1, ha9.2.1, hp1b_l]; omega
    have hp2_c : ∀ w, p2.count w = [c32].count w + [c10].count w + [kc].count w + pool.count w := fun w => by
      have _o1 := hr2.2 w; have _o2 := hr2a.2 w; have _o3 := hr1d.2 w; have _o4 := ha9.2.2 w; have _o5 := hp1b_c w; have _o6 := hp1_c w; clear * - _o1 _o2 _o3 _o4 _o5 _o6; omega
    -- Step 3: andChainKbankRev0T (only `.oneLvl` since `fused0TOk = true`)
    cases stHi with
    | flat _ => simp [andChainStateShape, fused0TOk] at h0t
    | clean _ => simp [andChainStateShape, fused0TOk] at h0t
    | oneLvl blocks newCur =>
      simp only [andChainStateShape, andChainKbankRev0TCnt] at hsR
      obtain ⟨_r, hsu⟩ : ∃ z, andChainUnblocksLoop0TCnt (blocks.map fun p => p.1.length).reverse (pool.length + 3) = z := ⟨_, rfl⟩
      rw [hsu] at hsR; rcases _r with ⟨okU, cU, avU⟩; dsimp (config := { etaStruct := .none }) only at hsR
      injection hsR with hokR_eq hrestR; injection hrestR with hcR_eq havR_eq
      rw [← hokR_eq, Bool.and_eq_true, decide_eq_true_eq] at okR
      obtain ⟨hcurCap, okU⟩ := okR
      obtain ⟨hInvB, hInvC⟩ := hInv
      dsimp only [andChainKbankRev0T]
      have hFlat := andChainFlat0T_stat newCur f p2
        (hctxB.of_count_le fun w => by
          have h1 := hInvC w; have h2 := hp2_c w; have h3 := count_slice_le Wlo 33 256 w
          simp only [andChainStateWires, List.count_append, count_cons_eq, List.count_nil] at h1 h2 h3 ⊢; omega)
        (by rw [hp2_l]; exact hcurCap)
      rcases he : andChainFlat0T newCur f p2 with ⟨pHi1, p2'⟩
      rw [he] at hFlat; dsimp (config := { etaStruct := .none }) only at hFlat ⊢; clear he
      have hmap_rev : blocks.reverse.map (fun p => p.1.length) = (blocks.map fun p => p.1.length).reverse := List.map_reverse
      have hUnb := andChainUnblocksLoop0T_stat (loGe :: slice Wlo 33 256) blocks.reverse p2'
        (hctxB.of_count_le fun w => by
          have h1 := hFlat.2.2 w; have h2 := hp2_c w; have h3 := count_slice_le Wlo 33 256 w
          have h4 := ((List.reverse_perm blocks).map Prod.snd).count_eq (a := w)
          simp only [andChainStateWires, List.count_append, count_cons_eq, List.count_nil] at h1 h2 h3 h4 ⊢; omega)
        (fun p hp => hInvB p (List.mem_reverse.mp hp))
        (by rw [hmap_rev, hFlat.2.1, hp2_l, hsu]; exact okU)
      rcases he : andChainUnblocksLoop0T blocks.reverse p2' with ⟨pHi2, p3⟩
      rw [he, hmap_rev, hFlat.2.1, hp2_l, hsu] at hUnb; dsimp (config := { etaStruct := .none }) only at hUnb ⊢; clear he
      have hp3_l : p3.length = avR := hUnb.2.1.trans havR_eq
      have hp3_c : ∀ w, p3.count w = (blocks.map Prod.snd).count w + [c32].count w + [c10].count w + [kc].count w + pool.count w := fun w => by
        have h1 := hUnb.2.2 w; have h2 := hFlat.2.2 w; have h3 := hp2_c w
        have h4 := ((List.reverse_perm blocks).map Prod.snd).count_eq (a := w); omega
      -- Step 4: toggleLoGeBody0T
      have hLo := toggleLoGeBody0T_stat Wlo loGe p3
        (hctxB.of_count_le fun w => by have _o1 := hp3_c w; simp only [andChainStateWires, List.count_append, count_cons_eq, List.count_nil] at _o1 ⊢; clear * - _o1; omega)
        hW (by rw [hp3_l, hsLo]; exact okLo)
      rcases he : toggleLoGeBody0T Wlo loGe p3 with ⟨pLo, p4⟩
      rw [he, hp3_l, hsLo] at hLo; dsimp (config := { etaStruct := .none }) only at hLo ⊢; clear he
      -- Single gates
      have h6 : CtxOK U [bHi, c32, c32b, w32, f, loGe] := hctxB.of_count_le fun w => by
        have _o1 := ha0.2 w; have _o2 := hw32 w; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
      have hbU := h6.sub bHi (by simp); have hc32U := h6.sub c32 (by simp)
      have hc32bU := h6.sub c32b (by simp); have hw32U := h6.sub w32 (by simp)
      have hfU := h6.sub f (by simp); have hlgU := h6.sub loGe (by simp)
      have hb_c32 : bHi ≠ c32 := h6.ne_of_count_le (fun w => by simp [count_cons_eq])
      have hb_c32b : bHi ≠ c32b := h6.ne_of_count_le (fun w => by simp [count_cons_eq]; clear * -; omega)
      have hc32_c32b : c32 ≠ c32b := h6.ne_of_count_le (fun w => by simp [count_cons_eq]; clear * -; omega)
      have hc32_w32 : c32 ≠ w32 := h6.ne_of_count_le (fun w => by simp [count_cons_eq]; clear * -; omega)
      have hb_f : bHi ≠ f := h6.ne_of_count_le (fun w => by simp [count_cons_eq]; clear * -; omega)
      have hf_w32 : f ≠ w32 := h6.ne_of_count_le (fun w => by simp [count_cons_eq]; clear * -; omega)
      have hw32_lg : w32 ≠ loGe := h6.ne_of_count_le (fun w => by simp [count_cons_eq]; clear * -; omega)
      have hPre1 : ProgStat U [.CCX bHi c32 c32b] ⟨1, 0, 1⟩ := ProgStat.CCX hbU hc32U hc32bU hb_c32 hb_c32b hc32_c32b
      have hPost1 : ProgStat U [.CX c32b c32, .CX c32 w32, .CX c32b c32, .measureX c32b [] [.CZ bHi c32]] ⟨0, 1, 5⟩ :=
        ((ProgStat.CX hc32bU hc32U hc32_c32b.symm |>.append (ProgStat.CX hc32U hw32U hc32_w32))
          |>.append (ProgStat.CX hc32bU hc32U hc32_c32b.symm) |>.append (ProgStat.measureX_CZ hc32bU hbU hc32U hb_c32)).of_eq rfl
      have hBf : ProgStat U [.CX bHi f] ⟨0, 0, 1⟩ := ProgStat.CX hbU hfU hb_f
      have hFan := fanOut_stat f (slice Wlo 33 256) (hctxB.of_count_le fun w => by
        have _o1 := count_slice_le Wlo 33 256 w; simp [List.count_append, count_cons_eq]; clear * - _o1; omega)
      rw [hS33] at hFan
      have hAddTop : ProgStat U ([.CX f w32] ++ fanOut f (slice Wlo 33 256)) ⟨0, 0, 224⟩ :=
        ((ProgStat.CX hfU hw32U hf_w32).append hFan).of_eq rfl
      have hCxLg : ProgStat U [.CX w32 loGe] ⟨0, 0, 1⟩ := ProgStat.CX hw32U hlgU hw32_lg
      have hHiR : ProgStat U (pHi1 ++ pHi2) cR := by rw [← hcR_eq]; exact hFlat.1.append hUnb.1
      have hrFin := release_spec [f, loGe] p4
      refine ⟨((((((hPre1.append (hHB.append hHA)).append hPost1).append
        ((hBf.append (hL22.append hL10)).append hBf)).append hAddTop).append hHiR).append hCxLg).append hLo.1,
        by rw [hrFin.1, hLo.2.1]; simp; omega, fun w => ?_⟩
      rw [hrFin.2 w, hLo.2.2 w, hp3_c w, hFW w]
      simp only [andChainStateWires, count_cons_eq, List.count_nil]; omega
  · exact fusedBhiNormRev_stat Wlo bHi st pool hctx hW hInv hok

/-- Pool permutation and `AndChainState` wire invariants of `fusedBhiNormFwd`. -/
theorem fusedBhiNormFwd_perm_inv (Wlo : List Wire) (bHi : Wire) (pool : Pool)
    (hW : Wlo.length = 256) (hpoolLen : 36 ≤ pool.length)
    (hnd : (bHi :: (Wlo ++ pool)).Nodup) :
    let res := fusedBhiNormFwd Wlo bHi pool
    let st := res.2.1
    List.Perm (fusedNormStWires st ++ res.2.2) pool ∧
    match st.stHi with
    | .oneLvl blocks newCur =>
        newCur.Nodup ∧ (∀ w ∈ newCur, w = st.loGe ∨ w ∈ Wlo ∨ w ∈ blocks.map Prod.snd) ∧
        (∀ p ∈ blocks, p.1.Nodup ∧ ∀ w ∈ p.1, w = st.loGe ∨ w ∈ Wlo)
    | _ => True := by
  unfold fusedBhiNormFwd; dsimp only
  obtain ⟨hp1_len, _, hperm1⟩ := alloc2_perm pool (by omega)
  set f := (alloc2 pool).1; set loGe := (alloc2 pool).2.1; set p1 := (alloc2 pool).2.2
  have hnd1 : (bHi :: (Wlo ++ (f :: loGe :: p1))).Nodup :=
    ((hperm1.append_left Wlo).cons bHi).nodup_iff.mpr hnd
  have hTL := W4_Toom4_Sem56.toggleLoGeBody_spec Wlo loGe p1 hW (by omega)
    (nodup_of_count_le hnd1 (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega))
    ⟨false, fun _ => false⟩ [] (fun _ _ => rfl)
  set p2 := (toggleLoGeBody Wlo loGe p1).2
  have hp2_perm : List.Perm p2 p1 := hTL.1
  have hS33 : (slice Wlo 33 256).length = 223 := slice_length_of_le Wlo 33 256 (by omega)
  have hnd_A : (f :: ((loGe :: slice Wlo 33 256) ++ p2)).Nodup := by
    have h0 : (f :: ((loGe :: slice Wlo 33 256) ++ p1)).Nodup :=
      nodup_of_count_le hnd1 (fun w => by have _o1 := count_slice_le Wlo 33 256 w; simp [List.count_append, count_cons_eq]; clear * - _o1; omega)
    exact ((hp2_perm.append_left _).cons f).nodup_iff.mpr h0
  have hAv := (W4_Toom4_Sem56.andChainKbank_spec (loGe :: slice Wlo 33 256) f p2
    (by rw [show (loGe :: slice Wlo 33 256).length = 224 by simp [hS33]]
        exact W4_Toom4_Sem56.hiFits _ (by rw [hp2_perm.length_eq]; omega))
    hnd_A ⟨false, fun _ => false⟩ [] (fun _ _ => rfl)).2.2.2
  set A := andChainKbank (loGe :: slice Wlo 33 256) f p2
  have hA_perm : List.Perm (andChainStateWires A.2.1 ++ A.2.2) p2 := by
    cases hst : A.2.1 with
    | flat bs => rw [hst] at hAv; exact hAv.2.1
    | clean bs => rw [hst] at hAv; exact hAv.2.1
    | oneLvl blks nc => rw [hst] at hAv; exact hAv.1
  have hA_le8 : (andChainStateWires A.2.1).length ≤ 8 := by
    have h := W4_Toom4_Sem56.acOuts_hi_le8 (loGe :: slice Wlo 33 256) f p2
      (by simp [hS33]) (by rw [hp2_perm.length_eq]; omega)
    change (W4_Toom4_Sem56.acOuts A.2.1).length ≤ 8 at h
    cases hst : A.2.1 <;> (simp only [hst, andChainStateWires, W4_Toom4_Sem56.acOuts] at h ⊢; exact h)
  have hA_len_ge : 26 ≤ A.2.2.length := by
    have h1 := hA_perm.length_eq; rw [List.length_append, hp2_perm.length_eq] at h1; omega
  obtain ⟨hp4_len, hperm4⟩ := alloc1_perm A.2.2 (by omega)
  set c32 := (alloc1 A.2.2).1; set p4 := (alloc1 A.2.2).2
  obtain ⟨hp4a_len, hperm4a⟩ := alloc1_perm p4 (by omega)
  set c10 := (alloc1 p4).1; set p4a := (alloc1 p4).2
  have hp4c_perm : List.Perm (release (alloc 9 p4a).1 (alloc 9 p4a).2) p4a :=
    (release_perm _ _).2.trans (alloc_perm 9 p4a (by rw [hp4a_len, hp4_len]; omega)).2.2
  set p4c := release (alloc 9 p4a).1 (alloc 9 p4a).2
  have hp5_perm : List.Perm (release (alloc 21 p4c).1 (alloc 21 p4c).2) p4a :=
    ((release_perm _ _).2.trans (alloc_perm 21 p4c (by rw [hp4c_perm.length_eq, hp4a_len, hp4_len]; omega)).2.2).trans hp4c_perm
  set p5 := release (alloc 21 p4c).1 (alloc 21 p4c).2
  obtain ⟨hp5a_len, hperm5a⟩ := alloc1_perm p5 (by rw [hp5_perm.length_eq, hp4a_len, hp4_len]; omega)
  set c32b := (alloc1 p5).1; set p5a := (alloc1 p5).2
  obtain ⟨hp5b_len, hperm5b⟩ := alloc1_perm p5a (by rw [hp5a_len, hp5_perm.length_eq, hp4a_len, hp4_len]; omega)
  set kc := (alloc1 p5a).1; set p5b := (alloc1 p5a).2
  have hp5d_perm : List.Perm (release (alloc 16 p5b).1 (alloc 16 p5b).2) p5b :=
    (release_perm _ _).2.trans (alloc_perm 16 p5b (by rw [hp5b_len, hp5a_len, hp5_perm.length_eq, hp4a_len, hp4_len]; omega)).2.2
  set p5d := release (alloc 16 p5b).1 (alloc 16 p5b).2
  have hp5f_perm : List.Perm (release (alloc 15 p5d).1 (alloc 15 p5d).2) p5b :=
    ((release_perm _ _).2.trans (alloc_perm 15 p5d (by rw [hp5d_perm.length_eq, hp5b_len, hp5a_len, hp5_perm.length_eq, hp4a_len, hp4_len]; omega)).2.2).trans hp5d_perm
  set p5f := release (alloc 15 p5d).1 (alloc 15 p5d).2
  have hp6_perm : List.Perm (c32 :: c10 :: kc :: release1 c32b p5f) A.2.2 := by
    have h1 : List.Perm (kc :: release1 c32b p5f) p5 :=
      (List.Perm.swap c32b kc p5f).trans (((hp5f_perm.cons kc).trans hperm5b).cons c32b |>.trans hperm5a)
    exact (((h1.trans hp5_perm).cons c10).trans hperm4a |>.cons c32).trans hperm4
  refine ⟨?_, ?_⟩
  · have hAll : List.Perm (f :: loGe :: (andChainStateWires A.2.1 ++ (c32 :: c10 :: kc :: release1 c32b p5f))) pool :=
      ((((hp6_perm.append_left _).trans hA_perm).trans hp2_perm).cons loGe |>.cons f).trans hperm1
    change List.Perm (fusedNormStWires ⟨f, loGe, A.2.1, c32, c10, kc⟩ ++ release1 c32b p5f) pool
    exact (List.perm_iff_count.mpr fun w => by
      simp only [fusedNormStWires, release1, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega).trans hAll
  · cases hst : A.2.1 with
    | flat _ => trivial
    | clean _ => trivial
    | oneLvl blocks newCur =>
      rw [hst] at hAv
      obtain ⟨_, _, hrev, hcnd, hcsub, _, _⟩ := hAv
      refine ⟨hcnd, fun w hw => ?_, fun p hp => ?_⟩
      · rcases hcsub w hw with h | h
        · rcases List.mem_cons.mp h with rfl | h'
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (mem_of_mem_slice h'))
        · exact Or.inr (Or.inr h)
      · have hmem : ∀ (bs : List (List Wire × Wire)) (av : Nat),
            W4_Toom4_Sem56.AndBlocksRevValid (loGe :: slice Wlo 33 256) bs av (run A.1 [] ⟨false, fun _ => false⟩).basis →
            ∀ q ∈ bs, q.1.Nodup ∧ ∀ w ∈ q.1, w = loGe ∨ w ∈ Wlo := by
          intro bs; induction bs with
          | nil => intro _ _ _ hq; nomatch hq
          | cons hd tl ih =>
            intro av hv q hq
            obtain ⟨hsub1, hnd1, _, _, htl⟩ := hv
            rcases List.mem_cons.mp hq with rfl | hq
            · exact ⟨hnd1, fun w hw => by
                rcases List.mem_cons.mp (hsub1 w hw) with rfl | h'
                · exact Or.inl rfl
                · exact Or.inr (mem_of_mem_slice h')⟩
            · exact ih (av + 1) htl q hq
        exact hmem blocks.reverse A.2.2.length hrev p (List.mem_reverse.mpr hp)

/-! ### 3B.5 `dec1BankFwd0T` & `foldF3bRev0T` (`-1 T, +1 M`) -/

def dec1BankFwdAux0T (reg cs : List Wire) (bin bo : Wire) : Program :=
  match reg with
  | [] => [.CX bin bo]
  | [r] => [.X r, .measureX bo [] [.CZ bin r], .X r, .CX bin r]
  | r :: r' :: rs =>
      match cs with
      | [] => []
      | co :: cs' =>
          [.X r, .CCX bin r co, .X r, .CX bin r] ++
          dec1BankFwdAux0T (r' :: rs) cs' co bo ++
          [.measureX co [] [.CZ bin r]]

def dec1BankFwd0T (reg : List Wire) (bin bo : Wire) (pool : Pool) : Program × Pool :=
  let m := reg.length
  if m ≤ 1 then (dec1BankFwdAux0T reg [] bin bo, pool)
  else
    let (cs, p1) := alloc (m - 1) pool
    (dec1BankFwdAux0T reg cs bin bo, release cs p1)

def dec1BankFwdAux0TCnt : Nat → Counts
  | 0 => ⟨0, 0, 1⟩
  | 1 => ⟨0, 1, 5⟩
  | n + 2 => (⟨1, 1, 6⟩ : Counts).add (dec1BankFwdAux0TCnt (n + 1))

theorem dec1BankFwd0T_snd (reg : List Wire) (bin bo : Wire) (pool : Pool) :
    (dec1BankFwd0T reg bin bo pool).2 = (dec1BankFwd reg bin (some bo) pool).2 := by
  unfold dec1BankFwd0T dec1BankFwd; dsimp only; split_ifs <;> rfl

theorem dec1BankFwdAux0T_runSub (reg cs : List Wire) (bin bo : Wire)
    (hnd : (bin :: (reg ++ cs ++ [bo])).Nodup) (hcs : reg.length - 1 ≤ cs.length) (s : State)
    (hzero : ∀ m, (run (dec1BankFwdAux reg cs bin (some bo)) m s).basis bo = false) :
    RunSub (dec1BankFwdAux0T reg cs bin bo) (dec1BankFwdAux reg cs bin (some bo)) s := by
  induction reg generalizing cs bin s with
  | nil => exact RunSub.refl [.CX bin bo] s
  | cons r rest ih =>
    cases rest with
    | nil =>
      unfold dec1BankFwdAux0T dec1BankFwdAux
      have hbb : bin ≠ bo := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
      have hrb : r ≠ bo := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
      have htn : targetNot bo [.X r, .CX bin r] := fun i hi => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> exact hrb
      have h1 := RunSub.replace_ccx_mid [.X r] [.X r, .CX bin r] bin r bo s hbb hrb htn (by simpa using hzero)
      simpa using h1
    | cons r' rs =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        unfold dec1BankFwdAux0T dec1BankFwdAux
        have hcb : co ≠ bo := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have htn : targetNot bo [.measureX co [] [.CZ bin r]] := fun i hi => by simp at hi; subst hi; exact hcb
        have hnd' : (co :: ((r' :: rs) ++ cs' ++ [bo])).Nodup :=
          nodup_of_count_le hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        simp only [List.append_assoc]
        apply RunSub.append (RunSub.refl [.X r, .CCX bin r co, .X r, .CX bin r] s)
        intro m1
        apply RunSub.append
        · apply ih cs' co hnd' (by simp at hcs ⊢; omega)
          intro mRec
          let nR := measurementCount (dec1BankFwdAux (r' :: rs) cs' co (some bo))
          let mRp := (mRec ++ List.replicate nR false).take nR
          have hmRp : mRp.length = nR := by simp [mRp]
          have hz := hzero (mRp ++ [])
          unfold dec1BankFwdAux at hz; dsimp only at hz
          rw [show [.X r, .CCX bin r co, .X r, .CX bin r] ++ dec1BankFwdAux (r' :: rs) cs' co (some bo) ++
              [.measureX co [] [.CZ bin r]] =
              [.X r, .CCX bin r co, .X r, .CX bin r] ++
                (dec1BankFwdAux (r' :: rs) cs' co (some bo) ++ [.measureX co [] [.CZ bin r]]) by simp [List.append_assoc],
              run_append, show measurementCount [.X r, .CCX bin r co, .X r, .CX bin r] = 0 from rfl,
              List.take_zero, List.drop_zero,
              show run [.X r, .CCX bin r co, .X r, .CX bin r] [] s =
                run [.X r, .CCX bin r co, .X r, .CX bin r] m1 s from rfl,
              run_append, List.take_left' hmRp, List.drop_left' hmRp,
              show run (dec1BankFwdAux (r' :: rs) cs' co (some bo)) mRp _ =
                run (dec1BankFwdAux (r' :: rs) cs' co (some bo)) mRec _ by
                rw [show mRp = (mRec ++ List.replicate nR false).take _ from rfl, run_take, run_pad_false],
              run_preserves_of_targetNot htn] at hz
          exact hz
        · intro _; exact RunSub.refl [.measureX co [] [.CZ bin r]] _

theorem dec1BankFwd0T_runSub (reg : List Wire) (bin bo : Wire) (pool : Pool)
    (hnd : (bin :: (reg ++ pool ++ [bo])).Nodup) (hp : reg.length - 1 ≤ pool.length) (s : State)
    (hzero : ∀ m, (run (dec1BankFwd reg bin (some bo) pool).1 m s).basis bo = false) :
    RunSub (dec1BankFwd0T reg bin bo pool).1 (dec1BankFwd reg bin (some bo) pool).1 s := by
  unfold dec1BankFwd0T
  unfold dec1BankFwd at hzero ⊢
  dsimp only at hzero ⊢
  split_ifs at hzero ⊢ with hle
  · exact dec1BankFwdAux0T_runSub reg [] bin bo (nodup_of_count_le hnd (fun w => by simp [List.count_append, count_cons_eq]))
      (by omega) s hzero
  · dsimp only [alloc] at hzero ⊢
    exact dec1BankFwdAux0T_runSub reg (pool.take (reg.length - 1)) bin bo
      (nodup_of_count_le hnd (fun w => by have _o1 := count_take_le pool (reg.length - 1) w; simp [List.count_append, count_cons_eq] at _o1 ⊢; clear * - _o1; omega))
      (by simp; omega) s hzero

theorem dec1BankFwdAux0T_stat {U : List Wire} (reg cs : List Wire) (bin bo : Wire)
    (hctx : CtxOK U (reg ++ cs ++ [bin, bo])) (hc : reg.length - 1 ≤ cs.length) :
    ProgStat U (dec1BankFwdAux0T reg cs bin bo) (dec1BankFwdAux0TCnt reg.length) := by
  induction reg generalizing cs bin with
  | nil =>
    have hbin := hctx.sub bin (by simp); have hbo := hctx.sub bo (by simp)
    have hne : bin ≠ bo := hctx.ne_of_count_le (fun w => by simp [List.count_append, count_cons_eq])
    exact ProgStat.CX hbin hbo hne
  | cons r rs ih =>
    have hr := hctx.sub r (by simp); have hbin := hctx.sub bin (by simp); have hbo := hctx.sub bo (by simp)
    have hbr : bin ≠ r := hctx.ne_of_count_le (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
    cases rs with
    | nil =>
      exact ((ProgStat.X hr |>.append (ProgStat.measureX_CZ hbo hbin hr hbr)) |>.append (ProgStat.X hr)
        |>.append (ProgStat.CX hbin hr hbr)).of_eq rfl
    | cons r' rs' =>
      cases cs with
      | nil => simp at hc
      | cons co cs' =>
        have hco := hctx.sub co (by simp)
        have hbco : bin ≠ co := hctx.ne_of_count_le (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hrco : r ≠ co := hctx.ne_of_count_le (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hrec := ih cs' co (hctx.of_count_le fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp at hc ⊢; omega)
        unfold dec1BankFwdAux0T
        have hfwd : ProgStat U [.X r, .CCX bin r co, .X r, .CX bin r] ⟨1, 0, 4⟩ :=
          ((ProgStat.X hr |>.append (ProgStat.CCX hbin hr hco hbr hbco hrco)) |>.append (ProgStat.X hr)
            |>.append (ProgStat.CX hbin hr hbr)).of_eq rfl
        exact (hfwd.append (hrec.append (ProgStat.measureX_CZ hco hbin hr hbr))).of_eq (by
          simp only [List.length_cons, dec1BankFwdAux0TCnt, Counts.add]; congr 1 <;> omega)

theorem dec1BankFwd0T_stat {U : List Wire} (reg : List Wire) (bin bo : Wire) (pool : Pool)
    (hctx : CtxOK U (reg ++ [bin, bo] ++ pool)) (hp : reg.length - 1 ≤ pool.length) :
    ProgStat U (dec1BankFwd0T reg bin bo pool).1 (dec1BankFwdAux0TCnt reg.length) ∧
    (dec1BankFwd0T reg bin bo pool).2.length = pool.length ∧
    ∀ w, (dec1BankFwd0T reg bin bo pool).2.count w = pool.count w := by
  unfold dec1BankFwd0T; dsimp only
  by_cases hm : reg.length ≤ 1
  · rw [if_pos hm]
    exact ⟨dec1BankFwdAux0T_stat reg [] bin bo (hctx.of_count_le fun w => by simp [List.count_append, count_cons_eq]) (by simp; omega),
      rfl, fun _ => rfl⟩
  · rw [if_neg hm]
    have ha := alloc_spec (reg.length - 1) pool hp
    set cs := (alloc (reg.length - 1) pool).1; set p1 := (alloc (reg.length - 1) pool).2
    have hrel := release_spec cs p1
    exact ⟨dec1BankFwdAux0T_stat reg cs bin bo
        (hctx.of_count_le fun w => by have h := ha.2.2 w; change cs.count w + p1.count w = pool.count w at h; simp [List.count_append, count_cons_eq] at h ⊢; omega) (by rw [ha.1]),
      by rw [hrel.1, ha.1, ha.2.1]; omega, fun w => by rw [hrel.2 w, ha.2.2 w]⟩

def foldF3bRev0T (Wlo : List Wire) (bHi : Wire) (o : F3bOut) (pool : Pool) : Program × Pool :=
  let (pDec, p8a) :=
    if o.propPos < 256 then
      if decide (256 - o.propPos - 1 ≤ pool.length) && o.kPropBanks.all (fun bk => bk.isKept) then
        dec1BankFwd0T (slice Wlo o.propPos 256) o.curPropC bHi pool
      else
        dec1Kbank (slice Wlo o.propPos 256) o.curPropC (some bHi) pool
    else ([], pool)
  let (pBkR, p9) := propKbcRevLoop Wlo o.kPropBanks.reverse p8a
  (pDec ++ pBkR, p9)

def foldPropRev0TCnt (propPos : Nat) (kPbShRev : List (Nat × Nat × Bool)) (av5 : Nat) :
    Bool × Counts × Nat :=
  let (okDec, cDec, av8a) :=
    if propPos < 256 then
      if decide (256 - propPos - 1 ≤ av5) && kPbShRev.all (fun b => b.2.2) then
        (true, dec1BankFwdAux0TCnt (256 - propPos), av5)
      else
        dec1KbankCnt (256 - propPos) true av5
    else (true, Counts.zero, av5)
  let (okBkR, cBkR, avBkR) := propKbcRevLoopCnt kPbShRev av8a
  (okDec && okBkR, cDec.add cBkR, avBkR)

private theorem dec1Kbank_eq_dec1BankFwd (reg : List Wire) (bin : Wire) (bout : Option Wire) (pool : Pool)
    (hp : reg.length - 1 ≤ pool.length) :
    dec1Kbank reg bin bout pool = dec1BankFwd reg bin bout pool := by
  unfold dec1Kbank dec1KbankAux; simp only [hp, ↓reduceIte]

theorem foldF3bRev0T_snd (Wlo : List Wire) (bHi : Wire) (o : F3bOut) (pool : Pool) (hW : Wlo.length = 256) :
    (foldF3bRev0T Wlo bHi o pool).2 = (foldF3bRev Wlo bHi o pool).2 := by
  unfold foldF3bRev0T foldF3bRev
  by_cases hlt : o.propPos < 256
  · simp only [hlt, ↓reduceIte]
    by_cases h0 : (decide (256 - o.propPos - 1 ≤ pool.length) && o.kPropBanks.all (fun bk => bk.isKept)) = true
    · simp only [h0, ↓reduceIte]
      have hcap : (slice Wlo o.propPos 256).length - 1 ≤ pool.length := by
        rw [slice_length_of_le Wlo o.propPos 256 (by omega)]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h0; exact h0.1
      rw [dec1Kbank_eq_dec1BankFwd _ _ _ _ hcap, dec1BankFwd0T_snd]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
  · simp only [hlt, ↓reduceIte]

theorem propKbcLoop_kept_ne_bHi (Wlo : List Wire) :
    ∀ (n pos : Nat) (c bHi : Wire) (p : Pool), n ≤ p.length → bHi ∉ p →
      ∀ bk ∈ (propKbcLoop n Wlo pos c bHi p).2.1, bk.isKept = true → bk.bcout ≠ bHi := by
  intro n; induction n with
  | zero => intro _ _ _ _ _ _ bk hbk; simp [propKbcLoop] at hbk
  | succ m ih =>
    intro pos c bHi p hn hp bk hbk hkept
    unfold propKbcLoop at hbk; dsimp only at hbk
    split_ifs at hbk with hfit
    · simp only [List.mem_singleton] at hbk; subst hbk; simp at hkept
    · simp only [List.mem_cons] at hbk
      cases p with
      | nil => simp at hn
      | cons w ws =>
        simp only [List.mem_cons, not_or] at hp
        have hne_kc : (alloc1 (w :: ws)).1 ≠ bHi := Ne.symm hp.1
        have hp3_not : bHi ∉ release (alloc ((w :: ws).length - 1) (alloc1 (w :: ws)).2).1
            (alloc ((w :: ws).length - 1) (alloc1 (w :: ws)).2).2 := by
          simp only [alloc1, alloc, release, List.mem_append, List.mem_reverse, not_or]
          exact ⟨fun h => hp.2 (List.mem_of_mem_take h), fun h => hp.2 (List.mem_of_mem_drop h)⟩
        have hp3_len : (release (alloc ((w :: ws).length - 1) (alloc1 (w :: ws)).2).1
            (alloc ((w :: ws).length - 1) (alloc1 (w :: ws)).2).2).length = ws.length := by
          simp only [alloc1, alloc, release, List.length_append, List.length_reverse, List.length_take,
            List.length_drop, List.length_cons, Nat.add_sub_cancel]; omega
        rcases hbk with rfl | hbk
        · exact hne_kc
        · exact ih _ (alloc1 (w :: ws)).1 bHi _ (by rw [hp3_len]; simp at hn; omega) hp3_not bk hbk hkept

private theorem targetNot_subGidneyCout0T (w : Wire) (A B carries : List Wire) (cin : Option Wire) (co : Wire)
    (hA : w ∉ A) (hB : w ∉ B) (hC : w ∉ carries) (hCo : w ≠ co) :
    targetNot w (subGidneyCout0T A B carries cin co) := by
  have hAux : ∀ (A B carries : List Wire) (cin : Option Wire),
      w ∉ A → w ∉ B → w ∉ carries → targetNot w (addGidneyCout0T A B carries cin co) := by
    intro A B; induction B generalizing A with
    | nil => intro _ _ _ _ _; exact targetNot_nil w
    | cons b bs ih =>
      intro carries cin hA' hB' hC'
      simp only [List.mem_cons, not_or] at hB'
      cases bs with
      | nil =>
        unfold addGidneyCout0T
        cases hAh : A.head? with
        | none =>
          cases cin with
          | none => exact targetNot_nil w
          | some ci =>
            intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl; exact hCo.symm; exact Ne.symm hB'.1
        | some a =>
          cases cin with
          | none =>
            intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl; exact hCo.symm; exact Ne.symm hB'.1
          | some ci =>
            intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
            rcases hi with rfl | rfl | rfl | rfl
            · exact Ne.symm hB'.1
            · exact hCo.symm
            · exact hCo.symm
            · exact Ne.symm hB'.1
      | cons b' bs' =>
        cases carries with
        | nil => exact targetNot_nil w
        | cons c0 cs =>
          simp only [List.mem_cons, not_or] at hC'
          unfold addGidneyCout0T
          apply targetNot_append
          · apply targetNot_append
            · cases hAh : A.head? with
              | none =>
                cases cin with
                | none => exact targetNot_nil w
                | some ci => intro i hi; simp at hi; subst hi; exact Ne.symm hC'.1
              | some a =>
                have hwa : a ≠ w := fun h => hA' (h ▸ mem_of_head?_eq hAh)
                cases cin with
                | none => intro i hi; simp at hi; subst hi; exact Ne.symm hC'.1
                | some ci =>
                  intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                  rcases hi with rfl | rfl | rfl | rfl | rfl
                  · exact hwa
                  · exact Ne.symm hB'.1
                  · exact Ne.symm hC'.1
                  · exact Ne.symm hC'.1
                  · exact hwa
            · exact ih A.tail cs (some c0) (fun h => hA' (List.mem_of_mem_tail h)) hB'.2 hC'.2
          · cases hAh : A.head? with
            | none =>
              cases cin with
              | none => exact targetNot_nil w
              | some ci =>
                intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                rcases hi with rfl | rfl; exact Ne.symm hC'.1; exact Ne.symm hB'.1
            | some a =>
              cases cin with
              | none =>
                intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                rcases hi with rfl | rfl; exact Ne.symm hC'.1; exact Ne.symm hB'.1
              | some ci =>
                intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                rcases hi with rfl | rfl | rfl; exact Ne.symm hC'.1; exact Ne.symm hC'.1; exact Ne.symm hB'.1
  exact targetNot_append (targetNot_append (targetNot_notReg w B hB) (hAux A B carries cin hA hB hC))
    (targetNot_notReg w B hB)

private theorem targetNot_propKbcRevLoop (w : Wire) (Wlo : List Wire) (bks : List PropBank) (pool : Pool)
    (hW : w ∉ Wlo) (hp : w ∉ pool) (hbks : ∀ bk ∈ bks, bk.bcout ≠ w) :
    targetNot w (propKbcRevLoop Wlo bks pool).1 := by
  induction bks generalizing pool with
  | nil => exact targetNot_nil w
  | cons bk rest ih =>
    dsimp only [propKbcRevLoop, alloc, release, release1]
    have hne : bk.bcout ≠ w := hbks bk (by simp)
    have hp1 : w ∉ (pool.take (bk.bsz - 1)).reverse ++ pool.drop (bk.bsz - 1) := by
      simp only [List.mem_append, List.mem_reverse, not_or]
      exact ⟨fun h => hp (List.mem_of_mem_take h), fun h => hp (List.mem_of_mem_drop h)⟩
    have hp3 : w ∉ (if bk.isKept then bk.bcout :: ((pool.take (bk.bsz - 1)).reverse ++ pool.drop (bk.bsz - 1))
        else (pool.take (bk.bsz - 1)).reverse ++ pool.drop (bk.bsz - 1)) := by
      split_ifs
      · simp only [List.mem_cons, not_or]; exact ⟨hne.symm, hp1⟩
      · exact hp1
    apply targetNot_append
    · split_ifs
      · exact targetNot_subGidneyCout0T w [] (slice Wlo bk.pos (bk.pos + bk.bsz)) (pool.take (bk.bsz - 1))
          (some bk.bcin) bk.bcout (by simp) (fun h => hW (mem_of_mem_slice h))
          (fun h => hp (List.mem_of_mem_take h)) hne.symm
      · exact targetNot_subGidney w [] (slice Wlo bk.pos (bk.pos + bk.bsz)) (pool.take (bk.bsz - 1))
          (some bk.bcin) (some bk.bcout) (by simp) (fun h => hW (mem_of_mem_slice h))
          (fun h => hp (List.mem_of_mem_take h)) (by simp [optL_some, W4_Toom4_Square.optL_some, hne.symm])
    · exact ih _ hp3 (fun b hb => hbks b (by simp [hb]))

theorem foldF3bRev0T_runSub (Wlo : List Wire) (bHi : Wire) (o : F3bOut) (pool : Pool)
    (hW : Wlo.length = 256)
    (hnd : (o.curPropC :: (slice Wlo o.propPos 256 ++ pool ++ [bHi])).Nodup)
    (hbW : bHi ∉ Wlo) (hbP : bHi ∉ pool)
    (hbK : ∀ bk ∈ o.kPropBanks, bk.isKept = true → bk.bcout ≠ bHi) (s : State)
    (hzero : ∀ m, (run (foldF3bRev Wlo bHi o pool).1 m s).basis bHi = false) :
    RunSub (foldF3bRev0T Wlo bHi o pool).1 (foldF3bRev Wlo bHi o pool).1 s := by
  unfold foldF3bRev0T
  unfold foldF3bRev at hzero ⊢
  by_cases hlt : o.propPos < 256
  · simp only [hlt, ↓reduceIte] at hzero ⊢
    by_cases h0 : (decide (256 - o.propPos - 1 ≤ pool.length) && o.kPropBanks.all (fun bk => bk.isKept)) = true
    · simp only [h0, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h0
      have hSlen : (slice Wlo o.propPos 256).length = 256 - o.propPos := slice_length_of_le Wlo o.propPos 256 (by omega)
      have hcap : (slice Wlo o.propPos 256).length - 1 ≤ pool.length := by rw [hSlen]; exact h0.1
      rw [dec1Kbank_eq_dec1BankFwd _ _ _ _ hcap] at hzero ⊢
      rw [dec1BankFwd0T_snd]
      have hp8_perm : List.Perm (dec1BankFwd (slice Wlo o.propPos 256) o.curPropC (some bHi) pool).2 pool := by
        unfold dec1BankFwd; dsimp only; split_ifs
        · exact List.Perm.refl _
        · dsimp only [alloc, release]
          exact ((List.reverse_perm _).append_right _).trans (by rw [List.take_append_drop])
      have htn_bk : targetNot bHi (propKbcRevLoop Wlo o.kPropBanks.reverse
          (dec1BankFwd (slice Wlo o.propPos 256) o.curPropC (some bHi) pool).2).1 :=
        targetNot_propKbcRevLoop bHi Wlo o.kPropBanks.reverse _ hbW (fun h => hbP (hp8_perm.subset h))
          (fun bk hbk => hbK bk (List.mem_reverse.mp hbk) (h0.2 bk (List.mem_reverse.mp hbk)))
      apply RunSub.append
      · apply dec1BankFwd0T_runSub (slice Wlo o.propPos 256) o.curPropC bHi pool hnd hcap s
        intro m1
        let n1 := measurementCount (dec1BankFwd (slice Wlo o.propPos 256) o.curPropC (some bHi) pool).1
        let m1p := (m1 ++ List.replicate n1 false).take n1
        have hm1p : m1p.length = n1 := by simp [m1p]
        have hz := hzero (m1p ++ [])
        rw [run_append, List.take_left' hm1p, List.drop_left' hm1p,
            show run _ m1p s = run _ m1 s by
              rw [show m1p = (m1 ++ List.replicate n1 false).take _ from rfl, run_take, run_pad_false],
            run_preserves_of_targetNot htn_bk] at hz
        exact hz
      · intro _; exact RunSub.refl _ _
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]; exact RunSub.refl _ s
  · simp only [hlt, ↓reduceIte]; exact RunSub.refl _ s

theorem foldPropRev0T_stat {U : List Wire} (Wlo : List Wire)
    (bHi curPropC u66 : Wire) (propPos : Nat) (kPropBanks : List PropBank) (p5 : Pool)
    (hctx : CtxOK U (Wlo ++ [bHi, u66] ++ propBankWires kPropBanks ++ p5))
    (hW : Wlo.length = 256) (hPosLe : propPos ≤ 256)
    (hPbRevInv : PropBankRevInv [u66, bHi] kPropBanks.reverse)
    (hCurLe : ∀ w, [curPropC].count w ≤ ([u66] ++ propBankWires kPropBanks).count w)
    (hok : (foldPropRev0TCnt propPos (kPropBanks.map (fun b => (b.pos, b.bsz, b.isKept))).reverse p5.length).1 = true) :
    let o : F3bOut := ⟨kPropBanks, propPos, curPropC⟩
    ProgStat U (foldF3bRev0T Wlo bHi o p5).1
      (foldPropRev0TCnt propPos (kPropBanks.map (fun b => (b.pos, b.bsz, b.isKept))).reverse p5.length).2.1 ∧
    (foldF3bRev0T Wlo bHi o p5).2.length =
      (foldPropRev0TCnt propPos (kPropBanks.map (fun b => (b.pos, b.bsz, b.isKept))).reverse p5.length).2.2 ∧
    ∀ w, (foldF3bRev0T Wlo bHi o p5).2.count w = (propBankWires kPropBanks).count w + p5.count w := by
  unfold foldPropRev0TCnt at hok ⊢
  have hall_eq : (kPropBanks.map (fun b => (b.pos, b.bsz, b.isKept))).reverse.all (fun b => b.2.2) =
      kPropBanks.all (fun bk => bk.isKept) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_reverse, List.mem_map]
    constructor
    · intro h bk hbk; exact h _ ⟨bk, hbk, rfl⟩
    · intro h x ⟨bk, hbk, hEq⟩; rw [← hEq]; exact h bk hbk
  rw [hall_eq] at hok ⊢
  unfold foldF3bRev0T; dsimp (config := { etaStruct := .none }) only
  obtain ⟨_r, hsDec⟩ : ∃ z, (if propPos < 256 then
      if decide (256 - propPos - 1 ≤ p5.length) && kPropBanks.all (fun bk => bk.isKept) then
        (true, dec1BankFwdAux0TCnt (256 - propPos), p5.length)
      else dec1KbankCnt (256 - propPos) true p5.length
    else (true, Counts.zero, p5.length)) = z := ⟨_, rfl⟩
  rw [hsDec] at hok ⊢; rcases _r with ⟨okDec, cDec, av8a⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsBkR⟩ : ∃ z, propKbcRevLoopCnt (kPropBanks.map (fun b => (b.pos, b.bsz, b.isKept))).reverse av8a = z := ⟨_, rfl⟩
  rw [hsBkR] at hok ⊢; rcases _r with ⟨okBkR, cBkR, avBkR⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok; obtain ⟨okDec, okBkR⟩ := hok
  have hDec : ProgStat U (if propPos < 256 then
      if decide (256 - propPos - 1 ≤ p5.length) && kPropBanks.all (fun bk => bk.isKept) then
        dec1BankFwd0T (slice Wlo propPos 256) curPropC bHi p5
      else dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p5
    else ([], p5)).1 cDec ∧
    (if propPos < 256 then
      if decide (256 - propPos - 1 ≤ p5.length) && kPropBanks.all (fun bk => bk.isKept) then
        dec1BankFwd0T (slice Wlo propPos 256) curPropC bHi p5
      else dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p5
    else ([], p5)).2.length = av8a ∧
    ∀ w, (if propPos < 256 then
      if decide (256 - propPos - 1 ≤ p5.length) && kPropBanks.all (fun bk => bk.isKept) then
        dec1BankFwd0T (slice Wlo propPos 256) curPropC bHi p5
      else dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p5
    else ([], p5)).2.count w = p5.count w := by
    by_cases hlt : propPos < 256
    · simp only [hlt, ↓reduceIte] at hsDec ⊢
      have hS : (slice Wlo propPos 256).length = 256 - propPos := slice_length_of_le Wlo propPos 256 (by omega)
      by_cases h0t : (decide (256 - propPos - 1 ≤ p5.length) && kPropBanks.all (fun bk => bk.isKept)) = true
      · simp only [h0t, ↓reduceIte] at hsDec ⊢
        cases hsDec
        have hcap : (slice Wlo propPos 256).length - 1 ≤ p5.length := by
          rw [hS]; simp only [Bool.and_eq_true, decide_eq_true_eq] at h0t; exact h0t.1
        have hD := dec1BankFwd0T_stat (slice Wlo propPos 256) curPropC bHi p5
          (hctx.of_count_le fun w => by have _o1 := hCurLe w; have _o2 := count_slice_le Wlo propPos 256 w; simp [List.count_append, count_cons_eq] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) hcap
        rw [hS] at hD; exact hD
      · simp only [h0t, Bool.false_eq_true, ↓reduceIte] at hsDec ⊢
        have hD := dec1Kbank_stat (slice Wlo propPos 256) curPropC (some bHi) p5
          (hctx.of_count_le fun w => by have _o1 := hCurLe w; have _o2 := count_slice_le Wlo propPos 256 w; simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)
          (by rw [hS, Option.isSome_some, hsDec]; exact okDec)
        rw [hS, Option.isSome_some, hsDec] at hD; exact hD
    · rw [if_neg hlt] at hsDec ⊢; cases hsDec; exact ⟨ProgStat.nil U, rfl, fun _ => rfl⟩
  rcases he1 : (if propPos < 256 then
      if decide (256 - propPos - 1 ≤ p5.length) && kPropBanks.all (fun bk => bk.isKept) then
        dec1BankFwd0T (slice Wlo propPos 256) curPropC bHi p5
      else dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p5
    else ([], p5)) with ⟨pDec, p8a⟩
  rw [he1] at hDec; dsimp (config := { etaStruct := .none }) only at hDec ⊢
  have hmap : kPropBanks.reverse.map (fun b => (b.pos, b.bsz, b.isKept)) = (kPropBanks.map (fun b => (b.pos, b.bsz, b.isKept))).reverse := List.map_reverse
  have hBkR := propKbcRevLoop_stat Wlo [u66, bHi] kPropBanks.reverse p8a
    (hctx.of_count_le fun w => by have _o1 := hDec.2.2 w; have _o2 := propBankWires_reverse_count kPropBanks w; simp [List.count_append, count_cons_eq] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)
    hW hPbRevInv (by rw [hmap, hDec.2.1, hsBkR]; exact okBkR)
  rcases he2 : propKbcRevLoop Wlo kPropBanks.reverse p8a with ⟨pBkR, p8b⟩
  rw [he2, hmap, hDec.2.1, hsBkR] at hBkR; dsimp (config := { etaStruct := .none }) only at hBkR ⊢
  exact ⟨hDec.1.append hBkR.1, hBkR.2.1, fun w => by rw [hBkR.2.2 w, hDec.2.2 w, propBankWires_reverse_count kPropBanks w]⟩

/-! ### 3B.6 `subGidneyOptCout0T` & `foldF3aRev0T` (`-1 T, +1 M`) -/

def addGidneyOptCout0T (A : List (Option Wire)) (B carries : List Wire) (cin : Option Wire) (co : Wire) : Program :=
  match B with
  | [] => []
  | [b] =>
      let aOpt := (A.head?).join
      match aOpt, cin with
      | some a, some ci => [.CX ci b, .CX ci co, .measureX co [] [.CZ a b, .CZ ci b], .CX a b]
      | some a, none    => [.measureX co [] [.CZ a b], .CX a b]
      | none,   some ci => [.measureX co [] [.CZ ci b], .CX ci b]
      | none,   none    => []
  | b :: b' :: bs =>
      match carries with
      | [] => []
      | c0 :: cs =>
          addGidneyOptFwd (A.head?).join cin b c0 ++
          addGidneyOptCout0T A.tail (b' :: bs) cs (some c0) co ++
          addGidneyOptBwd (A.head?).join cin b c0

def subGidneyOptCout0T (A : List (Option Wire)) (B carries : List Wire) (cin : Option Wire) (co : Wire) : Program :=
  notReg B ++ addGidneyOptCout0T A B carries cin co ++ notReg B

def addGidneyOptCout0TCnt (mask : List Bool) : Nat → Bool → Counts
  | 0, _ => Counts.zero
  | 1, hasCin =>
      match mask.headD false, hasCin with
      | true,  true  => ⟨0, 1, 6⟩
      | true,  false => ⟨0, 1, 3⟩
      | false, true  => ⟨0, 1, 3⟩
      | false, false => Counts.zero
  | n + 2, hasCin =>
      let hasA := mask.headD false
      (addGidneyOptFwdCnt hasA hasCin |>.add (addGidneyOptCout0TCnt mask.tail (n + 1) true)).add
        (addGidneyOptBwdCnt hasA hasCin)

def subGidneyOptCout0TCnt (mask : List Bool) (bLen : Nat) (hasCin : Bool) : Counts :=
  ((⟨0, 0, bLen⟩ : Counts).add (addGidneyOptCout0TCnt mask bLen hasCin)).add ⟨0, 0, bLen⟩

theorem addGidneyOptCout0T_runSub (A : List (Option Wire)) (B carries : List Wire) (cin : Option Wire) (co : Wire)
    (hnd : (B ++ carries ++ optL cin ++ [co]).Nodup)
    (hdisj : ∀ w ∈ optWires A, w ∉ B ++ carries ++ optL cin ++ [co])
    (hC : B.length - 1 ≤ carries.length) (s : State)
    (hzero : ∀ m, (run (addGidneyOpt A B carries cin (some co)) m s).basis co = false) :
    RunSub (addGidneyOptCout0T A B carries cin co) (addGidneyOpt A B carries cin (some co)) s := by
  induction B generalizing A carries cin s with
  | nil => exact RunSub.refl [] s
  | cons b bs ih =>
    have hbc : b ≠ co := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
    cases bs with
    | nil =>
      unfold addGidneyOptCout0T addGidneyOpt
      unfold addGidneyOpt at hzero; dsimp only at hzero ⊢
      cases hAh : (A.head?).join with
      | none =>
        cases cin with
        | none => exact RunSub.refl [] s
        | some ci =>
          have hcic : ci ≠ co := ne_of_nodup_count hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          have h1 := RunSub.replace_ccx_mid [] [.CX ci b] ci b co s hcic hbc
            (fun i hi => by simp at hi; subst hi; exact hbc) (by simpa [hAh] using hzero)
          simpa using h1
      | some a =>
        have haOpt : a ∈ optWires A := by
          cases A with
          | nil => simp at hAh
          | cons o os => cases o with | none => simp at hAh | some x => simp at hAh; subst hAh; simp [optWires]
        have haN := hdisj a haOpt
        have hac : a ≠ co := fun h => haN (by simp [h])
        have hab : a ≠ b := fun h => haN (by simp [h])
        cases cin with
        | none =>
          have h1 := RunSub.replace_ccx_mid [] [.CX a b] a b co s hac hbc
            (fun i hi => by simp at hi; subst hi; exact hbc) (by simpa [hAh] using hzero)
          simpa using h1
        | some ci =>
          have hcic : ci ≠ co := ne_of_nodup_count hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          have hcib : ci ≠ b := ne_of_nodup_count hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          have hcia : ci ≠ a := fun h => haN (by simp [optL_some, W4_Toom4_Square.optL_some, ← h])
          intro m'
          exact ⟨[], addGidney_base_0T_eq a b ci co s m' hac hbc hcic hab hcib hcia (by simpa [hAh] using hzero [])⟩
    | cons b' bs' =>
      cases carries with
      | nil => simp at hC
      | cons c0 cs =>
        unfold addGidneyOptCout0T addGidneyOpt
        have hc0c : c0 ≠ co := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hbwd_tn : targetNot co (addGidneyOptBwd (A.head?).join cin b c0) := by
          unfold addGidneyOptBwd
          cases (A.head?).join <;> cases cin
          · exact targetNot_nil co
          · intro i hi; simp at hi; rcases hi with rfl | rfl; exact hc0c; exact hbc
          · intro i hi; simp at hi; rcases hi with rfl | rfl; exact hc0c; exact hbc
          · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl; exact hc0c; exact hc0c; exact hbc
        have hnd' : ((b' :: bs') ++ cs ++ optL (some c0) ++ [co]).Nodup :=
          nodup_of_count_le hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
        have hdisj' : ∀ w ∈ optWires A.tail, w ∉ (b' :: bs') ++ cs ++ optL (some c0) ++ [co] := fun w hw hm => by
          have hwA : w ∈ optWires A := by
            cases A with
            | nil => simp [optWires] at hw
            | cons o os => cases o <;> simp [optWires] at hw ⊢ <;> tauto
          exact hdisj w hwA (by
            simp only [optL_some, W4_Toom4_Square.optL_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
            rcases hm with ((hm | hm) | rfl) | rfl <;> simp [*])
        simp only [List.append_assoc]
        apply RunSub.append (RunSub.refl (addGidneyOptFwd (A.head?).join cin b c0) s)
        intro mF
        apply RunSub.append
        · apply ih A.tail cs (some c0) hnd' hdisj' (by simp at hC ⊢; omega)
          intro mRec
          let nF := measurementCount (addGidneyOptFwd (A.head?).join cin b c0)
          let mFp := (mF ++ List.replicate nF false).take nF
          let nR := measurementCount (addGidneyOpt A.tail (b' :: bs') cs (some c0) (some co))
          let mRp := (mRec ++ List.replicate nR false).take nR
          have hmFp : mFp.length = nF := by simp [mFp]
          have hmRp : mRp.length = nR := by simp [mRp]
          have hz := hzero (mFp ++ (mRp ++ []))
          unfold addGidneyOpt at hz; dsimp only at hz
          rw [show addGidneyOptFwd (A.head?).join cin b c0 ++
                addGidneyOpt A.tail (b' :: bs') cs (some c0) (some co) ++
                addGidneyOptBwd (A.head?).join cin b c0 =
              addGidneyOptFwd (A.head?).join cin b c0 ++
                (addGidneyOpt A.tail (b' :: bs') cs (some c0) (some co) ++
                  addGidneyOptBwd (A.head?).join cin b c0) by simp [List.append_assoc],
              run_append, List.take_left' hmFp, List.drop_left' hmFp,
              show run (addGidneyOptFwd (A.head?).join cin b c0) mFp s =
                run (addGidneyOptFwd (A.head?).join cin b c0) mF s by
                rw [show mFp = (mF ++ List.replicate nF false).take _ from rfl, run_take, run_pad_false],
              run_append, List.take_left' hmRp, List.drop_left' hmRp,
              show run (addGidneyOpt A.tail (b' :: bs') cs (some c0) (some co)) mRp _ =
                run (addGidneyOpt A.tail (b' :: bs') cs (some c0) (some co)) mRec _ by
                rw [show mRp = (mRec ++ List.replicate nR false).take _ from rfl, run_take, run_pad_false],
              run_preserves_of_targetNot hbwd_tn] at hz
          exact hz
        · intro _; exact RunSub.refl _ _

theorem subGidneyOptCout0T_runSub (A : List (Option Wire)) (B carries : List Wire) (cin : Option Wire) (co : Wire)
    (hnd : (B ++ carries ++ optL cin ++ [co]).Nodup)
    (hdisj : ∀ w ∈ optWires A, w ∉ B ++ carries ++ optL cin ++ [co])
    (hC : B.length - 1 ≤ carries.length) (s : State)
    (hzero : ∀ m, (run (subGidneyOpt A B carries cin (some co)) m s).basis co = false) :
    RunSub (subGidneyOptCout0T A B carries cin co) (subGidneyOpt A B carries cin (some co)) s := by
  unfold subGidneyOptCout0T subGidneyOpt
  have hcoB : co ∉ B := not_mem_of_nodup_count_two hnd (a := [co])
    (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp)
  have htnB : targetNot co (notReg B) := targetNot_notReg co B hcoB
  have hmc0 : measurementCount (notReg B) = 0 := by
    have h : ∀ l : List Wire, measurementCount (notReg l) = 0 := fun l => by
      induction l with | nil => rfl | cons _ _ ih => exact ih
    exact h B
  simp only [List.append_assoc]
  apply RunSub.append (RunSub.refl (notReg B) s)
  intro m1
  apply RunSub.append
  · apply addGidneyOptCout0T_runSub A B carries cin co hnd hdisj hC
    intro m2
    let n2 := measurementCount (addGidneyOpt A B carries cin (some co))
    let m2p := (m2 ++ List.replicate n2 false).take n2
    have hm2p : m2p.length = n2 := by simp [m2p]
    have hz := hzero (m2p ++ [])
    unfold subGidneyOpt at hz
    rw [List.append_assoc, run_append, hmc0, List.take_zero, List.drop_zero,
        show run (notReg B) [] s = run (notReg B) m1 s by rw [← run_take (notReg B) m1 s, hmc0, List.take_zero],
        run_append, List.take_left' hm2p, List.drop_left' hm2p,
        show run (addGidneyOpt A B carries cin (some co)) m2p _ =
          run (addGidneyOpt A B carries cin (some co)) m2 _ by
          rw [show m2p = (m2 ++ List.replicate n2 false).take _ from rfl, run_take, run_pad_false],
        run_preserves_of_targetNot htnB] at hz
    exact hz
  · intro _; exact RunSub.refl (notReg B) _

theorem addGidneyOptCout0T_stat {U : List Wire} (A : List (Option Wire)) (B carries : List Wire)
    (cin : Option Wire) (co : Wire)
    (hctx : CtxOK U (B ++ carries ++ optL cin ++ [co]))
    (hAU : ∀ w ∈ optWires A, w ∈ U)
    (hdisj : ∀ w ∈ optWires A, w ∉ B ++ carries ++ optL cin ++ [co])
    (hc : B.length - 1 ≤ carries.length) :
    ProgStat U (addGidneyOptCout0T A B carries cin co)
      (addGidneyOptCout0TCnt (A.map Option.isSome) B.length cin.isSome) := by
  induction B generalizing A carries cin with
  | nil => exact ProgStat.nil U
  | cons b bs ih =>
    have hhead : (A.map Option.isSome).headD false = ((A.head?).join).isSome := by
      cases A with | nil => rfl | cons o _ => cases o <;> rfl
    have htail : (A.map Option.isSome).tail = A.tail.map Option.isSome := by cases A <;> rfl
    have hbU : b ∈ U := hctx.sub b (by simp)
    have hcoU : co ∈ U := hctx.sub co (by simp)
    cases bs with
    | nil =>
      unfold addGidneyOptCout0T addGidneyOptCout0TCnt
      rw [hhead]
      cases hAh : (A.head?).join with
      | none =>
        cases cin with
        | none => exact ProgStat.nil U
        | some ci =>
          have hciU : ci ∈ U := hctx.sub ci (by simp)
          have hcb : ci ≠ b := hctx.ne_of_count_le (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          exact (ProgStat.append (ProgStat.measureX_CZ hcoU hciU hbU hcb) (ProgStat.CX hciU hbU hcb)).of_eq rfl
      | some a =>
        have haOpt : a ∈ optWires A := by
          cases A with | nil => simp at hAh | cons o os => cases o with | none => simp at hAh | some x => simp at hAh; subst hAh; simp [optWires]
        have haU : a ∈ U := hAU a haOpt
        have haN := hdisj a haOpt
        have hab : a ≠ b := fun h => haN (by simp [h])
        cases cin with
        | none =>
          exact (ProgStat.append (ProgStat.measureX_CZ hcoU haU hbU hab) (ProgStat.CX haU hbU hab)).of_eq rfl
        | some ci =>
          have hciU : ci ∈ U := hctx.sub ci (by simp)
          have hcb : ci ≠ b := hctx.ne_of_count_le (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          have hcco : ci ≠ co := hctx.ne_of_count_le (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          exact (ProgStat.append (ProgStat.CX hciU hbU hcb)
            (ProgStat.append (ProgStat.CX hciU hcoU hcco)
              (ProgStat.append (ProgStat.measureX_CZ2 hcoU haU hbU hciU hab hcb)
                (ProgStat.CX haU hbU hab)))).of_eq rfl
    | cons b' bs' =>
      cases carries with
      | nil => simp at hc
      | cons c0 cs =>
        have hc0U : c0 ∈ U := hctx.sub c0 (by simp)
        have hbc0 : b ≠ c0 := hctx.ne_of_count_le (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hctxN : CtxOK U ((b' :: bs') ++ cs ++ optL (some c0) ++ [co]) :=
          hctx.of_count_le (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
        have hAU' : ∀ w ∈ optWires A.tail, w ∈ U := fun w hw => hAU w (by
          cases A with | nil => simp [optWires] at hw | cons o os => cases o <;> simp [optWires] at hw ⊢ <;> tauto)
        have hdisj' : ∀ w ∈ optWires A.tail, w ∉ (b' :: bs') ++ cs ++ optL (some c0) ++ [co] := fun w hw hm =>
          hdisj w (by cases A with | nil => simp [optWires] at hw | cons o os => cases o <;> simp [optWires] at hw ⊢ <;> tauto)
            (by simp only [optL_some, W4_Toom4_Square.optL_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
                rcases hm with ((hm | hm) | rfl) | rfl <;> simp [*])
        have hrec := ih A.tail cs (some c0) hctxN hAU' hdisj' (by simp at hc ⊢; omega)
        have hfwd : ProgStat U (addGidneyOptFwd (A.head?).join cin b c0)
            (addGidneyOptFwdCnt ((A.head?).join).isSome cin.isSome) := by
          unfold addGidneyOptFwd addGidneyOptFwdCnt
          cases hAh : (A.head?).join with
          | none =>
            cases cin with
            | none => exact ProgStat.nil U
            | some ci =>
              have hciU := hctx.sub ci (by simp)
              have hcb : ci ≠ b := hctx.ne_of_count_le (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
              have hcc0 : ci ≠ c0 := hctx.ne_of_count_le (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
              exact ProgStat.CCX hciU hbU hc0U hcb hcc0 hbc0
          | some a =>
            have haOpt : a ∈ optWires A := by
              cases A with | nil => simp at hAh | cons o os => cases o with | none => simp at hAh | some x => simp at hAh; subst hAh; simp [optWires]
            have haU := hAU a haOpt; have haN := hdisj a haOpt
            have hab : a ≠ b := fun h => haN (by simp [h])
            have hac0 : a ≠ c0 := fun h => haN (by simp [h])
            cases cin with
            | none => exact ProgStat.CCX haU hbU hc0U hab hac0 hbc0
            | some ci =>
              have hciU := hctx.sub ci (by simp)
              have hcia : ci ≠ a := fun h => haN (by simp [optL_some, W4_Toom4_Square.optL_some, ← h])
              have hcb : ci ≠ b := hctx.ne_of_count_le (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
              have hcc0 : ci ≠ c0 := hctx.ne_of_count_le (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
              exact (ProgStat.append (ProgStat.CX hciU haU hcia)
                (ProgStat.append (ProgStat.CX hciU hbU hcb)
                  (ProgStat.append (ProgStat.CCX haU hbU hc0U hab hac0 hbc0)
                    (ProgStat.append (ProgStat.CX hciU hc0U hcc0) (ProgStat.CX hciU haU hcia))))).of_eq rfl
        have hbwd : ProgStat U (addGidneyOptBwd (A.head?).join cin b c0)
            (addGidneyOptBwdCnt ((A.head?).join).isSome cin.isSome) := by
          unfold addGidneyOptBwd addGidneyOptBwdCnt
          cases hAh : (A.head?).join with
          | none =>
            cases cin with
            | none => exact ProgStat.nil U
            | some ci =>
              have hciU := hctx.sub ci (by simp)
              have hcb : ci ≠ b := hctx.ne_of_count_le (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
              exact (ProgStat.append (ProgStat.measureX_CZ hc0U hciU hbU hcb) (ProgStat.CX hciU hbU hcb)).of_eq rfl
          | some a =>
            have haOpt : a ∈ optWires A := by
              cases A with | nil => simp at hAh | cons o os => cases o with | none => simp at hAh | some x => simp at hAh; subst hAh; simp [optWires]
            have haU := hAU a haOpt; have haN := hdisj a haOpt
            have hab : a ≠ b := fun h => haN (by simp [h])
            cases cin with
            | none => exact (ProgStat.append (ProgStat.measureX_CZ hc0U haU hbU hab) (ProgStat.CX haU hbU hab)).of_eq rfl
            | some ci =>
              have hciU := hctx.sub ci (by simp)
              have hcb : ci ≠ b := hctx.ne_of_count_le (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
              have hcc0 : ci ≠ c0 := hctx.ne_of_count_le (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
              exact (ProgStat.append (ProgStat.CX hciU hc0U hcc0)
                (ProgStat.append (ProgStat.measureX_CZ2 hc0U haU hbU hciU hab hcb)
                  (ProgStat.CX haU hbU hab))).of_eq rfl
        unfold addGidneyOptCout0T
        simp only [List.length_cons, addGidneyOptCout0TCnt, hhead, htail]
        exact (hfwd.append hrec).append hbwd

theorem subGidneyOptCout0T_stat {U : List Wire} (A : List (Option Wire)) (B carries : List Wire)
    (cin : Option Wire) (co : Wire)
    (hctx : CtxOK U (B ++ carries ++ optL cin ++ [co]))
    (hAU : ∀ w ∈ optWires A, w ∈ U)
    (hdisj : ∀ w ∈ optWires A, w ∉ B ++ carries ++ optL cin ++ [co])
    (hc : B.length - 1 ≤ carries.length) :
    ProgStat U (subGidneyOptCout0T A B carries cin co)
      (subGidneyOptCout0TCnt (A.map Option.isSome) B.length cin.isSome) := by
  have hB : ∀ w ∈ B, w ∈ U := fun w hw => hctx.sub w (by simp [hw])
  unfold subGidneyOptCout0T subGidneyOptCout0TCnt
  exact ((notReg_stat B hB).append (addGidneyOptCout0T_stat A B carries cin co hctx hAU hdisj hc)).append (notReg_stat B hB)

private theorem blindTo_addGidneyOpt (co : Wire) (A : List (Option Wire)) (B carries : List Wire) (cin : Option Wire)
    (hnd : (B ++ carries ++ optL cin ++ [co]).Nodup)
    (hdisj : ∀ w ∈ optWires A, w ∉ B ++ carries ++ optL cin ++ [co]) :
    blindTo co (addGidneyOpt A B carries cin (some co)) := by
  induction B generalizing A carries cin with
  | nil => exact blindTo_nil co
  | cons b bs ih =>
    have hbc : b ≠ co := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
    cases bs with
    | nil =>
      unfold addGidneyOpt
      cases hAh : (A.head?).join with
      | none =>
        cases cin with
        | none => exact blindTo_nil co
        | some ci =>
          have hcic : ci ≠ co := ne_of_nodup_count hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl; exact ⟨hcic, hbc⟩; exact hcic
      | some a =>
        have haOpt : a ∈ optWires A := by
          cases A with | nil => simp at hAh | cons o os => cases o with | none => simp at hAh | some x => simp at hAh; subst hAh; simp [optWires]
        have hac : a ≠ co := fun h => hdisj a haOpt (by simp [h])
        cases cin with
        | none =>
          intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl; exact ⟨hac, hbc⟩; exact hac
        | some ci =>
          have hcic : ci ≠ co := ne_of_nodup_count hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hcic
          · exact hcic
          · exact ⟨hac, hbc⟩
          · exact hcic
          · exact hcic
          · exact hac
    | cons b' bs' =>
      cases carries with
      | nil => exact blindTo_nil co
      | cons c0 cs =>
        have hc0c : c0 ≠ co := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hnd' : ((b' :: bs') ++ cs ++ optL (some c0) ++ [co]).Nodup :=
          nodup_of_count_le hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
        have hdisj' : ∀ w ∈ optWires A.tail, w ∉ (b' :: bs') ++ cs ++ optL (some c0) ++ [co] := fun w hw hm =>
          hdisj w (by cases A with | nil => simp [optWires] at hw | cons o os => cases o <;> simp [optWires] at hw ⊢ <;> tauto)
            (by simp only [optL_some, W4_Toom4_Square.optL_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
                rcases hm with ((hm | hm) | rfl) | rfl <;> simp [*])
        unfold addGidneyOpt
        apply blindTo_append
        · apply blindTo_append
          · unfold addGidneyOptFwd
            cases hAh : (A.head?).join with
            | none =>
              cases cin with
              | none => exact blindTo_nil co
              | some ci =>
                have hcic : ci ≠ co := ne_of_nodup_count hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
                intro i hi; simp at hi; subst hi; exact ⟨hcic, hbc⟩
            | some a =>
              have haOpt : a ∈ optWires A := by
                cases A with | nil => simp at hAh | cons o os => cases o with | none => simp at hAh | some x => simp at hAh; subst hAh; simp [optWires]
              have hac : a ≠ co := fun h => hdisj a haOpt (by simp [h])
              cases cin with
              | none => intro i hi; simp at hi; subst hi; exact ⟨hac, hbc⟩
              | some ci =>
                have hcic : ci ≠ co := ne_of_nodup_count hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
                intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                rcases hi with rfl | rfl | rfl | rfl | rfl
                · exact hcic
                · exact hcic
                · exact ⟨hac, hbc⟩
                · exact hcic
                · exact hcic
          · exact ih A.tail cs (some c0) hnd' hdisj'
        · unfold addGidneyOptBwd
          cases hAh : (A.head?).join with
          | none =>
            cases cin with
            | none => exact blindTo_nil co
            | some ci =>
              have hcic : ci ≠ co := ne_of_nodup_count hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
              intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl
              · exact ⟨hc0c, by simp [correctionWires], by simp [correctionWires, hcic.symm, hbc.symm]⟩
              · exact hcic
          | some a =>
            have haOpt : a ∈ optWires A := by
              cases A with | nil => simp at hAh | cons o os => cases o with | none => simp at hAh | some x => simp at hAh; subst hAh; simp [optWires]
            have hac : a ≠ co := fun h => hdisj a haOpt (by simp [h])
            cases cin with
            | none =>
              intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl
              · exact ⟨hc0c, by simp [correctionWires], by simp [correctionWires, hac.symm, hbc.symm]⟩
              · exact hac
            | some ci =>
              have hcic : ci ≠ co := ne_of_nodup_count hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
              intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              rcases hi with rfl | rfl | rfl
              · exact hcic
              · exact ⟨hc0c, by simp [correctionWires], by simp [correctionWires, hac.symm, hbc.symm, hcic.symm]⟩
              · exact hac

private theorem addGidneyOpt_preserves_outside (w : Wire) (A : List (Option Wire)) (B carries : List Wire)
    (cin : Option Wire) (co : Wire)
    (hnd : (B ++ carries ++ optL cin ++ [co]).Nodup)
    (hw : w ∉ B ++ carries ++ optL cin ++ [co])
    (hdisj : ∀ a ∈ optWires A, a ∉ B ++ carries ++ optL cin ++ [co])
    (m : List Bool) (s : State) :
    (run (addGidneyOpt A B carries cin (some co)) m s).basis w = s.basis w := by
  induction B generalizing A carries cin m s with
  | nil => rfl
  | cons b bs ih =>
    have hwb : b ≠ w := fun h => hw (by simp [h])
    have hwco : co ≠ w := fun h => hw (by simp [h])
    cases bs with
    | nil =>
      unfold addGidneyOpt
      cases hAh : (A.head?).join with
      | none =>
        cases cin with
        | none => rfl
        | some ci => simp only [run, writeBit_of_ne _ _ hwb.symm, writeBit_of_ne _ _ hwco.symm]
      | some a =>
        cases cin with
        | none => simp only [run, writeBit_of_ne _ _ hwb.symm, writeBit_of_ne _ _ hwco.symm]
        | some ci =>
          have hciw : ci ≠ w := fun h => hw (by simp [optL_some, W4_Toom4_Square.optL_some, h])
          have hcib : ci ≠ b := ne_of_nodup_count hnd (fun u => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          have hcico : ci ≠ co := ne_of_nodup_count hnd (fun u => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          have haOpt : a ∈ optWires A := by
            cases A with | nil => simp at hAh | cons o os => cases o with | none => simp at hAh | some x => simp at hAh; subst hAh; simp [optWires]
          have haN := hdisj a haOpt
          have hcia : ci ≠ a := fun h => haN (by simp [optL_some, W4_Toom4_Square.optL_some, ← h])
          have hab : a ≠ b := fun h => haN (by simp [h])
          have haco : a ≠ co := fun h => haN (by simp [h])
          by_cases hwa : w = a
          · subst hwa
            simp only [run, writeBit, Function.update_self, Function.update_of_ne hcia,
              Function.update_of_ne hab, Function.update_of_ne haco, Function.update_of_ne hab.symm,
              Function.update_of_ne haco.symm, Function.update_of_ne hcia.symm,
              Function.update_of_ne hcib, Function.update_of_ne hcico]
            cases s.basis w <;> cases s.basis ci <;> rfl
          · simp only [run, writeBit_of_ne _ _ hwb.symm, writeBit_of_ne _ _ hwco.symm, writeBit_of_ne _ _ hwa]
    | cons b' bs' =>
      cases carries with
      | nil => rfl
      | cons c0 cs =>
        have hwc0 : c0 ≠ w := fun h => hw (by simp [h])
        have hnd' : ((b' :: bs') ++ cs ++ optL (some c0) ++ [co]).Nodup :=
          nodup_of_count_le hnd (fun u => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
        have hw' : w ∉ (b' :: bs') ++ cs ++ optL (some c0) ++ [co] := fun hm =>
          hw (by simp only [optL_some, W4_Toom4_Square.optL_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
                 rcases hm with ((hm | hm) | rfl) | rfl <;> simp [*])
        have hdisj' : ∀ a ∈ optWires A.tail, a ∉ (b' :: bs') ++ cs ++ optL (some c0) ++ [co] := fun a ha hm =>
          hdisj a (by cases A with | nil => simp [optWires] at ha | cons o os => cases o <;> simp [optWires] at ha ⊢ <;> tauto)
            (by simp only [optL_some, W4_Toom4_Square.optL_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
                rcases hm with ((hm | hm) | rfl) | rfl <;> simp [*])
        unfold addGidneyOpt
        obtain ⟨m1, m2, m3, hrun⟩ := run_append3 (addGidneyOptFwd (A.head?).join cin b c0)
          (addGidneyOpt A.tail (b' :: bs') cs (some c0) (some co))
          (addGidneyOptBwd (A.head?).join cin b c0) m s
        rw [hrun]
        have hbwd_tn : targetNot w (addGidneyOptBwd (A.head?).join cin b c0) := by
          unfold addGidneyOptBwd
          cases (A.head?).join <;> cases cin
          · exact targetNot_nil w
          · intro i hi; simp at hi; rcases hi with rfl | rfl; exact hwc0; exact hwb
          · intro i hi; simp at hi; rcases hi with rfl | rfl; exact hwc0; exact hwb
          · intro i hi; simp at hi; rcases hi with rfl | rfl | rfl; exact hwc0; exact hwc0; exact hwb
        rw [run_preserves_of_targetNot hbwd_tn, ih A.tail cs (some c0) hnd' hw' hdisj']
        unfold addGidneyOptFwd
        cases hAh : (A.head?).join with
        | none =>
          cases cin with
          | none => rfl
          | some ci => simp only [run, writeBit_of_ne _ _ hwc0.symm]
        | some a =>
          cases cin with
          | none => simp only [run, writeBit_of_ne _ _ hwc0.symm]
          | some ci =>
            have hcib : ci ≠ b := ne_of_nodup_count hnd (fun u => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
            have hcic0 : ci ≠ c0 := ne_of_nodup_count hnd (fun u => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
            have haOpt : a ∈ optWires A := by
              cases A with | nil => simp at hAh | cons o os => cases o with | none => simp at hAh | some x => simp at hAh; subst hAh; simp [optWires]
            have haN := hdisj a haOpt
            have hcia : ci ≠ a := fun h => haN (by simp [optL_some, W4_Toom4_Square.optL_some, ← h])
            have hab : a ≠ b := fun h => haN (by simp [h])
            have hac0 : a ≠ c0 := fun h => haN (by simp [h])
            by_cases hwa : w = a
            · subst hwa
              simp only [run, writeBit, Function.update_self, Function.update_of_ne hcia,
                Function.update_of_ne hab, Function.update_of_ne hac0, Function.update_of_ne hab.symm,
                Function.update_of_ne hac0.symm, Function.update_of_ne hcia.symm,
                Function.update_of_ne hcib, Function.update_of_ne hcic0]
              cases s.basis w <;> cases s.basis ci <;> rfl
            · simp only [run, writeBit_of_ne _ _ hwb.symm, writeBit_of_ne _ _ hwc0.symm, writeBit_of_ne _ _ hwa]

def foldF3aRev0T (Wlo Q : List Wire) (o : F3aOut) (pool : Pool) : Program × Pool :=
  let (cs33, p10) := alloc 33 pool
  let cs32 := cs33.take 32
  let (neg, p11) := alloc1 p10
  let pPreR := [.X o.u2, .CCX o.u2 o.u3 neg, .X o.u2, .CX o.u3 o.u2, .CX o.u1 o.u66, .CX neg o.u66]
  let pSubV := subGidneyOptCout0T (v33OptWires o.u2 o.u3 o.u4 o.u5 neg) (slice Wlo 33 66) cs32 none o.u66
  let pPostR := [.CX o.u3 o.u2, .measureX neg [] [.Z o.u3, .CZ o.u2 o.u3]]
  let pu5R := subGidneyCout0T Q (slice Wlo 0 33)  cs32 none o.u5
  let pu4R := subGidneyCout0T Q (slice Wlo 4 37)  cs32 none o.u4
  let pu3R := addGidneyCout0T Q (slice Wlo 6 39)  cs32 none o.u3
  let pu2R := subGidneyCout0T Q (slice Wlo 10 43) cs32 none o.u2
  let pu1R := subGidneyCout0T Q (slice Wlo 32 66) cs33 none o.u1
  let p12 := release [o.u1, o.u2, o.u3, o.u4, o.u5, o.bHi, o.u66] (release cs33 (release1 neg p11))
  (pPreR ++ pSubV ++ pPostR ++ pu5R ++ pu4R ++ pu3R ++ pu2R ++ pu1R, p12)

theorem foldF3aRev0T_snd (Wlo Q : List Wire) (o : F3aOut) (pool : Pool) :
    (foldF3aRev0T Wlo Q o pool).2 = (foldF3aRev Wlo Q o pool).2 := rfl

private theorem targetNot_addGidneyCout0T (w : Wire) (A B carries : List Wire) (cin : Option Wire) (co : Wire)
    (hA : w ∉ A) (hB : w ∉ B) (hC : w ∉ carries) (hCo : w ≠ co) :
    targetNot w (addGidneyCout0T A B carries cin co) := by
  induction B generalizing A carries cin with
  | nil => exact targetNot_nil w
  | cons b bs ih =>
    simp only [List.mem_cons, not_or] at hB
    cases bs with
    | nil =>
      unfold addGidneyCout0T
      cases hAh : A.head? with
      | none =>
        cases cin with
        | none => exact targetNot_nil w
        | some ci => intro i hi; simp at hi; rcases hi with rfl | rfl; exact hCo.symm; exact Ne.symm hB.1
      | some a =>
        cases cin with
        | none => intro i hi; simp at hi; rcases hi with rfl | rfl; exact hCo.symm; exact Ne.symm hB.1
        | some ci =>
          intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl; exact Ne.symm hB.1; exact hCo.symm; exact hCo.symm; exact Ne.symm hB.1
    | cons b' bs' =>
      cases carries with
      | nil => exact targetNot_nil w
      | cons c0 cs =>
        simp only [List.mem_cons, not_or] at hC
        unfold addGidneyCout0T
        apply targetNot_append
        · apply targetNot_append
          · cases hAh : A.head? with
            | none =>
              cases cin with
              | none => exact targetNot_nil w
              | some ci => intro i hi; simp at hi; subst hi; exact Ne.symm hC.1
            | some a =>
              have hwa : a ≠ w := fun h => hA (h ▸ mem_of_head?_eq hAh)
              cases cin with
              | none => intro i hi; simp at hi; subst hi; exact Ne.symm hC.1
              | some ci =>
                intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                rcases hi with rfl | rfl | rfl | rfl | rfl
                · exact hwa
                · exact Ne.symm hB.1
                · exact Ne.symm hC.1
                · exact Ne.symm hC.1
                · exact hwa
          · exact ih A.tail cs (some c0) (fun h => hA (List.mem_of_mem_tail h)) hB.2 hC.2
        · cases hAh : A.head? with
          | none =>
            cases cin with
            | none => exact targetNot_nil w
            | some ci => intro i hi; simp at hi; rcases hi with rfl | rfl; exact Ne.symm hC.1; exact Ne.symm hB.1
          | some a =>
            cases cin with
            | none => intro i hi; simp at hi; rcases hi with rfl | rfl; exact Ne.symm hC.1; exact Ne.symm hB.1
            | some ci => intro i hi; simp at hi; rcases hi with rfl | rfl | rfl; exact Ne.symm hC.1; exact Ne.symm hC.1; exact Ne.symm hB.1

theorem foldF3aRev0T_runSub (Wlo Q : List Wire) (o : F3aOut) (pool : Pool)
    (hW : Wlo.length = 256) (hp : 34 ≤ pool.length)
    (hnd : (Wlo ++ Q ++ o.wires ++ pool).Nodup) (s : State)
    (hzero : ∀ m, (run (foldF3aRev Wlo Q o pool).1 m s).basis o.u66 = false) :
    RunSub (foldF3aRev0T Wlo Q o pool).1 (foldF3aRev Wlo Q o pool).1 s := by
  unfold foldF3aRev0T
  unfold foldF3aRev at hzero ⊢
  dsimp only [alloc] at hzero ⊢
  set cs33 := pool.take 33
  set p10 := pool.drop 33
  set cs32 := cs33.take 32
  have hp10_len : 1 ≤ p10.length := by simp [p10]; omega
  obtain ⟨neg, p11, ha11⟩ : ∃ n p, alloc1 p10 = (n, p) := ⟨_, _, rfl⟩
  have hperm11 := alloc1_perm p10 hp10_len
  rw [ha11] at hperm11 ⊢ hzero; dsimp only at hperm11 ⊢ hzero
  have hnd_all : (Wlo ++ Q ++ [o.u1, o.u2, o.u3, o.u4, o.u5, o.bHi, o.u66] ++ (cs33 ++ neg :: p11)).Nodup := by
    have hp_all : List.Perm (cs33 ++ neg :: p11) pool :=
      (hperm11.2.append_left cs33).trans (by simp [cs33, p10])
    exact (hp_all.append_left _).nodup_iff.mpr hnd
  have hcs33_len : cs33.length = 33 := by simp [cs33]; omega
  have hcs32_len : cs32.length = 32 := by simp [cs32, hcs33_len]
  have hS33 : (slice Wlo 33 66).length = 33 := slice_length_of_le Wlo 33 66 (by omega)
  have hnd_sub : (slice Wlo 33 66 ++ cs32 ++ optL none ++ [o.u66]).Nodup :=
    nodup_of_count_le hnd_all (fun w => by
      have h1 := count_slice_le Wlo 33 66 w; have h2 := count_take_le cs33 32 w
      change cs32.count w ≤ cs33.count w at h2
      simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, count_cons_eq, List.count_nil]; omega)
  have hdisj_v : ∀ w ∈ optWires (v33OptWires o.u2 o.u3 o.u4 o.u5 neg),
      w ∉ slice Wlo 33 66 ++ cs32 ++ optL none ++ [o.u66] := fun w hw hm => by
    have hmem := v33OptWires_mem o.u2 o.u3 o.u4 o.u5 neg w hw
    exact not_mem_of_nodup_count_two hnd_all (a := [o.u2, o.u3, o.u4, o.u5, neg]) (fun x => by
      have h1 := count_slice_le Wlo 33 66 x; have h2 := count_take_le cs33 32 x
      change cs32.count x ≤ cs33.count x at h2
      simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, count_cons_eq, List.count_nil]; omega) hmem hm
  -- Commute `[.CX o.u1 o.u66, .CX neg o.u66]` across `subGidneyOpt ... ++ [.CX o.u3 o.u2]`!
  set pPre0 : Program := [.X o.u2, .CCX o.u2 o.u3 neg, .X o.u2, .CX o.u3 o.u2]
  set pSubOrig := subGidneyOpt (v33OptWires o.u2 o.u3 o.u4 o.u5 neg) (slice Wlo 33 66) cs32 none (some o.u66)
  set pSub0T := subGidneyOptCout0T (v33OptWires o.u2 o.u3 o.u4 o.u5 neg) (slice Wlo 33 66) cs32 none o.u66
  set pTail : Program := [.measureX neg [] [.Z o.u3, .CZ o.u2 o.u3]] ++
    subGidneyCout0T Q (slice Wlo 0 33) cs32 none o.u5 ++
    subGidneyCout0T Q (slice Wlo 4 37) cs32 none o.u4 ++
    addGidneyCout0T Q (slice Wlo 6 39) cs32 none o.u3 ++
    subGidneyCout0T Q (slice Wlo 10 43) cs32 none o.u2 ++
    subGidneyCout0T Q (slice Wlo 32 66) cs33 none o.u1
  have hu1_66 : o.u1 ≠ o.u66 := ne_of_nodup_count hnd_all (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
  have hneg_66 : neg ≠ o.u66 := ne_of_nodup_count hnd_all (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
  have hu3_66 : o.u3 ≠ o.u66 := ne_of_nodup_count hnd_all (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
  have hu2_66 : o.u2 ≠ o.u66 := ne_of_nodup_count hnd_all (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
  have hu1_u2 : o.u1 ≠ o.u2 := ne_of_nodup_count hnd_all (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
  have hneg_u2 : neg ≠ o.u2 := ne_of_nodup_count hnd_all (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
  have hblind_sub : blindTo o.u66 (pSubOrig ++ [.CX o.u3 o.u2]) := by
    apply blindTo_append
    · unfold pSubOrig subGidneyOpt
      exact blindTo_append (blindTo_append (fun i hi => by
        have h : ∀ l, blindTo o.u66 (notReg l) := fun l => by
          induction l with | nil => exact blindTo_nil _ | cons x xs ih =>
            intro j hj; simp [notReg] at hj; rcases hj with rfl | hj; trivial; exact ih j hj
        exact h _ i hi) (blindTo_addGidneyOpt o.u66 _ _ _ none hnd_sub hdisj_v))
        (fun i hi => by
          have h : ∀ l, blindTo o.u66 (notReg l) := fun l => by
            induction l with | nil => exact blindTo_nil _ | cons x xs ih =>
              intro j hj; simp [notReg] at hj; rcases hj with rfl | hj; trivial; exact ih j hj
          exact h _ i hi)
    · intro i hi; simp at hi; subst hi; exact hu3_66
  have hpres_sub : ∀ (w : Wire), w ∉ slice Wlo 33 66 ++ cs32 ++ optL none ++ [o.u66] → w ≠ o.u2 →
      ∀ m s0, (run (pSubOrig ++ [.CX o.u3 o.u2]) m s0).basis w = s0.basis w := by
    intro w hw hwu2 m s0
    obtain ⟨m1, m2, hr⟩ := run_append2 pSubOrig [.CX o.u3 o.u2] m s0
    rw [hr, run_preserves_of_targetNot (fun i hi => by simp at hi; subst hi; exact hwu2.symm)]
    unfold pSubOrig subGidneyOpt
    obtain ⟨ma, mb, mc, hr3⟩ := run_append3 (notReg (slice Wlo 33 66))
      (addGidneyOpt (v33OptWires o.u2 o.u3 o.u4 o.u5 neg) (slice Wlo 33 66) cs32 none (some o.u66))
      (notReg (slice Wlo 33 66)) m1 s0
    have hwS : w ∉ slice Wlo 33 66 := fun h => hw (by simp [h])
    rw [hr3, run_preserves_of_targetNot (targetNot_notReg w _ hwS),
        addGidneyOpt_preserves_outside w _ _ _ none o.u66 hnd_sub hw hdisj_v,
        run_preserves_of_targetNot (targetNot_notReg w _ hwS)]
  have hu1_not : o.u1 ∉ slice Wlo 33 66 ++ cs32 ++ optL none ++ [o.u66] :=
    not_mem_of_nodup_count_two hnd_all (a := [o.u1]) (fun x => by
      have h1 := count_slice_le Wlo 33 66 x; have h2 := count_take_le cs33 32 x
      change cs32.count x ≤ cs33.count x at h2
      simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, count_cons_eq, List.count_nil]; omega) (by simp)
  have hneg_not : neg ∉ slice Wlo 33 66 ++ cs32 ++ optL none ++ [o.u66] :=
    not_mem_of_nodup_count_two hnd_all (a := [neg]) (fun x => by
      have h1 := count_slice_le Wlo 33 66 x; have h2 := count_take_le cs33 32 x
      change cs32.count x ≤ cs33.count x at h2
      simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, count_cons_eq, List.count_nil]; omega) (by simp)
  have hcomm_both : ∀ m s0,
      run ([.CX o.u1 o.u66, .CX neg o.u66] ++ (pSubOrig ++ [.CX o.u3 o.u2])) m s0 =
        run ((pSubOrig ++ [.CX o.u3 o.u2]) ++ [.CX neg o.u66, .CX o.u1 o.u66]) m s0 := fun m s0 => by
    have h2 := run_cx_comm_of_blindTo neg o.u66 (pSubOrig ++ [.CX o.u3 o.u2]) hneg_66 hblind_sub (hpres_sub neg hneg_not hneg_u2)
    have h12 : ∀ s', run ([.CX o.u1 o.u66] ++ (pSubOrig ++ [.CX o.u3 o.u2] ++ [.CX neg o.u66])) m s' =
        run (((pSubOrig ++ [.CX o.u3 o.u2]) ++ [.CX neg o.u66]) ++ [.CX o.u1 o.u66]) m s' := fun s' => by
      have hbl : blindTo o.u66 (pSubOrig ++ [.CX o.u3 o.u2] ++ [.CX neg o.u66]) :=
        blindTo_append hblind_sub (fun i hi => by simp at hi; subst hi; exact hneg_66)
      have hpr : ∀ m' s'', (run (pSubOrig ++ [.CX o.u3 o.u2] ++ [.CX neg o.u66]) m' s'').basis o.u1 = s''.basis o.u1 := fun m' s'' => by
        obtain ⟨ma, mb, hr⟩ := run_append2 (pSubOrig ++ [.CX o.u3 o.u2]) [.CX neg o.u66] m' s''
        rw [hr, run_preserves_of_targetNot (fun i hi => by simp at hi; subst hi; exact hu1_66.symm)]
        exact hpres_sub o.u1 hu1_not hu1_u2 ma s''
      exact run_cx_comm_of_blindTo o.u1 o.u66 (pSubOrig ++ [.CX o.u3 o.u2] ++ [.CX neg o.u66]) hu1_66 hbl hpr m s'
    have hL : ([.CX o.u1 o.u66, .CX neg o.u66] ++ (pSubOrig ++ [.CX o.u3 o.u2]) : Program) =
        [.CX o.u1 o.u66] ++ ([.CX neg o.u66] ++ (pSubOrig ++ [.CX o.u3 o.u2])) := by simp [List.append_assoc]
    have hM : ([.CX o.u1 o.u66] ++ (pSubOrig ++ [.CX o.u3 o.u2] ++ [.CX neg o.u66]) : Program) =
        [.CX o.u1 o.u66] ++ ((pSubOrig ++ [.CX o.u3 o.u2]) ++ [.CX neg o.u66]) := by simp [List.append_assoc]
    have hR : (((pSubOrig ++ [.CX o.u3 o.u2]) ++ [.CX neg o.u66]) ++ [.CX o.u1 o.u66] : Program) =
        (pSubOrig ++ [.CX o.u3 o.u2]) ++ [.CX neg o.u66, .CX o.u1 o.u66] := by simp [List.append_assoc]
    calc run ([.CX o.u1 o.u66, .CX neg o.u66] ++ (pSubOrig ++ [.CX o.u3 o.u2])) m s0
        = run ([.CX neg o.u66] ++ (pSubOrig ++ [.CX o.u3 o.u2])) m (run [.CX o.u1 o.u66] [] s0) := by
            rw [hL, run_append, show measurementCount [.CX o.u1 o.u66] = 0 from rfl, List.take_zero, List.drop_zero]
      _ = run ((pSubOrig ++ [.CX o.u3 o.u2]) ++ [.CX neg o.u66]) m (run [.CX o.u1 o.u66] [] s0) := h2 m _
      _ = run ([.CX o.u1 o.u66] ++ (pSubOrig ++ [.CX o.u3 o.u2] ++ [.CX neg o.u66])) m s0 := by
            symm; rw [hM, run_append, show measurementCount [.CX o.u1 o.u66] = 0 from rfl, List.take_zero, List.drop_zero]
      _ = run ((pSubOrig ++ [.CX o.u3 o.u2]) ++ [.CX neg o.u66, .CX o.u1 o.u66]) m s0 := by
            rw [h12 s0, hR]
  -- `pTail` and `[.CX o.u3 o.u2]` never target `o.u66`
  have h66_W : o.u66 ∉ Wlo := not_mem_of_nodup_count_two hnd_all (a := [o.u66]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp)
  have h66_Q : o.u66 ∉ Q := not_mem_of_nodup_count_two hnd_all (a := [o.u66]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp)
  have h66_cs33 : o.u66 ∉ cs33 := not_mem_of_nodup_count_two hnd_all (a := [o.u66]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp)
  have h66_cs32 : o.u66 ∉ cs32 := fun hm => h66_cs33 (List.mem_of_mem_take hm)
  have h66_sl : ∀ a b, o.u66 ∉ slice Wlo a b := fun a b hm => h66_W (mem_of_mem_slice hm)
  have hu5_66 : o.u66 ≠ o.u5 := ne_of_nodup_count hnd_all (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
  have hu4_66 : o.u66 ≠ o.u4 := ne_of_nodup_count hnd_all (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
  have htn_tail : targetNot o.u66 ([.CX o.u3 o.u2] ++ pTail) := by
    apply targetNot_append (fun i hi => by simp at hi; subst hi; exact hu2_66)
    unfold pTail
    exact targetNot_append (targetNot_append (targetNot_append (targetNot_append (targetNot_append
      (fun i hi => by simp at hi; subst hi; exact hneg_66)
      (targetNot_subGidneyCout0T o.u66 Q (slice Wlo 0 33) cs32 none o.u5 h66_Q (h66_sl 0 33) h66_cs32 hu5_66))
      (targetNot_subGidneyCout0T o.u66 Q (slice Wlo 4 37) cs32 none o.u4 h66_Q (h66_sl 4 37) h66_cs32 hu4_66))
      (targetNot_addGidneyCout0T o.u66 Q (slice Wlo 6 39) cs32 none o.u3 h66_Q (h66_sl 6 39) h66_cs32 hu3_66.symm))
      (targetNot_subGidneyCout0T o.u66 Q (slice Wlo 10 43) cs32 none o.u2 h66_Q (h66_sl 10 43) h66_cs32 hu2_66.symm))
      (targetNot_subGidneyCout0T o.u66 Q (slice Wlo 32 66) cs33 none o.u1 h66_Q (h66_sl 32 66) h66_cs33 hu1_66.symm)
  -- Reassociate both sides around `pPre1`, the middle block, and `pTail`
  set pPre1 : Program := pPre0 ++ [.CX o.u1 o.u66, .CX neg o.u66]
  have hLHS : ([.X o.u2, .CCX o.u2 o.u3 neg, .X o.u2, .CX o.u3 o.u2, .CX o.u1 o.u66, .CX neg o.u66] ++
      pSub0T ++ [.CX o.u3 o.u2, .measureX neg [] [.Z o.u3, .CZ o.u2 o.u3]] ++
      subGidneyCout0T Q (slice Wlo 0 33) cs32 none o.u5 ++
      subGidneyCout0T Q (slice Wlo 4 37) cs32 none o.u4 ++
      addGidneyCout0T Q (slice Wlo 6 39) cs32 none o.u3 ++
      subGidneyCout0T Q (slice Wlo 10 43) cs32 none o.u2 ++
      subGidneyCout0T Q (slice Wlo 32 66) cs33 none o.u1 : Program) =
      pPre1 ++ (pSub0T ++ ([.CX o.u3 o.u2] ++ pTail)) := by
    simp [pPre1, pPre0, pTail, List.append_assoc]
  have hMidEq : (pPre1 ++ (pSubOrig ++ ([.CX o.u3 o.u2] ++ pTail)) : Program) =
      pPre0 ++ (([.CX o.u1 o.u66, .CX neg o.u66] ++ (pSubOrig ++ [.CX o.u3 o.u2])) ++ pTail) := by
    simp [pPre1, List.append_assoc]
  have hRHS : (pPre0 ++ pSubOrig ++ [.CX o.u3 o.u2, .CX neg o.u66, .CX o.u1 o.u66, .measureX neg [] [.Z o.u3, .CZ o.u2 o.u3]] ++
      subGidneyCout0T Q (slice Wlo 0 33) cs32 none o.u5 ++
      subGidneyCout0T Q (slice Wlo 4 37) cs32 none o.u4 ++
      addGidneyCout0T Q (slice Wlo 6 39) cs32 none o.u3 ++
      subGidneyCout0T Q (slice Wlo 10 43) cs32 none o.u2 ++
      subGidneyCout0T Q (slice Wlo 32 66) cs33 none o.u1 : Program) =
      pPre0 ++ (((pSubOrig ++ [.CX o.u3 o.u2]) ++ [.CX neg o.u66, .CX o.u1 o.u66]) ++ pTail) := by
    simp [pPre0, pTail, List.append_assoc]
  have hMidRunEq : ∀ m,
      run (pPre1 ++ (pSubOrig ++ ([.CX o.u3 o.u2] ++ pTail))) m s =
        run (pPre0 ++ (((pSubOrig ++ [.CX o.u3 o.u2]) ++ [.CX neg o.u66, .CX o.u1 o.u66]) ++ pTail)) m s := fun m => by
    rw [hMidEq]
    have hmc : measurementCount ([.CX o.u1 o.u66, .CX neg o.u66] ++ (pSubOrig ++ [.CX o.u3 o.u2])) =
        measurementCount ((pSubOrig ++ [.CX o.u3 o.u2]) ++ [.CX neg o.u66, .CX o.u1 o.u66]) := by
      simp [measurementCount_append, measurementCount]
    rw [run_append pPre0, run_append pPre0, run_append _ pTail, run_append _ pTail, hmc, hcomm_both]
  rw [hLHS, hRHS]
  apply RunSub.trans _ (RunSub.of_eq hMidRunEq)
  apply RunSub.append (RunSub.refl pPre1 s)
  intro mPre
  apply RunSub.append _ (fun _ => RunSub.refl ([.CX o.u3 o.u2] ++ pTail) _)
  apply subGidneyOptCout0T_runSub _ _ _ none o.u66 hnd_sub hdisj_v (by omega)
  intro mSub
  let nPre := measurementCount pPre1
  let mPrep := (mPre ++ List.replicate nPre false).take nPre
  have hmPrep : mPrep.length = nPre := by simp [mPrep]
  let nSub := measurementCount pSubOrig
  let mSubp := (mSub ++ List.replicate nSub false).take nSub
  have hmSubp : mSubp.length = nSub := by simp [mSubp]
  have hz := hzero (mPrep ++ (mSubp ++ []))
  rw [hRHS, ← hMidRunEq (mPrep ++ (mSubp ++ []))] at hz
  rw [run_append, List.take_left' hmPrep, List.drop_left' hmPrep,
      show run pPre1 mPrep s = run pPre1 mPre s by
        rw [show mPrep = (mPre ++ List.replicate nPre false).take _ from rfl, run_take, run_pad_false],
      run_append, List.take_left' hmSubp, List.drop_left' hmSubp,
      show run pSubOrig mSubp _ = run pSubOrig mSub _ by
        rw [show mSubp = (mSub ++ List.replicate nSub false).take _ from rfl, run_take, run_pad_false],
      run_preserves_of_targetNot htn_tail] at hz
  exact hz

/-! ### 3B.7 `qprogTqCtrl0T` (`eraseDecBorrow` + `carryOutFlagConstKCout0T` + `cuccaroLtCtrlHybrid0_0T`, `-3 T, +3 M`) -/

theorem eraseDecBorrow_snd (reg : List Wire) (bin bout : Wire) (pool : Pool) :
    (eraseDecBorrow reg bin bout pool).2 = (uncompDec1Bout reg bin bout pool).2 := by
  unfold eraseDecBorrow uncompDec1Bout; dsimp only; split_ifs <;> rfl

theorem eraseDecBorrowAux_runSub (reg cs : List Wire) (bin bout : Wire)
    (hnd : (reg ++ cs ++ [bin, bout]).Nodup) (hcs : reg.length - 1 ≤ cs.length) (s : State)
    (hzero : ∀ m, (run (uncompDec1BoutAux reg cs bin bout) m s).basis bout = false) :
    RunSub (eraseDecBorrowAux reg cs bin bout) (uncompDec1BoutAux reg cs bin bout) s := by
  induction reg generalizing cs bin s with
  | nil => exact RunSub.refl _ s
  | cons r rs ih =>
    cases rs with
    | nil =>
      unfold eraseDecBorrowAux
      unfold uncompDec1BoutAux at hzero ⊢
      have hbi_bo : bin ≠ bout := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
      have hr_bo  : r ≠ bout := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
      exact RunSub.ccx_to_measureX bin r bout s hbi_bo hr_bo (hzero [])
    | cons r' rs' =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        unfold eraseDecBorrowAux
        unfold uncompDec1BoutAux at hzero ⊢
        dsimp only at hzero ⊢
        have hco_bo : co ≠ bout := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hnd' : ((r' :: rs') ++ cs' ++ [co, bout]).Nodup :=
          nodup_of_count_le hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        simp only [List.append_assoc] at hzero ⊢
        apply RunSub.append (RunSub.refl [.CCX bin r co] s)
        intro _
        apply RunSub.append _ (fun _ => RunSub.refl [.measureX co [] [.CZ bin r]] _)
        apply ih cs' co hnd' (by simp at hcs ⊢; omega) _
        intro m1
        let n1 := measurementCount (uncompDec1BoutAux (r' :: rs') cs' co bout)
        let m1p := (m1 ++ List.replicate n1 false).take n1
        have hm1p : m1p.length = n1 := by simp [m1p]
        have hz := hzero (m1p ++ [])
        rw [run_append, show measurementCount [.CCX bin r co] = 0 from rfl, List.take_zero, List.drop_zero,
            run_append, List.take_left' hm1p, List.drop_left' hm1p,
            show run (uncompDec1BoutAux (r' :: rs') cs' co bout) m1p _ =
                 run (uncompDec1BoutAux (r' :: rs') cs' co bout) m1 _ by
              rw [show m1p = (m1 ++ List.replicate n1 false).take _ from rfl, run_take, run_pad_false],
            run_preserves_of_targetNot (fun i hi => by simp at hi; subst hi; exact hco_bo)] at hz
        exact hz

theorem eraseDecBorrow_runSub (reg : List Wire) (bin bout : Wire) (pool : Pool)
    (hnd : (reg ++ [bin, bout] ++ pool).Nodup) (hp : reg.length - 1 ≤ pool.length) (s : State)
    (hzero : ∀ m, (run (uncompDec1Bout reg bin bout pool).1 m s).basis bout = false) :
    RunSub (eraseDecBorrow reg bin bout pool).1 (uncompDec1Bout reg bin bout pool).1 s := by
  unfold eraseDecBorrow
  unfold uncompDec1Bout at hzero ⊢
  dsimp only at hzero ⊢
  split_ifs at hzero ⊢ with hm
  · exact eraseDecBorrowAux_runSub reg [] bin bout
      (nodup_of_count_le hnd (fun w => by simp [List.count_append, count_cons_eq])) (by simp; omega) s hzero
  · dsimp only [alloc] at hzero ⊢
    have hcs_len : (pool.take (reg.length - 1)).length = reg.length - 1 := by simp; omega
    exact eraseDecBorrowAux_runSub reg (pool.take (reg.length - 1)) bin bout
      (nodup_of_count_le hnd (fun w => by have _o1 := count_take_le pool (reg.length - 1) w; simp [List.count_append, count_cons_eq] at _o1 ⊢; clear * - _o1; omega))
      (by omega) s hzero

private theorem targetNot_carryOutFlagConstKAux (w flag : Wire) (constVal : Nat) (B cs : List Wire)
    (cin : Option Wire) (cout : Wire)
    (hf : w ≠ flag) (hB : w ∉ B) (hC : w ∉ cs) (hCo : w ≠ cout) :
    targetNot w (carryOutFlagConstKAux flag constVal B cs cin cout) := by
  induction B generalizing constVal cs cin with
  | nil => exact targetNot_nil w
  | cons b bs ih =>
    simp only [List.mem_cons, not_or] at hB
    cases bs with
    | nil =>
      unfold carryOutFlagConstKAux; dsimp only
      split_ifs
      · cases cin with
        | none => intro i hi; simp at hi; subst hi; exact hCo.symm
        | some ci =>
          intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hf.symm
          · exact Ne.symm hB.1
          · exact hCo.symm
          · exact hCo.symm
          · exact hf.symm
          · exact Ne.symm hB.1
      · cases cin with
        | none => exact targetNot_nil w
        | some ci => intro i hi; simp at hi; subst hi; exact hCo.symm
    | cons b' bs' =>
      cases cs with
      | nil => exact targetNot_nil w
      | cons co cs' =>
        simp only [List.mem_cons, not_or] at hC
        unfold carryOutFlagConstKAux; dsimp only
        apply targetNot_append
        · apply targetNot_append
          · split_ifs
            · cases cin with
              | none => intro i hi; simp at hi; subst hi; exact Ne.symm hC.1
              | some ci =>
                intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
                rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
                · exact hf.symm
                · exact Ne.symm hB.1
                · exact Ne.symm hC.1
                · exact Ne.symm hC.1
                · exact hf.symm
                · exact Ne.symm hB.1
            · cases cin with
              | none => exact targetNot_nil w
              | some ci => intro i hi; simp at hi; subst hi; exact Ne.symm hC.1
          · exact ih (constVal / 2) cs' (some co) hB.2 hC.2
        · split_ifs
          · cases cin with
            | none => intro i hi; simp at hi; subst hi; exact Ne.symm hC.1
            | some ci => intro i hi; simp at hi; subst hi; exact Ne.symm hC.1
          · cases cin with
            | none => exact targetNot_nil w
            | some ci => intro i hi; simp at hi; subst hi; exact Ne.symm hC.1

theorem carryOut_base_0T_eq (flag b ci co : Wire) (s : State) (m : List Bool)
    (hfc : flag ≠ co) (hbc : b ≠ co) (hcic : ci ≠ co) (hfb : flag ≠ b) (hcib : ci ≠ b) (hcif : ci ≠ flag)
    (h0 : (run [.CX ci flag, .CX ci b, .CCX flag b co, .CX ci co, .CX ci flag, .CX ci b] [] s).basis co = false) :
    run [.measureX co [] [.CZ flag b, .CZ flag ci, .CZ b ci]] m s =
      run [.CX ci flag, .CX ci b, .CCX flag b co, .CX ci co, .CX ci flag, .CX ci b] [] s := by
  simp only [run, measureAndCorrect, writeBit] at h0 ⊢
  simp only [Function.update_self, Function.update_of_ne hfc, Function.update_of_ne hfc.symm,
    Function.update_of_ne hbc, Function.update_of_ne hbc.symm,
    Function.update_of_ne hcic, Function.update_of_ne hcic.symm,
    Function.update_of_ne hfb, Function.update_of_ne hfb.symm,
    Function.update_of_ne hcib, Function.update_of_ne hcib.symm,
    Function.update_of_ne hcif, Function.update_of_ne hcif.symm] at h0 ⊢
  cases hm : m.headD false
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.xor_false, correct]
    apply state_ext
    · rfl
    · funext w
      by_cases hwco : w = co
      · subst hwco
        simp only [Function.update_of_ne hbc.symm, Function.update_of_ne hfc.symm, Function.update_self]
        exact h0.symm
      · by_cases hwb : w = b
        · subst hwb
          simp only [Function.update_self, Function.update_of_ne hbc, Function.update_of_ne hfb.symm]
          cases s.basis w <;> cases s.basis ci <;> rfl
        · by_cases hwf : w = flag
          · subst hwf
            simp only [Function.update_of_ne hfb, Function.update_of_ne hfc, Function.update_self]
            cases s.basis w <;> cases s.basis ci <;> rfl
          · simp only [Function.update_of_ne hwb, Function.update_of_ne hwco, Function.update_of_ne hwf]
  · simp only [↓reduceIte, Bool.true_and, correct, Function.update_self,
      Function.update_of_ne hfc, Function.update_of_ne hbc, Function.update_of_ne hcic,
      Function.update_of_ne hfb, Function.update_of_ne hcib, Function.update_of_ne hcif,
      Function.update_of_ne hfc.symm, Function.update_of_ne hbc.symm, Function.update_of_ne hcic.symm,
      Function.update_of_ne hfb.symm, Function.update_of_ne hcib.symm, Function.update_of_ne hcif.symm]
    apply state_ext
    · cases s.phase <;> cases hf : s.basis flag <;> cases hb : s.basis b <;> cases hci : s.basis ci <;> cases hco : s.basis co <;> simp [hf, hb, hci, hco] at h0 ⊢
    · funext w
      by_cases hwco : w = co
      · subst hwco
        simp only [Function.update_of_ne hbc.symm, Function.update_of_ne hfc.symm, Function.update_self]
        exact h0.symm
      · by_cases hwb : w = b
        · subst hwb
          simp only [Function.update_self, Function.update_of_ne hbc, Function.update_of_ne hfb.symm]
          cases s.basis w <;> cases s.basis ci <;> rfl
        · by_cases hwf : w = flag
          · subst hwf
            simp only [Function.update_of_ne hfb, Function.update_of_ne hfc, Function.update_self]
            cases s.basis w <;> cases s.basis ci <;> rfl
          · simp only [Function.update_of_ne hwb, Function.update_of_ne hwco, Function.update_of_ne hwf]

def carryOutFlagConstKAux0T (flag : Wire) (constVal : Nat) (B cs : List Wire)
    (cin : Option Wire) (cout : Wire) : Program :=
  match B with
  | [] => []
  | [b] =>
      let bit := constVal % 2 == 1
      if bit then
        match cin with
        | none    => [.measureX cout [] [.CZ flag b]]
        | some ci => [.measureX cout [] [.CZ flag b, .CZ flag ci, .CZ b ci]]
      else
        match cin with
        | none    => []
        | some ci => [.measureX cout [] [.CZ ci b]]
  | b :: b' :: bs =>
      match cs with
      | [] => []
      | co :: cs' =>
          let bit := constVal % 2 == 1
          let fwd : Program :=
            if bit then
              match cin with
              | none    => [.CCX flag b co]
              | some ci => [.CX ci flag, .CX ci b, .CCX flag b co, .CX ci co, .CX ci flag, .CX ci b]
            else
              match cin with
              | none    => []
              | some ci => [.CCX ci b co]
          let bwd : Program :=
            if bit then
              match cin with
              | none    => [.measureX co [] [.CZ flag b]]
              | some ci => [.measureX co [] [.CZ flag b, .CZ flag ci, .CZ b ci]]
            else
              match cin with
              | none    => []
              | some ci => [.measureX co [] [.CZ ci b]]
          fwd ++ carryOutFlagConstKAux0T flag (constVal / 2) (b' :: bs) cs' (some co) cout ++ bwd

def carryOutFlagConstKCout0T (flag : Wire) (constVal : Nat) (B cs : List Wire) (cout : Wire) : Program :=
  carryOutFlagConstKAux0T flag constVal B cs none cout

def carryOutFlagConstKAux0TCnt (constVal : Nat) : Nat → Bool → Counts
  | 0, _ => Counts.zero
  | 1, hasCin =>
      match (constVal % 2 == 1), hasCin with
      | true,  false => ⟨0, 1, 2⟩
      | true,  true  => ⟨0, 1, 4⟩
      | false, false => Counts.zero
      | false, true  => ⟨0, 1, 2⟩
  | n + 2, hasCin =>
      let step : Counts :=
        match (constVal % 2 == 1), hasCin with
        | true,  false => ⟨1, 1, 3⟩
        | true,  true  => ⟨1, 1, 10⟩
        | false, false => Counts.zero
        | false, true  => ⟨1, 1, 3⟩
      step.add (carryOutFlagConstKAux0TCnt (constVal / 2) (n + 1) true)

def carryOutFlagConstKCout0TCnt (constVal bLen : Nat) : Counts :=
  carryOutFlagConstKAux0TCnt constVal bLen false

theorem carryOutFlagConstKAux0T_runSub (flag : Wire) (constVal : Nat) (B cs : List Wire)
    (cin : Option Wire) (cout : Wire)
    (hnd : ([flag, cout] ++ B ++ cs ++ optL cin).Nodup) (hcs : B.length - 1 ≤ cs.length) (s : State)
    (hzero : ∀ m, (run (carryOutFlagConstKAux flag constVal B cs cin cout) m s).basis cout = false) :
    RunSub (carryOutFlagConstKAux0T flag constVal B cs cin cout)
           (carryOutFlagConstKAux flag constVal B cs cin cout) s := by
  induction B generalizing constVal cs cin s with
  | nil => exact RunSub.refl [] s
  | cons b bs ih =>
    cases bs with
    | nil =>
      unfold carryOutFlagConstKAux0T
      unfold carryOutFlagConstKAux at hzero ⊢
      dsimp only at hzero ⊢
      have hfc : flag ≠ cout := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq])
      have hbc : b ≠ cout := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
      have hfb : flag ≠ b := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
      split_ifs at hzero ⊢
      · cases cin with
        | none => exact RunSub.ccx_to_measureX flag b cout s hfc hbc (hzero [])
        | some ci =>
          have hcic : ci ≠ cout := ne_of_nodup_count hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          have hcib : ci ≠ b := ne_of_nodup_count hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          have hcif : ci ≠ flag := ne_of_nodup_count hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          exact fun m' => ⟨[], carryOut_base_0T_eq flag b ci cout s m' hfc hbc hcic hfb hcib hcif (hzero [])⟩
      · cases cin with
        | none => exact RunSub.refl [] s
        | some ci =>
          have hcic : ci ≠ cout := ne_of_nodup_count hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          exact RunSub.ccx_to_measureX ci b cout s hcic hbc (hzero [])
    | cons b' bs' =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        have hco_ne : co ≠ cout := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hnd' : ([flag, cout] ++ (b' :: bs') ++ cs' ++ optL (some co)).Nodup :=
          nodup_of_count_le hnd (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
        set fwd : Program :=
          if (constVal % 2 == 1) then
            match cin with
            | none    => [.CCX flag b co]
            | some ci => [.CX ci flag, .CX ci b, .CCX flag b co, .CX ci co, .CX ci flag, .CX ci b]
          else
            match cin with
            | none    => []
            | some ci => [.CCX ci b co]
        set bwd : Program :=
          if (constVal % 2 == 1) then
            match cin with
            | none    => [.measureX co [] [.CZ flag b]]
            | some ci => [.measureX co [] [.CZ flag b, .CZ flag ci, .CZ b ci]]
          else
            match cin with
            | none    => []
            | some ci => [.measureX co [] [.CZ ci b]]
        have hfwd_mc : measurementCount fwd = 0 := by
          dsimp only [fwd]; split_ifs <;> cases cin <;> rfl
        have htn_bwd : targetNot cout bwd := by
          dsimp only [bwd]; split_ifs <;> cases cin
          · intro i hi; simp at hi; subst hi; exact hco_ne
          · intro i hi; simp at hi; subst hi; exact hco_ne
          · exact targetNot_nil cout
          · intro i hi; simp at hi; subst hi; exact hco_ne
        have hEqL : carryOutFlagConstKAux0T flag constVal (b :: b' :: bs') (co :: cs') cin cout =
            fwd ++ (carryOutFlagConstKAux0T flag (constVal / 2) (b' :: bs') cs' (some co) cout ++ bwd) := by
          conv_lhs => unfold carryOutFlagConstKAux0T
          dsimp only; cases hbt : (constVal % 2 == 1) <;> cases cin <;> simp [fwd, bwd, hbt, List.append_assoc]
        have hEqR : carryOutFlagConstKAux flag constVal (b :: b' :: bs') (co :: cs') cin cout =
            fwd ++ (carryOutFlagConstKAux flag (constVal / 2) (b' :: bs') cs' (some co) cout ++ bwd) := by
          conv_lhs => unfold carryOutFlagConstKAux
          dsimp only; cases hbt : (constVal % 2 == 1) <;> cases cin <;> simp [fwd, bwd, hbt, List.append_assoc]
        rw [hEqL, hEqR]
        apply RunSub.append (RunSub.refl fwd s)
        intro mF
        apply RunSub.append _ (fun _ => RunSub.refl bwd _)
        apply ih (constVal / 2) cs' (some co) hnd' (by simp at hcs ⊢; omega) _
        intro m1
        let n1 := measurementCount (carryOutFlagConstKAux flag (constVal / 2) (b' :: bs') cs' (some co) cout)
        let m1p := (m1 ++ List.replicate n1 false).take n1
        have hm1p : m1p.length = n1 := by simp [m1p]
        have hz := hzero (m1p ++ [])
        have hmF_eq : run fwd mF s = run fwd [] s := by
          rw [← run_take, hfwd_mc, List.take_zero]
        rw [hEqR,
            run_append, hfwd_mc, List.take_zero, List.drop_zero, ← hmF_eq,
            run_append, List.take_left' hm1p, List.drop_left' hm1p,
            show run _ m1p _ = run _ m1 _ by
              rw [show m1p = (m1 ++ List.replicate n1 false).take _ from rfl, run_take, run_pad_false],
            run_preserves_of_targetNot htn_bwd] at hz
        exact hz

theorem carryOutFlagConstKAux0T_stat {U : List Wire} (flag : Wire) (constVal : Nat)
    (B cs : List Wire) (cin : Option Wire) (cout : Wire)
    (hctx : CtxOK U ([flag, cout] ++ B ++ cs ++ optL cin))
    (hc : B.length - 1 ≤ cs.length) :
    ProgStat U (carryOutFlagConstKAux0T flag constVal B cs cin cout)
      (carryOutFlagConstKAux0TCnt constVal B.length cin.isSome) := by
  induction B generalizing constVal cs cin with
  | nil => exact ProgStat.nil U
  | cons b bs ih =>
    have hfU : flag ∈ U := hctx.sub flag (by simp)
    have hbU : b ∈ U := hctx.sub b (by simp)
    have hcoU : cout ∈ U := hctx.sub cout (by simp)
    have hfb : flag ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
    cases bs with
    | nil =>
      unfold carryOutFlagConstKAux0T carryOutFlagConstKAux0TCnt
      cases hbit : (constVal % 2 == 1)
      · cases cin with
        | none => exact (ProgStat.nil U).of_eq (by simp [hbit])
        | some ci =>
          have hciU : ci ∈ U := hctx.sub ci (by simp)
          have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          exact (ProgStat.measureX_CZ hcoU hciU hbU hcb).of_eq (by simp [hbit])
      · cases cin with
        | none => exact (ProgStat.measureX_CZ hcoU hfU hbU hfb).of_eq (by simp [hbit])
        | some ci =>
          have hciU : ci ∈ U := hctx.sub ci (by simp)
          have hfc : flag ≠ ci := CtxOK.ne_of_count_le hctx (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          have hbc : b ≠ ci := CtxOK.ne_of_count_le hctx (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
          exact (ProgStat.measureX_CZ3 hcoU hfU hbU hciU hfb hfc hbc).of_eq (by simp [hbit])
    | cons b' bs' =>
      cases cs with
      | nil => simp at hc
      | cons co cs' =>
        have hco'U : co ∈ U := hctx.sub co (by simp)
        have hfco' : flag ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hbco' : b ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hctxNext : CtxOK U ([flag, cout] ++ (b' :: bs') ++ cs' ++ optL (some co)) :=
          CtxOK.of_count_le hctx (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
        have hrec := ih (constVal / 2) cs' (some co) hctxNext (by simp at hc ⊢; omega)
        unfold carryOutFlagConstKAux0T
        cases hbit : (constVal % 2 == 1)
        · cases cin with
          | none =>
            simpa only [hbit, Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil,
              List.length_cons, carryOutFlagConstKAux0TCnt, Option.isSome_none, Option.isSome_some,
              Counts.zero_add] using hrec
          | some ci =>
            have hciU : ci ∈ U := hctx.sub ci (by simp)
            have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
            have hcco' : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
            exact (ProgStat.append (ProgStat.CCX hciU hbU hco'U hcb hcco' hbco')
              (ProgStat.append hrec (ProgStat.measureX_CZ hco'U hciU hbU hcb))).of_eq (by
                simp only [List.length_cons, carryOutFlagConstKAux0TCnt, hbit, Option.isSome_some, Counts.add]
                congr 1 <;> omega)
        · cases cin with
          | none =>
            exact (ProgStat.append (ProgStat.CCX hfU hbU hco'U hfb hfco' hbco')
              (ProgStat.append hrec (ProgStat.measureX_CZ hco'U hfU hbU hfb))).of_eq (by
                simp only [List.length_cons, carryOutFlagConstKAux0TCnt, hbit, Option.isSome_none,
                  Option.isSome_some, Counts.add]
                congr 1 <;> omega)
          | some ci =>
            have hciU : ci ∈ U := hctx.sub ci (by simp)
            have hcf : ci ≠ flag := CtxOK.ne_of_count_le hctx (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
            have hcb : ci ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
            have hcco' : ci ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq]; clear * -; omega)
            have hfwd : ProgStat U [.CX ci flag, .CX ci b, .CCX flag b co, .CX ci co, .CX ci flag, .CX ci b] ⟨1, 0, 6⟩ :=
              (ProgStat.append (ProgStat.CX hciU hfU hcf)
                (ProgStat.append (ProgStat.CX hciU hbU hcb)
                  (ProgStat.append (ProgStat.CCX hfU hbU hco'U hfb hfco' hbco')
                    (ProgStat.append (ProgStat.CX hciU hco'U hcco')
                      (ProgStat.append (ProgStat.CX hciU hfU hcf) (ProgStat.CX hciU hbU hcb)))))).of_eq rfl
            have hbwd := ProgStat.measureX_CZ3 hco'U hfU hbU hciU hfb hcf.symm hcb.symm
            exact (ProgStat.append hfwd (ProgStat.append hrec hbwd)).of_eq (by
              simp only [List.length_cons, carryOutFlagConstKAux0TCnt, hbit, Option.isSome_some, Counts.add]
              congr 1 <;> omega)

theorem carryOutFlagConstKCout0T_stat {U : List Wire} (flag : Wire) (constVal : Nat) (B cs : List Wire)
    (cout : Wire) (hctx : CtxOK U ([flag, cout] ++ B ++ cs)) (hc : B.length - 1 ≤ cs.length) :
    ProgStat U (carryOutFlagConstKCout0T flag constVal B cs cout)
      (carryOutFlagConstKCout0TCnt constVal B.length) :=
  carryOutFlagConstKAux0T_stat flag constVal B cs none cout
    (CtxOK.of_count_le hctx (fun w => by simp only [List.count_append, optL_none, W4_Toom4_Square.optL_none, List.count_nil]; clear * -; omega)) hc

def subFlagC256_0T (flag : Wire) (B : List Wire) (pool : Pool) : Program × Pool :=
  if 24 ≤ pool.length then
    let (bw10, bw32, bw33, p1) := alloc3 pool
    let (cs10, p2) := alloc 10 p1
    let pStep1 := subFlagConstK flag 977 (slice B 0 11) cs10 (some bw10)
    let p3 := release cs10 p2
    let (pStep2, p4) := dec1BankFwd (slice B 11 32) bw10 (some bw32) p3
    let b32 := (B.drop 32).headD 0
    let pStep3 : Program :=
      [.CX bw32 flag, .X b32, .CCX flag b32 bw33, .X b32, .CX bw32 bw33, .CX flag b32, .CX bw32 flag]
    let (pStep4, p6) := dec1Kbank (slice B 33 256) bw33 none p4
    let pStep5 : Program := [.measureX bw33 [] [.Z bw32, .CZ flag b32, .CZ bw32 b32]]
    let (pStep6, p8) := eraseDecBorrow (slice B 11 32) bw10 bw32 p6
    let (cs10d, p9) := alloc 10 p8
    let pStep7 := carryOutFlagConstKCout0T flag 977 (slice B 0 11) cs10d bw10
    let p10 := release cs10d p9
    let p11 := release [bw33, bw32, bw10] p10
    (pStep1 ++ pStep2 ++ pStep3 ++ pStep4 ++ pStep5 ++ pStep6 ++ pStep7, p11)
  else
    subFlagC256 flag B pool

def subFlagC256_0TCnt (av : Nat) : Bool × Counts × Nat :=
  if 24 ≤ av then
    let av1 := av - 3
    let c1 := subFlagConstKCnt 977 11 true
    let c2 := dec1BankFwdAuxCnt 21 true
    let c3 : Counts := ⟨1, 0, 7⟩
    let (ok4, c4, av6) := dec1KbankCnt 223 false av1
    let c5 : Counts := ⟨0, 1, 4⟩
    let ok6 := decide (20 ≤ av6)
    let c6 := eraseDecBorrowCnt 21
    let ok7 := decide (10 ≤ av6)
    let c7 := carryOutFlagConstKCout0TCnt 977 11
    (ok4 && ok6 && ok7, (((((c1.add c2).add c3).add c4).add c5).add c6).add c7, av6 + 3)
  else
    subFlagC256Cnt av

private theorem banks22FwdLoop_single (B : List Wire) (bw10 bw32 : Wire) (p3 : Pool) (hp3 : 20 ≤ p3.length) :
    banks22FwdLoop 21 B 11 bw10 bw32 p3 =
      let (p, p') := dec1BankFwd (slice B 11 32) bw10 (some bw32) p3
      (p, [⟨11, 21, bw10, bw32, false⟩], p') := by
  unfold banks22FwdLoop
  simp only [show ¬ (11 ≥ 32) by decide, ↓reduceIte, show 32 - 11 - 1 ≤ p3.length by omega]

private theorem banks22RevLoop_single (B : List Wire) (bw10 bw32 : Wire) (p6 : Pool) :
    banks22RevLoop B [⟨11, 21, bw10, bw32, false⟩] p6 =
      ((uncompDec1Bout (slice B 11 32) bw10 bw32 p6).1 ++ [],
       (uncompDec1Bout (slice B 11 32) bw10 bw32 p6).2) := by
  simp [banks22RevLoop]

private theorem dec1BankFwd_perm (reg : List Wire) (bin : Wire) (bout : Option Wire) (pool : Pool) :
    List.Perm (dec1BankFwd reg bin bout pool).2 pool := by
  unfold dec1BankFwd; dsimp only; split_ifs
  · exact List.Perm.refl _
  · dsimp only [alloc, release]
    exact ((List.reverse_perm _).append_right _).trans (by rw [List.take_append_drop])

private theorem uncompDec1Bout_perm (reg : List Wire) (bin bout : Wire) (pool : Pool) :
    List.Perm (uncompDec1Bout reg bin bout pool).2 pool := by
  unfold uncompDec1Bout; dsimp only; split_ifs
  · exact List.Perm.refl _
  · dsimp only [alloc, release]
    exact ((List.reverse_perm _).append_right _).trans (by rw [List.take_append_drop])

theorem subFlagC256_0T_snd (flag : Wire) (B : List Wire) (pool : Pool) :
    (subFlagC256_0T flag B pool).2 = (subFlagC256 flag B pool).2 := by
  unfold subFlagC256_0T
  split_ifs with h24
  · unfold subFlagC256
    dsimp only
    obtain ⟨hp1_len, _⟩ := alloc3_perm pool (by omega)
    set bw10 := (alloc3 pool).1; set bw32 := (alloc3 pool).2.1
    set bw33 := (alloc3 pool).2.2.1; set p1 := (alloc3 pool).2.2.2
    obtain ⟨_, _, hperm2⟩ := alloc_perm 10 p1 (by omega)
    set cs10 := (alloc 10 p1).1; set p2 := (alloc 10 p1).2
    set p3 := release cs10 p2
    have hp3_len : p3.length = pool.length - 3 := by
      rw [((release_perm cs10 p2).2.trans hperm2).length_eq, hp1_len]
    rw [banks22FwdLoop_single B bw10 bw32 p3 (by omega)]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append]
    rw [banks22RevLoop_single, eraseDecBorrow_snd]
  · rfl

theorem subFlagC256_0T_runSub (flag : Wire) (B : List Wire) (pool : Pool)
    (hB : B.length = 256) (hnd : (flag :: (B ++ pool)).Nodup) (s : State)
    (hOut0 : ∀ m, AllZero (subFlagC256 flag B pool).2 (run (subFlagC256 flag B pool).1 m s).basis) :
    RunSub (subFlagC256_0T flag B pool).1 (subFlagC256 flag B pool).1 s := by
  unfold subFlagC256_0T
  split_ifs with h24
  · unfold subFlagC256 at hOut0 ⊢
    dsimp only at hOut0 ⊢
    obtain ⟨hp1_len, hperm1⟩ := alloc3_perm pool (by omega)
    set bw10 := (alloc3 pool).1; set bw32 := (alloc3 pool).2.1
    set bw33 := (alloc3 pool).2.2.1; set p1 := (alloc3 pool).2.2.2
    obtain ⟨_, _, hperm2⟩ := alloc_perm 10 p1 (by omega)
    set cs10 := (alloc 10 p1).1; set p2 := (alloc 10 p1).2
    set p3 := release cs10 p2
    have hp3_p1 : List.Perm p3 p1 := (release_perm cs10 p2).2.trans hperm2
    have hp3_len : p3.length = pool.length - 3 := by rw [hp3_p1.length_eq, hp1_len]
    rw [banks22FwdLoop_single B bw10 bw32 p3 (by omega)] at hOut0 ⊢
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append] at hOut0 ⊢
    rw [banks22RevLoop_single] at hOut0 ⊢
    dsimp only at hOut0 ⊢
    rw [List.append_nil] at hOut0
    set pStep1 := subFlagConstK flag 977 (slice B 0 11) cs10 (some bw10)
    set pStep2 := (dec1BankFwd (slice B 11 32) bw10 (some bw32) p3).1
    set p4 := (dec1BankFwd (slice B 11 32) bw10 (some bw32) p3).2
    set b32 := (B.drop 32).headD 0
    set pStep3 : Program :=
      [.CX bw32 flag, .X b32, .CCX flag b32 bw33, .X b32, .CX bw32 bw33, .CX flag b32, .CX bw32 flag]
    set pStep4 := (dec1Kbank (slice B 33 256) bw33 none p4).1
    set p6 := (dec1Kbank (slice B 33 256) bw33 none p4).2
    set pStep5 : Program := [.measureX bw33 [] [.Z bw32, .CZ flag b32, .CZ bw32 b32]]
    set pPre := pStep1 ++ pStep2 ++ pStep3 ++ pStep4 ++ pStep5
    have hp4_perm : List.Perm p4 p1 := (dec1BankFwd_perm _ _ _ _).trans hp3_p1
    have hp4_len : p4.length = pool.length - 3 := by rw [hp4_perm.length_eq, hp1_len]
    have hnd_all : (flag :: (B ++ (bw10 :: bw32 :: bw33 :: p4))).Nodup :=
      ((((hp4_perm.cons bw33).cons bw32).cons bw10 |>.trans hperm1).append_left B |>.cons flag).nodup_iff.mpr hnd
    have hS33 : (slice B 33 256).length = 223 := slice_length_of_le B 33 256 (by omega)
    have hnd_dec : (bw33 :: (slice B 33 256 ++ p4 ++ optL none)).Nodup :=
      nodup_of_count_le hnd_all (fun w => by have _o1 := count_slice_le B 33 256 w; simp [optL_none, W4_Toom4_Square.optL_none, List.count_append, count_cons_eq]; clear * - _o1; omega)
    have hp6_perm : List.Perm p6 p4 :=
      (W4_Toom4_Sem56.dec1Kbank_spec (slice B 33 256) bw33 none p4
        (by rw [hS33, hp4_len]; exact W4_Toom4_Sem56.dec1Fits223 _ (by omega))
        hnd_dec ⟨false, fun _ => false⟩ [] (fun _ _ => rfl)).2.1
    have hp6_p1 : List.Perm p6 p1 := hp6_perm.trans hp4_perm
    have hp6_len : p6.length = pool.length - 3 := by rw [hp6_p1.length_eq, hp1_len]
    have hnd6 : (flag :: (B ++ (bw10 :: bw32 :: bw33 :: p6))).Nodup :=
      ((((hp6_p1.cons bw33).cons bw32).cons bw10 |>.trans hperm1).append_left B |>.cons flag).nodup_iff.mpr hnd
    set p8 := (uncompDec1Bout (slice B 11 32) bw10 bw32 p6).2
    have hp8_p1 : List.Perm p8 p1 := (uncompDec1Bout_perm _ _ _ _).trans hp6_p1
    have hp8_len : p8.length = pool.length - 3 := by rw [hp8_p1.length_eq, hp1_len]
    set cs10d := (alloc 10 p8).1
    have hcs10d_len : cs10d.length = 10 := (alloc_perm 10 p8 (by omega)).1
    have hcs10d_sub : ∀ w, cs10d.count w ≤ p8.count w := fun w => by
      have hp := (alloc_perm 10 p8 (by omega)).2.2.count_eq (a := w); rw [List.count_append] at hp
      change cs10d.count w + (alloc 10 p8).2.count w = p8.count w at hp; omega
    have hnd8 : (flag :: (B ++ (bw10 :: bw32 :: bw33 :: p8))).Nodup :=
      ((((hp8_p1.cons bw33).cons bw32).cons bw10 |>.trans hperm1).append_left B |>.cons flag).nodup_iff.mpr hnd
    have hbw32_mem : bw32 ∈ release [bw33, bw32, bw10] (release cs10d (alloc 10 p8).2) := by
      simp [release]
    have hbw10_mem : bw10 ∈ release [bw33, bw32, bw10] (release cs10d (alloc 10 p8).2) := by
      simp [release]
    have hnd_s6 : (slice B 11 32 ++ [bw10, bw32] ++ p6).Nodup :=
      nodup_of_count_le hnd6 (fun w => by have _o1 := count_slice_le B 11 32 w; simp [List.count_append, count_cons_eq]; clear * - _o1; omega)
    have hnd_s7 : ([flag, bw10] ++ slice B 0 11 ++ cs10d ++ optL none).Nodup :=
      nodup_of_count_le hnd8 (fun w => by
        have _o1 := count_slice_le B 0 11 w; have _o2 := hcs10d_sub w
        ; simp [optL_none, W4_Toom4_Square.optL_none, List.count_append, count_cons_eq]; clear * - _o1 _o2; omega)
    have htn_s7 : targetNot bw32 (carryOutFlagConstK flag 977 (slice B 0 11) cs10d bw10) := by
      apply targetNot_carryOutFlagConstKAux bw32 flag 977 (slice B 0 11) cs10d none bw10
      · exact ne_of_nodup_count hnd8 (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
      · exact fun hm => not_mem_of_nodup_count_two hnd8 (a := [bw32]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp) (mem_of_mem_slice hm)
      · exact fun hm => not_mem_of_nodup_count_two hnd8 (a := [bw32]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp)
          (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (List.count_pos_iff.mpr hm) (hcs10d_sub bw32)))
      · exact ne_of_nodup_count hnd8 (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
    have hS11 : (slice B 11 32).length = 21 := slice_length_of_le B 11 32 (by omega)
    have hS011 : (slice B 0 11).length = 11 := slice_length_of_le B 0 11 (by omega)
    have hEqL : (pStep1 ++ pStep2 ++ pStep3 ++ pStep4 ++ pStep5 ++
        (eraseDecBorrow (slice B 11 32) bw10 bw32 p6).1 ++
        carryOutFlagConstKCout0T flag 977 (slice B 0 11) cs10d bw10 : Program) =
        pPre ++ ((eraseDecBorrow (slice B 11 32) bw10 bw32 p6).1 ++
          carryOutFlagConstKCout0T flag 977 (slice B 0 11) cs10d bw10) := by
      simp [pPre, List.append_assoc]
    have hEqR : (pStep1 ++ pStep2 ++ pStep3 ++ pStep4 ++ pStep5 ++
        ((uncompDec1Bout (slice B 11 32) bw10 bw32 p6).1 ++ []) ++
        carryOutFlagConstK flag 977 (slice B 0 11) cs10d bw10 : Program) =
        pPre ++ ((uncompDec1Bout (slice B 11 32) bw10 bw32 p6).1 ++
          carryOutFlagConstK flag 977 (slice B 0 11) cs10d bw10) := by
      simp [pPre, List.append_assoc]
    rw [eraseDecBorrow_snd, hEqL, hEqR]
    apply RunSub.append (RunSub.refl pPre s)
    intro mPre
    apply RunSub.append
    · apply eraseDecBorrow_runSub (slice B 11 32) bw10 bw32 p6 hnd_s6 (by rw [hS11, hp6_len]; omega) _
      intro m6
      let nPre := measurementCount pPre
      let mPrep := (mPre ++ List.replicate nPre false).take nPre
      have hmPrep : mPrep.length = nPre := by simp [mPrep]
      let n6 := measurementCount (uncompDec1Bout (slice B 11 32) bw10 bw32 p6).1
      let m6p := (m6 ++ List.replicate n6 false).take n6
      have hm6p : m6p.length = n6 := by simp [m6p]
      have hz := hOut0 (mPrep ++ (m6p ++ [])) bw32 hbw32_mem
      rw [show (pStep1 ++ pStep2 ++ pStep3 ++ pStep4 ++ pStep5 ++
            (uncompDec1Bout (slice B 11 32) bw10 bw32 p6).1 ++
            carryOutFlagConstK flag 977 (slice B 0 11) cs10d bw10 : Program) =
            pPre ++ ((uncompDec1Bout (slice B 11 32) bw10 bw32 p6).1 ++
              carryOutFlagConstK flag 977 (slice B 0 11) cs10d bw10) by simp [pPre, List.append_assoc],
          run_append, List.take_left' hmPrep, List.drop_left' hmPrep,
          show run pPre mPrep s = run pPre mPre s by
            rw [show mPrep = (mPre ++ List.replicate nPre false).take _ from rfl, run_take, run_pad_false],
          run_append, List.take_left' hm6p, List.drop_left' hm6p,
          show run _ m6p _ = run _ m6 _ by
            rw [show m6p = (m6 ++ List.replicate n6 false).take _ from rfl, run_take, run_pad_false],
          run_preserves_of_targetNot htn_s7] at hz
      exact hz
    · intro m6
      apply carryOutFlagConstKAux0T_runSub flag 977 (slice B 0 11) cs10d none bw10 hnd_s7 (by rw [hS011, hcs10d_len]) _
      intro m7
      let nPre := measurementCount pPre
      let mPrep := (mPre ++ List.replicate nPre false).take nPre
      have hmPrep : mPrep.length = nPre := by simp [mPrep]
      let n6 := measurementCount (uncompDec1Bout (slice B 11 32) bw10 bw32 p6).1
      let m6p := (m6 ++ List.replicate n6 false).take n6
      have hm6p : m6p.length = n6 := by simp [m6p]
      have hz := hOut0 (mPrep ++ m6p ++ m7) bw10 hbw10_mem
      rw [show (pStep1 ++ pStep2 ++ pStep3 ++ pStep4 ++ pStep5 ++
            (uncompDec1Bout (slice B 11 32) bw10 bw32 p6).1 ++
            carryOutFlagConstK flag 977 (slice B 0 11) cs10d bw10 : Program) =
            pPre ++ ((uncompDec1Bout (slice B 11 32) bw10 bw32 p6).1 ++
              carryOutFlagConstK flag 977 (slice B 0 11) cs10d bw10) by simp [pPre, List.append_assoc],
          List.append_assoc mPrep m6p m7,
          run_append, List.take_left' hmPrep, List.drop_left' hmPrep,
          show run pPre mPrep s = run pPre mPre s by
            rw [show mPrep = (mPre ++ List.replicate nPre false).take _ from rfl, run_take, run_pad_false],
          run_append, List.take_left' hm6p, List.drop_left' hm6p,
          show run _ m6p _ = run _ m6 _ by
            rw [show m6p = (m6 ++ List.replicate n6 false).take _ from rfl, run_take, run_pad_false]] at hz
      exact hz
  · exact RunSub.refl _ s

theorem subFlagC256_0T_stat {U : List Wire} (flag : Wire) (B : List Wire) (pool : Pool)
    (hctx : CtxOK U ([flag] ++ B ++ pool)) (hBlen : B.length = 256)
    (hok : (subFlagC256_0TCnt pool.length).1 = true) :
    ProgStat U (subFlagC256_0T flag B pool).1 (subFlagC256_0TCnt pool.length).2.1 ∧
    (subFlagC256_0T flag B pool).2.length = pool.length ∧
    ∀ w, (subFlagC256_0T flag B pool).2.count w = pool.count w := by
  unfold subFlagC256_0TCnt at hok ⊢
  unfold subFlagC256_0T
  split_ifs at hok ⊢ with h24
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨⟨hok4, hok6⟩, hok7⟩ := hok
    have ha3 := alloc3_spec pool (by omega)
    set bw10 := (alloc3 pool).1; set bw32 := (alloc3 pool).2.1
    set bw33 := (alloc3 pool).2.2.1; set p1 := (alloc3 pool).2.2.2
    have ha10 := alloc_spec 10 p1 (by rw [ha3.1]; omega)
    set cs10 := (alloc 10 p1).1; set p2 := (alloc 10 p1).2
    have hrel3 := release_spec cs10 p2
    set p3 := release cs10 p2
    have hp3len : p3.length = pool.length - 3 := by rw [hrel3.1, ha10.1, ha10.2.1, ha3.1]; omega
    have hp3cnt : ∀ w, [bw10].count w + [bw32].count w + [bw33].count w + p3.count w = pool.count w :=
      fun w => by have h1 := ha3.2 w; have h2 := ha10.2.2 w; rw [hrel3.2 w]; omega
    have hS011 : (slice B 0 11).length = 11 := slice_length_of_le B 0 11 (by omega)
    have hS11 : (slice B 11 32).length = 21 := slice_length_of_le B 11 32 (by omega)
    have hS33 : (slice B 33 256).length = 223 := slice_length_of_le B 33 256 (by omega)
    have hSt1 := subFlagConstK_stat flag 977 (slice B 0 11) cs10 (some bw10)
      (CtxOK.of_count_le hctx (fun w => by
        have h1 := count_slice_le B 0 11 w; have h2 := ha3.2 w; have h3 := ha10.2.2 w
        simp only [List.count_append, optL_some, W4_Toom4_Square.optL_some]; omega))
      (by rw [hS011, ha10.1])
    rw [hS011] at hSt1
    have hSt2 := dec1BankFwd_stat (slice B 11 32) bw10 (some bw32) p3
      (CtxOK.of_count_le hctx (fun w => by
        have h1 := count_slice_le B 11 32 w; have h2 := hp3cnt w
        simp only [List.count_append, optL_some, W4_Toom4_Square.optL_some, count_cons_eq, List.count_nil] at h2 ⊢; omega))
      (by rw [hS11, hp3len]; omega)
    rw [hS11] at hSt2
    set p4 := (dec1BankFwd (slice B 11 32) bw10 (some bw32) p3).2
    have hp4len : p4.length = pool.length - 3 := by rw [hSt2.2.1, hp3len]
    have hp4cnt : ∀ w, [bw10].count w + [bw32].count w + [bw33].count w + p4.count w = pool.count w := fun w => by
      rw [hSt2.2.2 w]; exact hp3cnt w
    set b32 := (B.drop 32).headD 0
    have hctx3 : CtxOK U [flag, b32, bw32, bw33] := CtxOK.of_count_le hctx (fun w => by
      have h1 := count_drop_headD_split (l := B) (k := 32) (by omega) w
      change (B.take 32).count w + [b32].count w + (B.drop 33).count w = B.count w at h1
      have h2 := hp4cnt w
      simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h2 ⊢; omega)
    have hfU : flag ∈ U := hctx3.sub flag (by simp)
    have hb32U : b32 ∈ U := hctx3.sub b32 (by simp)
    have hbw32U : bw32 ∈ U := hctx3.sub bw32 (by simp)
    have hbw33U : bw33 ∈ U := hctx3.sub bw33 (by simp)
    have h32f : bw32 ≠ flag := CtxOK.ne_of_count_le hctx3 (fun w => by simp [count_cons_eq]; clear * -; omega)
    have hfb32 : flag ≠ b32 := CtxOK.ne_of_count_le hctx3 (fun w => by simp [count_cons_eq])
    have hf33 : flag ≠ bw33 := CtxOK.ne_of_count_le hctx3 (fun w => by simp [count_cons_eq]; clear * -; omega)
    have hb3233 : b32 ≠ bw33 := CtxOK.ne_of_count_le hctx3 (fun w => by simp [count_cons_eq]; clear * -; omega)
    have h3233 : bw32 ≠ bw33 := CtxOK.ne_of_count_le hctx3 (fun w => by simp [count_cons_eq]; clear * -; omega)
    have h32b32 : bw32 ≠ b32 := CtxOK.ne_of_count_le hctx3 (fun w => by simp [count_cons_eq]; clear * -; omega)
    have hSt3 : ProgStat U [.CX bw32 flag, .X b32, .CCX flag b32 bw33, .X b32, .CX bw32 bw33, .CX flag b32, .CX bw32 flag] ⟨1, 0, 7⟩ :=
      (ProgStat.append (ProgStat.CX hbw32U hfU h32f)
        (ProgStat.append (ProgStat.X hb32U)
          (ProgStat.append (ProgStat.CCX hfU hb32U hbw33U hfb32 hf33 hb3233)
            (ProgStat.append (ProgStat.X hb32U)
              (ProgStat.append (ProgStat.CX hbw32U hbw33U h3233)
                (ProgStat.append (ProgStat.CX hfU hb32U hfb32)
                  (ProgStat.CX hbw32U hfU h32f))))))).of_eq rfl
    have hSt5 : ProgStat U [.measureX bw33 [] [.Z bw32, .CZ flag b32, .CZ bw32 b32]] ⟨0, 1, 4⟩ :=
      ProgStat.measureX hbw33U (by simp [correctionWires])
        (by intro w hw; simp [correctionWires] at hw; rcases hw with rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by simp) (by simp [Challenge.correctionValid, hfb32, h32b32])
    have hSt4 := dec1Kbank_stat (slice B 33 256) bw33 none p4
      (CtxOK.of_count_le hctx (fun w => by
        have h1 := count_slice_le B 33 256 w; have h2 := hp4cnt w
        simp only [List.count_append, optL_none, W4_Toom4_Square.optL_none, List.count_nil]; omega))
      (by rw [hS33, hp4len]; exact hok4)
    simp only [hS33, hp4len, Option.isSome_none] at hSt4
    set p6 := (dec1Kbank (slice B 33 256) bw33 none p4).2
    have hSt6 := eraseDecBorrow_stat (slice B 11 32) bw10 bw32 p6
      (CtxOK.of_count_le hctx (fun w => by
        have h1 := count_slice_le B 11 32 w; have h2 := hp4cnt w; have h3 := hSt4.2.2 w
        simp only [List.count_append, count_cons_eq, List.count_nil] at h2 h3 ⊢; omega))
      (by rw [hS11, hSt4.2.1]; exact hok6)
    rw [hS11] at hSt6
    set p8 := (eraseDecBorrow (slice B 11 32) bw10 bw32 p6).2
    have hp8cnt : ∀ w, [bw10].count w + [bw32].count w + [bw33].count w + p8.count w = pool.count w := fun w => by
      rw [hSt6.2.2 w, hSt4.2.2 w]; exact hp4cnt w
    have ha10d := alloc_spec 10 p8 (by rw [hSt6.2.1, hSt4.2.1]; exact hok7)
    have hrel10 := release_spec (alloc 10 p8).1 (alloc 10 p8).2
    have hrel11 := release_spec [bw33, bw32, bw10] (release (alloc 10 p8).1 (alloc 10 p8).2)
    have hSt7 := carryOutFlagConstKCout0T_stat flag 977 (slice B 0 11) (alloc 10 p8).1 bw10
      (CtxOK.of_count_le hctx (fun w => by
        have h1 := count_slice_le B 0 11 w; have h2 := hp8cnt w; have h3 := ha10d.2.2 w
        simp only [List.count_append, count_cons_eq, List.count_nil] at h2 ⊢; omega))
      (by rw [hS011, ha10d.1])
    rw [hS011] at hSt7
    have hFinCnt : ∀ w, (release [bw33, bw32, bw10] (release (alloc 10 p8).1 (alloc 10 p8).2)).count w =
        pool.count w := fun w => by
      rw [hrel11.2 w, hrel10.2 w, ha10d.2.2 w]
      have := hp8cnt w; simp only [count_cons_eq, List.count_nil] at this ⊢; omega
    exact ⟨ProgStat.append (ProgStat.append (ProgStat.append (ProgStat.append (ProgStat.append
      (ProgStat.append hSt1 hSt2.1) hSt3) hSt4.1) hSt5) hSt6.1) hSt7,
      (List.perm_iff_count.mpr hFinCnt).length_eq, hFinCnt⟩
  · exact subFlagC256_stat flag B pool hctx hBlen hok

def gidneyLtCtrlTop0T (G : Wire) (B A cs : List Wire) (cin target : Wire) : Program :=
  match B, A, cs with
  | [b], [a], co :: _ =>
      [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b,
       .measureX target [] [.CZ G co],
       .measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]]
  | b :: b' :: bs', a :: a' :: as', co :: cs' =>
      [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] ++
      gidneyLtCtrlTop0T G (b' :: bs') (a' :: as') cs' co target ++
      [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]]
  | _, _, _ => []

def cuccaroLtCtrlHybridAux0T (G : Wire) (B A cs : List Wire) (cin target : Wire) : Program :=
  match B, A with
  | b :: bs, a :: as =>
      if (b :: bs).length ≤ cs.length then
        gidneyLtCtrlTop0T G (b :: bs) (a :: as) cs cin target
      else
        W4_Toom4_Square.cuccaroMaj cin b a ++ cuccaroLtCtrlHybridAux0T G bs as cs a target ++ cuccaroMajInv cin b a
  | _, _ => []

def cuccaroLtCtrlHybrid0_0T (G : Wire) (B A cs : List Wire) (c0 target : Wire) : Program :=
  match B, A with
  | b0 :: bs, a0 :: as =>
      notReg (b0 :: bs) ++ [.CCX a0 b0 c0] ++
      cuccaroLtCtrlHybridAux0T G bs as cs c0 target ++
      [.measureX c0 [] [.CZ a0 b0]] ++ notReg (b0 :: bs)
  | _, _ => []

def gidneyLtCtrlTop0TCnt : Nat → Counts
  | 0 => Counts.zero
  | 1 => ⟨1, 2, 12⟩
  | n + 2 => (⟨1, 1, 10⟩ : Counts).add (gidneyLtCtrlTop0TCnt (n + 1))

def cuccaroLtCtrlHybridAux0TCnt : Nat → Nat → Counts
  | 0, _ => Counts.zero
  | n + 1, k =>
      if n + 1 ≤ k then gidneyLtCtrlTop0TCnt (n + 1)
      else (⟨2, 0, 6⟩ : Counts).add (cuccaroLtCtrlHybridAux0TCnt n k)

def cuccaroLtCtrlHybrid0_0TCnt : Nat → Nat → Counts
  | 0, _ => Counts.zero
  | n + 1, k => ((((⟨0, 0, n + 1⟩ : Counts).add ⟨1, 0, 1⟩).add (cuccaroLtCtrlHybridAux0TCnt n k)).add ⟨0, 1, 2⟩).add
      ⟨0, 0, n + 1⟩

theorem gidneyLtCtrlTop0T_runSub (G : Wire) (B A cs : List Wire) (cin target : Wire)
    (hnd : ([G, cin, target] ++ B ++ A ++ cs).Nodup)
    (hlen : B.length = A.length) (hcs : B.length ≤ cs.length) (s : State)
    (hzero : ∀ m, (run (gidneyLtCtrlTop G B A cs cin target) m s).basis target = false) :
    RunSub (gidneyLtCtrlTop0T G B A cs cin target) (gidneyLtCtrlTop G B A cs cin target) s := by
  induction B generalizing A cs cin s with
  | nil => cases A <;> exact RunSub.refl _ s
  | cons b bs ih =>
    cases A with
    | nil => simp at hlen
    | cons a as =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        have hGt : G ≠ target := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hcot : co ≠ target := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        cases bs with
        | nil =>
          cases as with
          | cons _ _ => simp at hlen
          | nil =>
            unfold gidneyLtCtrlTop0T
            unfold gidneyLtCtrlTop at hzero ⊢
            have hL : ([.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b,
                .measureX target [] [.CZ G co], .measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]] : Program) =
                [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] ++
                [.measureX target [] [.CZ G co]] ++ [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]] := rfl
            have hR : ([.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b,
                .CCX G co target, .measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]] : Program) =
                [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] ++
                [.CCX G co target] ++ [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]] := rfl
            rw [hL, hR]
            exact RunSub.replace_ccx_mid _ _ G co target s hGt hcot
              (fun i hi => by simp at hi; subst hi; exact hcot) (by simpa only [hR] using hzero)
        | cons b' bs' =>
          cases as with
          | nil => simp at hlen
          | cons a' as' =>
            unfold gidneyLtCtrlTop0T
            unfold gidneyLtCtrlTop at hzero ⊢
            set fwd : Program := [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b]
            set bwd : Program := [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]]
            have hnd' : ([G, co, target] ++ (b' :: bs') ++ (a' :: as') ++ cs').Nodup :=
              nodup_of_count_le hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
            simp only [List.append_assoc] at hzero ⊢
            apply RunSub.append (RunSub.refl fwd s)
            intro mF
            apply RunSub.append _ (fun _ => RunSub.refl bwd _)
            apply ih (a' :: as') cs' co hnd' (by simpa using hlen) (by simpa using hcs) _
            intro m1
            let n1 := measurementCount (gidneyLtCtrlTop G (b' :: bs') (a' :: as') cs' co target)
            let m1p := (m1 ++ List.replicate n1 false).take n1
            have hm1p : m1p.length = n1 := by simp [m1p]
            have hz := hzero (m1p ++ [])
            have hmF_eq : run fwd mF s = run fwd [] s := by
              rw [← run_take, show measurementCount fwd = 0 from rfl, List.take_zero]
            rw [run_append, show measurementCount fwd = 0 from rfl, List.take_zero, List.drop_zero, ← hmF_eq,
                run_append, List.take_left' hm1p, List.drop_left' hm1p,
                show run _ m1p _ = run _ m1 _ by
                  rw [show m1p = (m1 ++ List.replicate n1 false).take _ from rfl, run_take, run_pad_false],
                run_preserves_of_targetNot (fun i hi => by simp [bwd] at hi; subst hi; exact hcot)] at hz
            exact hz

theorem cuccaroLtCtrlHybridAux0T_runSub (G : Wire) (B A cs : List Wire) (cin target : Wire)
    (hnd : ([G, cin, target] ++ B ++ A ++ cs).Nodup)
    (hlen : B.length = A.length) (s : State)
    (hzero : ∀ m, (run (cuccaroLtCtrlHybridAux G B A cs cin target) m s).basis target = false) :
    RunSub (cuccaroLtCtrlHybridAux0T G B A cs cin target) (cuccaroLtCtrlHybridAux G B A cs cin target) s := by
  induction B generalizing A cin s with
  | nil => cases A <;> exact RunSub.refl _ s
  | cons b bs ih =>
    cases A with
    | nil => simp at hlen
    | cons a as =>
      unfold cuccaroLtCtrlHybridAux0T
      unfold cuccaroLtCtrlHybridAux at hzero ⊢
      split_ifs at hzero ⊢ with hle
      · exact gidneyLtCtrlTop0T_runSub G (b :: bs) (a :: as) cs cin target hnd hlen hle s hzero
      · have hnd' : ([G, a, target] ++ bs ++ as ++ cs).Nodup :=
          nodup_of_count_le hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hct : cin ≠ target := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hbt : b ≠ target := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have hat : a ≠ target := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
        have htn_inv : targetNot target (cuccaroMajInv cin b a) := fun i hi => by
          simp [cuccaroMajInv] at hi; rcases hi with rfl | rfl | rfl; exact hat; exact hct; exact hbt
        simp only [List.append_assoc] at hzero ⊢
        apply RunSub.append (RunSub.refl (W4_Toom4_Square.cuccaroMaj cin b a) s)
        intro mF
        apply RunSub.append _ (fun _ => RunSub.refl (cuccaroMajInv cin b a) _)
        apply ih as a hnd' (by simpa using hlen) _
        intro m1
        let n1 := measurementCount (cuccaroLtCtrlHybridAux G bs as cs a target)
        let m1p := (m1 ++ List.replicate n1 false).take n1
        have hm1p : m1p.length = n1 := by simp [m1p]
        have hz := hzero (m1p ++ [])
        have hmF_eq : run (W4_Toom4_Square.cuccaroMaj cin b a) mF s = run (W4_Toom4_Square.cuccaroMaj cin b a) [] s := by
          rw [← run_take, show measurementCount (W4_Toom4_Square.cuccaroMaj cin b a) = 0 from rfl, List.take_zero]
        rw [run_append, show measurementCount (W4_Toom4_Square.cuccaroMaj cin b a) = 0 from rfl, List.take_zero, List.drop_zero, ← hmF_eq,
            run_append, List.take_left' hm1p, List.drop_left' hm1p,
            show run _ m1p _ = run _ m1 _ by
              rw [show m1p = (m1 ++ List.replicate n1 false).take _ from rfl, run_take, run_pad_false],
            run_preserves_of_targetNot htn_inv] at hz
        exact hz

theorem cuccaroLtCtrlHybrid0_0T_runSub (G : Wire) (B A cs : List Wire) (c0 target : Wire)
    (hnd : ([G, c0, target] ++ B ++ A ++ cs).Nodup)
    (hlen : B.length = A.length) (s : State)
    (hzero : ∀ m, (run (cuccaroLtCtrlHybrid0 G B A cs c0 target) m s).basis target = false) :
    RunSub (cuccaroLtCtrlHybrid0_0T G B A cs c0 target) (cuccaroLtCtrlHybrid0 G B A cs c0 target) s := by
  cases B with
  | nil => cases A <;> exact RunSub.refl _ s
  | cons b0 bs =>
    cases A with
    | nil => simp at hlen
    | cons a0 as =>
      unfold cuccaroLtCtrlHybrid0_0T
      unfold cuccaroLtCtrlHybrid0 at hzero ⊢
      dsimp only at hzero ⊢
      have hnd' : ([G, c0, target] ++ bs ++ as ++ cs).Nodup :=
        nodup_of_count_le hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
      have hc0t : c0 ≠ target := ne_of_nodup_count hnd (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
      have htB : target ∉ (b0 :: bs) :=
        not_mem_of_nodup_count_two hnd (a := [target]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp)
      have htn_post : targetNot target ([.measureX c0 [] [.CZ a0 b0]] ++ notReg (b0 :: bs)) :=
        targetNot_append (fun i hi => by simp at hi; subst hi; exact hc0t) (targetNot_notReg target _ htB)
      set pre : Program := notReg (b0 :: bs) ++ [.CCX a0 b0 c0]
      set post : Program := [.measureX c0 [] [.CZ a0 b0]] ++ notReg (b0 :: bs)
      have hmc_pre : measurementCount pre = 0 := by
        simp [pre, measurementCount_append, measurementCount]
        have : ∀ l, measurementCount (notReg l) = 0 := fun l => by
          induction l with | nil => rfl | cons x xs ih => simpa [notReg, measurementCount] using ih
        exact this _
      have hL : (notReg (b0 :: bs) ++ [.CCX a0 b0 c0] ++ cuccaroLtCtrlHybridAux0T G bs as cs c0 target ++
          [.measureX c0 [] [.CZ a0 b0]] ++ notReg (b0 :: bs) : Program) =
          pre ++ (cuccaroLtCtrlHybridAux0T G bs as cs c0 target ++ post) := by simp [pre, post, List.append_assoc]
      have hR : (notReg (b0 :: bs) ++ [.CCX a0 b0 c0] ++ cuccaroLtCtrlHybridAux G bs as cs c0 target ++
          [.measureX c0 [] [.CZ a0 b0]] ++ notReg (b0 :: bs) : Program) =
          pre ++ (cuccaroLtCtrlHybridAux G bs as cs c0 target ++ post) := by simp [pre, post, List.append_assoc]
      rw [hL, hR]
      apply RunSub.append (RunSub.refl pre s)
      intro mPre
      apply RunSub.append _ (fun _ => RunSub.refl post _)
      apply cuccaroLtCtrlHybridAux0T_runSub G bs as cs c0 target hnd' (by simpa using hlen) _
      intro m1
      let n1 := measurementCount (cuccaroLtCtrlHybridAux G bs as cs c0 target)
      let m1p := (m1 ++ List.replicate n1 false).take n1
      have hm1p : m1p.length = n1 := by simp [m1p]
      have hz := hzero (m1p ++ [])
      have hmP_eq : run pre mPre s = run pre [] s := by rw [← run_take, hmc_pre, List.take_zero]
      rw [hR, run_append, hmc_pre, List.take_zero, List.drop_zero, ← hmP_eq,
          run_append, List.take_left' hm1p, List.drop_left' hm1p,
          show run _ m1p _ = run _ m1 _ by
            rw [show m1p = (m1 ++ List.replicate n1 false).take _ from rfl, run_take, run_pad_false],
          run_preserves_of_targetNot htn_post] at hz
      exact hz

private theorem fwdMaj_stat_0T {U : List Wire} (a b cin co : Wire)
    (hctx : CtxOK U [cin, a, b, co]) :
    ProgStat U [.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] ⟨1, 0, 6⟩ := by
  have hcU := hctx.sub cin (by simp); have haU := hctx.sub a (by simp)
  have hbU := hctx.sub b (by simp); have hoU := hctx.sub co (by simp)
  have hca : cin ≠ a := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq])
  have hcb : cin ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; clear * -; omega)
  have hco : cin ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; clear * -; omega)
  have hab : a ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; clear * -; omega)
  have hao : a ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; clear * -; omega)
  have hbo : b ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; clear * -; omega)
  exact ((ProgStat.CX hcU haU hca).append (ProgStat.CX hcU hbU hcb)
    |>.append (ProgStat.CCX haU hbU hoU hab hao hbo) |>.append (ProgStat.CX hcU hoU hco)
    |>.append (ProgStat.CX hcU haU hca) |>.append (ProgStat.CX hcU hbU hcb)).of_eq rfl

private theorem measureX_maj_stat_0T {U : List Wire} (a b cin co : Wire)
    (hctx : CtxOK U [cin, a, b, co]) :
    ProgStat U [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]] ⟨0, 1, 4⟩ := by
  have hcU := hctx.sub cin (by simp); have haU := hctx.sub a (by simp)
  have hbU := hctx.sub b (by simp); have hoU := hctx.sub co (by simp)
  have hab : a ≠ b := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; clear * -; omega)
  have hac : a ≠ cin := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; clear * -; omega)
  have hbc : b ≠ cin := CtxOK.ne_of_count_le hctx (fun w => by simp [count_cons_eq]; clear * -; omega)
  exact ProgStat.measureX_CZ3 hoU haU hbU hcU hab hac hbc

theorem gidneyLtCtrlTop0T_stat {U : List Wire} (G : Wire) (B A cs : List Wire) (cin target : Wire)
    (hctx : CtxOK U ([G, cin, target] ++ B ++ A ++ cs))
    (hlen : B.length = A.length) (hcs : B.length ≤ cs.length) :
    ProgStat U (gidneyLtCtrlTop0T G B A cs cin target) (gidneyLtCtrlTop0TCnt B.length) := by
  induction B generalizing A cs cin with
  | nil => cases A <;> (simp [gidneyLtCtrlTop0T, gidneyLtCtrlTop0TCnt]; exact ProgStat.nil U)
  | cons b bs ih =>
    cases A with
    | nil => simp at hlen
    | cons a as =>
      cases cs with
      | nil => simp at hcs
      | cons co cs' =>
        have hlen' : bs.length = as.length := by simpa using hlen
        have hFwd := fwdMaj_stat_0T a b cin co (CtxOK.of_count_le hctx (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega))
        have hMx := measureX_maj_stat_0T a b cin co (CtxOK.of_count_le hctx (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega))
        cases bs with
        | nil =>
          cases as with
          | cons _ _ => simp at hlen'
          | nil =>
            have hGU := hctx.sub G (by simp); have hoU := hctx.sub co (by simp); have htU := hctx.sub target (by simp)
            have hGo : G ≠ co := CtxOK.ne_of_count_le hctx (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
            have hMeasT := ProgStat.measureX_CZ htU hGU hoU hGo
            have htot : ProgStat U
                ([.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] ++
                 [.measureX target [] [.CZ G co]] ++
                 [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]])
                (gidneyLtCtrlTop0TCnt 1) :=
              ((hFwd.append hMeasT).append hMx).of_eq rfl
            simpa [gidneyLtCtrlTop0T, List.append_assoc] using htot
        | cons b' bs' =>
          cases as with
          | nil => simp at hlen'
          | cons a' as' =>
            have hrec := ih (a' :: as') cs' co
              (CtxOK.of_count_le hctx (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)) hlen' (by simpa using hcs)
            have htot : ProgStat U
                ([.CX cin a, .CX cin b, .CCX a b co, .CX cin co, .CX cin a, .CX cin b] ++
                 gidneyLtCtrlTop0T G (b' :: bs') (a' :: as') cs' co target ++
                 [.measureX co [] [.CZ a b, .CZ a cin, .CZ b cin]])
                (gidneyLtCtrlTop0TCnt (b :: b' :: bs').length) :=
              ((hFwd.append hrec).append hMx).of_eq (by
                simp only [List.length_cons, gidneyLtCtrlTop0TCnt, Counts.add]
                cases gidneyLtCtrlTop0TCnt (bs'.length + 1) with | mk tc mc sl => congr 1 <;> omega)
            simpa [gidneyLtCtrlTop0T, List.append_assoc] using htot

theorem cuccaroLtCtrlHybridAux0T_stat {U : List Wire} (G : Wire) (B A cs : List Wire) (cin target : Wire)
    (hctx : CtxOK U ([G, cin, target] ++ B ++ A ++ cs)) (hlen : B.length = A.length) :
    ProgStat U (cuccaroLtCtrlHybridAux0T G B A cs cin target) (cuccaroLtCtrlHybridAux0TCnt B.length cs.length) := by
  induction B generalizing A cin with
  | nil => cases A <;> (simp [cuccaroLtCtrlHybridAux0T, cuccaroLtCtrlHybridAux0TCnt]; exact ProgStat.nil U)
  | cons b bs ih =>
    cases A with
    | nil => simp at hlen
    | cons a as =>
      unfold cuccaroLtCtrlHybridAux0T cuccaroLtCtrlHybridAux0TCnt
      by_cases hle : (b :: bs).length ≤ cs.length
      · have hle' : bs.length + 1 ≤ cs.length := by simpa using hle
        simp only [hle, hle', ↓reduceIte, List.length_cons]
        exact gidneyLtCtrlTop0T_stat G (b :: bs) (a :: as) cs cin target hctx hlen hle
      · have hle' : ¬ (bs.length + 1 ≤ cs.length) := by simpa using hle
        simp only [hle, hle', ↓reduceIte, List.length_cons]
        have hMaj := cuccaroMaj_stat cin b a (CtxOK.of_count_le hctx (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega))
        have hInv := cuccaroMajInv_stat cin b a (CtxOK.of_count_le hctx (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega))
        have hrec := ih as a (CtxOK.of_count_le hctx (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)) (by simpa using hlen)
        exact ((hMaj.append hrec).append hInv).of_eq (by
          cases cuccaroLtCtrlHybridAux0TCnt bs.length cs.length with
          | mk tc mc sl => simp [Counts.add]; omega)

theorem cuccaroLtCtrlHybrid0_0T_stat {U : List Wire} (G : Wire) (B A cs : List Wire) (c0 target : Wire)
    (hctx : CtxOK U ([G, c0, target] ++ B ++ A ++ cs)) (hlen : B.length = A.length) :
    ProgStat U (cuccaroLtCtrlHybrid0_0T G B A cs c0 target) (cuccaroLtCtrlHybrid0_0TCnt B.length cs.length) := by
  cases B with
  | nil => cases A <;> (simp [cuccaroLtCtrlHybrid0_0T, cuccaroLtCtrlHybrid0_0TCnt]; exact ProgStat.nil U)
  | cons b0 bs =>
    cases A with
    | nil => simp at hlen
    | cons a0 as =>
      unfold cuccaroLtCtrlHybrid0_0T cuccaroLtCtrlHybrid0_0TCnt
      have h4 : CtxOK U [c0, a0, b0] := CtxOK.of_count_le hctx (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)
      have hc := h4.sub c0 (by simp); have ha := h4.sub a0 (by simp); have hb := h4.sub b0 (by simp)
      have hab : a0 ≠ b0 := CtxOK.ne_of_count_le h4 (fun w => by simp [count_cons_eq])
      have hac : a0 ≠ c0 := CtxOK.ne_of_count_le h4 (fun w => by simp [count_cons_eq]; clear * -; omega)
      have hbc : b0 ≠ c0 := CtxOK.ne_of_count_le h4 (fun w => by simp [count_cons_eq]; clear * -; omega)
      have hBU : ∀ w ∈ b0 :: bs, w ∈ U := fun w hw => hctx.sub w (by
        simp only [List.mem_cons] at hw; rcases hw with rfl | hw
        · simp
        · simp [hw])
      have hrec := cuccaroLtCtrlHybridAux0T_stat G bs as cs c0 target
        (CtxOK.of_count_le hctx (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega)) (by simpa using hlen)
      have hN := notReg_stat (b0 :: bs) hBU
      have h1 : ProgStat U [.CCX a0 b0 c0] ⟨1, 0, 1⟩ := ProgStat.CCX ha hb hc hab hac hbc
      have h2 : ProgStat U [.measureX c0 [] [.CZ a0 b0]] ⟨0, 1, 2⟩ := ProgStat.measureX_CZ hc ha hb hab
      simpa [List.length_cons] using (((hN.append h1).append hrec).append h2).append hN

def qprogTqCtrl0T (G : Wire) (Wlo out : List Wire) (pool : Pool) : Program × Pool :=
  if 25 ≤ pool.length then
    let (high, c0, p1) := alloc2 pool
    let pA := notReg out ++ cuccaroAddCtrlHybrid0 G Wlo out p1 c0 high
    let p2 := release1 c0 p1
    let pB : Program := [.X high]
    let (pC, p3) := subFlagC256_0T high out p2
    let pD : Program := [.X high]
    let (c0b, p4) := alloc1 p3
    let pE := cuccaroLtCtrlHybrid0_0T G out Wlo p4 c0b high
    let p5 := release [c0b, high] p4
    (pA ++ pB ++ pC ++ pD ++ pE, p5)
  else
    qprogTqCtrl G Wlo out pool

def qprogTqCtrl0TCnt (av : Nat) : Bool × Counts × Nat :=
  if 25 ≤ av then
    let cA := (⟨0, 0, 256⟩ : Counts).add (cuccaroAddCtrlHybrid0Cnt 256 (av - 2))
    let cB : Counts := ⟨0, 0, 1⟩
    let (okC, cC, _) := subFlagC256_0TCnt (av - 1)
    let cD : Counts := ⟨0, 0, 1⟩
    let cE := cuccaroLtCtrlHybrid0_0TCnt 256 (av - 2)
    (okC, (((cA.add cB).add cC).add cD).add cE, av)
  else
    qprogTqCtrlCnt av

theorem qprogTqCtrl0T_snd (G : Wire) (Wlo out : List Wire) (pool : Pool) :
    (qprogTqCtrl0T G Wlo out pool).2 = (qprogTqCtrl G Wlo out pool).2 := by
  unfold qprogTqCtrl0T
  split_ifs with h25
  · unfold qprogTqCtrl; dsimp only
    rw [subFlagC256_0T_snd]
  · rfl

theorem qprogTqCtrl0T_runSub (G : Wire) (Wlo out : List Wire) (pool : Pool)
    (hW : Wlo.length = 256) (hO : out.length = 256) (hpoolLen : 22 ≤ pool.length)
    (hnd : (G :: (Wlo ++ out ++ pool)).Nodup)
    (s : State) (hpool : AllZero pool s.basis)
    (hWlt : regValue Wlo s.basis < p) (hOlt : regValue out s.basis < p) :
    RunSub (qprogTqCtrl0T G Wlo out pool).1 (qprogTqCtrl G Wlo out pool).1 s := by
  unfold qprogTqCtrl0T
  split_ifs with h25
  · unfold qprogTqCtrl; dsimp only
    obtain ⟨hp1_len, _, hperm1⟩ := alloc2_perm pool (by omega)
    set high := (alloc2 pool).1; set c0 := (alloc2 pool).2.1; set p1 := (alloc2 pool).2.2
    obtain ⟨hp2_len, hp2_perm⟩ := release1_perm c0 p1
    set p2 := release1 c0 p1
    set pA := notReg out ++ cuccaroAddCtrlHybrid0 G Wlo out p1 c0 high
    set pB : Program := [.X high]
    set pC0 := subFlagC256_0T high out p2
    set pC := subFlagC256 high out p2
    set pD : Program := [.X high]
    have hp3_eq : pC0.2 = pC.2 := subFlagC256_0T_snd high out p2
    rw [hp3_eq]
    set c0b := (alloc1 pC.2).1; set p4 := (alloc1 pC.2).2
    set pE0 := cuccaroLtCtrlHybrid0_0T G out Wlo p4 c0b high
    set pE := cuccaroLtCtrlHybrid0 G out Wlo p4 c0b high
    have hΩ : (G :: (Wlo ++ out ++ (high :: c0 :: p1))).Nodup :=
      ((hperm1.append_left (Wlo ++ out)).cons G).nodup_iff.mpr hnd
    have hzP : AllZero (high :: c0 :: p1) s.basis := fun w hw => hpool w (hperm1.subset hw)
    have hnd4 : (high :: (out ++ p2)).Nodup :=
      ((hp2_perm.append_left out).cons high).nodup_iff.mpr
        (nodup_of_count_le hΩ (fun q => by simp [List.count_append, count_cons_eq]; omega))
    -- Step-by-step pool zeroing after `pA ++ pB` (to get `AllZero p2` for `subFlagC256_spec`)
    have hndO : out.Nodup := nodup_of_count_le hΩ (fun q => by simp [List.count_append, count_cons_eq]; omega)
    have hnd2 : (G :: c0 :: high :: (Wlo ++ out ++ p1)).Nodup :=
      nodup_of_count_le hΩ (fun q => by simp [List.count_append, count_cons_eq]; omega)
    have hp2_zero : ∀ mAB, AllZero p2 (run (pA ++ pB) mAB s).basis := fun mAB => by
      obtain ⟨mN, mAdd, mB, hr3⟩ := run_append3 (notReg out) (cuccaroAddCtrlHybrid0 G Wlo out p1 c0 high) pB mAB s
      have hEq : pA ++ pB = notReg out ++ cuccaroAddCtrlHybrid0 G Wlo out p1 c0 high ++ pB := rfl
      rw [hEq, hr3]
      set s1 := run (notReg out) mN s
      have hnr := (notReg_spec out hndO s mN).2.2
      have hcO : c0 ∉ out := not_mem_of_nodup_count_two hΩ (a := [c0]) (fun q => by simp [List.count_append, count_cons_eq]; omega) (by simp)
      have hp1O : ∀ w ∈ p1, w ∉ out := fun w hw => not_mem_of_nodup_count_two hΩ (a := p1) (fun q => by simp [List.count_append, count_cons_eq]; omega) hw
      have hhc : high ≠ c0 := ne_of_nodup_count hΩ (fun q => by simp [List.count_append, count_cons_eq]; omega)
      have hhp1 : high ∉ p1 := not_mem_of_nodup_count_two hΩ (a := [high]) (fun q => by simp [List.count_append, count_cons_eq]; omega) (by simp)
      have hc1 : s1.basis c0 = false := by rw [hnr c0 hcO]; exact hzP c0 (by simp)
      have hp1_1 : AllZero p1 s1.basis := fun w hw => by rw [hnr w (hp1O w hw)]; exact hzP w (by simp [hw])
      have hAdd := W4_Toom4_Sem56.cuccaroAddCtrlHybrid0_spec G Wlo out p1 c0 high (by omega) (by omega) (by rw [hp1_len]; omega) hnd2 s1 mAdd hc1 hp1_1
      intro w hw
      have hw' : w = c0 ∨ w ∈ p1 := by simpa using hp2_perm.subset hw
      rcases hw' with rfl | hwp1
      · simp only [pB, run, writeBit_of_ne _ _ hhc.symm]
        rw [hAdd.2.1 c0 (by simp [hcO, hhc.symm]), hc1]
      · have hwh : w ≠ high := fun h => hhp1 (h ▸ hwp1)
        simp only [pB, run, writeBit_of_ne _ _ hwh]
        rw [hAdd.2.1 w (by simp [hp1O w hwp1, hwh]), hp1_1 w hwp1]
    -- Permutation & `Nodup` for `pE`
    have hCspecZ := W4_Toom4_Sem56.subFlagC256_spec high out p2 hO (by rw [hp2_len, hp1_len]; omega) hnd4 ⟨false, fun _ => false⟩ [] (fun _ _ => rfl)
    obtain ⟨_, hperm_c0b⟩ := alloc1_perm pC.2 (by rw [hCspecZ.1, hp2_len, hp1_len]; omega)
    have hperm_p4 : List.Perm (c0b :: p4) (c0 :: p1) := (hperm_c0b.trans hCspecZ.2.1).trans hp2_perm
    have hΩ2 : (G :: (Wlo ++ out ++ (high :: (c0b :: p4)))).Nodup :=
      (((hperm_p4.cons high).append_left (Wlo ++ out)).cons G).nodup_iff.mpr hΩ
    have hndE : ([G, c0b, high] ++ out ++ Wlo ++ p4).Nodup :=
      nodup_of_count_le hΩ2 (fun q => by simp [List.count_append, count_cons_eq]; omega)
    -- `high ∈ p5 = release [c0b, high] p4`, so `high = false` at end of `qprogTqCtrl`
    have hhigh_p5 : high ∈ release [c0b, high] p4 := by simp [release]
    have hAllZeroEnd : ∀ m, (run (pA ++ pB ++ pC.1 ++ pD ++ pE) m s).basis high = false := fun m => by
      have hq := (W4_Toom4_Sem56.qprogTqCtrl_spec G Wlo out pool hW hO hpoolLen hnd s m hpool hWlt hOlt).2.2.2.1
      unfold qprogTqCtrl at hq; dsimp only at hq
      exact hq high hhigh_p5
    have hL : (pA ++ pB ++ pC0.1 ++ pD ++ pE0 : Program) = (pA ++ pB) ++ (pC0.1 ++ (pD ++ pE0)) := by simp [List.append_assoc]
    have hR : (pA ++ pB ++ pC.1 ++ pD ++ pE : Program) = (pA ++ pB) ++ (pC.1 ++ (pD ++ pE)) := by simp [List.append_assoc]
    rw [hL, hR]
    apply RunSub.append (RunSub.refl (pA ++ pB) s)
    intro mAB
    apply RunSub.append
    · apply subFlagC256_0T_runSub high out p2 hO hnd4 _
      intro mC
      exact (W4_Toom4_Sem56.subFlagC256_spec high out p2 hO (by rw [hp2_len, hp1_len]; omega) hnd4 _ mC (hp2_zero mAB)).2.2.2.2.2
    · intro mC
      apply RunSub.append (RunSub.refl pD _)
      intro mD
      apply cuccaroLtCtrlHybrid0_0T_runSub G out Wlo p4 c0b high hndE (by omega) _
      intro mE
      let nAB := measurementCount (pA ++ pB)
      let mABp := (mAB ++ List.replicate nAB false).take nAB
      have hmABp : mABp.length = nAB := by simp [mABp]
      let nC := measurementCount pC.1
      let mCp := (mC ++ List.replicate nC false).take nC
      have hmCp : mCp.length = nC := by simp [mCp]
      have hz := hAllZeroEnd (mABp ++ mCp ++ mE)
      have hmD_eq : ∀ st0, run pD mD st0 = run pD [] st0 := fun st0 => by
        rw [← run_take, show measurementCount pD = 0 from rfl, List.take_zero]
      rw [hR, List.append_assoc mABp mCp mE,
          run_append, List.take_left' hmABp, List.drop_left' hmABp,
          show run (pA ++ pB) mABp s = run (pA ++ pB) mAB s by
            rw [show mABp = (mAB ++ List.replicate nAB false).take _ from rfl, run_take, run_pad_false],
          run_append, List.take_left' hmCp, List.drop_left' hmCp,
          show run pC.1 mCp _ = run pC.1 mC _ by
            rw [show mCp = (mC ++ List.replicate nC false).take _ from rfl, run_take, run_pad_false],
          run_append, show measurementCount pD = 0 from rfl, List.take_zero, List.drop_zero, ← hmD_eq] at hz
      exact hz
  · exact RunSub.refl _ s

theorem qprogTqCtrl0T_spec
    (G : Wire) (Wlo out : List Wire) (pool : Pool)
    (hW : Wlo.length = 256) (hO : out.length = 256) (hpoolLen : 22 ≤ pool.length)
    (hnd : (G :: (Wlo ++ out ++ pool)).Nodup)
    (s : State) (m : List Bool)
    (hpool : AllZero pool s.basis)
    (hWlt : regValue Wlo s.basis < p) (hOlt : regValue out s.basis < p) :
    let res := qprogTqCtrl0T G Wlo out pool
    let s' := run res.1 m s
    List.Perm res.2 pool ∧
    s'.phase = s.phase ∧
    regValue out s'.basis =
      p - 1 - ((regValue out s.basis + p - (if s.basis G then regValue Wlo s.basis else 0)) % p) ∧
    AllZero res.2 s'.basis ∧
    ∀ q, q ∉ out ++ pool → s'.basis q = s.basis q := by
  obtain ⟨mOrig, hm⟩ := qprogTqCtrl0T_runSub G Wlo out pool hW hO hpoolLen hnd s hpool hWlt hOlt m
  dsimp only
  rw [qprogTqCtrl0T_snd G Wlo out pool, hm]
  exact W4_Toom4_Sem56.qprogTqCtrl_spec G Wlo out pool hW hO hpoolLen hnd s mOrig hpool hWlt hOlt

theorem qprogTqCtrl0T_stat {U : List Wire} (G : Wire) (Wlo out : List Wire) (pool : Pool)
    (hctx : CtxOK U ([G] ++ Wlo ++ out ++ pool)) (hW : Wlo.length = 256) (hO : out.length = 256)
    (hok : (qprogTqCtrl0TCnt pool.length).1 = true) :
    ProgStat U (qprogTqCtrl0T G Wlo out pool).1 (qprogTqCtrl0TCnt pool.length).2.1 ∧
    (qprogTqCtrl0T G Wlo out pool).2.length = pool.length ∧
    ∀ w, (qprogTqCtrl0T G Wlo out pool).2.count w = pool.count w := by
  unfold qprogTqCtrl0TCnt at hok ⊢
  unfold qprogTqCtrl0T
  split_ifs at hok ⊢ with h25
  · have ha2 := alloc2_spec pool (by omega)
    set high := (alloc2 pool).1; set cin := (alloc2 pool).2.1; set p1 := (alloc2 pool).2.2
    have hrel2 := release1_spec cin p1
    set p2 := release1 cin p1
    have hp2len : p2.length = pool.length - 1 := by rw [hrel2.1, ha2.1]; omega
    have hp2cnt : ∀ w, [high].count w + p2.count w = pool.count w := fun w => by
      rw [hrel2.2 w]; have := ha2.2 w; omega
    have houtU : ∀ w ∈ out, w ∈ U := fun w hw => hctx.sub w (by simp [hw])
    have hctxA : CtxOK U ([G, cin, high] ++ Wlo ++ out ++ p1) := CtxOK.of_count_le hctx (fun w => by
      have _o1 := ha2.2 w; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 ⊢; clear * - _o1; omega)
    have hA := ProgStat.append (notReg_stat out houtU)
      (cuccaroAddCtrlHybrid0_stat G Wlo out p1 cin high hctxA (by omega))
    rw [hW, hO, ha2.1] at hA
    have hhU : high ∈ U := hctx.sub high (by
      have h := ha2.2 high; simp at h
      have : 0 < pool.count high := by omega
      simp [List.count_pos_iff.mp this])
    have hB : ProgStat U [.X high] ⟨0, 0, 1⟩ := ProgStat.X hhU
    have hctxC : CtxOK U ([high] ++ out ++ p2) := CtxOK.of_count_le hctx (fun w => by
      have _o1 := hp2cnt w; simp only [List.count_append]; clear * - _o1; omega)
    have hC := subFlagC256_0T_stat high out p2 hctxC hO (by rw [hp2len]; exact hok)
    rw [hp2len] at hC
    set p3 := (subFlagC256_0T high out p2).2
    have hD : ProgStat U [.X high] ⟨0, 0, 1⟩ := ProgStat.X hhU
    have ha1 := alloc1_spec p3 (by rw [hC.2.1]; omega)
    set cin2 := (alloc1 p3).1; set p4 := (alloc1 p3).2
    have hp4len : p4.length = pool.length - 2 := by rw [ha1.1, hC.2.1]; omega
    have hctxE : CtxOK U ([G, cin2, high] ++ out ++ Wlo ++ p4) := CtxOK.of_count_le hctx (fun w => by
      have h1 := hp2cnt w; have h2 := hC.2.2 w; have h3 := ha1.2 w
      simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h3 ⊢; omega)
    have hE := cuccaroLtCtrlHybrid0_0T_stat G out Wlo p4 cin2 high hctxE (by omega)
    rw [hO, hp4len] at hE
    have hrel5 := release_spec [cin2, high] p4
    have hFinCnt : ∀ w, (release [cin2, high] p4).count w = pool.count w := fun w => by
      rw [hrel5.2 w]
      have h1 := hp2cnt w; have h2 := hC.2.2 w; have h3 := ha1.2 w
      simp only [count_cons_eq, List.count_nil] at h1 h3 ⊢; omega
    have hFinLen : (release [cin2, high] p4).length = pool.length :=
      (List.perm_iff_count.mpr hFinCnt).length_eq
    exact ⟨(((hA.append hB).append hC.1).append hD).append hE, hFinLen, hFinCnt⟩
  · exact qprogTqCtrl_stat G Wlo out pool hctx hW hO hok

end ECDSAAdd.Entrant.OptSquareCFull
end Consolidated_OptSquareCFull_Opt0T


-- ===== Section 4: `FoldOv` (Reordered F1 + `ov512`-Fused F2 + `Q ≤ secpC+2` F3a + `toom4FoldFwdOv`/`RevOv`) =====
section Consolidated_OptSquareCFull_FoldOv

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareCFull

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic
open W4_Toom4_Square hiding count_cons_eq count_drop_headD_split count_drop_le count_headD_add_tail count_slice_le count_take_le count_take_add_drop optL optL_none optL_some slice_length_of_le v33OptWires_mem
open W4_Toom4_Sem W4_Toom4_Arith7
open W4_Toom4_Sem7b hiding mem_of_mem_slice run_append2 run_append3 run_append5

/-! ### 4A. Reordered Fold Stage F1 (`pf2, pf3, pf4, pf1, [.X w0], pf5`: fits in `74 ≤ pool.length`, saves 1 bank) -/

def foldF1FwdReord (Whi H : List Wire) (pool : Pool) : Program × F1Out × Pool :=
  let (b2, p1) := alloc1 pool
  let (pf2, kf2, p2) := addKBC (slice H 0 246) (slice Whi 7 253) none (some b2) p1
  let (b3, p3) := alloc1 p2
  let (pf3, kf3, p4) := subKBC (slice H 0 250) (slice Whi 3 253) none (some b3) p3
  let (b4, p5) := alloc1 p4
  let (pf4, kf4, p6) := addKBC (slice H 0 252) (slice Whi 1 253) none (some b4) p5
  let (b1, p7) := alloc1 p6
  let (pf1, kf1, p8) := addKBC (slice H 0 224) (slice Whi 29 253) none (some b1) p7
  let (w0, w1l, w2l, p9) := alloc3 p8
  let (b5, p10) := alloc1 p9
  let h0 := H.headD 0
  let (pf5, kf5, p11) := addKBC (slice H 1 256) (w1l :: w2l :: Whi) (some h0) (some b5) p10
  (pf2 ++ pf3 ++ pf4 ++ pf1 ++ [.X w0, .CX h0 w0] ++ pf5,
   ⟨w0, w1l, w2l, b1, b2, b3, b4, b5, kf1, kf2, kf3, kf4, kf5⟩, p11)

def foldF1RevReord (Whi H : List Wire) (o : F1Out) (pool : Pool) : Program × Pool :=
  let h0 := H.headD 0
  let (pf5R, p28) := addKBCRevCout0T (slice H 1 256) (o.w1l :: o.w2l :: Whi) o.kf5 (some h0) o.b5 pool
  let p29 := release [o.w0, o.w1l, o.w2l] (release1 o.b5 p28)
  let (pf1R, p30) := addKBCRevCout0T (slice H 0 224) (slice Whi 29 253) o.kf1 none o.b1 p29
  let p31 := release1 o.b1 p30
  let (pf4R, p32) := addKBCRevCout0T (slice H 0 252) (slice Whi 1 253) o.kf4 none o.b4 p31
  let p33 := release1 o.b4 p32
  let (pf3R, p34) := subKBCRevCout0T (slice H 0 250) (slice Whi 3 253) o.kf3 none o.b3 p33
  let p35 := release1 o.b3 p34
  let (pf2R, p36) := addKBCRevCout0T (slice H 0 246) (slice Whi 7 253) o.kf2 none o.b2 p35
  let p37 := release1 o.b2 p36
  (pf5R ++ [.CX h0 o.w0, .X o.w0] ++ pf1R ++ pf4R ++ pf3R ++ pf2R, p37)

def F1RevReadyReord (Whi H : List Wire) (o : F1Out) (pIn pOut : Pool) (s0 s1 : State) : Prop :=
  ∀ (pRev : Pool) (s2 : State) (mR : List Bool),
    List.Perm pRev pOut →
    AllZero pRev s2.basis →
    (∀ q ∈ Whi ++ H ++ o.wires, s2.basis q = s1.basis q) →
    let resR := foldF1RevReord Whi H o pRev
    let s3 := run resR.1 mR s2
    s3.phase = s2.phase ∧
    List.Perm resR.2 pIn ∧
    AllZero resR.2 s3.basis ∧
    regValue Whi s3.basis = regValue Whi s0.basis ∧
    ∀ q, q ∉ Whi ++ pIn → s3.basis q = s2.basis q

private theorem slice_add_step_local (w a sh k n : Nat) (hsh : sh + k = n)
    (hw : w < 2 ^ n) (ha : a < 2 ^ k) :
    let b : Nat := (w / 2 ^ sh + a) / 2 ^ k
    let w' : Nat := w % 2 ^ sh + (w / 2 ^ sh + a) % 2 ^ k * 2 ^ sh
    b ≤ 1 ∧ w' < 2 ^ n ∧
    (w : Int) + (a : Int) * (2 ^ sh : Int) = (w' : Int) + (b : Int) * (2 ^ n : Int) := by
  dsimp only
  have hpow : 2 ^ sh * 2 ^ k = 2 ^ n := by rw [← Nat.pow_add, hsh]
  have hdiv_lt : w / 2 ^ sh < 2 ^ k := by
    apply Nat.div_lt_of_lt_mul; rw [hpow]; exact hw
  have hb : (w / 2 ^ sh + a) / 2 ^ k ≤ 1 := by
    have : (w / 2 ^ sh + a) / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by omega)
    omega
  have hw' : w % 2 ^ sh + (w / 2 ^ sh + a) % 2 ^ k * 2 ^ sh < 2 ^ n := by
    have hm1 : w % 2 ^ sh < 2 ^ sh := Nat.mod_lt _ (Nat.two_pow_pos sh)
    have hm2 : (w / 2 ^ sh + a) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hmul : ((w / 2 ^ sh + a) % 2 ^ k + 1) * 2 ^ sh ≤ 2 ^ k * 2 ^ sh :=
      Nat.mul_le_mul_right _ hm2
    rw [Nat.mul_comm (2 ^ k) (2 ^ sh), hpow, Nat.add_mul, Nat.one_mul] at hmul
    omega
  have hnat : w + a * 2 ^ sh =
      (w % 2 ^ sh + (w / 2 ^ sh + a) % 2 ^ k * 2 ^ sh) + (w / 2 ^ sh + a) / 2 ^ k * 2 ^ n := by
    have h1 := Nat.mod_add_div w (2 ^ sh)
    have h2 := Nat.mod_add_div (w / 2 ^ sh + a) (2 ^ k)
    calc w + a * 2 ^ sh
        = (w % 2 ^ sh + 2 ^ sh * (w / 2 ^ sh)) + a * 2 ^ sh := by rw [h1]
      _ = w % 2 ^ sh + (w / 2 ^ sh + a) * 2 ^ sh := by ring
      _ = w % 2 ^ sh + ((w / 2 ^ sh + a) % 2 ^ k + 2 ^ k * ((w / 2 ^ sh + a) / 2 ^ k)) * 2 ^ sh := by rw [h2]
      _ = (w % 2 ^ sh + (w / 2 ^ sh + a) % 2 ^ k * 2 ^ sh) + ((w / 2 ^ sh + a) / 2 ^ k) * (2 ^ sh * 2 ^ k) := by ring
      _ = (w % 2 ^ sh + (w / 2 ^ sh + a) % 2 ^ k * 2 ^ sh) + (w / 2 ^ sh + a) / 2 ^ k * 2 ^ n := by rw [hpow]
  refine ⟨hb, hw', ?_⟩
  exact_mod_cast hnat

private theorem slice_sub_step_local (w a sh k n : Nat) (hsh : sh + k = n)
    (hw : w < 2 ^ n) (ha : a < 2 ^ k) :
    let b : Nat := if w / 2 ^ sh < a then 1 else 0
    let w' : Nat := w % 2 ^ sh + (2 ^ k + w / 2 ^ sh - a) % 2 ^ k * 2 ^ sh
    b ≤ 1 ∧ w' < 2 ^ n ∧
    (w : Int) - (a : Int) * (2 ^ sh : Int) = (w' : Int) - (b : Int) * (2 ^ n : Int) := by
  dsimp only
  have hpow : 2 ^ sh * 2 ^ k = 2 ^ n := by rw [← Nat.pow_add, hsh]
  have hdiv_lt : w / 2 ^ sh < 2 ^ k := by
    apply Nat.div_lt_of_lt_mul; rw [hpow]; exact hw
  have hb : (if w / 2 ^ sh < a then 1 else 0) ≤ 1 := by split_ifs <;> omega
  have hw' : w % 2 ^ sh + (2 ^ k + w / 2 ^ sh - a) % 2 ^ k * 2 ^ sh < 2 ^ n := by
    have hm1 : w % 2 ^ sh < 2 ^ sh := Nat.mod_lt _ (Nat.two_pow_pos sh)
    have hm2 : (2 ^ k + w / 2 ^ sh - a) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hmul : ((2 ^ k + w / 2 ^ sh - a) % 2 ^ k + 1) * 2 ^ sh ≤ 2 ^ k * 2 ^ sh :=
      Nat.mul_le_mul_right _ hm2
    rw [Nat.mul_comm (2 ^ k) (2 ^ sh), hpow, Nat.add_mul, Nat.one_mul] at hmul
    omega
  refine ⟨hb, hw', ?_⟩
  have h1 : (w : Int) = ((w % 2 ^ sh : Nat) : Int) + ((w / 2 ^ sh : Nat) : Int) * (2 ^ sh : Int) := by
    have := Nat.mod_add_div w (2 ^ sh); exact_mod_cast (by linarith : w = w % 2 ^ sh + w / 2 ^ sh * 2 ^ sh)
  have hpowZ : (2 ^ sh : Int) * (2 ^ k : Int) = (2 ^ n : Int) := by exact_mod_cast hpow
  by_cases hlt : w / 2 ^ sh < a
  · simp only [hlt, ↓reduceIte, Nat.cast_one, one_mul]
    have hmod : (2 ^ k + w / 2 ^ sh - a) % 2 ^ k = 2 ^ k + w / 2 ^ sh - a :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hcast : ((2 ^ k + w / 2 ^ sh - a : Nat) : Int) = (2 ^ k : Int) + ((w / 2 ^ sh : Nat) : Int) - (a : Int) := by
      rw [Nat.cast_sub (Nat.le_trans (Nat.le_of_lt ha) (Nat.le_add_right _ _)), Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h1, hcast]
    linear_combination -hpowZ
  · simp only [hlt, ↓reduceIte, Nat.cast_zero, zero_mul, sub_zero]
    have hmod : (2 ^ k + w / 2 ^ sh - a) % 2 ^ k = w / 2 ^ sh - a := by
      rw [show 2 ^ k + w / 2 ^ sh - a = (w / 2 ^ sh - a) + 2 ^ k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have hcast : ((w / 2 ^ sh - a : Nat) : Int) = ((w / 2 ^ sh : Nat) : Int) - (a : Int) := by
      rw [Nat.cast_sub (by omega)]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, h1, hcast]
    ring

theorem fold_F1_reord_exact {Whi H w1 w2 w3 w4 Wlo_s b1 b2 b3 b4 b5 : Nat}
    (hWhi : Whi < 2 ^ 253) (hH : H < 2 ^ 256)
    (hb2_def : b2 = (Whi / 2 ^ 7 + H % 2 ^ 246) / 2 ^ 246)
    (hw1_def : w1 = Whi % 2 ^ 7 + (Whi / 2 ^ 7 + H % 2 ^ 246) % 2 ^ 246 * 2 ^ 7)
    (hb3_def : b3 = if w1 / 2 ^ 3 < H % 2 ^ 250 then 1 else 0)
    (hw2_def : w2 = w1 % 2 ^ 3 + (2 ^ 250 + w1 / 2 ^ 3 - H % 2 ^ 250) % 2 ^ 250 * 2 ^ 3)
    (hb4_def : b4 = (w2 / 2 + H % 2 ^ 252) / 2 ^ 252)
    (hw3_def : w3 = w2 % 2 + (w2 / 2 + H % 2 ^ 252) % 2 ^ 252 * 2)
    (hb1_def : b1 = (w3 / 2 ^ 29 + H % 2 ^ 224) / 2 ^ 224)
    (hw4_def : w4 = w3 % 2 ^ 29 + (w3 / 2 ^ 29 + H % 2 ^ 224) % 2 ^ 224 * 2 ^ 29)
    (hb5_def : b5 = (1 + 8 * w4 + H) / 2 ^ 256)
    (hWlo_def : Wlo_s = (1 + 8 * w4 + H) % 2 ^ 256) :
    let Q_int : Int := ((H / 2 ^ 224 : Nat) : Int) + ((H / 2 ^ 246 : Nat) : Int) -
                       ((H / 2 ^ 250 : Nat) : Int) + ((H / 2 ^ 252 : Nat) : Int) +
                       (b1 : Int) + b2 + b4 + b5 - b3
    b1 ≤ 1 ∧ b2 ≤ 1 ∧ b3 ≤ 1 ∧ b4 ≤ 1 ∧ b5 ≤ 1 ∧
    w1 < 2 ^ 253 ∧ w2 < 2 ^ 253 ∧ w3 < 2 ^ 253 ∧ w4 < 2 ^ 253 ∧ Wlo_s < 2 ^ 256 ∧
    ((1 + 8 * Whi + secpC * H : Nat) : Int) = (Wlo_s : Int) + (2 ^ 256 : Int) * Q_int ∧
    0 ≤ Q_int ∧ Q_int ≤ (secpC : Int) ∧ (H < 2 ^ 193 → Q_int ≤ 1) := by
  intro Q_int
  obtain ⟨hb2, hw1, heq1⟩ := slice_add_step_local Whi (H % 2 ^ 246) 7 246 253 rfl hWhi (Nat.mod_lt _ (by positivity))
  rw [← hb2_def] at hb2 heq1; rw [← hw1_def] at hw1 heq1
  obtain ⟨hb3, hw2, heq2⟩ := slice_sub_step_local w1 (H % 2 ^ 250) 3 250 253 rfl hw1 (Nat.mod_lt _ (by positivity))
  rw [← hb3_def] at hb3 heq2; rw [← hw2_def] at hw2 heq2
  obtain ⟨hb4, hw3, heq3⟩ := slice_add_step_local w2 (H % 2 ^ 252) 1 252 253 rfl hw2 (Nat.mod_lt _ (by positivity))
  simp only [Nat.pow_one] at hb4 hw3 heq3
  rw [← hb4_def] at hb4 heq3; rw [← hw3_def] at hw3 heq3
  obtain ⟨hb1, hw4, heq4⟩ := slice_add_step_local w3 (H % 2 ^ 224) 29 224 253 rfl hw3 (Nat.mod_lt _ (by positivity))
  rw [← hb1_def] at hb1 heq4; rw [← hw4_def] at hw4 heq4
  have hb5 : b5 ≤ 1 := by
    rw [hb5_def]; have : (1 + 8 * w4 + H) / 2 ^ 256 < 2 := Nat.div_lt_of_lt_mul (by omega); omega
  have hWlo_s : Wlo_s < 2 ^ 256 := by rw [hWlo_def]; exact Nat.mod_lt _ (by positivity)
  have heq5 : (1 : Int) + 8 * (w4 : Int) + H = (Wlo_s : Int) + (b5 : Int) * 2 ^ 256 := by
    have h := Nat.mod_add_div (1 + 8 * w4 + H) (2 ^ 256)
    rw [← hWlo_def, ← hb5_def] at h
    have : 1 + 8 * w4 + H = Wlo_s + b5 * 2 ^ 256 := by linarith
    exact_mod_cast this
  have hdm : ∀ k, (H : Int) = ((H % 2 ^ k : Nat) : Int) + ((H / 2 ^ k : Nat) : Int) * (2 ^ k : Int) := fun k => by
    have h := Nat.mod_add_div H (2 ^ k)
    have : H = H % 2 ^ k + H / 2 ^ k * 2 ^ k := by linarith
    exact_mod_cast this
  have hsecp : (secpC : Int) = 2 ^ 32 + 2 ^ 10 - 2 ^ 6 + 2 ^ 4 + 1 := by decide
  have hEq : ((1 + 8 * Whi + secpC * H : Nat) : Int) = (Wlo_s : Int) + (2 ^ 256 : Int) * Q_int := by
    dsimp only [Q_int]
    have hdm224 := hdm 224; have hdm246 := hdm 246; have hdm250 := hdm 250; have hdm252 := hdm 252
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat, hsecp]
    linear_combination 8 * heq1 + 8 * heq2 + 8 * heq3 + 8 * heq4 + heq5
      + 2 ^ 32 * hdm224 + 2 ^ 10 * hdm246 - 2 ^ 6 * hdm250 + 2 ^ 4 * hdm252
  have hQ0 : 0 ≤ Q_int := by
    have : (Wlo_s : Int) < 2 ^ 256 := by exact_mod_cast hWlo_s
    have : (0 : Int) ≤ (1 + 8 * Whi + secpC * H : Nat) := Nat.cast_nonneg _
    omega
  have hQ1 : Q_int ≤ (secpC : Int) := by
    have hWhiZ : (Whi : Int) < 2 ^ 253 := by exact_mod_cast hWhi
    have hHZ : (H : Int) < 2 ^ 256 := by exact_mod_cast hH
    have hWloZ : (0 : Int) ≤ Wlo_s := Nat.cast_nonneg _
    push_cast at hEq
    omega
  have hQ_ov : H < 2 ^ 193 → Q_int ≤ 1 := fun hH193 => by
    have hWhiZ : (Whi : Int) < 2 ^ 253 := by exact_mod_cast hWhi
    have hHZ : (H : Int) < 2 ^ 193 := by exact_mod_cast hH193
    have hWloZ : (0 : Int) ≤ Wlo_s := Nat.cast_nonneg _
    push_cast at hEq
    omega
  exact ⟨hb1, hb2, hb3, hb4, hb5, hw1, hw2, hw3, hw4, hWlo_s, hEq, hQ0, hQ1, hQ_ov⟩

attribute [local irreducible] alloc alloc1 alloc2 alloc3 release release1
  addKBC subKBC addKBCRevCout0T subKBCRevCout0T ECDSAAdd.run in
/-- Forward + reverse specification of reordered Fold Stage F1 (`74 ≤ pool.length → 50 ≤ p11.length`). -/
theorem foldF1Reord_spec (Whi H : List Wire) (pool : Pool)
    (hWhi : Whi.length = 253) (hH : H.length = 256) (hpoolLen : 74 ≤ pool.length)
    (hnd : (Whi ++ H ++ pool).Nodup)
    (s0 : State) (mF : List Bool) (hpool : AllZero pool s0.basis) :
    let res := foldF1FwdReord Whi H pool
    let o := res.2.1
    let p11 := res.2.2
    let Wlo := o.w0 :: o.w1l :: o.w2l :: Whi
    let s1 := run res.1 mF s0
    let vWhi := regValue Whi s0.basis
    let vH := regValue H s0.basis
    let Q_int : Int := ((vH / 2 ^ 224 : Nat) : Int) + ((vH / 2 ^ 246 : Nat) : Int) -
                       ((vH / 2 ^ 250 : Nat) : Int) + ((vH / 2 ^ 252 : Nat) : Int) +
                       ((s1.basis o.b1).toNat : Int) + (s1.basis o.b2).toNat +
                       (s1.basis o.b4).toNat + (s1.basis o.b5).toNat - (s1.basis o.b3).toNat
    50 ≤ p11.length ∧
    List.Perm (o.wires ++ p11) pool ∧
    s1.phase = s0.phase ∧
    AllZero p11 s1.basis ∧
    (∀ q, q ∉ Whi ++ o.wires → s1.basis q = s0.basis q) ∧
    ((1 + 8 * vWhi + secpC * vH : Nat) : Int) = (regValue Wlo s1.basis : Int) + (2 ^ 256 : Int) * Q_int ∧
    0 ≤ Q_int ∧ Q_int ≤ (secpC : Int) ∧ (vH < 2 ^ 193 → Q_int ≤ 1) ∧
    F1RevReadyReord Whi H o pool p11 s0 s1 := by
  unfold foldF1FwdReord
  dsimp (config := { etaStruct := .none }) only
  -- Peel allocations and KBCs in reordered sequence: b2 (246), b3 (250 sub), b4 (252), b1 (224), w0..w2l, b5 (256)
  have ha1 := alloc1_perm pool (by omega)
  rcases hl1 : alloc1 pool with ⟨b2, p1⟩
  rw [hl1] at ha1; dsimp (config := { etaStruct := .none }) only at ha1 ⊢; clear hl1
  have hk2_le := addKBC_kept_le 3 (slice H 0 246) (slice Whi 7 253) none (some b2) p1
    (by rw [slice_length_of_le Whi 7 253 (by omega)]; exact Nat.le_trans (by decide : 246 ≤ kbcCov 73 3) (kbcCov_mono (by omega) 3))
  rcases hl2 : addKBC (slice H 0 246) (slice Whi 7 253) none (some b2) p1 with ⟨pf2, kf2, p2⟩
  rw [hl2] at hk2_le; dsimp (config := { etaStruct := .none }) only at hk2_le ⊢
  have hnd_p1 : (Whi ++ H ++ (b2 :: p1)).Nodup := (ha1.2.append_left (Whi ++ H)).nodup_iff.mpr hnd
  have hb2_0 : s0.basis b2 = false := hpool b2 (ha1.2.subset (by simp))
  have hp1_0 : AllZero p1 s0.basis := AllZero.of_subset (fun w hw => ha1.2.subset (List.mem_cons_of_mem b2 hw)) hpool
  have hH_val : ∀ k, k ≤ 256 → regValue (slice H 0 k) s0.basis = regValue H s0.basis % 2 ^ k := fun k _ => by
    rw [regValue_slice_eq, Nat.pow_zero, Nat.div_one, Nat.sub_zero]
  have hK2_len : List.Perm (keptWires kf2 ++ p2) p1 := by
    have h := addKBC_top_spec (slice H 0 246) Whi 7 b2 p1 (by omega)
      (by rw [slice_length_of_le H 0 246 (by omega), hWhi])
      (by rw [hWhi]; exact Nat.le_trans (by decide : 246 ≤ kbcCap 73) (kbcCap_mono (by omega)))
      (nodup_of_count_le hnd_p1 (fun w => by have h1 := count_slice_le H 0 246 w; simp only [List.count_append, count_cons_eq, List.count_nil]; omega))
      s0 [] hb2_0 hp1_0
    rw [hWhi, hl2] at h; exact h.2.2.2.2.2.1
  have hp2_len : 70 ≤ p2.length := by
    have := hK2_len.length_eq; rw [List.length_append, keptWires_length] at this; omega
  have ha2 := alloc1_perm p2 (by omega)
  rcases hl3 : alloc1 p2 with ⟨b3, p3⟩
  rw [hl3] at ha2; dsimp (config := { etaStruct := .none }) only at ha2 ⊢; clear hl3
  have hk3_le := subKBC_kept_le 3 (slice H 0 250) (slice Whi 3 253) none (some b3) p3
    (by rw [slice_length_of_le Whi 3 253 (by omega)]; exact Nat.le_trans (by decide : 250 ≤ kbcCov 69 3) (kbcCov_mono (by omega) 3))
  rcases hl4 : subKBC (slice H 0 250) (slice Whi 3 253) none (some b3) p3 with ⟨pf3, kf3, p4⟩
  rw [hl4] at hk3_le; dsimp (config := { etaStruct := .none }) only at hk3_le ⊢
  have hperm_p3 : List.Perm (b2 :: keptWires kf2 ++ (b3 :: p3)) pool := by
    have h1 : List.Perm (keptWires kf2 ++ (b3 :: p3)) p1 := (ha2.2.append_left _).trans hK2_len
    rw [List.cons_append]; exact (h1.cons b2).trans ha1.2
  have hnd_p3 : (Whi ++ H ++ (b2 :: keptWires kf2 ++ (b3 :: p3))).Nodup :=
    (hperm_p3.append_left (Whi ++ H)).nodup_iff.mpr hnd
  have hK3_len : List.Perm (keptWires kf3 ++ p4) p3 := by
    have h := subKBC_top_spec (slice H 0 250) Whi 3 b3 p3 (by omega)
      (by rw [slice_length_of_le H 0 250 (by omega), hWhi])
      (by rw [hWhi]; exact Nat.le_trans (by decide : 250 ≤ kbcCap 69) (kbcCap_mono (by omega)))
      (nodup_of_count_le hnd_p3 (fun w => by have h1 := count_slice_le H 0 250 w; simp only [List.count_append, count_cons_eq, List.count_nil]; omega))
      ⟨s0.phase, fun _ => false⟩ [] rfl (fun _ _ => rfl)
    rw [hWhi, hl4] at h; exact h.2.2.2.2.2.1
  have hp4_len : 66 ≤ p4.length := by
    have := hK3_len.length_eq; rw [List.length_append, keptWires_length] at this; omega
  have ha3 := alloc1_perm p4 (by omega)
  rcases hl5 : alloc1 p4 with ⟨b4, p5⟩
  rw [hl5] at ha3; dsimp (config := { etaStruct := .none }) only at ha3 ⊢; clear hl5
  have hk4_le := addKBC_kept_le 3 (slice H 0 252) (slice Whi 1 253) none (some b4) p5
    (by rw [slice_length_of_le Whi 1 253 (by omega)]; exact Nat.le_trans (by decide : 252 ≤ kbcCov 65 3) (kbcCov_mono (by omega) 3))
  rcases hl6 : addKBC (slice H 0 252) (slice Whi 1 253) none (some b4) p5 with ⟨pf4, kf4, p6⟩
  rw [hl6] at hk4_le; dsimp (config := { etaStruct := .none }) only at hk4_le ⊢
  have hperm_p5 : List.Perm ([b2, b3, b4] ++ keptWires kf2 ++ keptWires kf3 ++ p5) pool := by
    have h1 : List.Perm (keptWires kf3 ++ (b4 :: p5)) p3 := (ha3.2.append_left _).trans hK3_len
    have h2 : List.Perm (b2 :: keptWires kf2 ++ (b3 :: (keptWires kf3 ++ (b4 :: p5)))) pool :=
      (((h1.cons b3).append_left _).cons b2).trans (by simpa [List.cons_append] using hperm_p3)
    exact (List.perm_iff_count.mpr (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)).trans h2
  have hnd_p5 : (Whi ++ H ++ ([b2, b3, b4] ++ keptWires kf2 ++ keptWires kf3 ++ p5)).Nodup :=
    (hperm_p5.append_left (Whi ++ H)).nodup_iff.mpr hnd
  have hK4_len : List.Perm (keptWires kf4 ++ p6) p5 := by
    have h := addKBC_top_spec (slice H 0 252) Whi 1 b4 p5 (by omega)
      (by rw [slice_length_of_le H 0 252 (by omega), hWhi])
      (by rw [hWhi]; exact Nat.le_trans (by decide : 252 ≤ kbcCap 65) (kbcCap_mono (by omega)))
      (nodup_of_count_le hnd_p5 (fun w => by have h1 := count_slice_le H 0 252 w; simp only [List.count_append, count_cons_eq, List.count_nil]; omega))
      ⟨s0.phase, fun _ => false⟩ [] rfl (fun _ _ => rfl)
    rw [hWhi, hl6] at h; exact h.2.2.2.2.2.1
  have hp6_len : 62 ≤ p6.length := by
    have := hK4_len.length_eq; rw [List.length_append, keptWires_length] at this; omega
  have ha4 := alloc1_perm p6 (by omega)
  rcases hl7 : alloc1 p6 with ⟨b1, p7⟩
  rw [hl7] at ha4; dsimp (config := { etaStruct := .none }) only at ha4 ⊢; clear hl7
  have hk1_le := addKBC_kept_le 3 (slice H 0 224) (slice Whi 29 253) none (some b1) p7
    (by rw [slice_length_of_le Whi 29 253 (by omega)]; exact Nat.le_trans (by decide : 224 ≤ kbcCov 61 3) (kbcCov_mono (by omega) 3))
  rcases hl8 : addKBC (slice H 0 224) (slice Whi 29 253) none (some b1) p7 with ⟨pf1, kf1, p8⟩
  rw [hl8] at hk1_le; dsimp (config := { etaStruct := .none }) only at hk1_le ⊢
  have hperm_p7 : List.Perm ([b1, b2, b3, b4] ++ keptWires kf2 ++ keptWires kf3 ++ keptWires kf4 ++ p7) pool := by
    have h1 : List.Perm (keptWires kf4 ++ (b1 :: p7)) p5 := (ha4.2.append_left _).trans hK4_len
    have h2 : List.Perm ([b2, b3, b4] ++ keptWires kf2 ++ keptWires kf3 ++ (keptWires kf4 ++ (b1 :: p7))) pool :=
      (h1.append_left _).trans hperm_p5
    exact (List.perm_iff_count.mpr (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)).trans h2
  have hnd_p7 : (Whi ++ H ++ ([b1, b2, b3, b4] ++ keptWires kf2 ++ keptWires kf3 ++ keptWires kf4 ++ p7)).Nodup :=
    (hperm_p7.append_left (Whi ++ H)).nodup_iff.mpr hnd
  have hK1_len : List.Perm (keptWires kf1 ++ p8) p7 := by
    have h := addKBC_top_spec (slice H 0 224) Whi 29 b1 p7 (by omega)
      (by rw [slice_length_of_le H 0 224 (by omega), hWhi])
      (by rw [hWhi]; exact Nat.le_trans (by decide : 224 ≤ kbcCap 61) (kbcCap_mono (by omega)))
      (nodup_of_count_le hnd_p7 (fun w => by have h1 := count_slice_le H 0 224 w; simp only [List.count_append, count_cons_eq, List.count_nil]; omega))
      ⟨s0.phase, fun _ => false⟩ [] rfl (fun _ _ => rfl)
    rw [hWhi, hl8] at h; exact h.2.2.2.2.2.1
  have hp8_len : 58 ≤ p8.length := by
    have := hK1_len.length_eq; rw [List.length_append, keptWires_length] at this; omega
  have ha5 := alloc3_perm p8 (by omega)
  rcases hl9 : alloc3 p8 with ⟨w0, w1l, w2l, p9⟩
  rw [hl9] at ha5; dsimp (config := { etaStruct := .none }) only at ha5 ⊢; clear hl9
  have ha6 := alloc1_perm p9 (by omega)
  rcases hl10 : alloc1 p9 with ⟨b5, p10⟩
  rw [hl10] at ha6; dsimp (config := { etaStruct := .none }) only at ha6 ⊢; clear hl10
  set Wlo : List Wire := w0 :: w1l :: w2l :: Whi
  set WloHi : List Wire := w1l :: w2l :: Whi
  set h0 : Wire := H.headD 0
  have hWlo_len : Wlo.length = 256 := by simp [Wlo, hWhi]
  have hWloHi_len : WloHi.length = 255 := by simp [WloHi, hWhi]
  have hH_split : H = h0 :: slice H 1 256 := by
    rcases hH_c : H with _ | ⟨a, t⟩
    · rw [hH_c] at hH; simp at hH
    · simp only [h0, hH_c, List.headD_cons, slice, List.drop_succ_cons, List.drop_zero]
      rw [show 256 - 1 = 255 by decide, List.take_of_length_le (by rw [hH_c] at hH; simp at hH; omega)]
  have hH_cnt_split : ∀ w, [h0].count w + (slice H 1 256).count w = H.count w := fun w => by
    have hc := congrArg (List.count w) hH_split
    simp only [count_cons_eq, List.count_nil] at hc ⊢; omega
  have hH_val_split : regValue H s0.basis = (s0.basis h0).toNat + 2 * regValue (slice H 1 256) s0.basis := by
    conv_lhs => rw [hH_split]; exact regValue_cons_eq h0 (slice H 1 256) s0.basis
  have hh0_in_H : h0 ∈ H := by rw [hH_split]; simp
  have hk5_le := addKBC_kept_le 4 (slice H 1 256) WloHi (some h0) (some b5) p10
    (by rw [hWloHi_len]; exact Nat.le_trans (by decide : 255 ≤ kbcCov 54 4) (kbcCov_mono (by omega) 4))
  rcases hl11 : addKBC (slice H 1 256) WloHi (some h0) (some b5) p10 with ⟨pf5, kf5, p11⟩
  rw [hl11] at hk5_le; dsimp (config := { etaStruct := .none }) only at hk5_le ⊢
  have hperm_p10 : List.Perm ([b1, b2, b3, b4, b5, w0, w1l, w2l] ++
      keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++ keptWires kf4 ++ p10) pool := by
    have h0p : List.Perm (w0 :: w1l :: w2l :: b5 :: p10) p8 :=
      ((ha6.2.cons w2l).cons w1l).cons w0 |>.trans ha5.2
    have h1 : List.Perm (keptWires kf1 ++ (w0 :: w1l :: w2l :: b5 :: p10)) p7 :=
      (h0p.append_left _).trans hK1_len
    have h2 : List.Perm ([b1, b2, b3, b4] ++ keptWires kf2 ++ keptWires kf3 ++ keptWires kf4 ++
        (keptWires kf1 ++ (w0 :: w1l :: w2l :: b5 :: p10))) pool :=
      (h1.append_left _).trans hperm_p7
    exact (List.perm_iff_count.mpr (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)).trans h2
  have hnd_p10 : (Whi ++ H ++ ([b1, b2, b3, b4, b5, w0, w1l, w2l] ++
      keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++ keptWires kf4 ++ p10)).Nodup :=
    (hperm_p10.append_left (Whi ++ H)).nodup_iff.mpr hnd
  -- Split forward run
  obtain ⟨m12345, m6, hrunA⟩ := run_append2 (pf2 ++ pf3 ++ pf4 ++ pf1 ++ [.X w0, .CX h0 w0]) pf5 mF s0
  obtain ⟨m1, m2, m3, m4, m5, hrunB⟩ := run_append5 pf2 pf3 pf4 pf1 [.X w0, .CX h0 w0] m12345 s0
  rw [hrunA, hrunB]
  -- Step 1: pf2
  have hK2 := addKBC_top_spec (slice H 0 246) Whi 7 b2 p1 (by omega)
    (by rw [slice_length_of_le H 0 246 (by omega), hWhi])
    (by rw [hWhi]; exact Nat.le_trans (by decide : 246 ≤ kbcCap 73) (kbcCap_mono (by omega)))
    (nodup_of_count_le hnd_p1 (fun w => by have h1 := count_slice_le H 0 246 w; simp only [List.count_append, count_cons_eq, List.count_nil]; omega))
    s0 m1 hb2_0 hp1_0
  rw [hWhi, hl2] at hK2; dsimp only at hK2
  set s1 := run pf2 m1 s0
  have hH_s1 : ∀ q ∈ H, s1.basis q = s0.basis q := fun q hq =>
    hK2.2.2.2.2.2.2.2 q (not_mem_of_nodup_count_two hnd_p10 (fun w => by
      have h1 := count_slice_le Whi 7 253 w; simp only [List.count_append, count_cons_eq, List.count_nil]; omega) hq)
  -- Step 2: pf3
  have hK3 := subKBC_top_spec (slice H 0 250) Whi 3 b3 p3 (by omega)
    (by rw [slice_length_of_le H 0 250 (by omega), hWhi])
    (by rw [hWhi]; exact Nat.le_trans (by decide : 250 ≤ kbcCap 69) (kbcCap_mono (by omega)))
    (nodup_of_count_le hnd_p3 (fun w => by have h1 := count_slice_le H 0 250 w; simp only [List.count_append, count_cons_eq, List.count_nil]; omega))
    s1 m2
    (by rw [hK2.2.2.2.2.2.2.2 b3 (not_mem_of_nodup_count_two hnd_p10 (fun w => by
          have h1 := count_slice_le Whi 7 253 w; simp only [List.count_append, count_cons_eq, List.count_nil]; omega) (by simp : b3 ∈ [b3]))]
        exact hpool b3 (hperm_p10.subset (by simp)))
    (hK2.2.2.2.2.2.2.1.of_subset (fun w hw => ha2.2.subset (List.mem_cons_of_mem b3 hw)))
  rw [hWhi, hl4] at hK3; dsimp only at hK3
  set s2 := run pf3 m2 s1
  have hH_s2 : ∀ q ∈ H, s2.basis q = s0.basis q := fun q hq =>
    (hK3.2.2.2.2.2.2.2 q (not_mem_of_nodup_count_two hnd_p10 (fun w => by
      have h1 := count_slice_le Whi 3 253 w; simp only [List.count_append, count_cons_eq, List.count_nil]; omega) hq)).trans (hH_s1 q hq)
  -- Step 3: pf4
  have hK4 := addKBC_top_spec (slice H 0 252) Whi 1 b4 p5 (by omega)
    (by rw [slice_length_of_le H 0 252 (by omega), hWhi])
    (by rw [hWhi]; exact Nat.le_trans (by decide : 252 ≤ kbcCap 65) (kbcCap_mono (by omega)))
    (nodup_of_count_le hnd_p5 (fun w => by have h1 := count_slice_le H 0 252 w; simp only [List.count_append, count_cons_eq, List.count_nil]; omega))
    s2 m3
    (by rw [hK3.2.2.2.2.2.2.2 b4 (not_mem_of_nodup_count_two hnd_p10 (fun w => by
          have h1 := count_slice_le Whi 3 253 w; simp only [List.count_append, count_cons_eq, List.count_nil]; omega) (by simp : b4 ∈ [b4])),
          hK2.2.2.2.2.2.2.2 b4 (not_mem_of_nodup_count_two hnd_p10 (fun w => by
          have h1 := count_slice_le Whi 7 253 w; simp only [List.count_append, count_cons_eq, List.count_nil]; omega) (by simp : b4 ∈ [b4]))]
        exact hpool b4 (hperm_p10.subset (by simp)))
    (hK3.2.2.2.2.2.2.1.of_subset (fun w hw => ha3.2.subset (List.mem_cons_of_mem b4 hw)))
  rw [hWhi, hl6] at hK4; dsimp only at hK4
  set s3 := run pf4 m3 s2
  have hH_s3 : ∀ q ∈ H, s3.basis q = s0.basis q := fun q hq =>
    (hK4.2.2.2.2.2.2.2 q (not_mem_of_nodup_count_two hnd_p10 (fun w => by
      have h1 := count_slice_le Whi 1 253 w; simp only [List.count_append, count_cons_eq, List.count_nil]; omega) hq)).trans (hH_s2 q hq)
  -- Step 4: pf1
  have hK1 := addKBC_top_spec (slice H 0 224) Whi 29 b1 p7 (by omega)
    (by rw [slice_length_of_le H 0 224 (by omega), hWhi])
    (by rw [hWhi]; exact Nat.le_trans (by decide : 224 ≤ kbcCap 61) (kbcCap_mono (by omega)))
    (nodup_of_count_le hnd_p7 (fun w => by have h1 := count_slice_le H 0 224 w; simp only [List.count_append, count_cons_eq, List.count_nil]; omega))
    s3 m4
    (by rw [hK4.2.2.2.2.2.2.2 b1 (not_mem_of_nodup_count_two hnd_p10 (fun w => by
          have h1 := count_slice_le Whi 1 253 w; simp only [List.count_append, count_cons_eq, List.count_nil]; omega) (by simp : b1 ∈ [b1])),
          hK3.2.2.2.2.2.2.2 b1 (not_mem_of_nodup_count_two hnd_p10 (fun w => by
          have h1 := count_slice_le Whi 3 253 w; simp only [List.count_append, count_cons_eq, List.count_nil]; omega) (by simp : b1 ∈ [b1])),
          hK2.2.2.2.2.2.2.2 b1 (not_mem_of_nodup_count_two hnd_p10 (fun w => by
          have h1 := count_slice_le Whi 7 253 w; simp only [List.count_append, count_cons_eq, List.count_nil]; omega) (by simp : b1 ∈ [b1]))]
        exact hpool b1 (hperm_p10.subset (by simp)))
    (hK4.2.2.2.2.2.2.1.of_subset (fun w hw => ha4.2.subset (List.mem_cons_of_mem b1 hw)))
  rw [hWhi, hl8] at hK1; dsimp only at hK1
  set s4 := run pf1 m4 s3
  have hH_s4 : ∀ q ∈ H, s4.basis q = s0.basis q := fun q hq =>
    (hK1.2.2.2.2.2.2.2 q (not_mem_of_nodup_count_two hnd_p10 (fun w => by
      have h1 := count_slice_le Whi 29 253 w; simp only [List.count_append, count_cons_eq, List.count_nil]; omega) hq)).trans (hH_s3 q hq)
  -- Step 5: `[.X w0, .CX h0 w0]`
  set s5 := run [.X w0, .CX h0 w0] m5 s4
  have hp8_zero4 : AllZero p8 s4.basis := hK1.2.2.2.2.2.2.1
  have hw0_s4 : s4.basis w0 = false := hp8_zero4 w0 (ha5.2.subset (by simp))
  have hw1_s4 : s4.basis w1l = false := hp8_zero4 w1l (ha5.2.subset (by simp))
  have hw2_s4 : s4.basis w2l = false := hp8_zero4 w2l (ha5.2.subset (by simp))
  have hb5_s4 : s4.basis b5 = false := hp8_zero4 b5 (ha5.2.subset (by simp [ha6.2.subset (by simp : b5 ∈ b5 :: p10)]))
  have hp10_s4 : AllZero p10 s4.basis :=
    hp8_zero4.of_subset (fun w hw => ha5.2.subset (by simp [ha6.2.subset (List.mem_cons_of_mem b5 hw)]))
  have hw0_ne_b5 : b5 ≠ w0 := ne_of_nodup_count hnd_p10 (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
  have hw0_ne_w1 : w1l ≠ w0 := ne_of_nodup_count hnd_p10 (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
  have hw0_ne_w2 : w2l ≠ w0 := ne_of_nodup_count hnd_p10 (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
  have hw0_not_Whi : ∀ q ∈ Whi, q ≠ w0 := fun q hq h =>
    not_mem_of_nodup_count_two hnd_p10 (b := [w0]) (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hq (by simp [h])
  have hw0_not_H : ∀ q ∈ H, q ≠ w0 := fun q hq h =>
    not_mem_of_nodup_count_two hnd_p10 (b := [w0]) (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hq (by simp [h])
  have hw0_not_p10 : ∀ q ∈ p10, q ≠ w0 := fun q hq h =>
    not_mem_of_nodup_count_two hnd_p10 (b := [w0]) (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hq (by simp [h])
  have hs5_eq : s5 = ⟨s4.phase, writeBit s4.basis w0 ((!s4.basis w0) ^^ s4.basis h0)⟩ := by
    simp only [s5, run, writeBit, Function.update_self, Function.update_of_ne (hw0_not_H h0 hh0_in_H), Function.update_idem]
  have hs5_basis : s5.basis = writeBit s4.basis w0 ((!s4.basis w0) ^^ s4.basis h0) := congrArg State.basis hs5_eq
  have hw0_s5 : s5.basis w0 = !s0.basis h0 := by
    rw [hs5_basis, writeBit_self, hw0_s4, hH_s4 h0 hh0_in_H]; cases s0.basis h0 <;> rfl
  have hh0_s5 : s5.basis h0 = s0.basis h0 := by
    rw [hs5_basis, writeBit_of_ne _ _ (hw0_not_H h0 hh0_in_H), hH_s4 h0 hh0_in_H]
  have hWloHi_s5 : regValue WloHi s5.basis = 4 * regValue Whi s4.basis := by
    simp only [WloHi, regValue_cons_eq, hs5_basis,
      writeBit_of_ne _ _ hw0_ne_w1, hw1_s4, writeBit_of_ne _ _ hw0_ne_w2, hw2_s4, Bool.toNat_false]
    rw [regValue_congr Whi _ _ (fun q hq => writeBit_of_ne _ _ (hw0_not_Whi q hq))]; ring
  -- Step 6: `pf5` (`addKBC (slice H 1 256) WloHi (some h0) (some b5) p10`)
  have hH1_len : (slice H 1 256).length = 255 := slice_length_of_le H 1 256 (by omega)
  have hK5 := addKBC_spec (slice H 1 256) WloHi (some h0) (some b5) p10
    (nodup_of_count_le hnd_p10 (fun w => by
      have hc := hH_cnt_split w
      simp only [WloHi, optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil] at hc ⊢; omega))
    (by omega) (by rw [hH1_len, hWloHi_len])
    (by rw [hWloHi_len]; exact Nat.le_trans (by decide : 255 ≤ kbcCap 54) (kbcCap_mono (by omega)))
    s5 m6 (hp10_s4.congr (fun w hw => by rw [hs5_basis, writeBit_of_ne _ _ (hw0_not_p10 w hw)]))
  rw [hl11, hWloHi_len] at hK5; dsimp only at hK5
  set s6 := run pf5 m6 s5
  -- Overall permutation & length
  set o : F1Out := ⟨w0, w1l, w2l, b1, b2, b3, b4, b5, kf1, kf2, kf3, kf4, kf5⟩
  have hperm_all : List.Perm (o.wires ++ p11) pool := by
    have h1 : List.Perm ([b1, b2, b3, b4, b5, w0, w1l, w2l] ++
        keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++ keptWires kf4 ++ (keptWires kf5 ++ p11)) pool :=
      (hK5.2.2.2.2.2.1.append_left _).trans hperm_p10
    simpa only [o, F1Out.wires, List.append_assoc] using h1
  have hnd_all : (Whi ++ H ++ o.wires ++ p11).Nodup := by
    have hp : List.Perm (Whi ++ H ++ o.wires ++ p11) (Whi ++ H ++ pool) := by
      simpa [List.append_assoc] using hperm_all.append_left (Whi ++ H)
    exact hp.nodup_iff.mpr hnd
  have hp11_len : 50 ≤ p11.length := by
    have hle := hK5.2.2.2.2.2.1.length_eq
    rw [List.length_append, keptWires_length] at hle
    have hp10_len : 54 ≤ p10.length := by omega
    omega
  have hp11_zero6 : AllZero p11 s6.basis := fun w hw => by
    rw [hK5.2.2.2.2.2.2 w (not_mem_of_nodup_count_two hnd_all (fun q => by
          simp only [WloHi, optL_some, W4_Toom4_Square.optL_some, o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega) hw),
        hs5_basis, writeBit_of_ne _ _ (hw0_not_p10 w (hK5.2.2.2.2.2.1.subset (List.mem_append_right _ hw)))]
    exact hp10_s4 w (hK5.2.2.2.2.2.1.subset (List.mem_append_right _ hw))
  -- Frame outside Whi ++ o.wires
  have hfr_all : ∀ q, q ∉ Whi ++ o.wires → s6.basis q = s0.basis q := fun q hq => by
    have hq_not : ∀ (sub : List Wire), (∀ w ∈ sub, w ∈ Whi ++ o.wires) → q ∉ sub :=
      fun _ hsub hm => hq (hsub q hm)
    have h6 : s6.basis q = s5.basis q := hK5.2.2.2.2.2.2 q (hq_not _ (fun w hw => by
      simp only [optL_some, W4_Toom4_Square.optL_some] at hw
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_append.mp hw with hw | hw
        · simp only [WloHi, List.mem_cons] at hw
          rcases hw with rfl | rfl | hw
          · simp [o, F1Out.wires]
          · simp [o, F1Out.wires]
          · exact List.mem_append_left _ hw
        · simp only [List.mem_singleton] at hw; subst hw; simp [o, F1Out.wires]
      · simp [o, F1Out.wires, hw]))
    have h5 : s5.basis q = s4.basis q := by
      rw [hs5_basis, writeBit_of_ne _ _ (fun h => hq (by subst h; simp [o, F1Out.wires]))]
    have h4 : s4.basis q = s3.basis q := hK1.2.2.2.2.2.2.2 q (hq_not _ (fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_append.mp hw with hw | hw
        · exact List.mem_append_left _ (mem_of_mem_slice hw)
        · simp only [List.mem_singleton] at hw; subst hw; simp [o, F1Out.wires]
      · simp [o, F1Out.wires, hw]))
    have h3 : s3.basis q = s2.basis q := hK4.2.2.2.2.2.2.2 q (hq_not _ (fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_append.mp hw with hw | hw
        · exact List.mem_append_left _ (mem_of_mem_slice hw)
        · simp only [List.mem_singleton] at hw; subst hw; simp [o, F1Out.wires]
      · simp [o, F1Out.wires, hw]))
    have h2 : s2.basis q = s1.basis q := hK3.2.2.2.2.2.2.2 q (hq_not _ (fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_append.mp hw with hw | hw
        · exact List.mem_append_left _ (mem_of_mem_slice hw)
        · simp only [List.mem_singleton] at hw; subst hw; simp [o, F1Out.wires]
      · simp [o, F1Out.wires, hw]))
    have h1 : s1.basis q = s0.basis q := hK2.2.2.2.2.2.2.2 q (hq_not _ (fun w hw => by
      rcases List.mem_append.mp hw with hw | hw
      · rcases List.mem_append.mp hw with hw | hw
        · exact List.mem_append_left _ (mem_of_mem_slice hw)
        · simp only [List.mem_singleton] at hw; subst hw; simp [o, F1Out.wires]
      · simp [o, F1Out.wires, hw]))
    rw [h6, h5, h4, h3, h2, h1]
  -- Exact b1..b4 values preserved to s6
  have hnot_s2 : ∀ w ∈ ([b2] ++ keptWires kf2), s2.basis w = s1.basis w := fun w hw =>
    hK3.2.2.2.2.2.2.2 w (not_mem_of_nodup_count_two hnd_all (fun q => by
      have h1 := count_slice_le Whi 3 253 q; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega) hw)
  have hnot_s3 : ∀ w ∈ ([b2, b3] ++ keptWires kf2 ++ keptWires kf3), s3.basis w = s2.basis w := fun w hw =>
    hK4.2.2.2.2.2.2.2 w (not_mem_of_nodup_count_two hnd_all (fun q => by
      have h1 := count_slice_le Whi 1 253 q; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega) hw)
  have hnot_s4 : ∀ w ∈ ([b2, b3, b4] ++ keptWires kf2 ++ keptWires kf3 ++ keptWires kf4), s4.basis w = s3.basis w := fun w hw =>
    hK1.2.2.2.2.2.2.2 w (not_mem_of_nodup_count_two hnd_all (fun q => by
      have h1 := count_slice_le Whi 29 253 q; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega) hw)
  have hnot_s5 : ∀ w ∈ ([b1, b2, b3, b4] ++ keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++ keptWires kf4),
      s5.basis w = s4.basis w := fun w hw => by
    rw [hs5_basis, writeBit_of_ne _ _ (fun h =>
      not_mem_of_nodup_count_two hnd_all (b := [w0]) (fun q => by
        simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega) hw (by simp [h]))]
  have hnot_s6 : ∀ w ∈ ([b1, b2, b3, b4] ++ keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++ keptWires kf4),
      s6.basis w = s5.basis w := fun w hw =>
    hK5.2.2.2.2.2.2 w (not_mem_of_nodup_count_two hnd_all (fun q => by
      simp only [WloHi, optL_some, W4_Toom4_Square.optL_some, o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega) hw)
  have hb2_6 : s6.basis b2 = s1.basis b2 := by
    rw [hnot_s6 b2 (by simp), hnot_s5 b2 (by simp), hnot_s4 b2 (by simp), hnot_s3 b2 (by simp), hnot_s2 b2 (by simp)]
  have hb3_6 : s6.basis b3 = s2.basis b3 := by
    rw [hnot_s6 b3 (by simp), hnot_s5 b3 (by simp), hnot_s4 b3 (by simp), hnot_s3 b3 (by simp)]
  have hb4_6 : s6.basis b4 = s3.basis b4 := by
    rw [hnot_s6 b4 (by simp), hnot_s5 b4 (by simp), hnot_s4 b4 (by simp)]
  have hb1_6 : s6.basis b1 = s4.basis b1 := by
    rw [hnot_s6 b1 (by simp), hnot_s5 b1 (by simp)]
  -- Connect to `fold_F1_reord_exact`!
  have hH1_s5 : regValue (slice H 1 256) s5.basis = regValue (slice H 1 256) s0.basis :=
    regValue_congr (slice H 1 256) s5.basis s0.basis (fun q hq => by
      have hqH := mem_of_mem_slice hq
      rw [hs5_basis, writeBit_of_ne _ _ (hw0_not_H q hqH), hH_s4 q hqH])
  have hw0_s6 : s6.basis w0 = !s0.basis h0 := by
    rw [hK5.2.2.2.2.2.2 w0 (not_mem_of_nodup_count_two hnd_all (a := [w0]) (fun q => by
          simp only [WloHi, optL_some, W4_Toom4_Square.optL_some, o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega) (by simp)), hw0_s5]
  have hb5_s5 : s5.basis b5 = false := by rw [hs5_basis, writeBit_of_ne _ _ hw0_ne_b5, hb5_s4]
  have hb5_s6_eq : s6.basis b5 = decide (2 ^ 255 ≤ 4 * regValue Whi s4.basis + regValue (slice H 1 256) s0.basis + (s0.basis h0).toNat) := by
    have hc := hK5.2.2.1 b5 rfl
    rw [hb5_s5, Bool.false_xor, hWloHi_s5, hH1_s5, optBit_some, hh0_s5] at hc; exact hc
  have hWloHi_s6 : regValue WloHi s6.basis = (4 * regValue Whi s4.basis + regValue (slice H 1 256) s0.basis + (s0.basis h0).toNat) % 2 ^ 255 := by
    have hv := hK5.2.1; rw [hWloHi_s5, hH1_s5, optBit_some, hh0_s5] at hv; exact hv
  have hWhi4_lt : regValue Whi s4.basis < 2 ^ 253 := by simpa [hWhi] using regValue_lt Whi s4.basis
  have hH1_lt : regValue (slice H 1 256) s0.basis < 2 ^ 255 := by simpa [hH1_len] using regValue_lt (slice H 1 256) s0.basis
  have hb5_div : (s6.basis b5).toNat = (1 + 8 * regValue Whi s4.basis + regValue H s0.basis) / 2 ^ 256 := by
    rw [hb5_s6_eq, hH_val_split]
    cases hs0h0 : s0.basis h0
    · simp only [hs0h0, Bool.toNat_false, Nat.add_zero]
      clear * - hWhi4_lt hH1_lt
      by_cases hlt : 2 ^ 255 ≤ 4 * regValue Whi s4.basis + regValue (slice H 1 256) s0.basis
      · rw [decide_eq_true hlt]; simp only [Bool.toNat_true]; omega
      · rw [decide_eq_false hlt]; simp only [Bool.toNat_false]; omega
    · simp only [hs0h0, Bool.toNat_true]
      clear * - hWhi4_lt hH1_lt
      by_cases hlt : 2 ^ 255 ≤ 4 * regValue Whi s4.basis + regValue (slice H 1 256) s0.basis + 1
      · rw [decide_eq_true hlt]; simp only [Bool.toNat_true]; omega
      · rw [decide_eq_false hlt]; simp only [Bool.toNat_false]; omega
  have hWlo_mod : regValue Wlo s6.basis = (1 + 8 * regValue Whi s4.basis + regValue H s0.basis) % 2 ^ 256 := by
    rw [show Wlo = w0 :: WloHi from rfl, regValue_cons_eq, hw0_s6, hWloHi_s6, hH_val_split]
    cases hs0h0 : s0.basis h0 <;> simp only [hs0h0, Bool.not_false, Bool.not_true, Bool.toNat_false, Bool.toNat_true] <;> omega
  have hH246 : regValue (slice H 0 246) s0.basis = regValue H s0.basis % 2 ^ 246 := hH_val 246 (by decide)
  have hH250 : regValue (slice H 0 250) s1.basis = regValue H s0.basis % 2 ^ 250 := by
    rw [regValue_congr _ _ s0.basis (fun q hq => hH_s1 q (mem_of_mem_slice hq))]; exact hH_val 250 (by decide)
  have hH252 : regValue (slice H 0 252) s2.basis = regValue H s0.basis % 2 ^ 252 := by
    rw [regValue_congr _ _ s0.basis (fun q hq => hH_s2 q (mem_of_mem_slice hq))]; exact hH_val 252 (by decide)
  have hH224 : regValue (slice H 0 224) s3.basis = regValue H s0.basis % 2 ^ 224 := by
    rw [regValue_congr _ _ s0.basis (fun q hq => hH_s3 q (mem_of_mem_slice hq))]; exact hH_val 224 (by decide)
  have hF1 := fold_F1_reord_exact
    (Whi := regValue Whi s0.basis) (H := regValue H s0.basis)
    (w1 := regValue Whi s1.basis) (w2 := regValue Whi s2.basis)
    (w3 := regValue Whi s3.basis) (w4 := regValue Whi s4.basis)
    (Wlo_s := regValue Wlo s6.basis)
    (b1 := (s6.basis b1).toNat) (b2 := (s6.basis b2).toNat) (b3 := (s6.basis b3).toNat)
    (b4 := (s6.basis b4).toNat) (b5 := (s6.basis b5).toNat)
    (by simpa [hWhi] using regValue_lt Whi s0.basis)
    (by simpa [hH] using regValue_lt H s0.basis)
    (by rw [hb2_6, hK2.2.2.1, hH246])
    (by rw [hK2.2.1, hH246])
    (by rw [hb3_6, hK3.2.2.1, hH250])
    (by rw [hK3.2.1, hH250])
    (by rw [hb4_6, hK4.2.2.1, hH252]; simp only [Nat.pow_one])
    (by rw [hK4.2.1, hH252]; simp only [Nat.pow_one])
    (by rw [hb1_6, hK1.2.2.1, hH224])
    (by rw [hK1.2.1, hH224])
    hb5_div hWlo_mod
  refine ⟨hp11_len, hperm_all,
    by rw [hK5.1, congrArg State.phase hs5_eq, hK1.1, hK4.1, hK3.1, hK2.1],
    hp11_zero6, hfr_all,
    hF1.2.2.2.2.2.2.2.2.2.2.1, hF1.2.2.2.2.2.2.2.2.2.2.2.1,
    hF1.2.2.2.2.2.2.2.2.2.2.2.2.1, hF1.2.2.2.2.2.2.2.2.2.2.2.2.2, ?_⟩
  -- Reverse continuation `F1RevReadyReord`
  intro pRev sR0 mR hpermR hzR0 hagr
  unfold foldF1RevReord
  dsimp (config := { etaStruct := .none }) only
  rcases hR5 : addKBCRevCout0T (slice H 1 256) WloHi kf5 (some h0) b5 pRev with ⟨pf5R, p28⟩
  dsimp (config := { etaStruct := .none }) only
  set p29 := release [w0, w1l, w2l] (release1 b5 p28)
  rcases hR1 : addKBCRevCout0T (slice H 0 224) (slice Whi 29 253) kf1 none b1 p29 with ⟨pf1R, p30⟩
  dsimp (config := { etaStruct := .none }) only
  set p31 := release1 b1 p30
  rcases hR4 : addKBCRevCout0T (slice H 0 252) (slice Whi 1 253) kf4 none b4 p31 with ⟨pf4R, p32⟩
  dsimp (config := { etaStruct := .none }) only
  set p33 := release1 b4 p32
  rcases hR3 : subKBCRevCout0T (slice H 0 250) (slice Whi 3 253) kf3 none b3 p33 with ⟨pf3R, p34⟩
  dsimp (config := { etaStruct := .none }) only
  set p35 := release1 b3 p34
  rcases hR2 : addKBCRevCout0T (slice H 0 246) (slice Whi 7 253) kf2 none b2 p35 with ⟨pf2R, p36⟩
  dsimp (config := { etaStruct := .none }) only
  obtain ⟨mR5143, mR2, hrA⟩ := run_append2 (pf5R ++ [.CX h0 w0, .X w0] ++ pf1R ++ pf4R ++ pf3R) pf2R mR sR0
  obtain ⟨mR5, mRX, mR1, mR4, mR3, hrB⟩ := run_append5 pf5R [.CX h0 w0, .X w0] pf1R pf4R pf3R mR5143 sR0
  rw [hrA, hrB]
  have hR0_WloHi : regValue WloHi sR0.basis = regValue WloHi s6.basis :=
    regValue_congr WloHi _ _ (fun q hq => hagr q (by
      simp only [WloHi, List.mem_cons] at hq
      rcases hq with rfl | rfl | hq
      · simp [o, F1Out.wires]
      · simp [o, F1Out.wires]
      · simp [hq]))
  have hR0_H : ∀ q ∈ H, sR0.basis q = s0.basis q := fun q hq =>
    (hagr q (by simp [hq])).trans (hfr_all q (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [List.count_append]; clear * -; omega) hq))
  -- R5: pf5R
  have hnd_r5 : (slice H 1 256 ++ WloHi ++ optL (some h0) ++ [b5] ++ keptWires kf5 ++ pRev).Nodup :=
    (hpermR.append_left _).nodup_iff.mpr (nodup_of_count_le hnd_all (fun w => by
      have hc := hH_cnt_split w
      simp only [WloHi, optL_some, W4_Toom4_Square.optL_some, o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil] at hc ⊢; omega))
  have hK5R := addKBCRevCout0T_spec (slice H 1 256) WloHi kf5 (some h0) b5 pRev
    hnd_r5 (by omega) (by rw [hH1_len, hWloHi_len])
    p11.length (by rw [hWloHi_len]; exact hK5.2.2.2.2.1) (by rw [hpermR.length_eq])
    (regValue (slice H 1 256) s0.basis) (4 * regValue Whi s4.basis) (s0.basis h0)
    (by rw [hWloHi_len]; omega)
    sR0 mR5 hzR0
    (regValue_congr (slice H 1 256) _ s0.basis (fun q hq => hR0_H q (mem_of_mem_slice hq)))
    (by rw [hR0_WloHi, hWloHi_s6, hWloHi_len])
    (by rw [optBit_some, hR0_H h0 hh0_in_H])
    (by have hk := hK5.2.2.2.1; rw [hWloHi_s5, hH1_s5, optBit_some, hh0_s5] at hk
        exact hk.congr (fun w hw => hagr w (by simp [o, F1Out.wires, hw])))
    (by rw [hagr b5 (by simp [o, F1Out.wires]), hb5_s6_eq, hWloHi_len])
  rw [hR5] at hK5R; dsimp only at hK5R
  set sR1 := run pf5R mR5 sR0
  -- RX: `[.CX h0 w0, .X w0]`
  set sR2 := run [.CX h0 w0, .X w0] mRX sR1
  have hsR2_eq : sR2 = ⟨sR1.phase, writeBit sR1.basis w0 (!(sR1.basis w0 ^^ sR1.basis h0))⟩ := by
    simp only [sR2, run, writeBit, Function.update_self, Function.update_of_ne (hw0_not_H h0 hh0_in_H), Function.update_idem]
  have hsR2_basis : sR2.basis = writeBit sR1.basis w0 (!(sR1.basis w0 ^^ sR1.basis h0)) := congrArg State.basis hsR2_eq
  have hWloHi_R1 : regValue WloHi sR1.basis = 4 * regValue Whi s4.basis := hK5R.2.1
  have hWlo_bits : sR1.basis w1l = false ∧ sR1.basis w2l = false ∧
      regValue Whi sR1.basis = regValue Whi s4.basis := by
    simp only [WloHi, regValue_cons_eq] at hWloHi_R1
    clear * - hWloHi_R1
    cases h1 : sR1.basis w1l <;> cases h2 : sR1.basis w2l <;>
      simp [h1, h2] at hWloHi_R1 ⊢ <;> omega
  have hw0_R1 : sR1.basis w0 = !s0.basis h0 := by
    rw [hK5R.2.2.2.2.2 w0 (not_mem_of_nodup_count_two hnd_all (a := [w0]) (fun q => by
          simp only [WloHi, o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega) (by simp)),
        hagr w0 (by simp [o, F1Out.wires]), hw0_s6]
  have hh0_R1 : sR1.basis h0 = s0.basis h0 := by
    rw [hK5R.2.2.2.2.2 h0 (not_mem_of_nodup_count_two hnd_all (a := [h0]) (fun q => by
          have hc := hH_cnt_split q
          simp only [WloHi, o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil] at hc ⊢; omega) (by simp)),
        hR0_H h0 hh0_in_H]
  have hWhi_R2 : regValue Whi sR2.basis = regValue Whi s4.basis := by
    rw [regValue_congr Whi _ sR1.basis (fun q hq => by rw [hsR2_basis, writeBit_of_ne _ _ (hw0_not_Whi q hq)]), hWlo_bits.2.2]
  have hp29_perm : List.Perm p29 ([w0, w1l, w2l, b5] ++ keptWires kf5 ++ p11) := by
    have hp28 : List.Perm p28 (keptWires kf5 ++ p11) := hK5R.2.2.2.2.1.trans (hpermR.append_left _)
    have h1 := (release1_perm b5 p28).2.trans (hp28.cons b5)
    have h2 := (release_perm [w0, w1l, w2l] _).2.trans (h1.append_left [w0, w1l, w2l])
    exact h2.trans (List.perm_iff_count.mpr (fun w => by clear * -; simp only [List.count_append, count_cons_eq, List.count_nil]; omega))
  have hp29_perm_p8 : List.Perm p29 p8 := by
    have h1 : List.Perm ([w0, w1l, w2l, b5] ++ keptWires kf5 ++ p11) (w0 :: w1l :: w2l :: b5 :: p10) := by
      have ha : List.Perm ([w0, w1l, w2l, b5] ++ (keptWires kf5 ++ p11)) ([w0, w1l, w2l, b5] ++ p10) :=
        hK5.2.2.2.2.2.1.append_left _
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using ha
    exact (hp29_perm.trans h1).trans (((ha6.2.cons w2l).cons w1l).cons w0 |>.trans ha5.2)
  have hp28_zero1 : AllZero p28 sR1.basis := fun w hw => by
    rcases List.mem_append.mp (hK5R.2.2.2.2.1.subset hw) with hm | hm
    · exact hK5R.2.2.2.1 w hm
    · rw [hK5R.2.2.2.2.2 w (not_mem_of_nodup_count_two hnd_all (fun q => by
            simp only [WloHi, o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega) (hpermR.subset hm))]
      exact hzR0 w hm
  have hp29_zero : AllZero p29 sR2.basis := by
    have hw0_2 : sR2.basis w0 = false := by rw [hsR2_basis, writeBit_self, hw0_R1, hh0_R1]; cases s0.basis h0 <;> rfl
    have hw1_2 : sR2.basis w1l = false := by rw [hsR2_basis, writeBit_of_ne _ _ hw0_ne_w1, hWlo_bits.1]
    have hw2_2 : sR2.basis w2l = false := by rw [hsR2_basis, writeBit_of_ne _ _ hw0_ne_w2, hWlo_bits.2.1]
    have hb5_2 : sR2.basis b5 = false := by rw [hsR2_basis, writeBit_of_ne _ _ hw0_ne_b5, hK5R.2.2.1]
    have hp28_2 : AllZero p28 sR2.basis :=
      hp28_zero1.congr (fun w hw => by
        rw [hsR2_basis, writeBit_of_ne _ _ (fun h => by
          rw [h] at hw
          have hm : w0 ∈ keptWires kf5 ++ p11 := (hK5R.2.2.2.2.1.trans (hpermR.append_left _)).subset hw
          exact not_mem_of_nodup_count_two hnd_all (b := [w0]) (fun q => by
            simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega) hm (by simp : w0 ∈ [w0]))])
    exact ((AllZero.cons hw0_2 (AllZero.cons hw1_2 (AllZero.cons hw2_2 (AllZero.nil _)))).append
      (AllZero.cons hb5_2 hp28_2)).of_perm ((release_perm [w0, w1l, w2l] _).2.trans ((release1_perm b5 p28).2.append_left _))
  have hR2_fr : ∀ q, q ∉ Wlo ++ [b5] ++ keptWires kf5 → sR2.basis q = sR0.basis q := fun q hq => by
    have hq_w0 : q ≠ w0 := fun h => hq (by subst h; simp [Wlo])
    rw [hsR2_basis, writeBit_of_ne _ _ hq_w0]
    exact hK5R.2.2.2.2.2 q (fun hm => hq (by
      rcases List.mem_append.mp hm with hm | hm
      · rcases List.mem_append.mp hm with hm | hm
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem w0 hm))
        · exact List.mem_append_left _ (List.mem_append_right _ hm)
      · exact List.mem_append_right _ hm))
  have hH_R2 : ∀ q ∈ H, sR2.basis q = s0.basis q := fun q hq =>
    (hR2_fr q (not_mem_of_nodup_count_two hnd_all (fun w => by
      simp only [Wlo, o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hq)).trans (hR0_H q hq)
  have hprev_R2 : ∀ q ∈ ([b1, b2, b3, b4] ++ keptWires kf1 ++ keptWires kf2 ++ keptWires kf3 ++ keptWires kf4),
      sR2.basis q = s4.basis q := fun q hq => by
    have hq_o : q ∈ Whi ++ H ++ o.wires := by
      simp only [o, F1Out.wires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with (((hq | hq) | hq) | hq) | hq
      · rcases hq with rfl | rfl | rfl | rfl <;> simp
      · simp [hq]
      · simp [hq]
      · simp [hq]
      · simp [hq]
    rw [hR2_fr q (not_mem_of_nodup_count_two hnd_all (fun w => by
      simp only [Wlo, o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hq),
      hagr q hq_o, hnot_s6 q hq, hnot_s5 q hq]
  -- R1: pf1R (undoes step 4: 224b, shift 29, b1)
  have hnd_r1 : (slice H 0 224 ++ Whi ++ [b1] ++ keptWires kf1 ++ p29).Nodup :=
    ((hp29_perm.append_left _).nodup_iff.mpr (nodup_of_count_le hnd_all (fun w => by
      have h1 := count_slice_le H 0 224 w
      simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega)))
  have hK1R := addKBC_top_rev_spec (slice H 0 224) Whi 29 kf1 b1 p29 (by omega)
    (by rw [slice_length_of_le H 0 224 (by omega), hWhi])
    p8.length (by rw [hWhi]; exact hK1.2.2.2.2.1) (by rw [hp29_perm_p8.length_eq])
    (regValue H s0.basis % 2 ^ 224) (regValue Whi s3.basis)
    (by rw [hWhi]; exact hWhi ▸ regValue_lt Whi s3.basis)
    hnd_r1 sR2 mR1 hp29_zero
    (by rw [regValue_congr _ _ s0.basis (fun q hq => hH_R2 q (mem_of_mem_slice hq))]; exact hH_val 224 (by decide))
    (by rw [hWhi, hWhi_R2, hK1.2.1, hH224])
    (by rw [hWhi, hprev_R2 b1 (by simp), hK1.2.2.1, hH224])
    (by rw [← hH224]; exact hK1.2.2.2.1.congr (fun w hw => hprev_R2 w (by simp [hw])))
  rw [hWhi, hR1] at hK1R; dsimp only at hK1R
  set sR3 := run pf1R mR1 sR2
  have hp31_perm : List.Perm p31 ([b1, w0, w1l, w2l, b5] ++ keptWires kf1 ++ keptWires kf5 ++ p11) := by
    have h1 : List.Perm p30 (keptWires kf1 ++ ([w0, w1l, w2l, b5] ++ keptWires kf5 ++ p11)) :=
      hK1R.2.2.2.2.1.trans (hp29_perm.append_left _)
    have h2 := (release1_perm b1 p30).2.trans (h1.cons b1)
    exact h2.trans (List.perm_iff_count.mpr (fun w => by clear * -; simp only [List.count_append, count_cons_eq, List.count_nil]; omega))
  have hp31_perm_p6 : List.Perm p31 p6 := by
    have h1 : List.Perm p30 p7 := (hK1R.2.2.2.2.1.trans (hp29_perm_p8.append_left _)).trans hK1_len
    exact ((release1_perm b1 p30).2.trans (h1.cons b1)).trans ha4.2
  have hp31_zero : AllZero p31 sR3.basis :=
    (AllZero.cons hK1R.2.2.1 hK1R.2.2.2.2.2.1).of_perm (release1_perm b1 p30).2
  have hH_R3 : ∀ q ∈ H, sR3.basis q = s0.basis q := fun q hq =>
    (hK1R.2.2.2.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by
      have h1 := count_slice_le Whi 29 253 w; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega) hq)).trans (hH_R2 q hq)
  have hprev_R3 : ∀ q ∈ ([b2, b3, b4] ++ keptWires kf2 ++ keptWires kf3 ++ keptWires kf4),
      sR3.basis q = s3.basis q := fun q hq => by
    rw [hK1R.2.2.2.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by
      have h1 := count_slice_le Whi 29 253 w; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega) hq),
      hprev_R2 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
                     rcases hq with ((hq | hq) | hq) | hq
                     · rcases hq with rfl | rfl | rfl <;> simp
                     · simp [hq]
                     · simp [hq]
                     · simp [hq]), hnot_s4 q hq]
  -- R4: pf4R (undoes step 3: 252b, shift 1, b4)
  have hnd_r4 : (slice H 0 252 ++ Whi ++ [b4] ++ keptWires kf4 ++ p31).Nodup :=
    ((hp31_perm.append_left _).nodup_iff.mpr (nodup_of_count_le hnd_all (fun w => by
      have h1 := count_slice_le H 0 252 w; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega)))
  have hK4R := addKBC_top_rev_spec (slice H 0 252) Whi 1 kf4 b4 p31 (by omega)
    (by rw [slice_length_of_le H 0 252 (by omega), hWhi])
    p6.length (by rw [hWhi]; exact hK4.2.2.2.2.1) (by rw [hp31_perm_p6.length_eq])
    (regValue H s0.basis % 2 ^ 252) (regValue Whi s2.basis)
    (by rw [hWhi]; exact hWhi ▸ regValue_lt Whi s2.basis)
    hnd_r4 sR3 mR4 hp31_zero
    (by rw [regValue_congr _ _ s0.basis (fun q hq => hH_R3 q (mem_of_mem_slice hq))]; exact hH_val 252 (by decide))
    (by rw [hWhi, hK1R.2.1, hK4.2.1, hH252])
    (by rw [hWhi, hprev_R3 b4 (by simp), hK4.2.2.1, hH252])
    (by rw [← hH252]; exact hK4.2.2.2.1.congr (fun w hw => hprev_R3 w (by simp [hw])))
  rw [hWhi, hR4] at hK4R; dsimp only at hK4R
  set sR4 := run pf4R mR4 sR3
  have hp33_perm : List.Perm p33 ([b4, b1, w0, w1l, w2l, b5] ++ keptWires kf4 ++ keptWires kf1 ++ keptWires kf5 ++ p11) := by
    have h1 := hK4R.2.2.2.2.1.trans (hp31_perm.append_left _)
    have h2 := (release1_perm b4 p32).2.trans (h1.cons b4)
    exact h2.trans (List.perm_iff_count.mpr (fun w => by clear * -; simp only [List.count_append, count_cons_eq, List.count_nil]; omega))
  have hp33_perm_p4 : List.Perm p33 p4 := by
    have h1 : List.Perm p32 p5 := (hK4R.2.2.2.2.1.trans (hp31_perm_p6.append_left _)).trans hK4_len
    exact ((release1_perm b4 p32).2.trans (h1.cons b4)).trans ha3.2
  have hp33_zero : AllZero p33 sR4.basis :=
    (AllZero.cons hK4R.2.2.1 hK4R.2.2.2.2.2.1).of_perm (release1_perm b4 p32).2
  have hH_R4 : ∀ q ∈ H, sR4.basis q = s0.basis q := fun q hq =>
    (hK4R.2.2.2.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by
      have h1 := count_slice_le Whi 1 253 w; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega) hq)).trans (hH_R3 q hq)
  have hprev_R4 : ∀ q ∈ ([b2, b3] ++ keptWires kf2 ++ keptWires kf3), sR4.basis q = s2.basis q := fun q hq => by
    rw [hK4R.2.2.2.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by
      have h1 := count_slice_le Whi 1 253 w; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega) hq),
      hprev_R3 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
                     rcases hq with (hq | hq) | hq
                     · rcases hq with rfl | rfl <;> simp
                     · simp [hq]
                     · simp [hq]), hnot_s3 q hq]
  -- R3: pf3R (undoes step 2: 250b sub, shift 3, b3)
  have hnd_r3 : (slice H 0 250 ++ Whi ++ [b3] ++ keptWires kf3 ++ p33).Nodup :=
    ((hp33_perm.append_left _).nodup_iff.mpr (nodup_of_count_le hnd_all (fun w => by
      have h1 := count_slice_le H 0 250 w; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega)))
  have hK3R := subKBC_top_rev_spec (slice H 0 250) Whi 3 kf3 b3 p33 (by omega)
    (by rw [slice_length_of_le H 0 250 (by omega), hWhi])
    p4.length (by rw [hWhi]; exact hK3.2.2.2.2.1) (by rw [hp33_perm_p4.length_eq])
    (regValue H s0.basis % 2 ^ 250) (regValue Whi s1.basis)
    (by rw [hWhi]; exact hWhi ▸ regValue_lt Whi s1.basis)
    hnd_r3 sR4 mR3 hp33_zero
    (by rw [regValue_congr _ _ s0.basis (fun q hq => hH_R4 q (mem_of_mem_slice hq))]; exact hH_val 250 (by decide))
    (by rw [hWhi, hK4R.2.1, hK3.2.1, hH250])
    (by rw [hprev_R4 b3 (by simp), hK3.2.2.1, hH250])
    (by rw [← hH250]; exact hK3.2.2.2.1.congr (fun w hw => hprev_R4 w (by simp [hw])))
  rw [hWhi, hR3] at hK3R; dsimp only at hK3R
  set sR5 := run pf3R mR3 sR4
  have hp35_perm : List.Perm p35 ([b3, b4, b1, w0, w1l, w2l, b5] ++ keptWires kf3 ++ keptWires kf4 ++ keptWires kf1 ++ keptWires kf5 ++ p11) := by
    have h1 := hK3R.2.2.2.2.1.trans (hp33_perm.append_left _)
    have h2 := (release1_perm b3 p34).2.trans (h1.cons b3)
    exact h2.trans (List.perm_iff_count.mpr (fun w => by clear * -; simp only [List.count_append, count_cons_eq, List.count_nil]; omega))
  have hp35_perm_p2 : List.Perm p35 p2 := by
    have h1 : List.Perm p34 p3 := (hK3R.2.2.2.2.1.trans (hp33_perm_p4.append_left _)).trans hK3_len
    exact ((release1_perm b3 p34).2.trans (h1.cons b3)).trans ha2.2
  have hp35_zero : AllZero p35 sR5.basis :=
    (AllZero.cons hK3R.2.2.1 hK3R.2.2.2.2.2.1).of_perm (release1_perm b3 p34).2
  have hH_R5 : ∀ q ∈ H, sR5.basis q = s0.basis q := fun q hq =>
    (hK3R.2.2.2.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by
      have h1 := count_slice_le Whi 3 253 w; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega) hq)).trans (hH_R4 q hq)
  have hprev_R5 : ∀ q ∈ ([b2] ++ keptWires kf2), sR5.basis q = s1.basis q := fun q hq => by
    rw [hK3R.2.2.2.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by
      have h1 := count_slice_le Whi 3 253 w; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega) hq),
      hprev_R4 q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
                     rcases hq with rfl | hq <;> simp [*]), hnot_s2 q hq]
  -- R2: pf2R (undoes step 1: 246b, shift 7, b2)
  have hnd_r2 : (slice H 0 246 ++ Whi ++ [b2] ++ keptWires kf2 ++ p35).Nodup :=
    ((hp35_perm.append_left _).nodup_iff.mpr (nodup_of_count_le hnd_all (fun w => by
      have h1 := count_slice_le H 0 246 w; simp only [o, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega)))
  have hK2R := addKBC_top_rev_spec (slice H 0 246) Whi 7 kf2 b2 p35 (by omega)
    (by rw [slice_length_of_le H 0 246 (by omega), hWhi])
    p2.length (by rw [hWhi]; exact hK2.2.2.2.2.1) (by rw [hp35_perm_p2.length_eq])
    (regValue H s0.basis % 2 ^ 246) (regValue Whi s0.basis)
    (by rw [hWhi]; exact hWhi ▸ regValue_lt Whi s0.basis)
    hnd_r2 sR5 mR2 hp35_zero
    (by rw [regValue_congr _ _ s0.basis (fun q hq => hH_R5 q (mem_of_mem_slice hq))]; exact hH_val 246 (by decide))
    (by rw [hWhi, hK3R.2.1, hK2.2.1, hH246])
    (by rw [hWhi, hprev_R5 b2 (by simp), hK2.2.2.1, hH246])
    (by rw [← hH246]; exact hK2.2.2.2.1.congr (fun w hw => hprev_R5 w (by simp [hw])))
  rw [hWhi, hR2] at hK2R; dsimp only at hK2R
  set sR6 := run pf2R mR2 sR5
  have hp37_perm : List.Perm (release1 b2 p36) pool := by
    have h1 : List.Perm p36 p1 := (hK2R.2.2.2.2.1.trans (hp35_perm_p2.append_left _)).trans hK2_len
    exact ((release1_perm b2 p36).2.trans (h1.cons b2)).trans ha1.2
  have hp37_zero : AllZero (release1 b2 p36) sR6.basis :=
    (AllZero.cons hK2R.2.2.1 hK2R.2.2.2.2.2.1).of_perm (release1_perm b2 p36).2
  refine ⟨by rw [hK2R.1, hK3R.1, hK4R.1, hK1R.1, congrArg State.phase hsR2_eq, hK5R.1],
    hp37_perm, hp37_zero, hK2R.2.1, ?_⟩
  intro q hq
  have hq_not_sub : ∀ (sub : List Wire), (∀ w ∈ sub, w ∈ Whi ++ pool) → q ∉ sub :=
    fun _ hsub hm => hq (hsub q hm)
  have hmem_o : ∀ w ∈ o.wires, w ∈ Whi ++ pool := fun w hw => List.mem_append_right _ (hperm_all.subset (List.mem_append_left _ hw))
  rw [hK2R.2.2.2.2.2.2 q (hq_not_sub _ (fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · rcases List.mem_append.mp hw with hw | hw
          · exact List.mem_append_left _ (mem_of_mem_slice hw)
          · simp only [List.mem_singleton] at hw; subst hw; exact hmem_o _ (by simp [o, F1Out.wires])
        · exact hmem_o _ (by simp [o, F1Out.wires, hw]))),
      hK3R.2.2.2.2.2.2 q (hq_not_sub _ (fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · rcases List.mem_append.mp hw with hw | hw
          · exact List.mem_append_left _ (mem_of_mem_slice hw)
          · simp only [List.mem_singleton] at hw; subst hw; exact hmem_o _ (by simp [o, F1Out.wires])
        · exact hmem_o _ (by simp [o, F1Out.wires, hw]))),
      hK4R.2.2.2.2.2.2 q (hq_not_sub _ (fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · rcases List.mem_append.mp hw with hw | hw
          · exact List.mem_append_left _ (mem_of_mem_slice hw)
          · simp only [List.mem_singleton] at hw; subst hw; exact hmem_o _ (by simp [o, F1Out.wires])
        · exact hmem_o _ (by simp [o, F1Out.wires, hw]))),
      hK1R.2.2.2.2.2.2 q (hq_not_sub _ (fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · rcases List.mem_append.mp hw with hw | hw
          · exact List.mem_append_left _ (mem_of_mem_slice hw)
          · simp only [List.mem_singleton] at hw; subst hw; exact hmem_o _ (by simp [o, F1Out.wires])
        · exact hmem_o _ (by simp [o, F1Out.wires, hw]))),
      hR2_fr q (hq_not_sub _ (fun w hw => by
        rcases List.mem_append.mp hw with hw | hw
        · rcases List.mem_append.mp hw with hw | hw
          · simp only [Wlo, List.mem_cons] at hw
            rcases hw with rfl | rfl | rfl | hw
            · exact hmem_o _ (by simp [o, F1Out.wires])
            · exact hmem_o _ (by simp [o, F1Out.wires])
            · exact hmem_o _ (by simp [o, F1Out.wires])
            · exact List.mem_append_left _ hw
          · simp only [List.mem_singleton] at hw; subst hw; exact hmem_o _ (by simp [o, F1Out.wires])
        · exact hmem_o _ (by simp [o, F1Out.wires, hw])))]

/-! ### 4B. `ov512`-Fused Fold Stage F2 (drops `c22p`, `cin = some ov512` + 23b `Q[10..33]` + 6 CX gates) -/

structure F2OutOv where
  kF2 : Wire
  q32 : Wire

def F2OutOv.wires (o : F2OutOv) : List Wire := [o.kF2, o.q32]

def f2OvCx (H : List Wire) (ov512 q32 : Wire) : Program :=
  [.CX ov512 ((H.drop 228).headD 0),
   .CX ov512 ((H.drop 230).headD 0),
   .CX ov512 ((H.drop 231).headD 0),
   .CX ov512 ((H.drop 232).headD 0),
   .CX ov512 ((H.drop 233).headD 0),
   .CX ov512 q32]

def foldF2FwdOv (H : List Wire) (b1 b2 b3 b4 b5 ov512 : Wire) (pool : Pool) :
    Program × F2OutOv × Pool :=
  let (pSpB, stSp, p12) := buildSPosV2 H b1 b2 b3 b4 b5 pool
  let (kF2, p13) := alloc1 p12
  let (cs9, p13a) := alloc 9 p13
  let pAddSpLo := addGidney stSp.sp (slice H 224 234) cs9 (some ov512) (some kF2)
  let p14 := release cs9 p13a
  let (pSpU, p15) := unbuildSPosV2_0T H b1 b2 b3 b4 b5 stSp p14
  let (q32, p16) := alloc1 p15
  let (cs21, p17) := alloc 21 p16
  let pQhi := addGidney [] (slice H 234 256) cs21 (some kF2) (some q32)
  let pOv := f2OvCx H ov512 q32
  let p21 := release cs21 p17
  (pSpB ++ pAddSpLo ++ pSpU ++ pQhi ++ pOv, ⟨kF2, q32⟩, p21)

def foldF2RevOv (H : List Wire) (b1 b2 b3 b4 b5 ov512 : Wire) (o : F2OutOv) (pool : Pool) :
    Program × Pool :=
  let pOv := f2OvCx H ov512 o.q32
  let (cs21, p22) := alloc 21 pool
  let pQhiR := subGidneyCout0T [] (slice H 234 256) cs21 (some o.kF2) o.q32
  let p23 := release1 o.q32 (release cs21 p22)
  let (pSpB, stSp, p24) := buildSPosV2 H b1 b2 b3 b4 b5 p23
  let (cs9, p25) := alloc 9 p24
  let pSubSpLo := subGidneyCout0T stSp.sp (slice H 224 234) cs9 (some ov512) o.kF2
  let p26 := release1 o.kF2 (release cs9 p25)
  let (pSpU, p27) := unbuildSPosV2_0T H b1 b2 b3 b4 b5 stSp p26
  (pOv ++ pQhiR ++ pSpB ++ pSubSpLo ++ pSpU, p27)

def F2RevReadyOv (H : List Wire) (b1 b2 b3 b4 b5 ov512 : Wire) (o : F2OutOv)
    (pIn pOut : Pool) (s0 s1 : State) : Prop :=
  ∀ (pRev : Pool) (s2 : State) (mR : List Bool),
    List.Perm pRev pOut →
    AllZero pRev s2.basis →
    (∀ q ∈ slice H 224 256 ++ [b1, b2, b3, b4, b5, ov512] ++ o.wires, s2.basis q = s1.basis q) →
    let resR := foldF2RevOv H b1 b2 b3 b4 b5 ov512 o pRev
    let s3 := run resR.1 mR s2
    s3.phase = s2.phase ∧
    List.Perm resR.2 pIn ∧
    AllZero resR.2 s3.basis ∧
    (∀ q ∈ slice H 224 256, s3.basis q = s0.basis q) ∧
    ∀ q, q ∉ slice H 224 256 ++ o.wires → s3.basis q = s2.basis q

private theorem slice_Q_10_33 (H : List Wire) (q32 : Wire) (hH : H.length = 256) :
    slice (slice H 224 256 ++ [q32]) 10 33 = slice H 234 256 ++ [q32] := by
  rw [slice_split H 224 234 256 (by decide) (by decide), List.append_assoc]
  have hlen : (slice H 224 234).length = 10 := slice_length_of_le H 224 234 (by rw [hH]; decide)
  have hlen2 : (slice H 234 256 ++ [q32]).length = 23 := by
    rw [List.length_append, slice_length_of_le H 234 256 (by rw [hH])]; rfl
  change List.take 23 (List.drop 10 (slice H 224 234 ++ (slice H 234 256 ++ [q32]))) = slice H 234 256 ++ [q32]
  rw [List.drop_append_of_le_length (by rw [hlen]), List.drop_eq_nil_of_le (by rw [hlen]), List.nil_append]
  exact List.take_of_length_le (by rw [hlen2])

private theorem regValue_Q_10_eq (H : List Wire) (q32 : Wire) (hH : H.length = 256) (b : BasisState) :
    regValue (slice H 224 256 ++ [q32]) b =
      regValue (slice H 224 234) b + 2 ^ 10 * regValue (slice H 234 256 ++ [q32]) b := by
  rw [slice_split H 224 234 256 (by decide) (by decide), List.append_assoc, regValue_append_eq,
      slice_length_of_le H 224 234 (by rw [hH]; decide)]

private theorem headD_drop_eq_Q (H : List Wire) (q32 : Wire) (hH : H.length = 256) (k : Nat) (hk : k < 32) :
    (H.drop (224 + k)).headD 0 = ((slice H 224 256 ++ [q32]).drop k).headD 0 := by
  have h1 : (slice H 224 256).length = 32 := slice_length_of_le H 224 256 (by rw [hH])
  have h2 : (slice H 224 256 ++ [q32]).drop k = (slice H 224 256).drop k ++ [q32] :=
    List.drop_append_of_le_length (by omega)
  rw [h2]
  have hne : ((slice H 224 256).drop k) ≠ [] := by intro h; have := congrArg List.length h; simp [h1] at this; omega
  have hhead : ∀ (l1 l2 : List Wire), l1 ≠ [] → (l1 ++ l2).headD 0 = l1.headD 0 := by
    intro l1 l2 h; cases l1 with | nil => exact absurd rfl h | cons a t => rfl
  rw [hhead _ _ hne]
  simp only [slice, List.drop_take, List.drop_drop, Nat.add_comm 224 k]
  have hlt : 224 + k < H.length := by omega
  have hlt2 : 32 - k > 0 := by omega
  rcases hL : H.drop (k + 224) with _ | ⟨a, t⟩
  · have : (H.drop (k + 224)).length = 0 := by rw [hL]; rfl
    simp [hH] at this; omega
  · cases h3 : 32 - k with
    | zero => omega
    | succ m => rfl

private theorem headD_drop_32_Q (H : List Wire) (q32 : Wire) (hH : H.length = 256) :
    q32 = ((slice H 224 256 ++ [q32]).drop 32).headD 0 := by
  have h1 : (slice H 224 256).length = 32 := slice_length_of_le H 224 256 (by rw [hH])
  rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega), List.nil_append]; rfl

private theorem regValue_bit_split (R : List Wire) (i : Nat) (hi : i < R.length) (b : BasisState) :
    regValue R b = regValue (R.take i) b +
      2 ^ i * (((b ((R.drop i).headD 0)).toNat) + 2 * regValue (R.drop (i + 1)) b) := by
  have hdrop : R.drop i = (R.drop i).headD 0 :: R.drop (i + 1) := by
    induction R generalizing i with
    | nil => simp at hi
    | cons a t ih =>
      cases i with
      | zero => rfl
      | succ m => simp only [List.drop_succ_cons]; exact ih m (by simp at hi; omega)
  have hsp : R = R.take i ++ R.drop i := (List.take_append_drop i R).symm
  conv_lhs => rw [hsp, hdrop]
  rw [regValue_append_eq, List.length_take_of_le (Nat.le_of_lt hi), regValue_cons_eq]

private theorem bit_false_of_regValue_lt {R : List Wire} {i : Nat} {b : BasisState}
    (hi : i < R.length) (hlt : regValue R b < 2 ^ i) : b ((R.drop i).headD 0) = false := by
  have hsp := regValue_bit_split R i hi b
  cases hb : b ((R.drop i).headD 0)
  · rfl
  · rw [hb, Bool.toNat_true] at hsp
    have hge : 2 ^ i ≤ regValue R b := by
      have : 2 ^ i * 1 ≤ 2 ^ i * (1 + 2 * regValue (R.drop (i + 1)) b) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    omega

private theorem drop_headD_cons_ov : ∀ (L : List Wire) (i : Nat), i < L.length →
    L.drop i = (L.drop i).headD 0 :: L.drop (i + 1) := by
  intro L; induction L with
  | nil => intro i hi; simp at hi
  | cons a t ih =>
    intro i hi; cases i with
    | zero => rfl
    | succ m => simp only [List.drop_succ_cons]; exact ih m (by simp at hi; omega)

private theorem drop_headD_eq_getElem_ov : ∀ (L : List Wire) (k : Nat) (hk : k < L.length),
    (L.drop k).headD 0 = L[k] := by
  intro L; induction L with
  | nil => intro k hk; simp at hk
  | cons a t ih =>
    intro k hk; cases k with
    | zero => rfl
    | succ m => simp only [List.drop_succ_cons, List.getElem_cons_succ]; exact ih m (by simp at hk; omega)

private theorem regValue_flip_bit {R : List Wire} {i : Nat} (hnd : R.Nodup) (hi : i < R.length)
    (b : BasisState) (h0 : b ((R.drop i).headD 0) = false) :
    regValue R (writeBit b ((R.drop i).headD 0) true) = regValue R b + 2 ^ i := by
  have hdrop : R.drop i = (R.drop i).headD 0 :: R.drop (i + 1) := drop_headD_cons_ov R i hi
  set t := (R.drop i).headD 0
  have hsp : R = R.take i ++ (t :: R.drop (i + 1)) := by rw [← hdrop, List.take_append_drop]
  have hnd' : (R.take i ++ (t :: R.drop (i + 1))).Nodup := hsp ▸ hnd
  have ht_not_take : t ∉ R.take i := fun hm =>
    (List.nodup_append.mp hnd').2.2 t hm t (by simp) rfl
  have ht_not_drop : t ∉ R.drop (i + 1) := (List.nodup_cons.mp (List.nodup_append.mp hnd').2.1).1
  rw [regValue_bit_split R i hi, regValue_bit_split R i hi]
  rw [regValue_congr (R.take i) _ b (fun q hq => writeBit_of_ne _ _ (fun h => ht_not_take (by subst h; exact hq))),
      regValue_congr (R.drop (i + 1)) _ b (fun q hq => writeBit_of_ne _ _ (fun h => ht_not_drop (by subst h; exact hq))),
      show (R.drop i).headD 0 = t from rfl, writeBit_self, h0]
  simp only [Bool.toNat_true, Bool.toNat_false]
  ring

private theorem run_cx_list_spec (c : Wire) (ts : List Wire) (hnd : (c :: ts).Nodup)
    (s : State) (m : List Bool) :
    let s' := run (ts.map (fun t => Instr.CX c t)) m s
    s'.phase = s.phase ∧
    ∀ q, s'.basis q = if q ∈ ts then s.basis q ^^ s.basis c else s.basis q := by
  induction ts generalizing s m with
  | nil => simp [run]
  | cons a rest ih =>
    have hca : c ≠ a := fun h => (List.nodup_cons.mp hnd).1 (by simp [h])
    have ha_rest : a ∉ rest := (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
    have hnd_r : (c :: rest).Nodup := List.nodup_cons.mpr
      ⟨fun hm => (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem a hm),
       (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2⟩
    simp only [List.map_cons]
    rw [show Instr.CX c a :: rest.map (fun t => Instr.CX c t) = [Instr.CX c a] ++ rest.map (fun t => Instr.CX c t) from rfl,
        run_append]
    have hstep : run [Instr.CX c a] (m.take (measurementCount [Instr.CX c a])) s =
        ⟨s.phase, writeBit s.basis a (s.basis a ^^ s.basis c)⟩ := by
      cases s; rfl
    rw [hstep]
    have hrec := ih hnd_r ⟨s.phase, writeBit s.basis a (s.basis a ^^ s.basis c)⟩ (m.drop (measurementCount [Instr.CX c a]))
    refine ⟨hrec.1, fun q => ?_⟩
    rw [hrec.2 q]; dsimp only
    have hc_eq : writeBit s.basis a (s.basis a ^^ s.basis c) c = s.basis c := writeBit_of_ne _ _ hca
    rw [hc_eq]
    by_cases hqa : q = a
    · subst hqa; simp [ha_rest, writeBit_self]
    · simp [hqa, writeBit_of_ne _ _ hqa]

private theorem f2OvCx_eq_map (H : List Wire) (ov512 q32 : Wire) :
    f2OvCx H ov512 q32 =
      [(H.drop 228).headD 0, (H.drop 230).headD 0, (H.drop 231).headD 0,
       (H.drop 232).headD 0, (H.drop 233).headD 0, q32].map (fun t => Instr.CX ov512 t) := rfl

private theorem f2OvCx_spec (H : List Wire) (ov512 q32 : Wire)
    (hH : H.length = 256) (hnd : (ov512 :: (slice H 224 256 ++ [q32])).Nodup)
    (s : State) (m : List Bool)
    (hlt16 : s.basis ov512 = true → regValue (slice H 224 256 ++ [q32]) s.basis < 16) :
    let Q := slice H 224 256 ++ [q32]
    let s' := run (f2OvCx H ov512 q32) m s
    s'.phase = s.phase ∧
    regValue Q s'.basis = regValue Q s.basis + (s.basis ov512).toNat * (secpC - 1) ∧
    (∀ q, q ∉ Q → s'.basis q = s.basis q) ∧
    ∀ s2 mR, s2.basis ov512 = s.basis ov512 →
      (∀ q ∈ Q, s2.basis q = s'.basis q) →
      (run (f2OvCx H ov512 q32) mR s2).phase = s2.phase ∧
      (∀ q ∈ Q, (run (f2OvCx H ov512 q32) mR s2).basis q = s.basis q) ∧
      ∀ q, q ∉ Q → (run (f2OvCx H ov512 q32) mR s2).basis q = s2.basis q := by
  set Q := slice H 224 256 ++ [q32]
  have hQ_l : Q.length = 33 := by simp [Q, slice_length_of_le H 224 256 (by omega)]
  have hQ_nd : Q.Nodup := (List.nodup_cons.mp hnd).2
  have ht4 : (H.drop 228).headD 0 = (Q.drop 4).headD 0 := headD_drop_eq_Q H q32 hH 4 (by decide)
  have ht6 : (H.drop 230).headD 0 = (Q.drop 6).headD 0 := headD_drop_eq_Q H q32 hH 6 (by decide)
  have ht7 : (H.drop 231).headD 0 = (Q.drop 7).headD 0 := headD_drop_eq_Q H q32 hH 7 (by decide)
  have ht8 : (H.drop 232).headD 0 = (Q.drop 8).headD 0 := headD_drop_eq_Q H q32 hH 8 (by decide)
  have ht9 : (H.drop 233).headD 0 = (Q.drop 9).headD 0 := headD_drop_eq_Q H q32 hH 9 (by decide)
  have ht32 : q32 = (Q.drop 32).headD 0 := headD_drop_32_Q H q32 hH
  have hmemQ : ∀ i, i < Q.length → (Q.drop i).headD 0 ∈ Q := fun i hi => by
    have hm : (Q.drop i).headD 0 ∈ Q.drop i := by rw [drop_headD_cons_ov Q i hi]; simp
    exact List.mem_of_mem_drop hm
  have hneQ : ∀ i j, i < Q.length → j < Q.length → i ≠ j → (Q.drop i).headD 0 ≠ (Q.drop j).headD 0 := fun i j hi hj hne => by
    rw [drop_headD_eq_getElem_ov Q i hi, drop_headD_eq_getElem_ov Q j hj]
    exact fun h => hne ((List.Nodup.getElem_inj_iff hQ_nd).mp h)
  set ts := [(H.drop 228).headD 0, (H.drop 230).headD 0, (H.drop 231).headD 0,
             (H.drop 232).headD 0, (H.drop 233).headD 0, q32]
  have hts_sub : ∀ q ∈ ts, q ∈ Q := fun q hq => by
    simp only [ts, ht4, ht6, ht7, ht8, ht9, ht32, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hmemQ _ (by omega)
  have hts_nd : (ov512 :: ts).Nodup := by
    have hov_notQ : ov512 ∉ Q := (List.nodup_cons.mp hnd).1
    rw [List.nodup_cons]
    refine ⟨fun hm => hov_notQ (hts_sub _ hm), ?_⟩
    simp only [ts, ht4, ht6, ht7, ht8, ht9, ht32, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨hneQ 4 6 (by omega) (by omega) (by decide), hneQ 4 7 (by omega) (by omega) (by decide),
             hneQ 4 8 (by omega) (by omega) (by decide), hneQ 4 9 (by omega) (by omega) (by decide),
             hneQ 4 32 (by omega) (by omega) (by decide)⟩,
            ⟨hneQ 6 7 (by omega) (by omega) (by decide), hneQ 6 8 (by omega) (by omega) (by decide),
             hneQ 6 9 (by omega) (by omega) (by decide), hneQ 6 32 (by omega) (by omega) (by decide)⟩,
            ⟨hneQ 7 8 (by omega) (by omega) (by decide), hneQ 7 9 (by omega) (by omega) (by decide),
             hneQ 7 32 (by omega) (by omega) (by decide)⟩,
            ⟨hneQ 8 9 (by omega) (by omega) (by decide), hneQ 8 32 (by omega) (by omega) (by decide)⟩,
            hneQ 9 32 (by omega) (by omega) (by decide)⟩
  have hrun := run_cx_list_spec ov512 ts hts_nd s m
  rw [← f2OvCx_eq_map] at hrun
  refine ⟨hrun.1, ?_, fun q hq => by rw [hrun.2 q, if_neg (fun hm => hq (hts_sub q hm))], ?_⟩
  · cases hov : s.basis ov512
    · simp only [Bool.toNat_false, Nat.zero_mul, Nat.add_zero]
      exact regValue_congr Q _ _ (fun q _ => by rw [hrun.2 q, hov]; split_ifs <;> simp)
    · simp only [Bool.toNat_true, Nat.one_mul]
      have hlt := hlt16 hov
      have hb0 : ∀ i, 4 ≤ i → i < 33 → s.basis ((Q.drop i).headD 0) = false := fun i h4 hi =>
        bit_false_of_regValue_lt (by omega) (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide : 0 < 2) h4))
      set b0 := s.basis
      set b1 := writeBit b0 ((Q.drop 4).headD 0) true
      set b2 := writeBit b1 ((Q.drop 6).headD 0) true
      set b3 := writeBit b2 ((Q.drop 7).headD 0) true
      set b4 := writeBit b3 ((Q.drop 8).headD 0) true
      set b5 := writeBit b4 ((Q.drop 9).headD 0) true
      set b6 := writeBit b5 ((Q.drop 32).headD 0) true
      have heqb6 : ∀ q ∈ Q, (run (f2OvCx H ov512 q32) m s).basis q = b6 q := fun q _ => by
        rw [hrun.2 q, hov]
        simp only [ts, ht4, ht6, ht7, ht8, ht9, ht32, List.mem_cons, List.not_mem_nil, or_false]
        dsimp only [b0] at hb0
        dsimp only [b6, b5, b4, b3, b2, b1, b0]
        by_cases h32 : q = (Q.drop 32).headD 0
        · subst h32; rw [if_pos (by simp), writeBit_self, hb0 32 (by decide) (by decide)]; rfl
        by_cases h9 : q = (Q.drop 9).headD 0
        · subst h9; rw [if_pos (by simp), writeBit_of_ne _ _ h32, writeBit_self, hb0 9 (by decide) (by decide)]; rfl
        by_cases h8 : q = (Q.drop 8).headD 0
        · subst h8; rw [if_pos (by simp), writeBit_of_ne _ _ h32, writeBit_of_ne _ _ h9, writeBit_self, hb0 8 (by decide) (by decide)]; rfl
        by_cases h7 : q = (Q.drop 7).headD 0
        · subst h7; rw [if_pos (by simp), writeBit_of_ne _ _ h32, writeBit_of_ne _ _ h9, writeBit_of_ne _ _ h8, writeBit_self, hb0 7 (by decide) (by decide)]; rfl
        by_cases h6 : q = (Q.drop 6).headD 0
        · subst h6; rw [if_pos (by simp), writeBit_of_ne _ _ h32, writeBit_of_ne _ _ h9, writeBit_of_ne _ _ h8, writeBit_of_ne _ _ h7, writeBit_self, hb0 6 (by decide) (by decide)]; rfl
        by_cases h4 : q = (Q.drop 4).headD 0
        · subst h4; rw [if_pos (by simp), writeBit_of_ne _ _ h32, writeBit_of_ne _ _ h9, writeBit_of_ne _ _ h8, writeBit_of_ne _ _ h7, writeBit_of_ne _ _ h6, writeBit_self, hb0 4 (by decide) (by decide)]; rfl
        rw [if_neg (by simp only [not_or]; exact ⟨h4, h6, h7, h8, h9, h32⟩),
            writeBit_of_ne _ _ h32, writeBit_of_ne _ _ h9, writeBit_of_ne _ _ h8,
            writeBit_of_ne _ _ h7, writeBit_of_ne _ _ h6, writeBit_of_ne _ _ h4]
      rw [regValue_congr Q _ b6 heqb6]
      have h1 := regValue_flip_bit hQ_nd (by omega : 4 < Q.length) b0 (hb0 4 (by decide) (by decide))
      have h2 := regValue_flip_bit hQ_nd (by omega : 6 < Q.length) b1 (by
        dsimp only [b1, b0]; rw [writeBit_of_ne _ _ (hneQ 6 4 (by omega) (by omega) (by decide))]; exact hb0 6 (by decide) (by decide))
      have h3 := regValue_flip_bit hQ_nd (by omega : 7 < Q.length) b2 (by
        dsimp only [b2, b1, b0]; rw [writeBit_of_ne _ _ (hneQ 7 6 (by omega) (by omega) (by decide)), writeBit_of_ne _ _ (hneQ 7 4 (by omega) (by omega) (by decide))]; exact hb0 7 (by decide) (by decide))
      have h4 := regValue_flip_bit hQ_nd (by omega : 8 < Q.length) b3 (by
        dsimp only [b3, b2, b1, b0]; rw [writeBit_of_ne _ _ (hneQ 8 7 (by omega) (by omega) (by decide)), writeBit_of_ne _ _ (hneQ 8 6 (by omega) (by omega) (by decide)), writeBit_of_ne _ _ (hneQ 8 4 (by omega) (by omega) (by decide))]; exact hb0 8 (by decide) (by decide))
      have h5 := regValue_flip_bit hQ_nd (by omega : 9 < Q.length) b4 (by
        dsimp only [b4, b3, b2, b1, b0]; rw [writeBit_of_ne _ _ (hneQ 9 8 (by omega) (by omega) (by decide)), writeBit_of_ne _ _ (hneQ 9 7 (by omega) (by omega) (by decide)), writeBit_of_ne _ _ (hneQ 9 6 (by omega) (by omega) (by decide)), writeBit_of_ne _ _ (hneQ 9 4 (by omega) (by omega) (by decide))]; exact hb0 9 (by decide) (by decide))
      have h6 := regValue_flip_bit hQ_nd (by omega : 32 < Q.length) b5 (by
        dsimp only [b5, b4, b3, b2, b1, b0]; rw [writeBit_of_ne _ _ (hneQ 32 9 (by omega) (by omega) (by decide)), writeBit_of_ne _ _ (hneQ 32 8 (by omega) (by omega) (by decide)), writeBit_of_ne _ _ (hneQ 32 7 (by omega) (by omega) (by decide)), writeBit_of_ne _ _ (hneQ 32 6 (by omega) (by omega) (by decide)), writeBit_of_ne _ _ (hneQ 32 4 (by omega) (by omega) (by decide))]; exact hb0 32 (by decide) (by decide))
      have hsecp : 2 ^ 4 + 2 ^ 6 + 2 ^ 7 + 2 ^ 8 + 2 ^ 9 + 2 ^ 32 = secpC - 1 := by decide
      dsimp only [b6, b5, b4, b3, b2, b1, b0] at h1 h2 h3 h4 h5 h6 ⊢; omega
  · intro s2 mR hov2 hagrQ
    have hrun2 := run_cx_list_spec ov512 ts hts_nd s2 mR
    rw [← f2OvCx_eq_map] at hrun2
    refine ⟨hrun2.1, fun q hq => ?_, fun q hq => by rw [hrun2.2 q, if_neg (fun hm => hq (hts_sub q hm))]⟩
    rw [hrun2.2 q, hov2, hagrQ q hq, hrun.2 q]
    by_cases hqt : q ∈ ts
    · simp [hqt]
    · simp [hqt]

attribute [local irreducible] addKBC subKBC addKBCRevCout0T subKBCRevCout0T ECDSAAdd.run in
theorem foldF2Ov_spec (H : List Wire) (b1 b2 b3 b4 b5 ov512 : Wire) (pool : Pool)
    (hH : H.length = 256) (hpoolLen : 43 ≤ pool.length)
    (hnd : (H ++ [b1, b2, b3, b4, b5, ov512] ++ pool).Nodup)
    (s0 : State) (mF : List Bool) (hpool : AllZero pool s0.basis)
    (hov : s0.basis ov512 = true →
      regValue H s0.basis < 2 ^ 193 ∧
      ((s0.basis b1).toNat : Int) + (s0.basis b2).toNat + (s0.basis b4).toNat +
        (s0.basis b5).toNat - (s0.basis b3).toNat ≤ 1) :
    let res := foldF2FwdOv H b1 b2 b3 b4 b5 ov512 pool
    let o := res.2.1
    let p21 := res.2.2
    let Q := slice H 224 256 ++ [o.q32]
    let s1 := run res.1 mF s0
    p21.length + 2 = pool.length ∧
    List.Perm (o.wires ++ p21) pool ∧
    s1.phase = s0.phase ∧
    AllZero p21 s1.basis ∧
    (∀ q, q ∉ slice H 224 256 ++ o.wires → s1.basis q = s0.basis q) ∧
    ((regValue Q s1.basis : Nat) : Int) =
      ((regValue H s0.basis / 2 ^ 224 : Nat) : Int) +
      ((regValue H s0.basis / 2 ^ 246 : Nat) : Int) -
      ((regValue H s0.basis / 2 ^ 250 : Nat) : Int) +
      ((regValue H s0.basis / 2 ^ 252 : Nat) : Int) +
      ((s0.basis b1).toNat : Int) + (s0.basis b2).toNat +
      (s0.basis b4).toNat + (s0.basis b5).toNat - (s0.basis b3).toNat + 1 +
      ((s0.basis ov512).toNat : Int) * (secpC : Int) ∧
    F2RevReadyOv H b1 b2 b3 b4 b5 ov512 o pool p21 s0 s1 := by
  unfold foldF2FwdOv
  dsimp only
  have hnd_sp : (H ++ [b1, b2, b3, b4, b5] ++ pool).Nodup :=
    nodup_of_count_le hnd (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
  obtain ⟨hBw, hBu, hBv, hBwh, hBsp, -, -, -⟩ := buildSPosV2_spec H b1 b2 b3 b4 b5 pool hH (by omega) hnd_sp s0 [] hpool
  rcases h1 : buildSPosV2 H b1 b2 b3 b4 b5 pool with ⟨pSpB, st, p12⟩
  rw [h1] at hBw hBu hBv hBwh hBsp; dsimp only at hBw hBu hBv hBwh hBsp ⊢
  have hWlen : st.wires.length = 33 := by simp [SPosV2State.wires, hBu, hBv, hBwh, hBsp]
  have hp12_len : 10 ≤ p12.length := by
    have := congrArg List.length hBw; rw [List.length_append, hWlen] at this; omega
  obtain ⟨kF2, R, rfl⟩ : ∃ a R, p12 = a :: R := by
    match p12, hp12_len with | a :: R, _ => exact ⟨a, R, rfl⟩
  have hR_len : 9 ≤ R.length := by simp at hp12_len; omega
  dsimp only [alloc1, alloc]
  set cs9 := R.take 9; set p13a := R.drop 9; set p14 := release cs9 p13a
  have hcs9_len : cs9.length = 9 := by simp [cs9]; omega
  have hUeq := unbuildSPosV2_eq H b1 b2 b3 b4 b5 st p14
  rcases h4 : unbuildSPosV2_0T H b1 b2 b3 b4 b5 st p14 with ⟨pSpU, p15⟩
  rw [h4] at hUeq; dsimp only
  have hp15_cnt : ∀ w, p15.count w = st.wires.count w + p14.count w := fun w => by
    have h := congrArg Prod.snd hUeq; dsimp only at h; rw [h]
    simp only [release, SPosV2State.wires, List.count_append, List.count_reverse, count_cons_eq, List.count_nil]; omega
  have hp15_len : 42 ≤ p15.length := by
    have h := congrArg Prod.snd hUeq; dsimp only at h; rw [h]
    simp [release, hBu, hBv, hBwh, hBsp, p14, cs9, p13a]; omega
  obtain ⟨q32, p16, rfl⟩ : ∃ a R, p15 = a :: R := by
    match p15, hp15_len with | a :: R, _ => exact ⟨a, R, rfl⟩
  dsimp only [alloc1, alloc]
  set cs21 := p16.take 21; set p17 := p16.drop 21; set p21 := release cs21 p17
  have hp16_len : 41 ≤ p16.length := by simp at hp15_len; omega
  have hcs21_len : cs21.length = 21 := by simp [cs21]; omega
  -- Count equations
  have K1 : ∀ w, cs9.count w + p13a.count w = R.count w := count_take_add_drop R 9
  have K2 : ∀ w, p14.count w = cs9.count w + p13a.count w := fun w => by simp [p14, release, List.count_append, List.count_reverse]
  have K3 : ∀ w, (q32 :: p16).count w = st.wires.count w + p14.count w := hp15_cnt
  have K4 : ∀ w, cs21.count w + p17.count w = p16.count w := count_take_add_drop p16 21
  have K5 : ∀ w, p21.count w = cs21.count w + p17.count w := fun w => by simp [p21, release, List.count_append, List.count_reverse]
  have KW : ∀ w, pool.count w = st.wires.count w + (kF2 :: R).count w := fun w => by rw [← hBw, List.count_append]
  have KH : ∀ w, (slice H 224 234).count w + (slice H 234 256).count w ≤ H.count w := fun w => by
    have a1 := count_slice_split H 224 234 256 (by omega) (by omega) w
    have a2 := count_slice_le H 224 256 w; omega
  have KS : ∀ w, st.sp.count w ≤ st.wires.count w := fun w => by simp only [SPosV2State.wires, List.count_append]; clear * -; omega
  have hperm_all : List.Perm ([kF2, q32] ++ p21) pool := List.perm_iff_count.mpr (fun q => by
    have k1 := K1 q; have k2 := K2 q; have k3 := K3 q; have k4 := K4 q; have k5 := K5 q; have kw := KW q
    simp only [List.count_append, count_cons_eq, List.count_nil] at k1 k2 k3 k4 k5 kw ⊢; omega)
  have hp21_len : p21.length + 2 = pool.length := by have := hperm_all.length_eq; simp at this; omega
  have hnd_st : (H ++ [b1, b2, b3, b4, b5] ++ st.wires).Nodup := nodup_of_count_le hnd (fun q => by
    have kw := KW q; simp only [List.count_append, count_cons_eq, List.count_nil] at kw ⊢; omega)
  have hmem_pool : ∀ {l : List Wire}, (∀ w, l.count w ≤ pool.count w) → ∀ q ∈ l, s0.basis q = false :=
    fun h q hq => hpool q (mem_of_cnt h hq)
  set Q := slice H 224 256 ++ [q32]
  have hQ10 := slice_Q_10_33 H q32 hH
  have hLo_len : (slice H 224 234).length = 10 := slice_length_of_le H 224 234 (by omega)
  have hHi_len : (slice H 234 256).length = 22 := slice_length_of_le H 234 256 (by omega)
  -- Run decomposition
  obtain ⟨mB, mLo, mU, mQ, mOv, hrun⟩ := run_append5 pSpB
    (addGidney st.sp (slice H 224 234) cs9 (some ov512) (some kF2)) pSpU
    (addGidney [] (slice H 234 256) cs21 (some kF2) (some q32)) (f2OvCx H ov512 q32) mF s0
  rw [hrun]
  -- Step A: buildSPosV2
  have hA := buildSPosV2_spec H b1 b2 b3 b4 b5 pool hH (by omega) hnd_sp s0 mB hpool
  rw [h1] at hA; dsimp only at hA
  obtain ⟨-, -, -, -, -, hAp, hAfr, hAv⟩ := hA
  set sa := run pSpB mB s0
  -- Step B: pAddSpLo (10b with cin = some ov512, cout = some kF2)
  have hz9 : AllZero cs9 sa.basis := fun q hq => by
    rw [hAfr q (disj_of_count hnd (fun x => by have k1 := K1 x; have kw := KW x; simp only [List.count_append, count_cons_eq, List.count_nil] at k1 kw ⊢; omega) hq)]
    exact hmem_pool (fun x => by have k1 := K1 x; have kw := KW x; simp only [List.count_append, count_cons_eq, List.count_nil] at k1 kw ⊢; omega) q hq
  have hkF2_a : sa.basis kF2 = false := by
    rw [hAfr kF2 (disj_of_count (l1 := [kF2]) hnd (fun x => by have kw := KW x; simp only [List.count_append, count_cons_eq, List.count_nil] at kw ⊢; omega) (by simp))]
    exact hmem_pool (l := [kF2]) (fun x => by have kw := KW x; simp only [List.count_append, count_cons_eq, List.count_nil] at kw ⊢; omega) kF2 (by simp)
  have hov_a : sa.basis ov512 = s0.basis ov512 :=
    hAfr ov512 (disj_of_count (l1 := [ov512]) hnd (fun x => by have kw := KW x; simp only [List.count_append, count_cons_eq, List.count_nil] at kw ⊢; omega) (by simp))
  have hBs := addGidney_spec st.sp (slice H 224 234) cs9 (some ov512) (some kF2)
    (nodup_of_count_le hnd (fun x => by
      have k1 := K1 x; have kw := KW x; have kh := KH x; have ks := KS x
      simp only [List.count_append, count_cons_eq, List.count_nil, optL_some, W4_Toom4_Square.optL_some] at k1 kw kh ks ⊢; omega))
    (by omega) (by rw [hLo_len, hBsp]) (by rw [hLo_len, hcs9_len]) sa mLo hz9
  dsimp only at hBs; obtain ⟨hLp, hLv, hLk, hLfr⟩ := hBs
  set sb := run (addGidney st.sp (slice H 224 234) cs9 (some ov512) (some kF2)) mLo sa
  -- Step C: unbuildSPosV2_0T
  have hstB : ∀ q ∈ st.wires ++ slice H 246 256 ++ [b1, b2, b3, b4, b5], sb.basis q = sa.basis q := fun q hq => by
    apply hLfr q
    simp only [optL_some, W4_Toom4_Square.optL_some, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or]
    have h246 : ∀ x, (slice H 246 256).count x ≤ (slice H 234 256).count x := fun x => by
      have := count_slice_split H 234 246 256 (by decide) (by decide) x; omega
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · exact ⟨disj_of_count hnd (fun x => by have kw := KW x; have kh := KH x; simp only [List.count_append, count_cons_eq, List.count_nil] at kw kh ⊢; omega) hq,
               fun h => disj_of_count (l2 := [kF2]) hnd (fun x => by have kw := KW x; simp only [List.count_append, count_cons_eq, List.count_nil] at kw ⊢; omega) hq (by simp [h])⟩
      · exact ⟨disj_of_count hnd (fun x => by have kh := KH x; have h2 := h246 x; simp only [List.count_append] at kh h2 ⊢; omega) hq,
               fun h => disj_of_count (l1 := slice H 246 256) (l2 := [kF2]) hnd (fun x => by have kw := KW x; have kh := count_slice_le H 246 256 x; simp only [List.count_append, count_cons_eq, List.count_nil] at kw kh ⊢; omega) hq (by simp [h])⟩
    · exact ⟨disj_of_count (l1 := [b1, b2, b3, b4, b5]) hnd (fun x => by have kh := count_slice_le H 224 234 x; simp only [List.count_append, count_cons_eq, List.count_nil] at kh ⊢; omega) hq,
             fun h => disj_of_count (l1 := [b1, b2, b3, b4, b5]) (l2 := [kF2]) hnd (fun x => by have kw := KW x; simp only [List.count_append, count_cons_eq, List.count_nil] at kw ⊢; omega) hq (by simp [h])⟩
  have hC := unbuildSPosV2_spec H b1 b2 b3 b4 b5 st p14 hH hBu hBv hBwh hBsp hnd_st sb mU (SPosV2Vals.congr hstB hAv)
  rw [h4] at hC; dsimp only at hC; obtain ⟨-, hCp, hCz, hCfr⟩ := hC
  set sc := run pSpU mU sb
  have hzc : ∀ q ∈ q32 :: p16, sc.basis q = false := fun q hq => by
    by_cases hw : q ∈ st.wires
    · exact hCz q hw
    · have hq14 : q ∈ p14 := by
        have := K3 q; have := List.count_pos_iff.mpr hq
        exact List.count_pos_iff.mp (by have h0 : st.wires.count q = 0 := List.count_eq_zero.mpr hw; omega)
      rw [hCfr q hw,
          hLfr q (disj_of_count (l1 := p14) hnd (fun x => by
            have k1 := K1 x; have k2 := K2 x; have kw := KW x; have kh := KH x
            simp only [List.count_append, count_cons_eq, List.count_nil, optL_some, W4_Toom4_Square.optL_some] at k1 k2 kw kh ⊢; omega) hq14),
          hAfr q (disj_of_count (l1 := p14) hnd (fun x => by
            have k1 := K1 x; have k2 := K2 x; have kw := KW x
            simp only [List.count_append, count_cons_eq, List.count_nil] at k1 k2 kw ⊢; omega) hq14)]
      exact hmem_pool (l := p14) (fun x => by have k1 := K1 x; have k2 := K2 x; have kw := KW x; simp only [List.count_append, count_cons_eq, List.count_nil] at k1 k2 kw ⊢; omega) q hq14
  -- Step D: pQhi (`addGidney [] (slice H 234 256) cs21 (some kF2) (some q32)`)
  have hz21c : AllZero cs21 sc.basis := fun q hq => hzc q (List.mem_cons_of_mem _ (mem_of_cnt (fun x => by have k4 := K4 x; omega) hq))
  have hDs := addGidney_spec [] (slice H 234 256) cs21 (some kF2) (some q32)
    (nodup_of_count_le hnd (fun x => by
      have k1 := K1 x; have k2 := K2 x; have k3 := K3 x; have k4 := K4 x; have kw := KW x; have kh := KH x
      simp only [List.count_append, count_cons_eq, List.count_nil, optL_some, W4_Toom4_Square.optL_some, List.nil_append] at k1 k2 k3 k4 kw kh ⊢; omega))
    (by rw [hHi_len]; decide) (by simp) (by rw [hHi_len, hcs21_len]) sc mQ hz21c
  dsimp only at hDs; obtain ⟨hDp, hDv, hDk, hDfr⟩ := hDs
  set sd := run (addGidney [] (slice H 234 256) cs21 (some kF2) (some q32)) mQ sc
  -- Compute exact arithmetic at `sd` before `f2OvCx`!
  have rv_eq : ∀ (r : List Wire) (b b' : BasisState), (∀ q ∈ r, b q = b' q) → regValue r b = regValue r b' :=
    fun r b b' h => (regValue_eq_iff r b b').mpr h
  have hHa : ∀ q ∈ H, sa.basis q = s0.basis q := fun q hq =>
    hAfr q (disj_of_count (l1 := H) hnd (fun x => by have kw := KW x; simp only [List.count_append, count_cons_eq, List.count_nil] at kw ⊢; omega) hq)
  have hba : ∀ q ∈ [b1, b2, b3, b4, b5], sa.basis q = s0.basis q := fun q hq =>
    hAfr q (disj_of_count (l1 := [b1, b2, b3, b4, b5]) hnd (fun x => by have kw := KW x; simp only [List.count_append, count_cons_eq, List.count_nil] at kw ⊢; omega) hq)
  have hS := SPosV2Vals.sp_val hH hBv hBwh hAv
  rw [rv_eq H _ _ hHa, hba b1 (by simp), hba b2 (by simp), hba b3 (by simp), hba b4 (by simp), hba b5 (by simp)] at hS
  set S := regValue st.sp sa.basis
  set vH := regValue H s0.basis
  have hwrap := f2v2_wrap vH (s0.basis b1).toNat (s0.basis b2).toNat (s0.basis b3).toNat (s0.basis b4).toNat
    (s0.basis b5).toNat (by simpa [hH] using regValue_lt H s0.basis)
    (Bool.toNat_le _) (Bool.toNat_le _) (Bool.toNat_le _) (Bool.toNat_le _) (Bool.toNat_le _)
  rw [← hS] at hwrap
  obtain ⟨hS_lt, hqHi_lt, hQeq_wrap⟩ := hwrap
  set L := regValue (slice H 224 234) s0.basis
  set Hhi := regValue (slice H 234 256) s0.basis
  have hL_a : regValue (slice H 224 234) sa.basis = L := rv_eq _ _ _ (fun q hq => hHa q (mem_of_mem_slice hq))
  have hL_lt : L < 2 ^ 10 := by simpa [L, hLo_len] using regValue_lt (slice H 224 234) s0.basis
  have hHhi_lt : Hhi < 2 ^ 22 := by simpa [Hhi, hHi_len] using regValue_lt (slice H 234 256) s0.basis
  have hH224_split : vH / 2 ^ 224 = L + 2 ^ 10 * Hhi := by
    have h1 : regValue (slice H 224 256) s0.basis = vH / 2 ^ 224 := by
      rw [slice_eq_drop H 224 256 (by rw [hH]), regValue_drop_eq]
    rw [← h1, regValue_slice_split H 224 234 256 (by decide) (by decide) (by rw [hH])]
  have hkF2_c : sc.basis kF2 = decide (2 ^ 10 ≤ L + S + (s0.basis ov512).toNat) := by
    rw [hCfr kF2 (disj_of_count (l1 := [kF2]) hnd (fun x => by have kw := KW x; simp only [List.count_append, count_cons_eq, List.count_nil] at kw ⊢; omega) (by simp)),
        hLk kF2 rfl, hkF2_a, Bool.false_xor, hLo_len, hL_a, optVal_some, hov_a]
  have hLo_d : regValue (slice H 224 234) sd.basis = (L + S + (s0.basis ov512).toNat) % 2 ^ 10 := by
    rw [rv_eq (slice H 224 234) sd.basis sb.basis (fun q hq => by
          rw [hDfr q (disj_of_count (l1 := slice H 224 234) hnd (fun x => by
                have k1 := K1 x; have k2 := K2 x; have k3 := K3 x; have kw := KW x; have kh := KH x
                simp only [List.count_append, count_cons_eq, List.count_nil, optL_some, W4_Toom4_Square.optL_some] at k1 k2 k3 kw kh ⊢; omega) hq),
              hCfr q (disj_of_count (l1 := slice H 224 234) hnd (fun x => by
                have kw := KW x; have kh := KH x; simp only [List.count_append, count_cons_eq, List.count_nil] at kw kh ⊢; omega) hq)]),
        hLv, hLo_len, hL_a, optVal_some, hov_a]
  have hHhi_c : regValue (slice H 234 256) sc.basis = Hhi :=
    rv_eq _ _ _ (fun q hq => by
      rw [hCfr q (disj_of_count (l1 := slice H 234 256) hnd (fun x => by
            have kw := KW x; have kh := KH x; simp only [List.count_append, count_cons_eq, List.count_nil] at kw kh ⊢; omega) hq),
          hLfr q (disj_of_count (l1 := slice H 234 256) hnd (fun x => by
            have kw := KW x; have kh := KH x; simp only [List.count_append, count_cons_eq, List.count_nil, optL_some, W4_Toom4_Square.optL_some] at kw kh ⊢; omega) hq),
          hHa q (mem_of_mem_slice hq)])
  have hHhi_d_mod : regValue (slice H 234 256) sd.basis =
      (Hhi + (decide (2 ^ 10 ≤ L + S + (s0.basis ov512).toNat)).toNat) % 2 ^ 22 := by
    rw [hDv, hHhi_c, regValue_nil_eq, Nat.add_zero, optVal_some, hkF2_c, hHi_len]
  have hq32_d : sd.basis q32 = decide (2 ^ 22 ≤ Hhi + (decide (2 ^ 10 ≤ L + S + (s0.basis ov512).toNat)).toNat) := by
    rw [hDk q32 rfl, hzc q32 (by simp), Bool.false_xor, hHhi_c, regValue_nil_eq, Nat.add_zero, optVal_some, hkF2_c, hHi_len]
  have hHi_d : regValue (slice H 234 256 ++ [q32]) sd.basis =
      Hhi + (decide (2 ^ 10 ≤ L + S + (s0.basis ov512).toNat)).toNat := by
    rw [regValue_append_eq, hHi_len, regValue_cons_eq, regValue_nil_eq, Nat.mul_zero, Nat.add_zero, hHhi_d_mod, hq32_d]
    have hk := Bool.toNat_le (decide (2 ^ 10 ≤ L + S + (s0.basis ov512).toNat))
    clear * - hHhi_lt hk
    by_cases hlt : 2 ^ 22 ≤ Hhi + (decide (2 ^ 10 ≤ L + S + (s0.basis ov512).toNat)).toNat
    · rw [decide_eq_true hlt]; simp only [Bool.toNat_true]; omega
    · rw [decide_eq_false hlt]; simp only [Bool.toNat_false]; omega
  have hS_ov_lt : S + (s0.basis ov512).toNat < 2 ^ 10 := by
    cases hov0 : s0.basis ov512
    · simp [hov0]; exact hS_lt
    · obtain ⟨hH193, hbs_le⟩ := hov hov0
      have h246 : vH / 2 ^ 246 = 0 := Nat.div_eq_of_lt (Nat.lt_trans hH193 (Nat.pow_lt_pow_right (by decide) (by decide)))
      have h250 : vH / 2 ^ 250 = 0 := Nat.div_eq_of_lt (Nat.lt_trans hH193 (Nat.pow_lt_pow_right (by decide) (by decide)))
      have h252 : vH / 2 ^ 252 = 0 := Nat.div_eq_of_lt (Nat.lt_trans hH193 (Nat.pow_lt_pow_right (by decide) (by decide)))
      have hS_eq : S = (s0.basis b1).toNat + (s0.basis b2).toNat + (s0.basis b4).toNat + (s0.basis b5).toNat + (1 - (s0.basis b3).toNat) := by
        rw [hS]; unfold spV2Val; rw [h246]; dsimp only
        have hb1 := Bool.toNat_le (s0.basis b1); have hb2 := Bool.toNat_le (s0.basis b2)
        have hb3 := Bool.toNat_le (s0.basis b3); have hb4 := Bool.toNat_le (s0.basis b4); have hb5 := Bool.toNat_le (s0.basis b5)
        omega
      have : S ≤ 2 := by
        have hb3 := Bool.toNat_le (s0.basis b3); omega
      simp [hov0]; omega
  have hQ_d : regValue Q sd.basis = vH / 2 ^ 224 + S + (s0.basis ov512).toNat := by
    rw [regValue_Q_10_eq H q32 hH, hLo_d, hHi_d, hH224_split]
    have hdiv : (decide (2 ^ 10 ≤ L + S + (s0.basis ov512).toNat)).toNat = (L + S + (s0.basis ov512).toNat) / 2 ^ 10 := by
      have := W4_Toom4_Sem7b.decide_le_toNat_eq_div hL_lt hS_ov_lt; simpa [Nat.add_assoc] using this
    rw [hdiv]
    have hdm := Nat.mod_add_div (L + S + (s0.basis ov512).toNat) (2 ^ 10)
    linarith
  have hov_d : sd.basis ov512 = s0.basis ov512 := by
    rw [hDfr ov512 (disj_of_count (l1 := [ov512]) hnd (fun x => by
          have k1 := K1 x; have k2 := K2 x; have k3 := K3 x; have kw := KW x; have kh := KH x
          simp only [List.count_append, count_cons_eq, List.count_nil, optL_some, W4_Toom4_Square.optL_some] at k1 k2 k3 kw kh ⊢; omega) (by simp)),
        hCfr ov512 (disj_of_count (l1 := [ov512]) hnd (fun x => by have kw := KW x; simp only [List.count_append, count_cons_eq, List.count_nil] at kw ⊢; omega) (by simp)),
        hLfr ov512 (disj_of_count (l1 := [ov512]) hnd (fun x => by have kw := KW x; have kh := KH x; simp only [List.count_append, count_cons_eq, List.count_nil, optL_some, W4_Toom4_Square.optL_some] at kw kh ⊢; omega) (by simp)),
        hov_a]
  have hQ_d_lt16 : sd.basis ov512 = true → regValue Q sd.basis < 16 := fun h => by
    rw [hov_d] at h
    obtain ⟨hH193, hbs_le⟩ := hov h
    have h224 : vH / 2 ^ 224 = 0 := Nat.div_eq_of_lt (Nat.lt_trans hH193 (Nat.pow_lt_pow_right (by decide) (by decide)))
    have h246 : vH / 2 ^ 246 = 0 := Nat.div_eq_of_lt (Nat.lt_trans hH193 (Nat.pow_lt_pow_right (by decide) (by decide)))
    have h250 : vH / 2 ^ 250 = 0 := Nat.div_eq_of_lt (Nat.lt_trans hH193 (Nat.pow_lt_pow_right (by decide) (by decide)))
    have h252 : vH / 2 ^ 252 = 0 := Nat.div_eq_of_lt (Nat.lt_trans hH193 (Nat.pow_lt_pow_right (by decide) (by decide)))
    have hS_eq : S = (s0.basis b1).toNat + (s0.basis b2).toNat + (s0.basis b4).toNat + (s0.basis b5).toNat + (1 - (s0.basis b3).toNat) := by
      rw [hS]; unfold spV2Val; rw [h246]; dsimp only
      have hb1 := Bool.toNat_le (s0.basis b1); have hb2 := Bool.toNat_le (s0.basis b2)
      have hb3 := Bool.toNat_le (s0.basis b3); have hb4 := Bool.toNat_le (s0.basis b4); have hb5 := Bool.toNat_le (s0.basis b5)
      omega
    rw [hQ_d, h224, h, hS_eq]
    have hb3 := Bool.toNat_le (s0.basis b3); simp; omega
  -- Step E: f2OvCx
  have hnd_ov : (ov512 :: Q).Nodup := nodup_of_count_le hnd (fun x => by
    have k1 := K1 x; have k2 := K2 x; have k3 := K3 x; have kw := KW x; have kh := count_slice_le H 224 256 x
    simp only [Q, List.count_append, count_cons_eq, List.count_nil] at k1 k2 k3 kw kh ⊢; omega)
  have hE := f2OvCx_spec H ov512 q32 hH hnd_ov sd mOv hQ_d_lt16
  set se := run (f2OvCx H ov512 q32) mOv sd
  have hQ_e_int : ((regValue Q se.basis : Nat) : Int) =
      ((vH / 2 ^ 224 : Nat) : Int) + ((vH / 2 ^ 246 : Nat) : Int) -
      ((vH / 2 ^ 250 : Nat) : Int) + ((vH / 2 ^ 252 : Nat) : Int) +
      ((s0.basis b1).toNat : Int) + (s0.basis b2).toNat +
      (s0.basis b4).toNat + (s0.basis b5).toNat - (s0.basis b3).toNat + 1 +
      ((s0.basis ov512).toNat : Int) * (secpC : Int) := by
    have hwrap_simp : (((vH / 2 ^ 224) + S : Nat) : Int) =
        ((vH / 2 ^ 224 : Nat) : Int) + ((vH / 2 ^ 246 : Nat) : Int) -
        ((vH / 2 ^ 250 : Nat) : Int) + ((vH / 2 ^ 252 : Nat) : Int) +
        ((s0.basis b1).toNat : Int) + (s0.basis b2).toNat +
        (s0.basis b4).toNat + (s0.basis b5).toNat - (s0.basis b3).toNat + 1 := by
      have hdm1 := Nat.mod_add_div (vH / 2 ^ 224) (2 ^ 22)
      have hdiv246 : (vH / 2 ^ 224) / 2 ^ 22 = vH / 2 ^ 246 := by rw [Nat.div_div_eq_div_mul]; rfl
      have hdm2 := Nat.mod_add_div ((vH / 2 ^ 224) % 2 ^ 22 + S) (2 ^ 22)
      have hEqN : ((vH / 2 ^ 224) % 2 ^ 22 + S) % 2 ^ 22 +
          (vH / 2 ^ 246 + ((vH / 2 ^ 224) % 2 ^ 22 + S) / 2 ^ 22) * 2 ^ 22 = vH / 2 ^ 224 + S := by
        rw [← hdiv246]; linarith
      rw [← hEqN]; exact hQeq_wrap
    rw [hE.2.1, hQ_d, hov_d]
    have hsecp1 : ((secpC - 1 : Nat) : Int) = (secpC : Int) - 1 := by decide
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, hsecp1]
    have hwrap_z : ((vH / 2 ^ 224 : Nat) : Int) + (S : Int) =
        ((vH / 2 ^ 224 : Nat) : Int) + ((vH / 2 ^ 246 : Nat) : Int) -
        ((vH / 2 ^ 250 : Nat) : Int) + ((vH / 2 ^ 252 : Nat) : Int) +
        ((s0.basis b1).toNat : Int) + (s0.basis b2).toNat +
        (s0.basis b4).toNat + (s0.basis b5).toNat - (s0.basis b3).toNat + 1 := by
      simpa using hwrap_simp
    linarith
  have hz21 : AllZero p21 se.basis := fun q hq => by
    have hq16 : q ∈ p16 := mem_of_cnt (fun x => by have k4 := K4 x; have k5 := K5 x; omega) hq
    have hq_notQ : q ∉ Q := disj_of_count (l1 := p21) hnd (fun x => by
      have k1 := K1 x; have k2 := K2 x; have k3 := K3 x; have k4 := K4 x; have k5 := K5 x; have kw := KW x; have kh := count_slice_le H 224 256 x
      simp only [Q, List.count_append, count_cons_eq, List.count_nil] at k1 k2 k3 k4 k5 kw kh ⊢; omega) hq
    rw [hE.2.2.1 q hq_notQ,
        hDfr q (fun hm => hq_notQ (by
          simp only [optL_some, W4_Toom4_Square.optL_some, List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · exact List.mem_append_left _ (mem_slice_mono (by omega) (by omega) (by omega) hm)
          · simp [Q])),
        hzc q (List.mem_cons_of_mem _ hq16)]
  have hfrF : ∀ q, q ∉ slice H 224 256 ++ [kF2, q32] → se.basis q = s0.basis q := fun q hq => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    obtain ⟨hqH, hqk, hqq⟩ := hq
    have hq_notQ : q ∉ Q := fun hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact hqH hm
      · simp only [List.mem_singleton] at hm; exact hqq hm
    by_cases hqp : q ∈ pool
    · have hq21 : q ∈ p21 := by
        rcases List.mem_append.mp (hperm_all.symm.subset hqp) with h | h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl
          · exact absurd rfl hqk
          · exact absurd rfl hqq
        · exact h
      rw [hz21 q hq21, hpool q hqp]
    · have hqw : q ∉ st.wires := fun h => hqp (mem_of_cnt (fun x => by have kw := KW x; omega) h)
      rw [hE.2.2.1 q hq_notQ,
          hDfr q (by simp only [optL_some, W4_Toom4_Square.optL_some, List.mem_append, List.mem_singleton, not_or]; exact ⟨fun h => hqH (mem_slice_mono (by omega) (by omega) (by omega) h), hqq⟩),
          hCfr q hqw,
          hLfr q (by simp only [optL_some, W4_Toom4_Square.optL_some, List.mem_append, List.mem_singleton, not_or]; exact ⟨fun h => hqH (mem_slice_mono (by omega) (by omega) (by omega) h), hqk⟩),
          hAfr q hqw]
  refine ⟨hp21_len, hperm_all, by rw [hE.1, hDp, hCp, hLp, hAp], hz21, hfrF, hQ_e_int, ?_⟩
  -- Reverse continuation `F2RevReadyOv`!
  intro pRev sR0 mR hpermR hzR0 hagr
  unfold foldF2RevOv; dsimp only [alloc]
  have hpRev_len : 41 ≤ pRev.length := by rw [hpermR.length_eq]; omega
  set cs21R := pRev.take 21; set p22R := pRev.drop 21
  set p23R := release1 q32 (release cs21R p22R)
  have hcs21R_len : cs21R.length = 21 := by simp [cs21R]; omega
  have hp23R_perm : List.Perm p23R (q32 :: p21) :=
    (release1_perm q32 _).2.trans (((release_perm cs21R p22R).2.trans (by rw [List.take_append_drop]; exact hpermR)).cons q32)
  have hp23R_len : 42 ≤ p23R.length := by rw [hp23R_perm.length_eq]; simp; omega
  have hnd_rAll : (H ++ [b1, b2, b3, b4, b5, ov512] ++ ([kF2] ++ p23R)).Nodup := by
    have hp : List.Perm ([kF2] ++ p23R) pool :=
      (hp23R_perm.append_left [kF2]).trans (by simpa [List.cons_append] using hperm_all)
    exact (hp.append_left _).nodup_iff.mpr hnd
  have hnd_spR : (H ++ [b1, b2, b3, b4, b5] ++ p23R).Nodup :=
    nodup_of_count_le hnd_rAll (fun x => by simp only [List.count_append, count_cons_eq, List.count_nil]; omega)
  rcases hRB : buildSPosV2 H b1 b2 b3 b4 b5 p23R with ⟨pSpBR, stR, p24R⟩
  try dsimp only
  obtain ⟨hRBw, hRBu, hRBv, hRBwh, hRBsp, -, -, -⟩ := buildSPosV2_spec H b1 b2 b3 b4 b5 p23R hH (by omega) hnd_spR ⟨false, fun _ => false⟩ [] (fun _ _ => rfl)
  rw [hRB] at hRBw hRBu hRBv hRBwh hRBsp; dsimp only at hRBw hRBu hRBv hRBwh hRBsp
  have hp24R_len : 9 ≤ p24R.length := by
    have := congrArg List.length hRBw; rw [List.length_append] at this
    simp [SPosV2State.wires, hRBu, hRBv, hRBwh, hRBsp] at this; omega
  set cs9R := p24R.take 9; set p25R := p24R.drop 9
  set p26R := release1 kF2 (release cs9R p25R)
  have hcs9R_len : cs9R.length = 9 := by simp [cs9R]; omega
  have hRUeq := unbuildSPosV2_eq H b1 b2 b3 b4 b5 stR p26R
  rcases hRU : unbuildSPosV2_0T H b1 b2 b3 b4 b5 stR p26R with ⟨pSpUR, p27R⟩
  rw [hRU] at hRUeq; dsimp only
  have hp27R_cnt : ∀ w, p27R.count w = stR.wires.count w + p26R.count w := fun w => by
    have h := congrArg Prod.snd hRUeq; dsimp only at h; rw [h]
    simp only [release, SPosV2State.wires, List.count_append, List.count_reverse, count_cons_eq, List.count_nil]; omega
  have hp27R_perm : List.Perm p27R pool := List.perm_iff_count.mpr (fun w => by
    have h1 := hp27R_cnt w
    have h2 : p26R.count w = [kF2].count w + p24R.count w := by
      simp only [p26R, cs9R, p25R, release1, release, List.count_append, List.count_reverse, count_take_add_drop, count_cons_eq, List.count_nil]; omega
    have h3 : stR.wires.count w + p24R.count w = p23R.count w := by rw [← List.count_append, hRBw]
    have h4 := hp23R_perm.count_eq (a := w); have h5 := hperm_all.count_eq (a := w)
    simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h2 h3 h4 h5 ⊢; omega)
  -- Split 5-stage reverse run
  obtain ⟨mROv, mRQ, mRB, mRLo, mRU, hrunR⟩ := run_append5 (f2OvCx H ov512 q32)
    (subGidneyCout0T [] (slice H 234 256) cs21R (some kF2) q32) pSpBR
    (subGidneyCout0T stR.sp (slice H 224 234) cs9R (some ov512) kF2) pSpUR mR sR0
  rw [hrunR]
  -- R1: f2OvCx (undoes Step E -> restores Q to sd!)
  have hov_R0 : sR0.basis ov512 = sd.basis ov512 := by
    rw [hagr ov512 (by simp), hE.2.2.1 ov512 (List.nodup_cons.mp hnd_ov).1]
  have hR1 := hE.2.2.2 sR0 mROv hov_R0 (fun q hq => hagr q (by
    rcases List.mem_append.mp hq with hq | hq
    · simp [hq]
    · simp only [List.mem_singleton] at hq; subst hq; simp [F2OutOv.wires]))
  set sR1 := run (f2OvCx H ov512 q32) mROv sR0
  -- R2: pQhiR (`subGidneyCout0T [] (slice H 234 256) cs21R (some kF2) q32` -> restores H[234..256] & q32=false!)
  have hnd_pRevQ : (pRev ++ Q).Nodup := (hpermR.append_right Q).nodup_iff.mpr (nodup_of_count_le hnd (fun x => by
    have hp := hperm_all.count_eq (a := x); have kh := count_slice_le H 224 256 x
    simp only [Q, List.count_append, count_cons_eq, List.count_nil] at hp kh ⊢; omega))
  have hcs21R_1 : AllZero cs21R sR1.basis := fun q hq => by
    have hqRev : q ∈ pRev := List.mem_of_mem_take hq
    rw [hR1.2.2 q (disj_of_count (l1 := pRev) hnd_pRevQ (fun x => by simp only [Q, List.count_append]; omega) hqRev), hzR0 q hqRev]
  have hnd_r2_sup : (slice H 234 256 ++ [kF2, q32] ++ pRev).Nodup :=
    (hpermR.append_left (slice H 234 256 ++ [kF2, q32])).nodup_iff.mpr (nodup_of_count_le hnd (fun x => by
      have hp := hperm_all.count_eq (a := x); have kh := KH x
      simp only [List.count_append, count_cons_eq, List.count_nil] at hp kh ⊢; omega))
  have hnd_r2 : ([] ++ slice H 234 256 ++ cs21R ++ optL (some kF2) ++ [q32]).Nodup :=
    nodup_of_count_le hnd_r2_sup (fun x => by have ht := count_take_le pRev 21 x; simp only [cs21R, optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil]; omega)
  have hkF2_R1 : sR1.basis kF2 = sc.basis kF2 := by
    have hk_notQ : kF2 ∉ Q := disj_of_count (l1 := [kF2]) hnd (fun x => by
      have k1 := K1 x; have k2 := K2 x; have k3 := K3 x; have kw := KW x; have kh := count_slice_le H 224 256 x
      simp only [Q, List.count_append, count_cons_eq, List.count_nil] at k1 k2 k3 kw kh ⊢; omega) (by simp)
    rw [hR1.2.2 kF2 hk_notQ, hagr kF2 (by simp [F2OutOv.wires]),
        hE.2.2.1 kF2 hk_notQ,
        hDfr kF2 (disj_of_count (l1 := [kF2]) hnd (fun x => by
          have k1 := K1 x; have k2 := K2 x; have k3 := K3 x; have kw := KW x; have kh := KH x
          simp only [List.count_append, count_cons_eq, List.count_nil, optL_some, W4_Toom4_Square.optL_some] at k1 k2 k3 kw kh ⊢; omega) (by simp))]
  have hHhi_R1 : regValue (slice H 234 256) sR1.basis =
      (Hhi + (decide (2 ^ 10 ≤ L + S + (s0.basis ov512).toNat)).toNat) % 2 ^ 22 := by
    rw [regValue_congr (slice H 234 256) sR1.basis sd.basis (fun q hq => hR1.2.1 q (List.mem_append_left _ (mem_slice_mono (by omega) (by omega) (by omega) hq))),
        hHhi_d_mod]
  have hq32_R1 : sR1.basis q32 = decide (2 ^ 22 ≤ Hhi + (decide (2 ^ 10 ≤ L + S + (s0.basis ov512).toNat)).toNat) := by
    rw [hR1.2.1 q32 (by simp [Q]), hq32_d]
  have hundoHi := add_sub_undo_mod (M := 2 ^ 22) hHhi_lt (Nat.lt_of_le_of_lt (Bool.toNat_le (decide (2 ^ 10 ≤ L + S + (s0.basis ov512).toNat))) (by omega : 1 < 2 ^ 22))
  have hR2 := subGidneyCout0T_spec [] (slice H 234 256) cs21R (some kF2) q32
    hnd_r2 (by rw [hHi_len]; decide) (by simp) (by rw [hHi_len, hcs21R_len]) sR1 mRQ hcs21R_1
    (by rw [hq32_R1, hHhi_R1, regValue_nil_eq, Nat.zero_add, optVal_some, hkF2_R1, hkF2_c, hundoHi.2])
  dsimp only at hR2; obtain ⟨hR2p, hR2v, hR2q0, hR2fr⟩ := hR2
  set sR2 := run (subGidneyCout0T [] (slice H 234 256) cs21R (some kF2) q32) mRQ sR1
  have hHi_R2 : ∀ q ∈ slice H 234 256, sR2.basis q = sc.basis q := by
    have hval : regValue (slice H 234 256) sR2.basis = Hhi := by
      rw [hR2v, hHi_len, hHhi_R1, regValue_nil_eq, Nat.zero_add, optVal_some, hkF2_R1, hkF2_c,
          Nat.add_comm ((Hhi + (decide (2 ^ 10 ≤ L + S + (s0.basis ov512).toNat)).toNat) % 2 ^ 22)]
      exact hundoHi.1
    rw [← hHhi_c] at hval
    exact (regValue_eq_iff _ _ _).mp hval
  have hp23R_0 : AllZero p23R sR2.basis := fun q hq => by
    have hm := (release1_perm q32 _).2.subset hq
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hR2q0
    · have hqRev : q ∈ pRev := by rw [← List.take_append_drop 21 pRev]; exact (release_perm cs21R p22R).2.subset hm
      have hq_notQ : q ∉ Q := disj_of_count (l1 := pRev) hnd_pRevQ (fun x => by simp only [Q, List.count_append]; omega) hqRev
      rw [hR2fr q (fun hm => hq_notQ (by
            simp only [List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | rfl
            · exact List.mem_append_left _ (mem_slice_mono (by omega) (by omega) (by omega) hm)
            · simp [Q])),
          hR1.2.2 q hq_notQ, hzR0 q hqRev]
  -- R3: buildSPosV2 on sR2
  have hR3 := buildSPosV2_spec H b1 b2 b3 b4 b5 p23R hH (by omega) hnd_spR sR2 mRB hp23R_0
  rw [hRB] at hR3; dsimp only at hR3; obtain ⟨-, -, -, -, -, hR3p, hR3fr, hR3v⟩ := hR3
  set sR3 := run pSpBR mRB sR2
  -- Show stR.sp at sR3 equals S!
  have hHR2_246 : ∀ q ∈ slice H 246 256 ++ [b1, b2, b3, b4, b5], sR2.basis q = s0.basis q := fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · have hq234 : q ∈ slice H 234 256 := mem_slice_mono (by omega) (by omega) (by omega) hq
      rw [hHi_R2 q hq234,
          hCfr q (disj_of_count (l1 := slice H 234 256) hnd (fun x => by have kw := KW x; have kh := KH x; simp only [List.count_append] at kw kh ⊢; omega) hq234),
          hLfr q (disj_of_count (l1 := slice H 234 256) hnd (fun x => by have kw := KW x; have kh := KH x; simp only [List.count_append, count_cons_eq, optL_some, W4_Toom4_Square.optL_some] at kw kh ⊢; omega) hq234),
          hHa q (mem_of_mem_slice hq234)]
    · have hq_notQ : q ∉ Q := disj_of_count (l1 := [b1, b2, b3, b4, b5]) hnd (fun x => by
        have hp := hperm_all.count_eq (a := x); have kh := count_slice_le H 224 256 x
        simp only [Q, List.count_append, count_cons_eq, List.count_nil] at hp kh ⊢; omega) hq
      rw [hR2fr q (fun hm => hq_notQ (by
            simp only [List.mem_append, List.mem_singleton] at hm
            rcases hm with hm | rfl
            · exact List.mem_append_left _ (mem_slice_mono (by omega) (by omega) (by omega) hm)
            · simp [Q])),
          hR1.2.2 q hq_notQ, hagr q (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp),
          hfrF q (disj_of_count (l1 := [b1, b2, b3, b4, b5]) hnd (fun x => by
            have hp := hperm_all.count_eq (a := x); have kh := count_slice_le H 224 256 x
            simp only [List.count_append, count_cons_eq, List.count_nil] at hp kh ⊢; omega) hq)]
  have hSR3_eq : regValue stR.sp sR3.basis = S := by
    have hspR := SPosV2Vals.sp_val hH hRBv hRBwh hR3v
    have h246_eq : regValue H sR3.basis / 2 ^ 246 = vH / 2 ^ 246 := by
      have h1 : ∀ b, regValue H b / 2 ^ 246 = regValue (slice H 246 256) b := fun b => by
        rw [slice_eq_drop H 246 256 (by rw [hH]), regValue_drop_eq]
      rw [h1, h1]
      exact rv_eq _ _ _ (fun q hq => by
        rw [hR3fr q (disj_of_count (l1 := slice H 246 256) hnd_spR (fun x => by
          have h1 := count_slice_le H 246 256 x; have h2 : stR.wires.count x ≤ p23R.count x := by rw [← hRBw, List.count_append]; omega
          simp only [List.count_append]; omega) hq), hHR2_246 q (List.mem_append_left _ hq)])
    have hb_eq : ∀ q ∈ [b1, b2, b3, b4, b5], sR3.basis q = s0.basis q := fun q hq => by
      rw [hR3fr q (disj_of_count (l1 := [b1, b2, b3, b4, b5]) hnd_spR (fun x => by
        have h2 : stR.wires.count x ≤ p23R.count x := by rw [← hRBw, List.count_append]; omega
        simp only [List.count_append]; omega) hq), hHR2_246 q (List.mem_append_right _ hq)]
    rw [hspR, h246_eq, hb_eq b1 (by simp), hb_eq b2 (by simp), hb_eq b3 (by simp), hb_eq b4 (by simp), hb_eq b5 (by simp), hS]
  -- R4: subGidneyCout0T (undoes Step B -> restores H[224..234] and kF2=false!)
  have hcs9R_3 : AllZero cs9R sR3.basis := fun q hq => by
    have hq24 : q ∈ p24R := List.mem_of_mem_take hq
    rw [hR3fr q (disj_of_count (l1 := p24R) (by have h := (List.nodup_append.mp hnd_spR).2.1; rw [← hRBw] at h; exact h) (fun x => by simp only [List.count_append]; omega) hq24)]
    exact hp23R_0 q (by rw [← hRBw]; exact List.mem_append_right _ hq24)
  have hLo_R3 : regValue (slice H 224 234) sR3.basis = (L + S + (s0.basis ov512).toNat) % 2 ^ 10 := by
    rw [← hLo_d]
    exact rv_eq _ _ _ (fun q hq => by
      rw [hR3fr q (disj_of_count (l1 := slice H 224 234) hnd_spR (fun x => by
            have h1 := count_slice_le H 224 234 x; have h2 : stR.wires.count x ≤ p23R.count x := by rw [← hRBw, List.count_append]; omega
            simp only [List.count_append]; omega) hq),
          hR2fr q (disj_of_count (l1 := slice H 224 234) hnd_rAll (fun x => by
            have hp := hp23R_perm.count_eq (a := x); have kh := KH x
            simp only [List.count_append, count_cons_eq, List.count_nil] at hp kh ⊢; omega) hq),
          hR1.2.1 q (List.mem_append_left _ (mem_slice_mono (by omega) (by omega) (by omega) hq))])
  have hov_R3 : sR3.basis ov512 = s0.basis ov512 := by
    have hov_notQ : ov512 ∉ Q := (List.nodup_cons.mp hnd_ov).1
    rw [hR3fr ov512 (disj_of_count (l1 := [ov512]) hnd_rAll (fun x => by
          have h2 : stR.wires.count x ≤ p23R.count x := by rw [← hRBw, List.count_append]; omega
          simp only [List.count_append, count_cons_eq, List.count_nil]; omega) (by simp)),
        hR2fr ov512 (fun hm => hov_notQ (by
          simp only [List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | rfl
          · exact List.mem_append_left _ (mem_slice_mono (by omega) (by omega) (by omega) hm)
          · simp [Q])),
        hR1.2.2 ov512 hov_notQ, hov_R0, hov_d]
  have hkF2_R3 : sR3.basis kF2 = decide (2 ^ 10 ≤ L + S + (s0.basis ov512).toNat) := by
    rw [hR3fr kF2 (disj_of_count (l1 := [kF2]) hnd_rAll (fun x => by
          have h2 : stR.wires.count x ≤ p23R.count x := by rw [← hRBw, List.count_append]; omega
          simp only [List.count_append, count_cons_eq, List.count_nil]; omega) (by simp)),
        hR2fr kF2 (disj_of_count (l1 := [kF2]) hnd_rAll (fun x => by
          have hp := hp23R_perm.count_eq (a := x); have kh := KH x
          simp only [List.count_append, count_cons_eq, List.count_nil] at hp kh ⊢; omega) (by simp)),
        hkF2_R1, hkF2_c]
  have hundoLo := add_sub_undo_mod (M := 2 ^ 10) hL_lt hS_ov_lt
  have hR4 := subGidneyCout0T_spec stR.sp (slice H 224 234) cs9R (some ov512) kF2
    (nodup_of_count_le hnd_rAll (fun x => by
      have h1 : stR.sp.count x ≤ stR.wires.count x := by simp only [SPosV2State.wires, List.count_append]; omega
      have h2 : cs9R.count x ≤ p24R.count x := count_take_le p24R 9 x
      have h3 : stR.wires.count x + p24R.count x = p23R.count x := by rw [← List.count_append, hRBw]
      have kh := KH x
      simp only [List.count_append, count_cons_eq, List.count_nil, optL_some, W4_Toom4_Square.optL_some] at h1 h2 h3 kh ⊢; omega))
    (by omega) (by rw [hLo_len, hRBsp]) (by rw [hLo_len, hcs9R_len]) sR3 mRLo hcs9R_3
    (by rw [hkF2_R3, hLo_R3, hSR3_eq, optVal_some, hov_R3, Nat.add_assoc, hundoLo.2])
  set sR4 := run (subGidneyCout0T stR.sp (slice H 224 234) cs9R (some ov512) kF2) mRLo sR3
  have hLo_R4 : ∀ q ∈ slice H 224 234, sR4.basis q = s0.basis q := by
    have hval : regValue (slice H 224 234) sR4.basis = L := by
      rw [hR4.2.1, hLo_len, hLo_R3, hSR3_eq, optVal_some, hov_R3, Nat.add_assoc, Nat.add_comm ((L + (S + (s0.basis ov512).toNat)) % 2 ^ 10)]
      exact hundoLo.1
    exact (regValue_eq_iff _ _ _).mp hval
  -- R5: unbuildSPosV2_0T
  have hstR4 : ∀ q ∈ stR.wires ++ slice H 246 256 ++ [b1, b2, b3, b4, b5], sR4.basis q = sR3.basis q := fun q hq => by
    apply hR4.2.2.2 q
    have h246 : ∀ x, (slice H 246 256).count x ≤ (slice H 234 256).count x := fun x => by
      have := count_slice_split H 234 246 256 (by decide) (by decide) x; omega
    have hw_le : ∀ x, stR.wires.count x ≤ p23R.count x := fun x => by rw [← hRBw, List.count_append]; omega
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · exact disj_of_count (l1 := stR.wires) hnd_rAll (fun x => by have h1 := hw_le x; have h2 := KH x; simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h2 ⊢; omega) hq
      · exact disj_of_count (l1 := slice H 246 256) hnd_rAll (fun x => by have h1 := h246 x; have h2 := KH x; simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h2 ⊢; omega) hq
    · exact disj_of_count (l1 := [b1, b2, b3, b4, b5]) hnd_rAll (fun x => by have h2 := KH x; simp only [List.count_append, count_cons_eq, List.count_nil] at h2 ⊢; omega) hq
  have hnd_stR : (H ++ [b1, b2, b3, b4, b5] ++ stR.wires).Nodup :=
    nodup_of_count_le hnd_spR (fun x => by have h : stR.wires.count x ≤ p23R.count x := (by rw [← hRBw, List.count_append]; omega); simp only [List.count_append] at h ⊢; omega)
  have hR5 := unbuildSPosV2_spec H b1 b2 b3 b4 b5 stR p26R hH hRBu hRBv hRBwh hRBsp hnd_stR sR4 mRU (SPosV2Vals.congr hstR4 hR3v)
  rw [hRU] at hR5; dsimp only at hR5; obtain ⟨-, hR5p, hR5z, hR5fr⟩ := hR5
  set sR5 := run pSpUR mRU sR4
  -- Combined reverse frame outside `slice H 224 256 ++ [kF2, q32]`
  have hfrR : ∀ q, q ∉ slice H 224 256 ++ [kF2, q32] → sR5.basis q = sR0.basis q := fun q hq => by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    obtain ⟨hqH, hqk, hqq⟩ := hq
    have hq_notQ : q ∉ Q := fun hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact hqH hm
      · simp only [List.mem_singleton] at hm; exact hqq hm
    by_cases hqw : q ∈ stR.wires
    · have hq23 : q ∈ p23R := by rw [← hRBw]; exact List.mem_append_left _ hqw
      have hqRev : q ∈ pRev := by
        have hm := (release1_perm q32 _).2.subset hq23
        rcases List.mem_cons.mp hm with rfl | hm
        · exact absurd rfl hqq
        · rw [← List.take_append_drop 21 pRev]; exact (release_perm cs21R p22R).2.subset hm
      rw [hR5z q hqw, hzR0 q hqRev]
    · rw [hR5fr q hqw,
          hR4.2.2.2 q (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun h => hqH (mem_slice_mono (by omega) (by omega) (by omega) h), hqk⟩),
          hR3fr q hqw,
          hR2fr q (by simp only [List.mem_append, List.mem_singleton, not_or]; exact ⟨fun h => hqH (mem_slice_mono (by omega) (by omega) (by omega) h), hqq⟩),
          hR1.2.2 q hq_notQ]
  have hp27R_0 : AllZero p27R sR5.basis := fun q hq => by
    by_cases hqw : q ∈ stR.wires
    · exact hR5z q hqw
    · have hq26 : q ∈ p26R := by
        have := hp27R_cnt q; have := List.count_pos_iff.mpr hq
        exact List.count_pos_iff.mp (by have h0 : stR.wires.count q = 0 := List.count_eq_zero.mpr hqw; omega)
      have hm := (release1_perm kF2 _).2.subset hq26
      rcases List.mem_cons.mp hm with rfl | hm
      · rw [hR5fr q hqw, hR4.2.2.1]
      · have hq24 : q ∈ p24R := by rw [← List.take_append_drop 9 p24R]; exact (release_perm cs9R p25R).2.subset hm
        have hq23 : q ∈ p23R := by rw [← hRBw]; exact List.mem_append_right _ hq24
        rw [hR5fr q hqw,
            hR4.2.2.2 q (disj_of_count (l1 := p24R) (by have h := hnd_rAll; exact h) (fun x => by
              have h3 : stR.wires.count x + p24R.count x = p23R.count x := by rw [← List.count_append, hRBw]
              have kh := KH x; simp only [List.count_append, count_cons_eq, List.count_nil] at h3 kh ⊢; omega) hq24),
            hR3fr q hqw, hp23R_0 q hq23]
  have hH224_R5 : ∀ q ∈ slice H 224 256, sR5.basis q = s0.basis q := fun q hq => by
    have hq_not_stR : q ∉ stR.wires := disj_of_count (l1 := slice H 224 256) hnd_spR (fun x => by
      have h1 := count_slice_le H 224 256 x; have h2 : stR.wires.count x ≤ p23R.count x := by rw [← hRBw, List.count_append]; omega
      simp only [List.count_append]; omega) hq
    rw [slice_split H 224 234 256 (by decide) (by decide), List.mem_append] at hq
    rcases hq with hq | hq
    · rw [hR5fr q hq_not_stR, hLo_R4 q hq]
    · rw [hR5fr q hq_not_stR,
          hR4.2.2.2 q (disj_of_count (l1 := slice H 234 256) hnd_rAll (fun x => by have kh := KH x; simp only [List.count_append, count_cons_eq, List.count_nil]; omega) hq),
          hR3fr q hq_not_stR, hHi_R2 q hq,
          hCfr q (disj_of_count (l1 := slice H 234 256) hnd (fun x => by have kw := KW x; have kh := KH x; simp only [List.count_append] at kw kh ⊢; omega) hq),
          hLfr q (disj_of_count (l1 := slice H 234 256) hnd (fun x => by have kw := KW x; have kh := KH x; simp only [List.count_append, count_cons_eq, optL_some, W4_Toom4_Square.optL_some] at kw kh ⊢; omega) hq),
          hHa q (mem_of_mem_slice hq)]
  exact ⟨by rw [hR5p, hR4.1, hR3p, hR2p, hR1.1], hp27R_perm, hp27R_0, hH224_R5, hfrR⟩


/-! ### 4C. `addV33_arith_le2`, `foldF3a_spec_le2`, `fold_F3_combine_tail_le2`, `fold_end_to_end_ov_mod_p` -/

private theorem add_sub_undo_mod'_ov {a b M : Nat} (ha : a < M) (hb : b < M) :
    ((a + b) % M + M - b) % M = a ∧ decide ((a + b) % M < b) = decide (M ≤ a + b) := by
  rw [Nat.add_comm ((a + b) % M) M]; exact add_sub_undo_mod ha hb

private theorem sub_gidney_undo_ov {a b w : Nat} (hb : b < 2 ^ w) (ha : a < 2 ^ w) :
    ((b + 2 ^ w - a) % 2 ^ w + a) % 2 ^ w = b ∧
    decide (2 ^ w ≤ (b + 2 ^ w - a) % 2 ^ w + a) = decide (b < a) := by
  by_cases h : b < a
  · have hm : (b + 2 ^ w - a) % 2 ^ w = b + 2 ^ w - a := Nat.mod_eq_of_lt (by omega)
    rw [hm, show b + 2 ^ w - a + a = b + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hb,
        decide_eq_true h, decide_eq_true (by omega)]; exact ⟨rfl, rfl⟩
  · have hm : (b + 2 ^ w - a) % 2 ^ w = b - a := by
      rw [show b + 2 ^ w - a = (b - a) + 2 ^ w by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm, show b - a + a = b by omega, Nat.mod_eq_of_lt hb,
        decide_eq_false h, decide_eq_false (by omega)]; exact ⟨rfl, rfl⟩

private theorem slice_of_slice66_ov (Wlo : List Wire) (lo hi : Nat) (hlo : lo ≤ hi) (hhi : hi ≤ 66) :
    slice (slice Wlo 0 66) lo hi = slice Wlo lo hi := by
  simp only [slice, List.drop_zero, Nat.sub_zero, List.drop_take, List.take_take]
  rw [Nat.min_eq_left (by omega)]

private theorem run_append8_ov (p1 p2 p3 p4 p5 p6 p7 p8 : Program) (m : List Bool) (s : State) :
    ∃ m1 m2 m3 m4 m5 m6 m7 m8,
      run (p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8) m s =
        run p8 m8 (run p7 m7 (run p6 m6 (run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s))))))) := by
  obtain ⟨ma, mb, h1⟩ := run_append2 (p1 ++ p2 ++ p3 ++ p4 ++ p5) (p6 ++ p7 ++ p8) m s
  obtain ⟨m1, m2, m3, m4, m5, h2⟩ := run_append5 p1 p2 p3 p4 p5 ma s
  obtain ⟨m6, m7, m8, h3⟩ := run_append3 p6 p7 p8 mb (run p5 m5 (run p4 m4 (run p3 m3 (run p2 m2 (run p1 m1 s)))))
  refine ⟨m1, m2, m3, m4, m5, m6, m7, m8, ?_⟩
  rw [show p1 ++ p2 ++ p3 ++ p4 ++ p5 ++ p6 ++ p7 ++ p8 = (p1 ++ p2 ++ p3 ++ p4 ++ p5) ++ (p6 ++ p7 ++ p8) by simp [List.append_assoc],
      h1, h2, h3]

theorem addV33_arith_le2 (W0 Q W1 W2 W3 W4 W5 W6 : Nat) (u1 u2 u3 u4 u5 ufix : Bool)
    (hW0 : W0 < 2 ^ 66) (hQ : Q ≤ secpC + 2) (hW6 : W6 < 2 ^ 66)
    (h1 : W1 + 2 ^ 66 * u1.toNat = W0 + 2 ^ 32 * Q)
    (h2 : W2 + 2 ^ 43 * u2.toNat = W1 + 2 ^ 10 * Q)
    (h3 : W3 + 2 ^ 6  * Q        = W2 + 2 ^ 39 * u3.toNat)
    (h4 : W4 + 2 ^ 37 * u4.toNat = W3 + 2 ^ 4  * Q)
    (h5 : W5 + 2 ^ 33 * u5.toNat = W4 + Q)
    (h6 : W6 + 2 ^ 66 * ufix.toNat =
      W5 + 2 ^ 33 * (u5.toNat + 2 ^ 4 * u4.toNat + u3.toNat * (2 ^ 10 - 2 ^ 6) +
        (u2 ^^ u3).toNat * 2 ^ 10 + ((!u2) && u3).toNat * (2 ^ 33 - 2 ^ 11))) :
    let u66 := u1 ^^ ((!u2) && u3) ^^ ufix
    W0 + secpC * Q = W6 + 2 ^ 66 * u66.toNat := by
  dsimp only
  have hCQ : secpC * Q < 2 ^ 65 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left secpC hQ) (by decide : secpC * (secpC + 2) < 2 ^ 65)
  have hV :
      (u5.toNat : Int) + 2 ^ 4 * u4.toNat + u3.toNat * (2 ^ 10 - 2 ^ 6) +
        (u2 ^^ u3).toNat * 2 ^ 10 + ((!u2) && u3).toNat * (2 ^ 33 - 2 ^ 11) =
      (u5.toNat : Int) + 2 ^ 4 * u4.toNat - 2 ^ 6 * u3.toNat + 2 ^ 10 * u2.toNat +
        ((!u2) && u3).toNat * 2 ^ 33 := by
    cases u2 <;> cases u3 <;> simp <;> ring
  have hZ : (W0 : Int) + secpC * Q = W6 + 2 ^ 66 * ((u1.toNat : Int) + ufix.toNat - ((!u2) && u3).toNat) := by
    have hsecp : (secpC : Int) = 2 ^ 32 + 2 ^ 10 - 2 ^ 6 + 2 ^ 4 + 1 := by decide
    have h1' : (W1 : Int) + 2 ^ 66 * u1.toNat = W0 + 2 ^ 32 * Q := by exact_mod_cast h1
    have h2' : (W2 : Int) + 2 ^ 43 * u2.toNat = W1 + 2 ^ 10 * Q := by exact_mod_cast h2
    have h3' : (W3 : Int) + 2 ^ 6  * Q        = W2 + 2 ^ 39 * u3.toNat := by exact_mod_cast h3
    have h4' : (W4 : Int) + 2 ^ 37 * u4.toNat = W3 + 2 ^ 4  * Q := by exact_mod_cast h4
    have h5' : (W5 : Int) + 2 ^ 33 * u5.toNat = W4 + Q := by exact_mod_cast h5
    have h6' : (W6 : Int) + 2 ^ 66 * ufix.toNat =
      W5 + 2 ^ 33 * ((u5.toNat : Int) + 2 ^ 4 * u4.toNat + u3.toNat * (2 ^ 10 - 2 ^ 6) +
        (u2 ^^ u3).toNat * 2 ^ 10 + ((!u2) && u3).toNat * (2 ^ 33 - 2 ^ 11)) := by
      have := congrArg (Nat.cast (R := Int)) h6; push_cast at this; exact this
    rw [hV] at h6'; rw [hsecp]; linarith
  have hbit : (u1.toNat : Int) + ufix.toNat - ((!u2) && u3).toNat = (u1 ^^ ((!u2) && u3) ^^ ufix).toNat := by
    have hCQ_Z : (4294968273 : Int) * Q < 2 ^ 65 := by
      simpa [show (secpC : Int) = 4294968273 by decide] using (by exact_mod_cast hCQ : (secpC : Int) * Q < 2 ^ 65)
    have hW0_Z : (W0 : Int) < 2 ^ 66 := by exact_mod_cast hW0
    have hW6_Z : (W6 : Int) < 2 ^ 66 := by exact_mod_cast hW6
    clear * - hZ hCQ_Z hW0_Z hW6_Z
    cases u1 <;> cases u2 <;> cases u3 <;> cases ufix <;> simp at hZ ⊢ <;> omega
  rw [hbit] at hZ; exact_mod_cast hZ

attribute [local irreducible] addGidney subGidney addGidneyCout0T subGidneyCout0T addGidneyOpt subGidneyOpt in
theorem foldF3a_spec_le2
    (Wlo Q : List Wire) (pool : Pool)
    (hWlo : Wlo.length = 256) (hQ : Q.length = 33) (hpoolLen : 47 ≤ pool.length)
    (hnd : (Wlo ++ Q ++ pool).Nodup)
    (s0 : State) (mF : List Bool) (hpool : AllZero pool s0.basis)
    (hQle : regValue Q s0.basis ≤ secpC + 2) :
    let res := foldF3aFwd Wlo Q pool
    let o := res.2.1
    let p27 := res.2.2
    let s1 := run res.1 mF s0
    40 ≤ p27.length ∧
    List.Perm (o.wires ++ p27) pool ∧
    s1.phase = s0.phase ∧
    AllZero p27 s1.basis ∧
    (∀ q, q ∉ slice Wlo 0 66 ++ o.wires → s1.basis q = s0.basis q) ∧
    s1.basis o.bHi = false ∧
    regValue Wlo s0.basis % 2 ^ 66 + secpC * regValue Q s0.basis =
      regValue (slice Wlo 0 66) s1.basis + 2 ^ 66 * (s1.basis o.u66).toNat ∧
    F3aRevReady Wlo Q o pool p27 s0 s1 := by
  unfold foldF3aFwd
  dsimp (config := { etaStruct := .none }) only
  set W66 := slice Wlo 0 66
  have hW66_len : W66.length = 66 := slice_length_of_le Wlo 0 66 (by omega)
  have hW66_nd : W66.Nodup := nodup_of_count_le hnd (fun w => by
    have hc := count_slice_le Wlo 0 66 w; simp only [W66, List.count_append]; clear * - hc; omega)
  have hQ_lt33 : regValue Q s0.basis < 2 ^ 33 := by simpa [hQ] using regValue_lt Q s0.basis
  have hQ_lt34 : regValue Q s0.basis < 2 ^ 34 := Nat.lt_trans hQ_lt33 (by decide)
  have ha1 := alloc5_perm pool (by omega)
  rcases hl1 : alloc5 pool with ⟨u1, u2, u3, u4, u5, p23⟩
  rw [hl1] at ha1; dsimp (config := { etaStruct := .none }) only at ha1 ⊢; clear hl1
  have ha2 := alloc2_perm p23 (by have := ha1.1; omega)
  rcases hl2 : alloc2 p23 with ⟨bHi, u66, p24⟩
  rw [hl2] at ha2; dsimp (config := { etaStruct := .none }) only at ha2 ⊢; clear hl2
  have ha3 := alloc_perm 33 p24 (by have := ha2.1; have := ha1.1; omega)
  rcases hl3 : alloc 33 p24 with ⟨cs33, p25⟩
  rw [hl3] at ha3; dsimp (config := { etaStruct := .none }) only at ha3 ⊢; clear hl3
  set cs32 := cs33.take 32
  have hcs32_len : cs32.length = 32 := by simp [cs32, ha3.1]
  have ha4 := alloc1_perm p25 (by have := ha3.2.1; have := ha2.1; have := ha1.1; omega)
  rcases hl4 : alloc1 p25 with ⟨neg, p26⟩
  rw [hl4] at ha4; dsimp (config := { etaStruct := .none }) only at ha4 ⊢; clear hl4
  set o : F3aOut := ⟨u1, u2, u3, u4, u5, bHi, u66⟩
  set p27 := release cs33 (release1 neg p26)
  have hp27_perm : List.Perm p27 p24 :=
    ((release_perm cs33 _).2.trans (((release1_perm neg p26).2.trans ha4.2).append_left cs33)).trans ha3.2.2
  have hp27_len : 40 ≤ p27.length := by rw [hp27_perm.length_eq]; have := ha2.1; have := ha1.1; omega
  have hperm_all : List.Perm (o.wires ++ p27) pool := by
    have h0 : List.Perm ([u1, u2, u3, u4, u5] ++ (bHi :: u66 :: p27)) pool :=
      (((hp27_perm.cons u66).cons bHi).trans ha2.2.2).append_left [u1, u2, u3, u4, u5] |>.trans ha1.2
    simpa only [o, F3aOut.wires, List.cons_append, List.nil_append] using h0
  have hperm_cs : List.Perm (o.wires ++ cs33 ++ [neg] ++ p26) pool := by
    have h0 : List.Perm (cs33 ++ (neg :: p26)) p24 := (ha4.2.append_left cs33).trans ha3.2.2
    have h1 : List.Perm (bHi :: u66 :: (cs33 ++ (neg :: p26))) p23 := ((h0.cons u66).cons bHi).trans ha2.2.2
    have h2 : List.Perm ([u1, u2, u3, u4, u5] ++ (bHi :: u66 :: (cs33 ++ (neg :: p26)))) pool :=
      (h1.append_left _).trans ha1.2
    simpa only [o, F3aOut.wires, List.append_assoc, List.cons_append, List.nil_append] using h2
  have hnd_all : (Wlo ++ Q ++ o.wires ++ cs33 ++ [neg] ++ p26).Nodup := by
    simpa only [List.append_assoc] using (hperm_cs.append_left (Wlo ++ Q)).nodup_iff.mpr hnd
  have hnd_p27 : (Wlo ++ Q ++ o.wires ++ p27).Nodup := by
    simpa only [List.append_assoc] using (hperm_all.append_left (Wlo ++ Q)).nodup_iff.mpr hnd
  have hS1 : (slice Wlo 32 66).length = 34 := slice_length_of_le Wlo 32 66 (by omega)
  have hS2 : (slice Wlo 10 43).length = 33 := slice_length_of_le Wlo 10 43 (by omega)
  have hS3 : (slice Wlo 6 39).length = 33 := slice_length_of_le Wlo 6 39 (by omega)
  have hS4 : (slice Wlo 4 37).length = 33 := slice_length_of_le Wlo 4 37 (by omega)
  have hS5 : (slice Wlo 0 33).length = 33 := slice_length_of_le Wlo 0 33 (by omega)
  have hS6 : (slice Wlo 33 66).length = 33 := slice_length_of_le Wlo 33 66 (by omega)
  have h0_o : AllZero o.wires s0.basis := fun w hw => hpool w (hperm_all.subset (List.mem_append_left _ hw))
  have h0_cs33 : AllZero cs33 s0.basis := fun w hw => hpool w (hperm_cs.subset (by simp [hw]))
  have h0_neg : s0.basis neg = false := hpool neg (hperm_cs.subset (by simp))
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, hrunF⟩ := run_append8_ov
    (addGidney Q (slice Wlo 32 66) cs33 none (some u1))
    (addGidney Q (slice Wlo 10 43) cs32 none (some u2))
    (subGidney Q (slice Wlo 6 39) cs32 none (some u3))
    (addGidney Q (slice Wlo 4 37) cs32 none (some u4))
    (addGidney Q (slice Wlo 0 33) cs32 none (some u5))
    [.CX u1 u66, .X u2, .CCX u2 u3 neg, .X u2, .CX neg u66, .CX u3 u2]
    (addGidneyOpt (v33OptWires u2 u3 u4 u5 neg) (slice Wlo 33 66) cs32 none (some u66))
    [.CX u3 u2, .measureX neg [] [.Z u3, .CZ u2 u3]] mF s0
  rw [hrunF]
  -- Step 1: pu1
  have h1 := addGidney_spec Q (slice Wlo 32 66) cs33 none (some u1)
    (nodup_of_count_le hnd_all (fun w => by have hc := count_slice_le Wlo 32 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_nil]; clear * - hc; omega))
    (by omega) (by omega) (by rw [hS1, ha3.1]) s0 m1 h0_cs33
  set s1 := run (addGidney Q (slice Wlo 32 66) cs33 none (some u1)) m1 s0; clear_value s1
  have hfr1 : ∀ q, q ∉ slice Wlo 32 66 ++ [u1] → s1.basis q = s0.basis q := fun q hq => h1.2.2.2 q (by simpa [optL_some, W4_Toom4_Square.optL_some] using hq)
  have hQ1 : regValue Q s1.basis = regValue Q s0.basis := regValue_congr Q s1.basis s0.basis (fun q hq => hfr1 q (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 32 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))
  have hcs32_1 : AllZero cs32 s1.basis := fun w hw => by
    have hwm := List.mem_of_mem_take hw
    rw [hfr1 w (not_mem_of_nodup_count_two hnd_all (fun x => by have hc := count_slice_le Wlo 32 66 x; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hwm), h0_cs33 w hwm]
  have hEq1 : regValue W66 s1.basis + 2 ^ 66 * (s1.basis u1).toNat = regValue W66 s0.basis + 2 ^ 32 * regValue Q s0.basis := by
    have hu1 : s1.basis u1 = decide (2 ^ 34 ≤ regValue (slice Wlo 32 66) s0.basis + regValue Q s0.basis) := by
      have hc := h1.2.2.1 u1 rfl; rw [hS1, optVal_none, Nat.add_zero, h0_o u1 (by simp [o, F3aOut.wires]), Bool.false_xor] at hc; exact hc
    rw [hu1, ← slice_of_slice66_ov Wlo 32 66 (by decide) (by decide)]
    exact slice_add_carry_step W66 32 66 (regValue Q s0.basis) (by decide) (by omega) hW66_nd hQ_lt34 s0.basis s1.basis
      (fun q hq hqn => hfr1 q (fun hm => by
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hqeq
        · exact hqn (by rw [slice_of_slice66_ov Wlo 32 66 (by decide) (by decide)]; exact hm)
        · exact not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [hqeq] : q ∈ [u1])))
      (by rw [slice_of_slice66_ov Wlo 32 66 (by decide) (by decide), h1.2.1, hS1, optVal_none, Nat.add_zero])
  -- Step 2: pu2
  have h2 := addGidney_spec Q (slice Wlo 10 43) cs32 none (some u2)
    (nodup_of_count_le hnd_all (fun w => by have hc1 := count_slice_le Wlo 10 43 w; have hc2 := count_take_le cs33 32 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_nil]; clear * - hc1 hc2; omega))
    (by omega) (by omega) (by omega) s1 m2 hcs32_1
  set s2 := run (addGidney Q (slice Wlo 10 43) cs32 none (some u2)) m2 s1; clear_value s2
  have hfr2 : ∀ q, q ∉ slice Wlo 10 43 ++ [u2] → s2.basis q = s1.basis q := fun q hq => h2.2.2.2 q (by simpa [optL_some, W4_Toom4_Square.optL_some] using hq)
  have hQ2 : regValue Q s2.basis = regValue Q s0.basis := (regValue_congr Q s2.basis s1.basis (fun q hq => hfr2 q (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 10 43 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))).trans hQ1
  have hcs32_2 : AllZero cs32 s2.basis := fun w hw => by
    have hwm := List.mem_of_mem_take hw
    rw [hfr2 w (not_mem_of_nodup_count_two hnd_all (fun x => by have hc := count_slice_le Wlo 10 43 x; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hwm), hcs32_1 w hw]
  have hu2_0 : s1.basis u2 = false := by
    rw [hfr1 u2 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 32 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u2 ∈ [u2]))]
    exact h0_o u2 (by simp [o, F3aOut.wires])
  have hEq2 : regValue W66 s2.basis + 2 ^ 43 * (s2.basis u2).toNat = regValue W66 s1.basis + 2 ^ 10 * regValue Q s0.basis := by
    have hu2 : s2.basis u2 = decide (2 ^ 33 ≤ regValue (slice Wlo 10 43) s1.basis + regValue Q s0.basis) := by
      have hc := h2.2.2.1 u2 rfl; rw [hS2, hQ1, optVal_none, Nat.add_zero, hu2_0, Bool.false_xor] at hc; exact hc
    rw [hu2, ← slice_of_slice66_ov Wlo 10 43 (by decide) (by decide)]
    exact slice_add_carry_step W66 10 43 (regValue Q s0.basis) (by decide) (by omega) hW66_nd hQ_lt33 s1.basis s2.basis
      (fun q hq hqn => hfr2 q (fun hm => by
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hqeq
        · exact hqn (by rw [slice_of_slice66_ov Wlo 10 43 (by decide) (by decide)]; exact hm)
        · exact not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [hqeq] : q ∈ [u2])))
      (by rw [slice_of_slice66_ov Wlo 10 43 (by decide) (by decide), h2.2.1, hS2, hQ1, optVal_none, Nat.add_zero])
  -- Step 3: pu3
  have h3 := subGidney_spec Q (slice Wlo 6 39) cs32 none (some u3)
    (nodup_of_count_le hnd_all (fun w => by have hc1 := count_slice_le Wlo 6 39 w; have hc2 := count_take_le cs33 32 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_nil]; clear * - hc1 hc2; omega))
    (by omega) (by omega) (by omega) s2 m3 hcs32_2
  set s3 := run (subGidney Q (slice Wlo 6 39) cs32 none (some u3)) m3 s2; clear_value s3
  have hfr3 : ∀ q, q ∉ slice Wlo 6 39 ++ [u3] → s3.basis q = s2.basis q := fun q hq => h3.2.2.2 q (by simpa [optL_some, W4_Toom4_Square.optL_some] using hq)
  have hQ3 : regValue Q s3.basis = regValue Q s0.basis := (regValue_congr Q s3.basis s2.basis (fun q hq => hfr3 q (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 6 39 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))).trans hQ2
  have hcs32_3 : AllZero cs32 s3.basis := fun w hw => by
    have hwm := List.mem_of_mem_take hw
    rw [hfr3 w (not_mem_of_nodup_count_two hnd_all (fun x => by have hc := count_slice_le Wlo 6 39 x; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hwm), hcs32_2 w hw]
  have hu3_0 : s2.basis u3 = false := by
    rw [hfr2 u3 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 10 43 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u3 ∈ [u3])),
        hfr1 u3 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 32 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u3 ∈ [u3]))]
    exact h0_o u3 (by simp [o, F3aOut.wires])
  have hEq3 : regValue W66 s3.basis + 2 ^ 6 * regValue Q s0.basis = regValue W66 s2.basis + 2 ^ 39 * (s3.basis u3).toNat := by
    have hu3 : s3.basis u3 = decide (regValue (slice Wlo 6 39) s2.basis < regValue Q s0.basis) := by
      have hc := h3.2.2.1 u3 rfl; rw [hQ2, optVal_none, Nat.add_zero, hu3_0, Bool.false_xor] at hc; exact hc
    rw [hu3, ← slice_of_slice66_ov Wlo 6 39 (by decide) (by decide)]
    exact slice_sub_borrow_step W66 6 39 (regValue Q s0.basis) (by decide) (by omega) hW66_nd hQ_lt33 s2.basis s3.basis
      (fun q hq hqn => hfr3 q (fun hm => by
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hqeq
        · exact hqn (by rw [slice_of_slice66_ov Wlo 6 39 (by decide) (by decide)]; exact hm)
        · exact not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [hqeq] : q ∈ [u3])))
      (by rw [slice_of_slice66_ov Wlo 6 39 (by decide) (by decide), h3.2.1, hS3, hQ2, optVal_none, Nat.add_zero])
  -- Step 4: pu4
  have h4 := addGidney_spec Q (slice Wlo 4 37) cs32 none (some u4)
    (nodup_of_count_le hnd_all (fun w => by have hc1 := count_slice_le Wlo 4 37 w; have hc2 := count_take_le cs33 32 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_nil]; clear * - hc1 hc2; omega))
    (by omega) (by omega) (by omega) s3 m4 hcs32_3
  set s4 := run (addGidney Q (slice Wlo 4 37) cs32 none (some u4)) m4 s3; clear_value s4
  have hfr4 : ∀ q, q ∉ slice Wlo 4 37 ++ [u4] → s4.basis q = s3.basis q := fun q hq => h4.2.2.2 q (by simpa [optL_some, W4_Toom4_Square.optL_some] using hq)
  have hQ4 : regValue Q s4.basis = regValue Q s0.basis := (regValue_congr Q s4.basis s3.basis (fun q hq => hfr4 q (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 4 37 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))).trans hQ3
  have hcs32_4 : AllZero cs32 s4.basis := fun w hw => by
    have hwm := List.mem_of_mem_take hw
    rw [hfr4 w (not_mem_of_nodup_count_two hnd_all (fun x => by have hc := count_slice_le Wlo 4 37 x; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hwm), hcs32_3 w hw]
  have hu4_0 : s3.basis u4 = false := by
    rw [hfr3 u4 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 6 39 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u4 ∈ [u4])),
        hfr2 u4 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 10 43 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u4 ∈ [u4])),
        hfr1 u4 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 32 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u4 ∈ [u4]))]
    exact h0_o u4 (by simp [o, F3aOut.wires])
  have hEq4 : regValue W66 s4.basis + 2 ^ 37 * (s4.basis u4).toNat = regValue W66 s3.basis + 2 ^ 4 * regValue Q s0.basis := by
    have hu4 : s4.basis u4 = decide (2 ^ 33 ≤ regValue (slice Wlo 4 37) s3.basis + regValue Q s0.basis) := by
      have hc := h4.2.2.1 u4 rfl; rw [hS4, hQ3, optVal_none, Nat.add_zero, hu4_0, Bool.false_xor] at hc; exact hc
    rw [hu4, ← slice_of_slice66_ov Wlo 4 37 (by decide) (by decide)]
    exact slice_add_carry_step W66 4 37 (regValue Q s0.basis) (by decide) (by omega) hW66_nd hQ_lt33 s3.basis s4.basis
      (fun q hq hqn => hfr4 q (fun hm => by
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hqeq
        · exact hqn (by rw [slice_of_slice66_ov Wlo 4 37 (by decide) (by decide)]; exact hm)
        · exact not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [hqeq] : q ∈ [u4])))
      (by rw [slice_of_slice66_ov Wlo 4 37 (by decide) (by decide), h4.2.1, hS4, hQ3, optVal_none, Nat.add_zero])
  -- Step 5: pu5
  have h5 := addGidney_spec Q (slice Wlo 0 33) cs32 none (some u5)
    (nodup_of_count_le hnd_all (fun w => by have hc1 := count_slice_le Wlo 0 33 w; have hc2 := count_take_le cs33 32 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_nil]; clear * - hc1 hc2; omega))
    (by omega) (by omega) (by omega) s4 m5 hcs32_4
  set s5 := run (addGidney Q (slice Wlo 0 33) cs32 none (some u5)) m5 s4; clear_value s5
  have hfr5 : ∀ q, q ∉ slice Wlo 0 33 ++ [u5] → s5.basis q = s4.basis q := fun q hq => h5.2.2.2 q (by simpa [optL_some, W4_Toom4_Square.optL_some] using hq)
  have hcs32_5 : AllZero cs32 s5.basis := fun w hw => by
    have hwm := List.mem_of_mem_take hw
    rw [hfr5 w (not_mem_of_nodup_count_two hnd_all (fun x => by have hc := count_slice_le Wlo 0 33 x; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hwm), hcs32_4 w hw]
  have hu5_0 : s4.basis u5 = false := by
    rw [hfr4 u5 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 4 37 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u5 ∈ [u5])),
        hfr3 u5 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 6 39 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u5 ∈ [u5])),
        hfr2 u5 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 10 43 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u5 ∈ [u5])),
        hfr1 u5 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 32 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u5 ∈ [u5]))]
    exact h0_o u5 (by simp [o, F3aOut.wires])
  have hEq5 : regValue W66 s5.basis + 2 ^ 33 * (s5.basis u5).toNat = regValue W66 s4.basis + regValue Q s0.basis := by
    have hu5 : s5.basis u5 = decide (2 ^ 33 ≤ regValue (slice Wlo 0 33) s4.basis + regValue Q s0.basis) := by
      have hc := h5.2.2.1 u5 rfl; rw [hS5, hQ4, optVal_none, Nat.add_zero, hu5_0, Bool.false_xor] at hc; exact hc
    rw [hu5, ← slice_of_slice66_ov Wlo 0 33 (by decide) (by decide)]
    simpa only [Nat.pow_zero, Nat.one_mul] using
      slice_add_carry_step W66 0 33 (regValue Q s0.basis) (by decide) (by omega) hW66_nd hQ_lt33 s4.basis s5.basis
        (fun q hq hqn => hfr5 q (fun hm => by
          simp only [List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | hqeq
          · exact hqn (by rw [slice_of_slice66_ov Wlo 0 33 (by decide) (by decide)]; exact hm)
          · exact not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [hqeq] : q ∈ [u5])))
        (by rw [slice_of_slice66_ov Wlo 0 33 (by decide) (by decide), h5.2.1, hS5, hQ4, optVal_none, Nat.add_zero])
  have hfr15 : ∀ q, q ∉ W66 ++ [u1, u2, u3, u4, u5] → s5.basis q = s0.basis q := fun q hq => by
    have hqsub : ∀ a b, a ≤ b → b ≤ 66 → q ∉ slice Wlo a b := fun a b hab hle hm => hq (List.mem_append_left _ (by
      have h1 : slice Wlo a b = slice W66 a b := (slice_of_slice66_ov Wlo a b hab hle).symm
      rw [h1] at hm; exact mem_of_mem_slice hm))
    rw [hfr5 q (by simp [hqsub 0 33 (by decide) (by decide), show q ≠ u5 from fun h => hq (by subst h; simp)]),
        hfr4 q (by simp [hqsub 4 37 (by decide) (by decide), show q ≠ u4 from fun h => hq (by subst h; simp)]),
        hfr3 q (by simp [hqsub 6 39 (by decide) (by decide), show q ≠ u3 from fun h => hq (by subst h; simp)]),
        hfr2 q (by simp [hqsub 10 43 (by decide) (by decide), show q ≠ u2 from fun h => hq (by subst h; simp)]),
        hfr1 q (by simp [hqsub 32 66 (by decide) (by decide), show q ≠ u1 from fun h => hq (by subst h; simp)])]
  have hu1_s5 : s5.basis u1 = s1.basis u1 := by
    rw [hfr5 u1 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 33 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1])),
        hfr4 u1 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 4 37 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1])),
        hfr3 u1 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 6 39 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1])),
        hfr2 u1 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 10 43 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1]))]
  have hu2_s5 : s5.basis u2 = s2.basis u2 := by
    rw [hfr5 u2 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 33 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u2 ∈ [u2])),
        hfr4 u2 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 4 37 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u2 ∈ [u2])),
        hfr3 u2 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 6 39 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u2 ∈ [u2]))]
  have hu3_s5 : s5.basis u3 = s3.basis u3 := by
    rw [hfr5 u3 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 33 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u3 ∈ [u3])),
        hfr4 u3 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 4 37 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u3 ∈ [u3]))]
  have hu4_s5 : s5.basis u4 = s4.basis u4 :=
    hfr5 u4 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 33 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u4 ∈ [u4]))
  have hneg_s5 : s5.basis neg = false := by
    rw [hfr15 neg (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : neg ∈ [neg])), h0_neg]
  have hu66_s5 : s5.basis u66 = false := by
    rw [hfr15 u66 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u66 ∈ [u66])), h0_o u66 (by simp [o, F3aOut.wires])]
  -- Step 6: pPre
  have h6 := f3a_pPre_run u1 u2 u3 neg u66
    (nodup_of_count_le hnd_all (fun w => by simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega))
    s5 m6 hneg_s5 hu66_s5
  set s6 := run [.CX u1 u66, .X u2, .CCX u2 u3 neg, .X u2, .CX neg u66, .CX u3 u2] m6 s5; clear_value s6
  have hcs32_6 : AllZero cs32 s6.basis := fun w hw => by
    have hwm := List.mem_of_mem_take hw
    rw [h6.2.2.2.2 w (not_mem_of_nodup_count_two hnd_all (fun x => by simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hwm), hcs32_5 w hw]
  -- Step 7: pAddV
  have h7 := addGidneyOpt_spec (v33OptWires u2 u3 u4 u5 neg) (slice Wlo 33 66) cs32 none (some u66)
    (nodup_of_count_le hnd_all (fun w => by have hc1 := count_slice_le Wlo 33 66 w; have hc2 := count_take_le cs33 32 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_nil]; clear * - hc1 hc2; omega))
    (fun a ha => not_mem_of_nodup_count_two hnd_all (fun w => by have hc1 := count_slice_le Wlo 33 66 w; have hc2 := count_take_le cs33 32 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_nil]; clear * - hc1 hc2; omega) (v33OptWires_mem u2 u3 u4 u5 neg a ha))
    (by omega) (by rw [v33OptWires_len, hS6]) (by omega) s6 m7 hcs32_6
  set s7 := run (addGidneyOpt (v33OptWires u2 u3 u4 u5 neg) (slice Wlo 33 66) cs32 none (some u66)) m7 s6; clear_value s7
  have hfr7 : ∀ q, q ∉ slice Wlo 33 66 ++ [u66] → s7.basis q = s6.basis q := fun q hq => h7.2.2.2 q (by simpa [optL_some, W4_Toom4_Square.optL_some] using hq)
  -- Step 8: pPost
  have hu2_s7 : s7.basis u2 = (s5.basis u2 ^^ s5.basis u3) := by
    rw [hfr7 u2 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u2 ∈ [u2])), h6.2.1]
  have hu3_s7 : s7.basis u3 = s5.basis u3 := by
    rw [hfr7 u3 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u3 ∈ [u3])),
        h6.2.2.2.2 u3 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u3 ∈ [u3]))]
  have hneg_s7 : s7.basis neg = ((!s5.basis u2) && s5.basis u3) := by
    rw [hfr7 neg (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : neg ∈ [neg])), h6.2.2.1]
  have h8 := f3a_pPost_run u2 u3 neg
    (nodup_of_count_le hnd_all (fun w => by simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega))
    s7 m8 (by rw [hneg_s7, hu2_s7, hu3_s7]; cases s5.basis u2 <;> cases s5.basis u3 <;> rfl)
  set s8 := run [.CX u3 u2, .measureX neg [] [.Z u3, .CZ u2 u3]] m8 s7; clear_value s8
  have hV_s6 : regValueOpt (v33OptWires u2 u3 u4 u5 neg) s6.basis =
      (s5.basis u5).toNat + 2 ^ 4 * (s5.basis u4).toNat + (s5.basis u3).toNat * (2 ^ 10 - 2 ^ 6) +
      (s5.basis u2 ^^ s5.basis u3).toNat * 2 ^ 10 + ((!s5.basis u2) && s5.basis u3).toNat * (2 ^ 33 - 2 ^ 11) := by
    rw [regValueOpt_v33, h6.2.1, h6.2.2.1,
        h6.2.2.2.2 u5 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u5 ∈ [u5])),
        h6.2.2.2.2 u4 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u4 ∈ [u4])),
        h6.2.2.2.2 u3 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u3 ∈ [u3]))]
  have hW66_s6 : regValue W66 s6.basis = regValue W66 s5.basis :=
    regValue_congr W66 s6.basis s5.basis (fun q hq => h6.2.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))
  have hW66_s8 : regValue W66 s8.basis = regValue W66 s7.basis :=
    regValue_congr W66 s8.basis s7.basis (fun q hq => h8.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))
  set ufix := decide (2 ^ 33 ≤ regValue (slice Wlo 33 66) s6.basis + regValueOpt (v33OptWires u2 u3 u4 u5 neg) s6.basis)
  have hEq6 : regValue W66 s8.basis + 2 ^ 66 * ufix.toNat =
      regValue W66 s5.basis + 2 ^ 33 *
        ((s5.basis u5).toNat + 2 ^ 4 * (s5.basis u4).toNat + (s5.basis u3).toNat * (2 ^ 10 - 2 ^ 6) +
         (s5.basis u2 ^^ s5.basis u3).toNat * 2 ^ 10 + ((!s5.basis u2) && s5.basis u3).toNat * (2 ^ 33 - 2 ^ 11)) := by
    rw [hW66_s8, ← hW66_s6, ← hV_s6]
    have hVlt : regValueOpt (v33OptWires u2 u3 u4 u5 neg) s6.basis < 2 ^ 33 := by
      simpa [v33OptWires_len] using regValueOpt_lt (v33OptWires u2 u3 u4 u5 neg) s6.basis
    have hs := slice_add_carry_step W66 33 66 (regValueOpt (v33OptWires u2 u3 u4 u5 neg) s6.basis)
      (by decide) (by omega) hW66_nd hVlt s6.basis s7.basis
      (fun q hq hqn => hfr7 q (fun hm => by
        simp only [List.mem_append, List.mem_singleton] at hm
        rcases hm with hm | hqeq
        · exact hqn (by rw [slice_of_slice66_ov Wlo 33 66 (by decide) (by decide)]; exact hm)
        · exact not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [hqeq] : q ∈ [u66])))
      (by rw [slice_of_slice66_ov Wlo 33 66 (by decide) (by decide), h7.2.1, hS6, optVal_none, Nat.add_zero])
    rw [slice_of_slice66_ov Wlo 33 66 (by decide) (by decide)] at hs; exact hs
  have hu66_s8 : s8.basis u66 = (s5.basis u1 ^^ ((!s5.basis u2) && s5.basis u3) ^^ ufix) := by
    rw [h8.2.2.2 u66 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u66 ∈ [u66])),
        h7.2.2.1 u66 rfl, h6.2.2.2.1, hS6, optVal_none, Nat.add_zero]
  have hMain : regValue Wlo s0.basis % 2 ^ 66 + secpC * regValue Q s0.basis =
      regValue W66 s8.basis + 2 ^ 66 * (s8.basis u66).toNat := by
    have hW0_eq : regValue Wlo s0.basis % 2 ^ 66 = regValue W66 s0.basis := by rw [regValue_slice_eq]; simp
    rw [hW0_eq, hu66_s8]
    rw [← hu1_s5] at hEq1; rw [← hu2_s5] at hEq2; rw [← hu3_s5] at hEq3; rw [← hu4_s5] at hEq4
    exact addV33_arith_le2 (regValue W66 s0.basis) (regValue Q s0.basis)
      (regValue W66 s1.basis) (regValue W66 s2.basis) (regValue W66 s3.basis)
      (regValue W66 s4.basis) (regValue W66 s5.basis) (regValue W66 s8.basis)
      (s5.basis u1) (s5.basis u2) (s5.basis u3) (s5.basis u4) (s5.basis u5) ufix
      (by simpa [hW66_len] using regValue_lt W66 s0.basis) hQle
      (by simpa [hW66_len] using regValue_lt W66 s8.basis) hEq1 hEq2 hEq3 hEq4 hEq5 hEq6
  have hfr_all : ∀ q, q ∉ W66 ++ o.wires → s8.basis q = s0.basis q := fun q hq => by
    by_cases hqn : q = neg
    · subst hqn; rw [h8.2.2.1, h0_neg]
    · have hq2 : q ≠ u2 := fun h => hq (by subst h; simp [o, F3aOut.wires])
      have hq66 : q ≠ u66 := fun h => hq (by subst h; simp [o, F3aOut.wires])
      have hq33 : q ∉ slice Wlo 33 66 := fun hm => hq (List.mem_append_left _ (by rw [← slice_of_slice66_ov Wlo 33 66 (by decide) (by decide)] at hm; exact mem_of_mem_slice hm))
      rw [h8.2.2.2 q (by simp [hq2, hqn]), hfr7 q (by simp [hq33, hq66]), h6.2.2.2.2 q (by simp [hq2, hqn, hq66]),
          hfr15 q (fun hm => hq (by simp only [o, F3aOut.wires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with hm | rfl | rfl | rfl | rfl | rfl <;> simp [*]))]
  have hp27_0 : AllZero p27 s8.basis := fun w hw => by
    rw [hfr_all w (not_mem_of_nodup_count_two hnd_p27 (fun q => by have hc := count_slice_le Wlo 0 66 q; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hw)]
    exact hpool w (hperm_all.subset (List.mem_append_right _ hw))
  have hbHi_s8 : s8.basis bHi = false := by
    have hnb : bHi ∉ slice Wlo 33 66 ++ [u66] := not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : bHi ∈ [bHi])
    rw [h8.2.2.2 bHi (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : bHi ∈ [bHi])),
        hfr7 bHi hnb,
        h6.2.2.2.2 bHi (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : bHi ∈ [bHi])),
        hfr15 bHi (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : bHi ∈ [bHi])),
        h0_o bHi (by simp [o, F3aOut.wires])]
  refine ⟨hp27_len, hperm_all, by rw [h8.1, h7.1, h6.1, h5.1, h4.1, h3.1, h2.1, h1.1],
    hp27_0, hfr_all, hbHi_s8, hMain, ?_⟩
  -- Reverse: F3aRevReady (identical to `foldF3a_spec`, independent of `hQle`)
  intro pRev sR0 mR hpermR hzR0 hbHiR0 hagr
  unfold foldF3aRev; dsimp (config := { etaStruct := .none }) only
  have hpRev_len : 40 ≤ pRev.length := by rw [hpermR.length_eq]; exact hp27_len
  have hra1 := alloc_perm 33 pRev (by omega)
  rcases hr1 : alloc 33 pRev with ⟨cs33R, p10R⟩
  rw [hr1] at hra1; dsimp (config := { etaStruct := .none }) only at hra1 ⊢; clear hr1
  set cs32R := cs33R.take 32
  have hcs32R_len : cs32R.length = 32 := by simp [cs32R, hra1.1]
  have hra2 := alloc1_perm p10R (by have := hra1.2.1; omega)
  rcases hr2 : alloc1 p10R with ⟨negR, p11R⟩
  rw [hr2] at hra2; dsimp (config := { etaStruct := .none }) only at hra2 ⊢; clear hr2
  set p12R := release [u1, u2, u3, u4, u5, bHi, u66] (release cs33R (release1 negR p11R))
  have hp12R_perm : List.Perm p12R pool := by
    have h0 : List.Perm (release cs33R (release1 negR p11R)) pRev :=
      ((release_perm cs33R _).2.trans (((release1_perm negR p11R).2.trans hra2.2).append_left cs33R)).trans hra1.2.2
    exact ((release_perm o.wires _).2.trans (h0.append_left o.wires)).trans ((hpermR.append_left o.wires).trans hperm_all)
  have hnd_rAll : (Wlo ++ Q ++ o.wires ++ cs33R ++ [negR] ++ p11R).Nodup := by
    have h0 : List.Perm (cs33R ++ [negR] ++ p11R) p27 := by
      have ha : List.Perm (cs33R ++ (negR :: p11R)) pRev := (hra2.2.append_left cs33R).trans hra1.2.2
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using ha.trans hpermR
    simpa only [List.append_assoc] using (h0.append_left (Wlo ++ Q ++ o.wires)).nodup_iff.mpr hnd_p27
  obtain ⟨mR1, mR2, mR3, mR4, mR5, mR6, mR7, mR8, hrunR⟩ := run_append8_ov
    [.X u2, .CCX u2 u3 negR, .X u2, .CX u3 u2]
    (subGidneyOpt (v33OptWires u2 u3 u4 u5 negR) (slice Wlo 33 66) cs32R none (some u66))
    [.CX u3 u2, .CX negR u66, .CX u1 u66, .measureX negR [] [.Z u3, .CZ u2 u3]]
    (subGidneyCout0T Q (slice Wlo 0 33) cs32R none u5)
    (subGidneyCout0T Q (slice Wlo 4 37) cs32R none u4)
    (addGidneyCout0T Q (slice Wlo 6 39) cs32R none u3)
    (subGidneyCout0T Q (slice Wlo 10 43) cs32R none u2)
    (subGidneyCout0T Q (slice Wlo 32 66) cs33R none u1) mR sR0
  rw [hrunR]
  have hnegR_0 : sR0.basis negR = false := hzR0 negR (hra1.2.2.subset (List.mem_append_right _ (hra2.2.subset (by simp))))
  have hcs33R_0 : AllZero cs33R sR0.basis := fun w hw => hzR0 w (hra1.2.2.subset (List.mem_append_left _ hw))
  have hcs32R_0 : AllZero cs32R sR0.basis := fun w hw => hcs33R_0 w (List.mem_of_mem_take hw)
  have hu_s8 : ∀ x ∈ ([u1, u2, u3, u4, u5] : List Wire), s8.basis x = s5.basis x := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h
    · rw [h, h8.2.2.2 u1 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u1 ∈ [u1])),
          hfr7 u1 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1])),
          h6.2.2.2.2 u1 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u1 ∈ [u1]))]
    · rw [h, h8.2.1, hu2_s7, hu3_s7, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [h, h8.2.2.2 u3 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u3 ∈ [u3])), hu3_s7]
    · rw [h, h8.2.2.2 u4 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u4 ∈ [u4])),
          hfr7 u4 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u4 ∈ [u4])),
          h6.2.2.2.2 u4 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u4 ∈ [u4]))]
    · rw [h, h8.2.2.2 u5 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u5 ∈ [u5])),
          hfr7 u5 (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u5 ∈ [u5])),
          h6.2.2.2.2 u5 (not_mem_of_nodup_count_two hnd_all (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u5 ∈ [u5]))]
  have hu_R0 : ∀ x ∈ ([u1, u2, u3, u4, u5] : List Wire), sR0.basis x = s5.basis x := fun x hx =>
    (hagr x (by simp only [o, F3aOut.keptCore, List.mem_append]; left; right; exact hx)).trans (hu_s8 x hx)
  have hQ_R0 : regValue Q sR0.basis = regValue Q s0.basis := by
    rw [regValue_congr Q sR0.basis s8.basis (fun q hq => hagr q (by simp [hq])),
        regValue_congr Q s8.basis s0.basis (fun q hq => hfr_all q (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))]
  -- R1..R8
  have hR1 := f3a_pPreR_run u2 u3 negR (nodup_of_count_le hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)) sR0 mR1 hnegR_0
  set sR1 := run [.X u2, .CCX u2 u3 negR, .X u2, .CX u3 u2] mR1 sR0; clear_value sR1
  have hcs32R_1 : AllZero cs32R sR1.basis := fun w hw => by
    have hwm := List.mem_of_mem_take hw
    rw [hR1.2.2.2 w (not_mem_of_nodup_count_two hnd_rAll (fun x => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hwm), hcs33R_0 w hwm]
  have hR2 := subGidneyOpt_spec (v33OptWires u2 u3 u4 u5 negR) (slice Wlo 33 66) cs32R none (some u66)
    (nodup_of_count_le hnd_rAll (fun w => by have hc1 := count_slice_le Wlo 33 66 w; have hc2 := count_take_le cs33R 32 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_nil]; clear * - hc1 hc2; omega))
    (fun a ha => not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc1 := count_slice_le Wlo 33 66 w; have hc2 := count_take_le cs33R 32 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_nil]; clear * - hc1 hc2; omega) (v33OptWires_mem u2 u3 u4 u5 negR a ha))
    (by omega) (by rw [v33OptWires_len, hS6]) (by omega) sR1 mR2 hcs32R_1
  set sR2 := run (subGidneyOpt (v33OptWires u2 u3 u4 u5 negR) (slice Wlo 33 66) cs32R none (some u66)) mR2 sR1; clear_value sR2
  have hfrR2 : ∀ q, q ∉ slice Wlo 33 66 ++ [u66] → sR2.basis q = sR1.basis q := fun q hq => hR2.2.2.2 q (by simpa [optL_some, W4_Toom4_Square.optL_some] using hq)
  have hVR1_eq : regValueOpt (v33OptWires u2 u3 u4 u5 negR) sR1.basis = regValueOpt (v33OptWires u2 u3 u4 u5 neg) s6.basis := by
    rw [regValueOpt_v33, hV_s6, hR1.2.1, hR1.2.2.1,
        hR1.2.2.2 u5 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u5 ∈ [u5])),
        hR1.2.2.2 u4 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u4 ∈ [u4])),
        hR1.2.2.2 u3 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u3 ∈ [u3])),
        hu_R0 u5 (by simp), hu_R0 u4 (by simp), hu_R0 u3 (by simp), hu_R0 u2 (by simp)]
  have hW33_R1 : regValue (slice Wlo 33 66) sR1.basis =
      (regValue (slice Wlo 33 66) s6.basis + regValueOpt (v33OptWires u2 u3 u4 u5 neg) s6.basis) % 2 ^ 33 := by
    have hagr33 : regValue (slice Wlo 33 66) sR1.basis = regValue (slice Wlo 33 66) s7.basis :=
      regValue_congr (slice Wlo 33 66) sR1.basis s7.basis (fun q hq => by
        have hq66 : q ∈ W66 := by rw [← slice_of_slice66_ov Wlo 33 66 (by decide) (by decide)] at hq; exact mem_of_mem_slice hq
        rw [hR1.2.2.2 q (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq66),
            hagr q (by simp only [List.mem_append]; left; left; left; exact hq66),
            h8.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq66)])
    rw [hagr33, h7.2.1, hS6, optVal_none, Nat.add_zero]
  have hundoV := add_sub_undo_mod'_ov (M := 2 ^ 33) (by rw [← hS6]; exact regValue_lt (slice Wlo 33 66) s6.basis)
    (by rw [← v33OptWires_len u2 u3 u4 u5 neg]; exact regValueOpt_lt (v33OptWires u2 u3 u4 u5 neg) s6.basis)
  have hW33_R2 : regValue (slice Wlo 33 66) sR2.basis = regValue (slice Wlo 33 66) s5.basis := by
    rw [hR2.2.1, hS6, hW33_R1, hVR1_eq, optVal_none, Nat.add_zero, hundoV.1]
    exact regValue_congr (slice Wlo 33 66) s6.basis s5.basis (fun q hq => h6.2.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))
  have hu66_R2 : sR2.basis u66 = (sR2.basis u1 ^^ sR2.basis negR) := by
    have hu66R1 : sR1.basis u66 = (s5.basis u1 ^^ ((!s5.basis u2) && s5.basis u3) ^^ ufix) := by
      rw [hR1.2.2.2 u66 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u66 ∈ [u66])),
          hagr u66 (by simp only [o, List.mem_append, List.mem_singleton, or_true]), hu66_s8]
    have hu1R2 : sR2.basis u1 = s5.basis u1 := by
      rw [hfrR2 u1 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1])),
          hR1.2.2.2 u1 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u1 ∈ [u1])), hu_R0 u1 (by simp)]
    have hnegR2 : sR2.basis negR = ((!s5.basis u2) && s5.basis u3) := by
      rw [hfrR2 negR (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : negR ∈ [negR])),
          hR1.2.2.1, hu_R0 u2 (by simp), hu_R0 u3 (by simp)]
    rw [hR2.2.2.1 u66 rfl, hu66R1, hW33_R1, hVR1_eq, optVal_none, Nat.add_zero, hundoV.2]
    dsimp only [ufix]; rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, hu1R2, hnegR2]
  have hu2_R2 : sR2.basis u2 = (s5.basis u2 ^^ s5.basis u3) := by
    rw [hfrR2 u2 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u2 ∈ [u2])),
        hR1.2.1, hu_R0 u2 (by simp), hu_R0 u3 (by simp)]
  have hu3_R2 : sR2.basis u3 = s5.basis u3 := by
    rw [hfrR2 u3 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u3 ∈ [u3])),
        hR1.2.2.2 u3 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u3 ∈ [u3])), hu_R0 u3 (by simp)]
  have hnegR_R2 : sR2.basis negR = ((!s5.basis u2) && s5.basis u3) := by
    rw [hfrR2 negR (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : negR ∈ [negR])),
        hR1.2.2.1, hu_R0 u2 (by simp), hu_R0 u3 (by simp)]
  have hR3 := f3a_pPostR_run u1 u2 u3 negR u66 (nodup_of_count_le hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega))
    sR2 mR3 (by rw [hnegR_R2, hu2_R2, hu3_R2]; cases s5.basis u2 <;> cases s5.basis u3 <;> rfl) hu66_R2
  set sR3 := run [.CX u3 u2, .CX negR u66, .CX u1 u66, .measureX negR [] [.Z u3, .CZ u2 u3]] mR3 sR2; clear_value sR3
  have hW66_R3 : ∀ q ∈ W66, sR3.basis q = s5.basis q := fun q hq => by
    rw [hR3.2.2.2.2 q (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq)]
    have hsp : W66 = slice Wlo 0 33 ++ slice Wlo 33 66 := slice_append_split Wlo 0 33 66 (by decide) (by decide)
    rw [hsp, List.mem_append] at hq
    rcases hq with hq | hq
    · have hq66 : q ∈ W66 := by rw [hsp]; exact List.mem_append_left _ hq
      have hq_not33 : q ∉ slice Wlo 33 66 ++ [u66] := not_mem_of_nodup_count_two hnd_all (fun w => by
        have hc := count_slice_le Wlo 0 66 w
        have hsp' : (slice Wlo 0 66).count w = (slice Wlo 0 33).count w + (slice Wlo 33 66).count w := by rw [← List.count_append, ← hsp]
        simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc hsp'; omega) hq
      rw [hfrR2 q hq_not33, hR1.2.2.2 q (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq66),
          hagr q (by simp only [List.mem_append]; left; left; left; exact hq66),
          h8.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq66),
          hfr7 q hq_not33, h6.2.2.2.2 q (not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq66)]
    · exact (regValue_eq_iff (slice Wlo 33 66) sR2.basis s5.basis).mp hW33_R2 q hq
  have hQ_R3 : regValue Q sR3.basis = regValue Q s0.basis := by
    rw [regValue_congr Q sR3.basis sR0.basis (fun q hq => by
      rw [hR3.2.2.2.2 q (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hq),
          hfrR2 q (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq),
          hR1.2.2.2 q (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hq)]), hQ_R0]
  have hcs33R_3 : AllZero cs33R sR3.basis := fun w hw => by
    rw [hR3.2.2.2.2 w (not_mem_of_nodup_count_two hnd_rAll (fun x => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hw),
        hfrR2 w (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 33 66 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hw),
        hR1.2.2.2 w (not_mem_of_nodup_count_two hnd_rAll (fun x => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hw), hcs33R_0 w hw]
  have hcs32R_3 : AllZero cs32R sR3.basis := fun w hw => hcs33R_3 w (List.mem_of_mem_take hw)
  have hu_R3 : ∀ x ∈ ([u1, u2, u3, u4, u5] : List Wire), sR3.basis x = s5.basis x := fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h | h
    · rw [h, hR3.2.2.2.2 u1 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u1 ∈ [u1])),
          hfrR2 u1 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1])),
          hR1.2.2.2 u1 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u1 ∈ [u1])), hu_R0 u1 (by simp)]
    · rw [h, hR3.2.1, hu2_R2, hu3_R2, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
    · rw [h, hR3.2.2.2.2 u3 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u3 ∈ [u3])), hu3_R2]
    · rw [h, hR3.2.2.2.2 u4 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u4 ∈ [u4])),
          hfrR2 u4 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u4 ∈ [u4])),
          hR1.2.2.2 u4 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u4 ∈ [u4])), hu_R0 u4 (by simp)]
    · rw [h, hR3.2.2.2.2 u5 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u5 ∈ [u5])),
          hfrR2 u5 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 33 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u5 ∈ [u5])),
          hR1.2.2.2 u5 (not_mem_of_nodup_count_two hnd_rAll (fun w => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : u5 ∈ [u5])), hu_R0 u5 (by simp)]
  -- R4: pu5R
  have hu5_R3_cond : sR3.basis u5 = decide (regValue (slice Wlo 0 33) sR3.basis < regValue Q sR3.basis + optVal none sR3.basis) := by
    have hundo := add_sub_undo_mod (by simpa [hS5] using regValue_lt (slice Wlo 0 33) s4.basis) hQ_lt33
    have hc5 := h5.2.2.1 u5 rfl; rw [hS5, hQ4, optVal_none, Nat.add_zero, hu5_0, Bool.false_xor] at hc5
    rw [hu_R3 u5 (by simp), hc5, hQ_R3, regValue_congr (slice Wlo 0 33) sR3.basis s5.basis (fun x hx => hW66_R3 x (by rw [← slice_of_slice66_ov Wlo 0 33 (by decide) (by decide)] at hx; exact mem_of_mem_slice hx)),
        h5.2.1, hS5, hQ4, optVal_none, Nat.add_zero, optVal_none, Nat.add_zero, hundo.2]
  have hR4 := subGidneyCout0T_spec Q (slice Wlo 0 33) cs32R none u5
    (nodup_of_count_le hnd_rAll (fun w => by have hc1 := count_slice_le Wlo 0 33 w; have hc2 := count_take_le cs33R 32 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, W4_Toom4_Square.optL_none, List.count_nil]; clear * - hc1 hc2; omega))
    (by omega) (by omega) (by omega) sR3 mR4 hcs32R_3 hu5_R3_cond
  set sR4 := run (subGidneyCout0T Q (slice Wlo 0 33) cs32R none u5) mR4 sR3; clear_value sR4
  have hfrR4 : ∀ q, q ∉ slice Wlo 0 33 ++ [u5] → sR4.basis q = sR3.basis q := hR4.2.2.2
  have hW66_R4 : ∀ q ∈ W66, sR4.basis q = s4.basis q := fun q hq => by
    by_cases hqsl : q ∈ slice Wlo 0 33
    · have hundo := add_sub_undo_mod'_ov (by simpa [hS5] using regValue_lt (slice Wlo 0 33) s4.basis) hQ_lt33
      have hv : regValue (slice Wlo 0 33) sR4.basis = regValue (slice Wlo 0 33) s4.basis := by
        rw [hR4.2.1, hS5, hQ_R3, regValue_congr (slice Wlo 0 33) sR3.basis s5.basis (fun x hx => hW66_R3 x (by rw [← slice_of_slice66_ov Wlo 0 33 (by decide) (by decide)] at hx; exact mem_of_mem_slice hx)),
            h5.2.1, hS5, hQ4, optVal_none, Nat.add_zero, optVal_none, Nat.add_zero]; exact hundo.1
      exact (regValue_eq_iff (slice Wlo 0 33) sR4.basis s4.basis).mp hv q hqsl
    · have hqnu5 : q ≠ u5 := fun h => not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [h] : q ∈ [u5])
      rw [hfrR4 q (by simp [hqsl, hqnu5]), hW66_R3 q hq, hfr5 q (by simp [hqsl, hqnu5])]
  have hu5_R4 : sR4.basis u5 = false := hR4.2.2.1
  -- R5: pu4R
  have hQ_R4 : regValue Q sR4.basis = regValue Q s0.basis := (regValue_congr Q sR4.basis sR3.basis (fun q hq => hfrR4 q (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 0 33 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))).trans hQ_R3
  have hcs33R_4 : AllZero cs33R sR4.basis := fun w hw => by rw [hfrR4 w (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 0 33 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hw), hcs33R_3 w hw]
  have hu4_R4_cond : sR4.basis u4 = decide (regValue (slice Wlo 4 37) sR4.basis < regValue Q sR4.basis + optVal none sR4.basis) := by
    have hundo := add_sub_undo_mod (by simpa [hS4] using regValue_lt (slice Wlo 4 37) s3.basis) hQ_lt33
    have hc4 := h4.2.2.1 u4 rfl; rw [hS4, hQ3, optVal_none, Nat.add_zero, hu4_0, Bool.false_xor] at hc4
    have hu4R4 : sR4.basis u4 = s4.basis u4 := by
      rw [hfrR4 u4 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 0 33 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u4 ∈ [u4])), hu_R3 u4 (by simp), hu4_s5]
    rw [hu4R4, hc4, hQ_R4, regValue_congr (slice Wlo 4 37) sR4.basis s4.basis (fun x hx => hW66_R4 x (by rw [← slice_of_slice66_ov Wlo 4 37 (by decide) (by decide)] at hx; exact mem_of_mem_slice hx)),
        h4.2.1, hS4, hQ3, optVal_none, Nat.add_zero, optVal_none, Nat.add_zero, hundo.2]
  have hR5 := subGidneyCout0T_spec Q (slice Wlo 4 37) cs32R none u4
    (nodup_of_count_le hnd_rAll (fun w => by have hc1 := count_slice_le Wlo 4 37 w; have hc2 := count_take_le cs33R 32 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, W4_Toom4_Square.optL_none, List.count_nil]; clear * - hc1 hc2; omega))
    (by omega) (by omega) (by omega) sR4 mR5 (fun w hw => hcs33R_4 w (List.mem_of_mem_take hw)) hu4_R4_cond
  set sR5 := run (subGidneyCout0T Q (slice Wlo 4 37) cs32R none u4) mR5 sR4; clear_value sR5
  have hfrR5 : ∀ q, q ∉ slice Wlo 4 37 ++ [u4] → sR5.basis q = sR4.basis q := hR5.2.2.2
  have hW66_R5 : ∀ q ∈ W66, sR5.basis q = s3.basis q := fun q hq => by
    by_cases hqsl : q ∈ slice Wlo 4 37
    · have hundo := add_sub_undo_mod'_ov (by simpa [hS4] using regValue_lt (slice Wlo 4 37) s3.basis) hQ_lt33
      have hv : regValue (slice Wlo 4 37) sR5.basis = regValue (slice Wlo 4 37) s3.basis := by
        rw [hR5.2.1, hS4, hQ_R4, regValue_congr (slice Wlo 4 37) sR4.basis s4.basis (fun x hx => hW66_R4 x (by rw [← slice_of_slice66_ov Wlo 4 37 (by decide) (by decide)] at hx; exact mem_of_mem_slice hx)),
            h4.2.1, hS4, hQ3, optVal_none, Nat.add_zero, optVal_none, Nat.add_zero]; exact hundo.1
      exact (regValue_eq_iff (slice Wlo 4 37) sR5.basis s3.basis).mp hv q hqsl
    · have hqnu4 : q ≠ u4 := fun h => not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [h] : q ∈ [u4])
      rw [hfrR5 q (by simp [hqsl, hqnu4]), hW66_R4 q hq, hfr4 q (by simp [hqsl, hqnu4])]
  have hu4_R5 : sR5.basis u4 = false := hR5.2.2.1
  -- R6: pu3R
  have hQ_R5 : regValue Q sR5.basis = regValue Q s0.basis := (regValue_congr Q sR5.basis sR4.basis (fun q hq => hfrR5 q (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 4 37 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))).trans hQ_R4
  have hcs33R_5 : AllZero cs33R sR5.basis := fun w hw => by rw [hfrR5 w (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 4 37 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hw), hcs33R_4 w hw]
  have hu3_R5_cond : sR5.basis u3 = decide (2 ^ (slice Wlo 6 39).length ≤ regValue (slice Wlo 6 39) sR5.basis + regValue Q sR5.basis + optVal none sR5.basis) := by
    have hundo := sub_gidney_undo_ov (by simpa [hS3] using regValue_lt (slice Wlo 6 39) s2.basis) hQ_lt33
    have hc3 := h3.2.2.1 u3 rfl; rw [hQ2, optVal_none, Nat.add_zero, hu3_0, Bool.false_xor] at hc3
    have hu3R5 : sR5.basis u3 = s3.basis u3 := by
      rw [hfrR5 u3 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 4 37 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u3 ∈ [u3])),
          hfrR4 u3 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 0 33 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u3 ∈ [u3])), hu_R3 u3 (by simp), hu3_s5]
    rw [hu3R5, hc3, hS3, hQ_R5, regValue_congr (slice Wlo 6 39) sR5.basis s3.basis (fun x hx => hW66_R5 x (by rw [← slice_of_slice66_ov Wlo 6 39 (by decide) (by decide)] at hx; exact mem_of_mem_slice hx)),
        h3.2.1, hS3, hQ2, optVal_none, Nat.add_zero, optVal_none, Nat.add_zero, hundo.2]
  have hR6 := addGidneyCout0T_spec Q (slice Wlo 6 39) cs32R none u3
    (nodup_of_count_le hnd_rAll (fun w => by have hc1 := count_slice_le Wlo 6 39 w; have hc2 := count_take_le cs33R 32 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, W4_Toom4_Square.optL_none, List.count_nil]; clear * - hc1 hc2; omega))
    (by omega) (by omega) (by omega) sR5 mR6 (fun w hw => hcs33R_5 w (List.mem_of_mem_take hw)) hu3_R5_cond
  set sR6 := run (addGidneyCout0T Q (slice Wlo 6 39) cs32R none u3) mR6 sR5; clear_value sR6
  have hfrR6 : ∀ q, q ∉ slice Wlo 6 39 ++ [u3] → sR6.basis q = sR5.basis q := hR6.2.2.2
  have hW66_R6 : ∀ q ∈ W66, sR6.basis q = s2.basis q := fun q hq => by
    by_cases hqsl : q ∈ slice Wlo 6 39
    · have hundo := sub_gidney_undo_ov (by simpa [hS3] using regValue_lt (slice Wlo 6 39) s2.basis) hQ_lt33
      have hv : regValue (slice Wlo 6 39) sR6.basis = regValue (slice Wlo 6 39) s2.basis := by
        rw [hR6.2.1, hS3, hQ_R5, regValue_congr (slice Wlo 6 39) sR5.basis s3.basis (fun x hx => hW66_R5 x (by rw [← slice_of_slice66_ov Wlo 6 39 (by decide) (by decide)] at hx; exact mem_of_mem_slice hx)),
            h3.2.1, hS3, hQ2, optVal_none, Nat.add_zero, optVal_none, Nat.add_zero]; exact hundo.1
      exact (regValue_eq_iff (slice Wlo 6 39) sR6.basis s2.basis).mp hv q hqsl
    · have hqnu3 : q ≠ u3 := fun h => not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [h] : q ∈ [u3])
      rw [hfrR6 q (by simp [hqsl, hqnu3]), hW66_R5 q hq, hfr3 q (by simp [hqsl, hqnu3])]
  have hu3_R6 : sR6.basis u3 = false := hR6.2.2.1
  -- R7: pu2R
  have hQ_R6 : regValue Q sR6.basis = regValue Q s0.basis := (regValue_congr Q sR6.basis sR5.basis (fun q hq => hfrR6 q (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 6 39 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))).trans hQ_R5
  have hcs33R_6 : AllZero cs33R sR6.basis := fun w hw => by rw [hfrR6 w (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 6 39 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hw), hcs33R_5 w hw]
  have hu2_R6_cond : sR6.basis u2 = decide (regValue (slice Wlo 10 43) sR6.basis < regValue Q sR6.basis + optVal none sR6.basis) := by
    have hundo := add_sub_undo_mod (by simpa [hS2] using regValue_lt (slice Wlo 10 43) s1.basis) hQ_lt33
    have hc2 := h2.2.2.1 u2 rfl; rw [hS2, hQ1, optVal_none, Nat.add_zero, hu2_0, Bool.false_xor] at hc2
    have hu2R6 : sR6.basis u2 = s2.basis u2 := by
      rw [hfrR6 u2 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 6 39 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u2 ∈ [u2])),
          hfrR5 u2 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 4 37 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u2 ∈ [u2])),
          hfrR4 u2 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 0 33 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u2 ∈ [u2])),
          hu_R3 u2 (by simp), hu2_s5]
    rw [hu2R6, hc2, hQ_R6, regValue_congr (slice Wlo 10 43) sR6.basis s2.basis (fun x hx => hW66_R6 x (by rw [← slice_of_slice66_ov Wlo 10 43 (by decide) (by decide)] at hx; exact mem_of_mem_slice hx)),
        h2.2.1, hS2, hQ1, optVal_none, Nat.add_zero, optVal_none, Nat.add_zero, hundo.2]
  have hR7 := subGidneyCout0T_spec Q (slice Wlo 10 43) cs32R none u2
    (nodup_of_count_le hnd_rAll (fun w => by have hc1 := count_slice_le Wlo 10 43 w; have hc2 := count_take_le cs33R 32 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, W4_Toom4_Square.optL_none, List.count_nil]; clear * - hc1 hc2; omega))
    (by omega) (by omega) (by omega) sR6 mR7 (fun w hw => hcs33R_6 w (List.mem_of_mem_take hw)) hu2_R6_cond
  set sR7 := run (subGidneyCout0T Q (slice Wlo 10 43) cs32R none u2) mR7 sR6; clear_value sR7
  have hfrR7 : ∀ q, q ∉ slice Wlo 10 43 ++ [u2] → sR7.basis q = sR6.basis q := hR7.2.2.2
  have hW66_R7 : ∀ q ∈ W66, sR7.basis q = s1.basis q := fun q hq => by
    by_cases hqsl : q ∈ slice Wlo 10 43
    · have hundo := add_sub_undo_mod'_ov (by simpa [hS2] using regValue_lt (slice Wlo 10 43) s1.basis) hQ_lt33
      have hv : regValue (slice Wlo 10 43) sR7.basis = regValue (slice Wlo 10 43) s1.basis := by
        rw [hR7.2.1, hS2, hQ_R6, regValue_congr (slice Wlo 10 43) sR6.basis s2.basis (fun x hx => hW66_R6 x (by rw [← slice_of_slice66_ov Wlo 10 43 (by decide) (by decide)] at hx; exact mem_of_mem_slice hx)),
            h2.2.1, hS2, hQ1, optVal_none, Nat.add_zero, optVal_none, Nat.add_zero]; exact hundo.1
      exact (regValue_eq_iff (slice Wlo 10 43) sR7.basis s1.basis).mp hv q hqsl
    · have hqnu2 : q ≠ u2 := fun h => not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [h] : q ∈ [u2])
      rw [hfrR7 q (by simp [hqsl, hqnu2]), hW66_R6 q hq, hfr2 q (by simp [hqsl, hqnu2])]
  have hu2_R7 : sR7.basis u2 = false := hR7.2.2.1
  -- R8: pu1R
  have hQ_R7 : regValue Q sR7.basis = regValue Q s0.basis := (regValue_congr Q sR7.basis sR6.basis (fun q hq => hfrR7 q (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 10 43 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq))).trans hQ_R6
  have hcs33R_7 : AllZero cs33R sR7.basis := fun w hw => by rw [hfrR7 w (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 10 43 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hw), hcs33R_6 w hw]
  have hu1_R7_cond : sR7.basis u1 = decide (regValue (slice Wlo 32 66) sR7.basis < regValue Q sR7.basis + optVal none sR7.basis) := by
    have hundo := add_sub_undo_mod (by simpa [hS1] using regValue_lt (slice Wlo 32 66) s0.basis) hQ_lt34
    have hc1 := h1.2.2.1 u1 rfl; rw [hS1, optVal_none, Nat.add_zero, h0_o u1 (by simp [o, F3aOut.wires]), Bool.false_xor] at hc1
    have hu1R7 : sR7.basis u1 = s1.basis u1 := by
      rw [hfrR7 u1 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 10 43 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1])),
          hfrR6 u1 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 6 39 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1])),
          hfrR5 u1 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 4 37 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1])),
          hfrR4 u1 (not_mem_of_nodup_count_two hnd_rAll (fun w => by have hc := count_slice_le Wlo 0 33 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u1 ∈ [u1])),
          hu_R3 u1 (by simp), hu1_s5]
    rw [hu1R7, hc1, hQ_R7, regValue_congr (slice Wlo 32 66) sR7.basis s1.basis (fun x hx => hW66_R7 x (by rw [← slice_of_slice66_ov Wlo 32 66 (by decide) (by decide)] at hx; exact mem_of_mem_slice hx)),
        h1.2.1, hS1, optVal_none, Nat.add_zero, optVal_none, Nat.add_zero, hundo.2]
  have hR8 := subGidneyCout0T_spec Q (slice Wlo 32 66) cs33R none u1
    (nodup_of_count_le hnd_rAll (fun w => by have hc := count_slice_le Wlo 32 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, optL_none, W4_Toom4_Square.optL_none, List.count_nil]; clear * - hc; omega))
    (by omega) (by omega) (by rw [hS1, hra1.1]) sR7 mR8 hcs33R_7 hu1_R7_cond
  set sR8 := run (subGidneyCout0T Q (slice Wlo 32 66) cs33R none u1) mR8 sR7; clear_value sR8
  have hfrR8 : ∀ q, q ∉ slice Wlo 32 66 ++ [u1] → sR8.basis q = sR7.basis q := hR8.2.2.2
  have hW66_R8 : ∀ q ∈ W66, sR8.basis q = s0.basis q := fun q hq => by
    by_cases hqsl : q ∈ slice Wlo 32 66
    · have hundo := add_sub_undo_mod'_ov (by simpa [hS1] using regValue_lt (slice Wlo 32 66) s0.basis) hQ_lt34
      have hv : regValue (slice Wlo 32 66) sR8.basis = regValue (slice Wlo 32 66) s0.basis := by
        rw [hR8.2.1, hS1, hQ_R7, regValue_congr (slice Wlo 32 66) sR7.basis s1.basis (fun x hx => hW66_R7 x (by rw [← slice_of_slice66_ov Wlo 32 66 (by decide) (by decide)] at hx; exact mem_of_mem_slice hx)),
            h1.2.1, hS1, optVal_none, Nat.add_zero, optVal_none, Nat.add_zero]; exact hundo.1
      exact (regValue_eq_iff (slice Wlo 32 66) sR8.basis s0.basis).mp hv q hqsl
    · have hqnu1 : q ≠ u1 := fun h => not_mem_of_nodup_count_two hnd_all (fun w => by have hc := count_slice_le Wlo 0 66 w; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hq (by simp [h] : q ∈ [u1])
      rw [hfrR8 q (by simp [hqsl, hqnu1]), hW66_R7 q hq, hfr1 q (by simp [hqsl, hqnu1])]
  have hu1_R8 : sR8.basis u1 = false := hR8.2.2.1
  have hfrR_all : ∀ q, q ∉ W66 ++ o.wires → sR8.basis q = sR0.basis q := fun q hq => by
    have hqsub : ∀ a b, a ≤ b → b ≤ 66 → q ∉ slice Wlo a b := fun a b hab hle hm => hq (List.mem_append_left _ (by rw [← slice_of_slice66_ov Wlo a b hab hle] at hm; exact mem_of_mem_slice hm))
    have hq1 : q ≠ u1 := fun h => hq (by subst h; simp [o, F3aOut.wires])
    have hq2 : q ≠ u2 := fun h => hq (by subst h; simp [o, F3aOut.wires])
    have hq3 : q ≠ u3 := fun h => hq (by subst h; simp [o, F3aOut.wires])
    have hq4 : q ≠ u4 := fun h => hq (by subst h; simp [o, F3aOut.wires])
    have hq5 : q ≠ u5 := fun h => hq (by subst h; simp [o, F3aOut.wires])
    have hq66 : q ≠ u66 := fun h => hq (by subst h; simp [o, F3aOut.wires])
    rw [hfrR8 q (by simp [hqsub 32 66 (by decide) (by decide), hq1]),
        hfrR7 q (by simp [hqsub 10 43 (by decide) (by decide), hq2]),
        hfrR6 q (by simp [hqsub 6 39 (by decide) (by decide), hq3]),
        hfrR5 q (by simp [hqsub 4 37 (by decide) (by decide), hq4]),
        hfrR4 q (by simp [hqsub 0 33 (by decide) (by decide), hq5])]
    by_cases hqn : q = negR
    · subst hqn; rw [hR3.2.2.2.1, hnegR_0]
    · rw [hR3.2.2.2.2 q (by simp [hq2, hqn, hq66]), hfrR2 q (by simp [hqsub 33 66 (by decide) (by decide), hq66]),
          hR1.2.2.2 q (by simp [hq2, hqn])]
  have hp12R_0 : AllZero p12R sR8.basis := fun w hw => by
    have hwm := (release_perm o.wires _).2.subset hw
    rcases List.mem_append.mp hwm with hwo | hwp
    · simp only [o, F3aOut.wires, List.mem_cons, List.not_mem_nil, or_false] at hwo
      rcases hwo with h | h | h | h | h | h | h
      · rw [h]; exact hu1_R8
      · rw [h, hfrR8 u2 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 32 66 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u2 ∈ [u2])), hu2_R7]
      · rw [h, hfrR8 u3 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 32 66 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u3 ∈ [u3])),
            hfrR7 u3 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 10 43 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u3 ∈ [u3])), hu3_R6]
      · rw [h, hfrR8 u4 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 32 66 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u4 ∈ [u4])),
            hfrR7 u4 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 10 43 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u4 ∈ [u4])),
            hfrR6 u4 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 6 39 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u4 ∈ [u4])), hu4_R5]
      · rw [h, hfrR8 u5 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 32 66 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u5 ∈ [u5])),
            hfrR7 u5 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 10 43 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u5 ∈ [u5])),
            hfrR6 u5 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 6 39 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u5 ∈ [u5])),
            hfrR5 u5 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 4 37 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u5 ∈ [u5])), hu5_R4]
      · rw [h, hfrR8 bHi (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 32 66 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : bHi ∈ [bHi])),
            hfrR7 bHi (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 10 43 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : bHi ∈ [bHi])),
            hfrR6 bHi (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 6 39 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : bHi ∈ [bHi])),
            hfrR5 bHi (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 4 37 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : bHi ∈ [bHi])),
            hfrR4 bHi (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 0 33 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : bHi ∈ [bHi])),
            hR3.2.2.2.2 bHi (not_mem_of_nodup_count_two hnd_rAll (fun x => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : bHi ∈ [bHi])),
            hfrR2 bHi (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 33 66 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : bHi ∈ [bHi])),
            hR1.2.2.2 bHi (not_mem_of_nodup_count_two hnd_rAll (fun x => by simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : bHi ∈ [bHi])), hbHiR0]
      · rw [h, hfrR8 u66 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 32 66 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u66 ∈ [u66])),
            hfrR7 u66 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 10 43 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u66 ∈ [u66])),
            hfrR6 u66 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 6 39 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u66 ∈ [u66])),
            hfrR5 u66 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 4 37 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u66 ∈ [u66])),
            hfrR4 u66 (not_mem_of_nodup_count_two hnd_rAll (fun x => by have hc := count_slice_le Wlo 0 33 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) (by simp : u66 ∈ [u66])), hR3.2.2.1]
    · have hwRev : w ∈ pRev :=
        (((release_perm cs33R _).2.trans (((release1_perm negR p11R).2.trans hra2.2).append_left cs33R)).trans hra1.2.2).subset hwp
      rw [hfrR_all w (not_mem_of_nodup_count_two ((hpermR.append_left _).nodup_iff.mpr hnd_p27) (fun x => by have hc := count_slice_le Wlo 0 66 x; simp only [W66, cs32, cs32R, o, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * - hc; omega) hwRev), hzR0 w hwRev]
  exact ⟨by rw [hR8.1, hR7.1, hR6.1, hR5.1, hR4.1, hR3.1, hR2.1, hR1.1], hp12R_perm, hp12R_0, hW66_R8, hfrR_all⟩

theorem fold_F3_combine_tail_le2 {Wlo_s Q w5 U : Nat}
    (hW : Wlo_s < 2 ^ 256) (hQ : Q ≤ secpC + 2) (hw5 : w5 < 2 ^ 66) (hU : U ≤ 1)
    (hEq66 : Wlo_s % 2 ^ 66 + secpC * Q = w5 + 2 ^ 66 * U) :
    let mid := Wlo_s / 2 ^ 66 + U
    let bHi := mid / 2 ^ 190
    let Wlo_s2 := w5 + (mid % 2 ^ 190) * 2 ^ 66
    Wlo_s + secpC * Q = Wlo_s2 + 2 ^ 256 * bHi ∧
    bHi ≤ 1 ∧ Wlo_s2 < 2 ^ 256 ∧
    (bHi = 1 → Wlo_s2 < 2 ^ 65 ∧ Wlo_s2 + secpC < 2 ^ 65) ∧
    Wlo_s2 + bHi * secpC < 2 ^ 256 := by
  dsimp only
  have hCQ : secpC * Q < 2 ^ 65 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left secpC hQ) (by decide : secpC * (secpC + 2) < 2 ^ 65)
  have hCQ_add : secpC * Q + secpC < 2 ^ 65 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left secpC hQ) secpC)
      (by decide : secpC * (secpC + 2) + secpC < 2 ^ 65)
  have hWdiv : Wlo_s / 2 ^ 66 < 2 ^ 190 := by
    have : Wlo_s < 2 ^ 190 * 2 ^ 66 := by rw [(Nat.pow_add 2 190 66).symm]; exact hW
    exact Nat.div_lt_of_lt_mul this
  have hmid_lt : Wlo_s / 2 ^ 66 + U < 2 * 2 ^ 190 := by clear * - hWdiv hU; omega
  have hbHi : (Wlo_s / 2 ^ 66 + U) / 2 ^ 190 ≤ 1 := by
    have h1 : (Wlo_s / 2 ^ 66 + U) / 2 ^ 190 < 2 := Nat.div_lt_of_lt_mul hmid_lt
    clear * - h1; omega
  have hWlo_s2 : w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190) * 2 ^ 66 < 2 ^ 256 := by
    have hm : (Wlo_s / 2 ^ 66 + U) % 2 ^ 190 < 2 ^ 190 := Nat.mod_lt _ (Nat.two_pow_pos 190)
    have hpow : 2 ^ 190 * 2 ^ 66 = 2 ^ 256 := (Nat.pow_add 2 190 66).symm
    have h1 : ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190 + 1) * 2 ^ 66 ≤ 2 ^ 190 * 2 ^ 66 := Nat.mul_le_mul_right _ hm
    clear * - hw5 h1 hpow; omega
  have hEq256 : Wlo_s + secpC * Q =
      (w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190) * 2 ^ 66) + 2 ^ 256 * ((Wlo_s / 2 ^ 66 + U) / 2 ^ 190) := by
    have hWs := Nat.mod_add_div Wlo_s (2 ^ 66)
    have hms := Nat.mod_add_div (Wlo_s / 2 ^ 66 + U) (2 ^ 190)
    have h256 : 2 ^ 66 * 2 ^ 190 = 2 ^ 256 := (Nat.pow_add 2 66 190).symm
    calc Wlo_s + secpC * Q
        = (Wlo_s % 2 ^ 66 + 2 ^ 66 * (Wlo_s / 2 ^ 66)) + secpC * Q := by rw [hWs]
      _ = (Wlo_s % 2 ^ 66 + secpC * Q) + 2 ^ 66 * (Wlo_s / 2 ^ 66) := by ring
      _ = (w5 + 2 ^ 66 * U) + 2 ^ 66 * (Wlo_s / 2 ^ 66) := by rw [hEq66]
      _ = w5 + 2 ^ 66 * (Wlo_s / 2 ^ 66 + U) := by ring
      _ = w5 + 2 ^ 66 * ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190 + 2 ^ 190 * ((Wlo_s / 2 ^ 66 + U) / 2 ^ 190)) := by rw [hms]
      _ = (w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190) * 2 ^ 66) + (2 ^ 66 * 2 ^ 190) * ((Wlo_s / 2 ^ 66 + U) / 2 ^ 190) := by ring
      _ = (w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190) * 2 ^ 66) + 2 ^ 256 * ((Wlo_s / 2 ^ 66 + U) / 2 ^ 190) := by rw [h256]
  have himp : (Wlo_s / 2 ^ 66 + U) / 2 ^ 190 = 1 →
      w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190) * 2 ^ 66 < 2 ^ 65 ∧
      w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190) * 2 ^ 66 + secpC < 2 ^ 65 := fun hb1 => by
    rw [hb1, Nat.mul_one] at hEq256
    have hlt : w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190) * 2 ^ 66 < secpC * Q := by clear * - hEq256 hW; omega
    exact ⟨Nat.lt_trans hlt hCQ, by clear * - hlt hCQ_add; omega⟩
  have hlt3 : w5 + ((Wlo_s / 2 ^ 66 + U) % 2 ^ 190) * 2 ^ 66 + (Wlo_s / 2 ^ 66 + U) / 2 ^ 190 * secpC < 2 ^ 256 := by
    by_cases hb1 : (Wlo_s / 2 ^ 66 + U) / 2 ^ 190 = 1
    · rw [hb1, Nat.one_mul]; exact Nat.lt_trans (himp hb1).2 (Nat.pow_lt_pow_right (by decide) (by decide))
    · have hb0 : (Wlo_s / 2 ^ 66 + U) / 2 ^ 190 = 0 := by clear * - hbHi hb1; omega
      rw [hb0, Nat.zero_mul, Nat.add_zero]; exact hWlo_s2
  exact ⟨hEq256, hbHi, hWlo_s2, himp, hlt3⟩

theorem fold_end_to_end_ov_mod_p (Whi H Wlo_s Q Wlo_s2 bHi : Nat) (ov : Bool)
    (h1 : 1 + 8 * Whi + secpC * H = Wlo_s + 2 ^ 256 * Q)
    (h2 : Wlo_s + secpC * (Q + 1 + ov.toNat * secpC) = Wlo_s2 + 2 ^ 256 * bHi) :
    (Wlo_s2 + bHi * secpC) % p = (1 + 8 * Whi + 2 ^ 256 * H + 2 ^ 512 * ov.toNat + secpC) % p := by
  have h512 : 2 ^ 512 = 2 ^ 256 * 2 ^ 256 := by rw [← Nat.pow_add]
  have hp0 : (1 + 8 * Whi + 2 ^ 256 * H + 2 ^ 512 * ov.toNat + secpC) % p =
      (1 + 8 * Whi + 2 ^ 256 * H + secpC * (secpC * ov.toNat) + secpC) % p := by
    rw [h512,
        show 1 + 8 * Whi + 2 ^ 256 * H + 2 ^ 256 * 2 ^ 256 * ov.toNat + secpC =
             (1 + 8 * Whi + 2 ^ 256 * H + secpC) + 2 ^ 256 * (2 ^ 256 * ov.toNat) by ring,
        secp256k1_fold_mod_p,
        show (1 + 8 * Whi + 2 ^ 256 * H + secpC) + secpC * (2 ^ 256 * ov.toNat) =
             (1 + 8 * Whi + 2 ^ 256 * H + secpC) + 2 ^ 256 * (secpC * ov.toNat) by ring,
        secp256k1_fold_mod_p,
        show (1 + 8 * Whi + 2 ^ 256 * H + secpC) + secpC * (secpC * ov.toNat) =
             1 + 8 * Whi + 2 ^ 256 * H + secpC * (secpC * ov.toNat) + secpC by ring]
  have hp1 : (1 + 8 * Whi + 2 ^ 256 * H + secpC * (secpC * ov.toNat) + secpC) % p =
      (1 + 8 * Whi + secpC * H + secpC * (secpC * ov.toNat) + secpC) % p := by
    rw [show 1 + 8 * Whi + 2 ^ 256 * H + secpC * (secpC * ov.toNat) + secpC =
             (1 + 8 * Whi + secpC * (secpC * ov.toNat) + secpC) + 2 ^ 256 * H by ring,
        secp256k1_fold_mod_p,
        show (1 + 8 * Whi + secpC * (secpC * ov.toNat) + secpC) + secpC * H =
             1 + 8 * Whi + secpC * H + secpC * (secpC * ov.toNat) + secpC by ring]
  have hp2 : (Wlo_s + 2 ^ 256 * Q + secpC * (secpC * ov.toNat) + secpC) % p =
      (Wlo_s + secpC * (Q + 1 + ov.toNat * secpC)) % p := by
    rw [show Wlo_s + 2 ^ 256 * Q + secpC * (secpC * ov.toNat) + secpC =
             (Wlo_s + secpC * (secpC * ov.toNat) + secpC) + 2 ^ 256 * Q by ring,
        secp256k1_fold_mod_p,
        show (Wlo_s + secpC * (secpC * ov.toNat) + secpC) + secpC * Q =
             Wlo_s + secpC * (Q + 1 + ov.toNat * secpC) by ring]
  have hp3 : (Wlo_s2 + 2 ^ 256 * bHi) % p = (Wlo_s2 + secpC * bHi) % p := secp256k1_fold_mod_p Wlo_s2 bHi
  rw [hp0, hp1, h1, hp2, h2, hp3, Nat.mul_comm secpC bHi]


/-! ### 4D. Complete `FoldStateOv`, `toom4FoldFwdOv` / `toom4FoldRevOv`, Semantics & Static Certificates -/

structure FoldStateOv where
  W_hi253    : List Wire
  W_lo       : List Wire
  H          : List Wire
  Q          : List Wire
  ov512      : Wire
  w0         : Wire
  w1_l       : Wire
  w2_l       : Wire
  b1         : Wire
  b2         : Wire
  b3         : Wire
  b4         : Wire
  b5         : Wire
  kf1        : List BankEntry
  kf2        : List BankEntry
  kf3        : List BankEntry
  kf4        : List BankEntry
  kf5        : List BankEntry
  kF2        : Wire
  q32        : Wire
  u1         : Wire
  u2         : Wire
  u3         : Wire
  u4         : Wire
  u5         : Wire
  bHi        : Wire
  u66        : Wire
  propBanks  : Nat
  kPropBanks : List PropBank
  propPos    : Nat
  curPropC   : Wire
  normSt     : FusedNormState

def foldStateWiresOv (F : FoldStateOv) : List Wire :=
  [F.w0, F.w1_l, F.w2_l, F.b1, F.b2, F.b3, F.b4, F.b5,
   F.kF2, F.q32, F.u1, F.u2, F.u3, F.u4, F.u5, F.bHi, F.u66] ++
  F.kf1.map BankEntry.kc ++ F.kf2.map BankEntry.kc ++ F.kf3.map BankEntry.kc ++
  F.kf4.map BankEntry.kc ++ F.kf5.map BankEntry.kc ++
  propBankWires F.kPropBanks ++ fusedNormStWires F.normSt

def toom4FoldFwdOv (I : InterpRegs) (C : CascadeStateC) (propBanks : Nat) (pool : Pool) :
    Program × FoldStateOv × Pool :=
  let Whi := slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
             slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64
  let H   := slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
             slice I.c5Hi 0 63 ++ slice C.c6 0 128
  let (p1, o1, pool1) := foldF1FwdReord Whi H pool
  let Wlo := o1.w0 :: o1.w1l :: o1.w2l :: Whi
  let (p2, o2, pool2) := foldF2FwdOv H o1.b1 o1.b2 o1.b3 o1.b4 o1.b5 C.ov512 pool1
  let Q := slice H 224 256 ++ [o2.q32]
  let (p3a, o3a, pool3a) := foldF3aFwd Wlo Q pool2
  let (p3b, o3b, pool3b) := foldF3bFwd Wlo o3a.bHi o3a.u66 propBanks pool3a
  let (p4, normSt, pool4) := fusedBhiNormFwd Wlo o3a.bHi pool3b
  let F : FoldStateOv :=
    ⟨Whi, Wlo, H, Q, C.ov512, o1.w0, o1.w1l, o1.w2l, o1.b1, o1.b2, o1.b3, o1.b4, o1.b5,
     o1.kf1, o1.kf2, o1.kf3, o1.kf4, o1.kf5, o2.kF2, o2.q32,
     o3a.u1, o3a.u2, o3a.u3, o3a.u4, o3a.u5, o3a.bHi, o3a.u66,
     propBanks, o3b.kPropBanks, o3b.propPos, o3b.curPropC, normSt⟩
  (p1 ++ p2 ++ p3a ++ p3b ++ p4, F, pool4)

theorem propKbcLoop_curPropC_mem (Wlo : List Wire) :
    ∀ (n pos : Nat) (c bHi : Wire) (p : Pool),
      (propKbcLoop n Wlo pos c bHi p).2.2.2.1 ∈ c :: propBankKept (propKbcLoop n Wlo pos c bHi p).2.1 := by
  intro n; induction n with
  | zero => intro pos c bHi p; simp [propKbcLoop]
  | succ m ih =>
    intro pos c bHi p
    unfold propKbcLoop; dsimp only
    split_ifs with hfit
    · simp [propBankKept]
    · cases p with
      | nil =>
        dsimp only [alloc1, alloc, release]
        have hrec := ih (pos + 0) 0 bHi []
        simp only [propBankKept, ↓reduceIte, List.singleton_append, List.mem_cons] at hrec ⊢
        exact Or.inr hrec
      | cons w rest =>
        dsimp only [alloc1, alloc, release]
        have hrec := ih (pos + (w :: rest).length) w bHi ((rest.take ((w :: rest).length - 1)).reverse ++ rest.drop ((w :: rest).length - 1))
        simp only [propBankKept, ↓reduceIte, List.singleton_append, List.mem_cons] at hrec ⊢
        exact Or.inr hrec

def toom4FoldRevOv (F : FoldStateOv) (pool : Pool) : Program × Pool :=
  let (p4R, p5) := fusedBhiNormRev0T F.W_lo F.bHi F.normSt pool
  let o3b : F3bOut := ⟨F.kPropBanks, F.propPos, F.curPropC⟩
  let (p3bR, p9) := foldF3bRev0T F.W_lo F.bHi o3b p5
  let o3a : F3aOut := ⟨F.u1, F.u2, F.u3, F.u4, F.u5, F.bHi, F.u66⟩
  let (p3aR, p19) := foldF3aRev0T F.W_lo F.Q o3a p9
  let o2 : F2OutOv := ⟨F.kF2, F.q32⟩
  let (p2R, p27) := foldF2RevOv F.H F.b1 F.b2 F.b3 F.b4 F.b5 F.ov512 o2 p19
  let o1 : F1Out := ⟨F.w0, F.w1_l, F.w2_l, F.b1, F.b2, F.b3, F.b4, F.b5, F.kf1, F.kf2, F.kf3, F.kf4, F.kf5⟩
  let (p1R, p37) := foldF1RevReord F.W_hi253 F.H o1 p27
  (p4R ++ p3bR ++ p3aR ++ p2R ++ p1R, p37)

def FoldRevReadyOv (I : InterpRegs) (C : CascadeStateC) (F : FoldStateOv) (pIn pOut : Pool)
    (s0 s1 : State) : Prop :=
  let Whi := slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
             slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64
  let H   := slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
             slice I.c5Hi 0 63 ++ slice C.c6 0 128
  ∀ (pRev : Pool) (s2 : State) (mR : List Bool),
    List.Perm pRev pOut →
    AllZero pRev s2.basis →
    (∀ q ∈ Whi ++ H ++ [C.ov512] ++ pIn, q ∉ pOut → s2.basis q = s1.basis q) →
    let resR := toom4FoldRevOv F pRev
    let s3 := run resR.1 mR s2
    s3.phase = s2.phase ∧
    List.Perm resR.2 pIn ∧
    AllZero resR.2 s3.basis ∧
    (∀ q ∈ Whi ++ H, s3.basis q = s0.basis q) ∧
    ∀ q, q ∉ Whi ++ H ++ pIn → s3.basis q = s2.basis q

attribute [local irreducible] foldF1FwdReord foldF1RevReord foldF2FwdOv foldF2RevOv
  foldF3aFwd foldF3aRev foldF3aRev0T foldF3bFwd foldF3bRev foldF3bRev0T
  fusedBhiNormFwd fusedBhiNormRev fusedBhiNormRev0T in
theorem toom4FoldFwdOv_spec [Sem56Iface]
    (I : InterpRegs) (C : CascadeStateC) (propBanks : Nat) (pool : Pool)
    (hWhi : (slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
             slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64).length = 253)
    (hH : (slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
           slice I.c5Hi 0 63 ++ slice C.c6 0 128).length = 256)
    (hpb : propBanks ≤ 4) (hpoolLen : 74 ≤ pool.length)
    (hnd : ((slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
             slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64) ++
            (slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
             slice I.c5Hi 0 63 ++ slice C.c6 0 128) ++ [C.ov512] ++ pool).Nodup)
    (s0 : State) (mF : List Bool) (hpool : AllZero pool s0.basis)
    (hov : s0.basis C.ov512 = true →
      regValue (slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
        slice I.c5Hi 0 63 ++ slice C.c6 0 128) s0.basis < 2 ^ 193) :
    let Whi := slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
               slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64
    let H   := slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
               slice I.c5Hi 0 63 ++ slice C.c6 0 128
    let res := toom4FoldFwdOv I C propBanks pool
    let F := res.2.1
    let p40 := res.2.2
    let s1 := run res.1 mF s0
    F.W_lo.length = 256 ∧
    23 ≤ p40.length ∧
    (∀ q ∈ F.W_lo, q ∈ Whi ++ pool) ∧
    (∀ q ∈ p40, q ∈ pool) ∧
    (F.W_lo ++ p40).Nodup ∧
    s1.phase = s0.phase ∧
    regValue F.W_lo s1.basis =
      (1 + 8 * regValue Whi s0.basis + 2 ^ 256 * regValue H s0.basis +
        2 ^ 512 * (s0.basis C.ov512).toNat + secpC) % p ∧
    AllZero p40 s1.basis ∧
    (∀ q, q ∉ Whi ++ H ++ pool → s1.basis q = s0.basis q) ∧
    FoldRevReadyOv I C F pool p40 s0 s1 := by
  set Whi := slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
             slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64
  set H   := slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
             slice I.c5Hi 0 63 ++ slice C.c6 0 128
  unfold toom4FoldFwdOv
  dsimp (config := { etaStruct := .none }) only
  rcases hf1 : foldF1FwdReord Whi H pool with ⟨p1, o1, pool1⟩
  dsimp (config := { etaStruct := .none }) only
  set Wlo := o1.w0 :: o1.w1l :: o1.w2l :: Whi
  rcases hf2 : foldF2FwdOv H o1.b1 o1.b2 o1.b3 o1.b4 o1.b5 C.ov512 pool1 with ⟨p2, o2, pool2⟩
  dsimp (config := { etaStruct := .none }) only
  set Q := slice H 224 256 ++ [o2.q32]
  rcases hf3a : foldF3aFwd Wlo Q pool2 with ⟨p3a, o3a, pool3a⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hf3b : foldF3bFwd Wlo o3a.bHi o3a.u66 propBanks pool3a with ⟨p3b, o3b, pool3b⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hf4 : fusedBhiNormFwd Wlo o3a.bHi pool3b with ⟨p4, normSt, pool4⟩
  dsimp (config := { etaStruct := .none }) only
  obtain ⟨m1, m2, m3a, m3b, m4, hrunB⟩ := run_append5 p1 p2 p3a p3b p4 mF s0
  rw [hrunB]
  -- Stage 1: F1 Reordered
  have hnd_f1 : (Whi ++ H ++ pool).Nodup :=
    nodup_of_count_le hnd (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
  have hF1 := foldF1Reord_spec Whi H pool hWhi hH hpoolLen hnd_f1 s0 m1 hpool
  rw [hf1] at hF1; dsimp only at hF1
  set s1 := run p1 m1 s0
  have hWlo_len : Wlo.length = 256 := by simp [Wlo, hWhi]
  have hnd1 : (Whi ++ H ++ [C.ov512] ++ o1.wires ++ pool1).Nodup := by
    have hp : List.Perm (Whi ++ H ++ [C.ov512] ++ o1.wires ++ pool1) (Whi ++ H ++ [C.ov512] ++ pool) := by
      simpa only [List.append_assoc] using hF1.2.1.append_left (Whi ++ H ++ [C.ov512])
    exact hp.nodup_iff.mpr hnd
  have hH_s1 : ∀ q ∈ H, s1.basis q = s0.basis q := fun q hq =>
    hF1.2.2.2.2.1 q (not_mem_of_nodup_count_two hnd1 (fun w => by simp only [List.count_append]; clear * -; omega) hq)
  have hH_val_s1 : regValue H s1.basis = regValue H s0.basis := regValue_congr H _ _ hH_s1
  have hov_s1 : s1.basis C.ov512 = s0.basis C.ov512 :=
    hF1.2.2.2.2.1 C.ov512 (not_mem_of_nodup_count_two hnd1 (fun w => by simp only [List.count_append]; clear * -; omega) (by simp : C.ov512 ∈ [C.ov512]))
  -- Stage 2: F2Ov
  have hnd_f2 : (H ++ [o1.b1, o1.b2, o1.b3, o1.b4, o1.b5, C.ov512] ++ pool1).Nodup :=
    nodup_of_count_le hnd1 (fun w => by simp only [F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
  have hov_f2 : s1.basis C.ov512 = true →
      regValue H s1.basis < 2 ^ 193 ∧
      ((s1.basis o1.b1).toNat : Int) + (s1.basis o1.b2).toNat + (s1.basis o1.b4).toNat +
        (s1.basis o1.b5).toNat - (s1.basis o1.b3).toNat ≤ 1 := fun h => by
    rw [hov_s1] at h
    have hH193 := hov h
    refine ⟨by rw [hH_val_s1]; exact hH193, ?_⟩
    have hQ1 := hF1.2.2.2.2.2.2.2.2.1 hH193
    have h224 : regValue H s0.basis / 2 ^ 224 = 0 := Nat.div_eq_of_lt (Nat.lt_trans hH193 (Nat.pow_lt_pow_right (by decide) (by decide)))
    have h246 : regValue H s0.basis / 2 ^ 246 = 0 := Nat.div_eq_of_lt (Nat.lt_trans hH193 (Nat.pow_lt_pow_right (by decide) (by decide)))
    have h250 : regValue H s0.basis / 2 ^ 250 = 0 := Nat.div_eq_of_lt (Nat.lt_trans hH193 (Nat.pow_lt_pow_right (by decide) (by decide)))
    have h252 : regValue H s0.basis / 2 ^ 252 = 0 := Nat.div_eq_of_lt (Nat.lt_trans hH193 (Nat.pow_lt_pow_right (by decide) (by decide)))
    rw [h224, h246, h250, h252] at hQ1; simpa using hQ1
  have hF2 := foldF2Ov_spec H o1.b1 o1.b2 o1.b3 o1.b4 o1.b5 C.ov512 pool1 hH (by have := hF1.1; omega) hnd_f2 s1 m2 hF1.2.2.2.1 hov_f2
  rw [hf2] at hF2; dsimp only at hF2
  set s2 := run p2 m2 s1
  have hnd2 : (Whi ++ H ++ [C.ov512] ++ o1.wires ++ o2.wires ++ pool2).Nodup := by
    have hp : List.Perm (Whi ++ H ++ [C.ov512] ++ o1.wires ++ o2.wires ++ pool2) (Whi ++ H ++ [C.ov512] ++ o1.wires ++ pool1) := by
      simpa only [List.append_assoc] using hF2.2.1.append_left (Whi ++ H ++ [C.ov512] ++ o1.wires)
    exact hp.nodup_iff.mpr hnd1
  have hQ_len : Q.length = 33 := by rw [List.length_append, slice_length_of_le H 224 256 (by rw [hH])]; rfl
  have hWlo_s2 : ∀ q ∈ Wlo, s2.basis q = s1.basis q := fun q hq =>
    hF2.2.2.2.2.1 q (not_mem_of_nodup_count_two hnd2 (fun w => by
      have h1 := count_slice_le H 224 256 w
      simp only [Wlo, F1Out.wires, F2OutOv.wires, List.count_append, count_cons_eq, List.count_nil]; omega) hq)
  have hWlo_val_s2 : regValue Wlo s2.basis = regValue Wlo s1.basis := regValue_congr Wlo _ _ hWlo_s2
  have hQ_ge : 1 + (s0.basis C.ov512).toNat * secpC ≤ regValue Q s2.basis := by
    have h1 := hF1.2.2.2.2.2.2.1; have h2 := hF2.2.2.2.2.2.1
    rw [hH_val_s1, hov_s1] at h2
    have : ((1 + (s0.basis C.ov512).toNat * secpC : Nat) : Int) ≤ (regValue Q s2.basis : Int) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one]; linarith
    exact_mod_cast this
  set Q_base := regValue Q s2.basis - 1 - (s0.basis C.ov512).toNat * secpC
  have hQ_base_add : Q_base + 1 + (s0.basis C.ov512).toNat * secpC = regValue Q s2.basis := by omega
  have hQ_eq_F1 : 1 + 8 * regValue Whi s0.basis + secpC * regValue H s0.basis =
      regValue Wlo s1.basis + 2 ^ 256 * Q_base := by
    have h1 := hF1.2.2.2.2.2.1; have h2 := hF2.2.2.2.2.2.1
    rw [hH_val_s1, hov_s1] at h2
    have hQb_cast : (Q_base : Int) = (regValue Q s2.basis : Int) - 1 - ((s0.basis C.ov512).toNat : Int) * (secpC : Int) := by
      have : ((Q_base + 1 + (s0.basis C.ov512).toNat * secpC : Nat) : Int) = (regValue Q s2.basis : Int) := by
        exact_mod_cast hQ_base_add
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at this; linarith
    have key : ((1 + 8 * regValue Whi s0.basis + secpC * regValue H s0.basis : Nat) : Int) =
        ((regValue Wlo s1.basis + 2 ^ 256 * Q_base : Nat) : Int) := by
      rw [h1, Nat.cast_add, Nat.cast_mul, hQb_cast, h2]
      simp only [Nat.cast_pow, Nat.cast_ofNat]; ring
    exact_mod_cast key
  have hQ_le_c2 : regValue Q s2.basis ≤ secpC + 2 := by
    have h2 := hF2.2.2.2.2.2.1; rw [hH_val_s1, hov_s1] at h2
    cases hov0 : s0.basis C.ov512
    · have h1 := hF1.2.2.2.2.2.2.2.1
      rw [hov0] at h2; simp only [Bool.toNat_false, Nat.cast_zero, zero_mul, add_zero] at h2
      have : ((regValue Q s2.basis : Nat) : Int) ≤ (secpC : Int) + 2 := by linarith
      exact_mod_cast this
    · have h1 := hF1.2.2.2.2.2.2.2.2.1 (hov hov0)
      rw [hov0] at h2; simp only [Bool.toNat_true, Nat.cast_one, one_mul] at h2
      have : ((regValue Q s2.basis : Nat) : Int) ≤ (secpC : Int) + 2 := by linarith
      exact_mod_cast this
  -- Stage 3a: F3a (with Q ≤ secpC + 2)
  have hnd_f3a : (Wlo ++ Q ++ pool2).Nodup :=
    nodup_of_count_le hnd2 (fun w => by
      have h1 := count_slice_le H 224 256 w
      simp only [Wlo, Q, F1Out.wires, F2OutOv.wires, List.count_append, count_cons_eq, List.count_nil]; omega)
  have hF3a := foldF3a_spec_le2 Wlo Q pool2 hWlo_len hQ_len (by have := hF2.1; have := hF1.1; omega) hnd_f3a s2 m3a hF2.2.2.2.1 hQ_le_c2
  rw [hf3a] at hF3a; dsimp only at hF3a
  set s3a := run p3a m3a s2
  have hnd3a : (Whi ++ H ++ [C.ov512] ++ o1.wires ++ o2.wires ++ o3a.wires ++ pool3a).Nodup := by
    have hp : List.Perm (Whi ++ H ++ [C.ov512] ++ o1.wires ++ o2.wires ++ o3a.wires ++ pool3a)
        (Whi ++ H ++ [C.ov512] ++ o1.wires ++ o2.wires ++ pool2) := by
      simpa only [List.append_assoc] using hF3a.2.1.append_left (Whi ++ H ++ [C.ov512] ++ o1.wires ++ o2.wires)
    exact hp.nodup_iff.mpr hnd2
  -- Stage 3b: F3b
  have hnd_f3b : (Wlo ++ [o3a.bHi, o3a.u66] ++ pool3a).Nodup :=
    nodup_of_count_le hnd3a (fun w => by simp only [Wlo, F1Out.wires, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
  have hF3b := foldF3b_spec Wlo o3a.bHi o3a.u66 propBanks pool3a hWlo_len hpb hF3a.1 hnd_f3b s3a m3b hF3a.2.2.2.1 hF3a.2.2.2.2.2.1
  rw [hf3b] at hF3b; dsimp only at hF3b
  set s3b := run p3b m3b s3a
  have hnd3b : (Whi ++ H ++ [C.ov512] ++ o1.wires ++ o2.wires ++ o3a.wires ++ o3b.wires ++ pool3b).Nodup := by
    have hp : List.Perm (Whi ++ H ++ [C.ov512] ++ o1.wires ++ o2.wires ++ o3a.wires ++ o3b.wires ++ pool3b)
        (Whi ++ H ++ [C.ov512] ++ o1.wires ++ o2.wires ++ o3a.wires ++ pool3a) := by
      simpa only [List.append_assoc] using hF3b.2.1.append_left (Whi ++ H ++ [C.ov512] ++ o1.wires ++ o2.wires ++ o3a.wires)
    exact hp.nodup_iff.mpr hnd3a
  -- Combine F3a + F3b arithmetic
  set Uval := (s3a.basis o3a.u66).toNat
  set Wlo_s := regValue Wlo s2.basis
  set w5 := regValue (slice Wlo 0 66) s3a.basis
  have hWlo_s_lt : Wlo_s < 2 ^ 256 := by simpa [Wlo_s, hWlo_len] using regValue_lt Wlo s2.basis
  have hw5_lt : w5 < 2 ^ 66 := by
    simpa [w5, slice_length_of_le Wlo 0 66 (by rw [hWlo_len]; decide)] using regValue_lt (slice Wlo 0 66) s3a.basis
  have hU_le : Uval ≤ 1 := Bool.toNat_le _
  have hW66_s3a : regValue (slice Wlo 66 256) s3a.basis = regValue (slice Wlo 66 256) s2.basis :=
    regValue_congr (slice Wlo 66 256) s3a.basis s2.basis (fun q hq => hF3a.2.2.2.2.1 q
      (not_mem_of_nodup_count_two hnd3a (fun w => by
        have hsp : Wlo.count w = (slice Wlo 0 66).count w + (slice Wlo 66 256).count w := by
          have h1 := slice_append_split Wlo 0 66 256 (by decide) (by decide)
          have h2 : slice Wlo 0 256 = Wlo := by rw [slice_eq_drop Wlo 0 256 (by rw [hWlo_len]), List.drop_zero]
          rw [h2] at h1; rw [← List.count_append, ← h1]
        have hWlo_c : Wlo.count w ≤ Whi.count w + o1.wires.count w := by
          simp only [Wlo, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega
        simp only [List.count_append]; omega) hq))
  have hW0_66_s3b : ∀ q ∈ slice Wlo 0 66, s3b.basis q = s3a.basis q := fun q hq =>
    hF3b.2.2.2.2.1 q (not_mem_of_nodup_count_two hnd3b (fun w => by
      have hsp : Wlo.count w = (slice Wlo 0 66).count w + (slice Wlo 66 256).count w := by
        have h1 := slice_append_split Wlo 0 66 256 (by decide) (by decide)
        have h2 : slice Wlo 0 256 = Wlo := by rw [slice_eq_drop Wlo 0 256 (by rw [hWlo_len]), List.drop_zero]
        rw [h2] at h1; rw [← List.count_append, ← h1]
      have hWlo_c : Wlo.count w ≤ Whi.count w + o1.wires.count w := by
        simp only [Wlo, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega
      have hb_c : ([o3a.bHi] : List Wire).count w ≤ o3a.wires.count w := by simp only [F3aOut.wires, count_cons_eq, List.count_nil]; omega
      simp only [List.count_append]; omega) hq)
  have hWdiv66 : regValue (slice Wlo 66 256) s2.basis = Wlo_s / 2 ^ 66 := by
    rw [slice_eq_drop Wlo 66 256 (by rw [hWlo_len]), regValue_drop_eq]
  have hW66_256_s3b : regValue (slice Wlo 66 256) s3b.basis = (Wlo_s / 2 ^ 66 + Uval) % 2 ^ 190 := by
    rw [hF3b.2.2.2.2.2.1, hW66_s3a, hWdiv66]
  have hbHi_s3b : (s3b.basis o3a.bHi).toNat = (Wlo_s / 2 ^ 66 + Uval) / 2 ^ 190 := by
    rw [hF3b.2.2.2.2.2.2.1, hW66_s3a, hWdiv66]
    have hdiv_lt : Wlo_s / 2 ^ 66 < 2 ^ 190 := Nat.div_lt_of_lt_mul (by rw [(Nat.pow_add 2 66 190).symm]; exact hWlo_s_lt)
    exact W4_Toom4_Sem7b.decide_le_toNat_eq_div hdiv_lt (Nat.lt_of_le_of_lt hU_le (by decide : 1 < 2 ^ 190))
  have hWlo_s3b : regValue Wlo s3b.basis = w5 + ((Wlo_s / 2 ^ 66 + Uval) % 2 ^ 190) * 2 ^ 66 := by
    have hfull : slice Wlo 0 256 = Wlo := by rw [slice_eq_drop Wlo 0 256 (by rw [hWlo_len]), List.drop_zero]
    have hsp := regValue_slice_split Wlo 0 66 256 (by decide) (by decide) (by rw [hWlo_len]) s3b.basis
    rw [hfull] at hsp
    rw [hsp, regValue_congr (slice Wlo 0 66) s3b.basis s3a.basis hW0_66_s3b, hW66_256_s3b, Nat.mul_comm]
  have hTail := fold_F3_combine_tail_le2 hWlo_s_lt hQ_le_c2 hw5_lt hU_le hF3a.2.2.2.2.2.2.1
  -- Stage 4: F4 (`fusedBhiNormFwd`)
  have hnd_f4 : (o3a.bHi :: (Wlo ++ pool3b)).Nodup :=
    nodup_of_count_le hnd3b (fun w => by simp only [Wlo, F1Out.wires, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
  have hF4 := Sem56Iface.fusedBhiNorm_spec Wlo o3a.bHi pool3b hWlo_len hF3b.1 hnd_f4 s3b m4 hF3b.2.2.2.1
    (fun hb => by rw [hWlo_s3b]; exact (hTail.2.2.2.1 (by rw [← hbHi_s3b, hb]; rfl)).2)
  rw [hf4] at hF4; dsimp only at hF4
  set s4 := run p4 m4 s3b
  have hperm_pool3b_sub : ∀ q ∈ pool3b, q ∈ pool := fun q hq =>
    hF1.2.1.subset (List.mem_append_right _ (hF2.2.1.subset (List.mem_append_right _
      (hF3a.2.1.subset (List.mem_append_right _ (hF3b.2.1.subset (List.mem_append_right _ hq)))))))
  have hp4_sub : ∀ q ∈ pool4, q ∈ pool := fun q hq => hperm_pool3b_sub q (hF4.2.1 q hq)
  have hWlo_sub : ∀ q ∈ Wlo, q ∈ Whi ++ pool := fun q hq => by
    simp only [Wlo, List.mem_cons] at hq
    rcases hq with rfl | rfl | rfl | hq
    · exact List.mem_append_right _ (hF1.2.1.subset (by simp [F1Out.wires]))
    · exact List.mem_append_right _ (hF1.2.1.subset (by simp [F1Out.wires]))
    · exact List.mem_append_right _ (hF1.2.1.subset (by simp [F1Out.wires]))
    · exact List.mem_append_left _ hq
  have hWlo_p4_nd : (Wlo ++ pool4).Nodup :=
    nodup_of_count_le (List.nodup_cons.mp hnd_f4).2 (fun w => by
      have h1 := count_le_of_nodup_subset hF4.2.2.1 hF4.2.1 w; simp only [List.count_append]; omega)
  have hWlo_s4 : regValue Wlo s4.basis =
      (1 + 8 * regValue Whi s0.basis + 2 ^ 256 * regValue H s0.basis + 2 ^ 512 * (s0.basis C.ov512).toNat + secpC) % p := by
    rw [hF4.2.2.2.2.1, hWlo_s3b, hbHi_s3b]
    exact fold_end_to_end_ov_mod_p (regValue Whi s0.basis) (regValue H s0.basis) Wlo_s Q_base
      (w5 + ((Wlo_s / 2 ^ 66 + Uval) % 2 ^ 190) * 2 ^ 66) ((Wlo_s / 2 ^ 66 + Uval) / 2 ^ 190) (s0.basis C.ov512)
      (by rw [hWlo_val_s2]; exact hQ_eq_F1) (by rw [hQ_base_add]; exact hTail.1)
  have hfr_all : ∀ q, q ∉ Whi ++ H ++ pool → s4.basis q = s0.basis q := fun q hq => by
    have hq_Wlo : q ∉ Wlo := fun hm => hq (by
      rcases List.mem_append.mp (hWlo_sub q hm) with hm | hm
      · exact List.mem_append_left _ (List.mem_append_left _ hm)
      · exact List.mem_append_right _ hm)
    have hq_p3b : q ∉ pool3b := fun hm => hq (List.mem_append_right _ (hperm_pool3b_sub q hm))
    have hq_o1 : q ∉ o1.wires := fun hm => hq (List.mem_append_right _ (hF1.2.1.subset (List.mem_append_left _ hm)))
    have hq_o2 : q ∉ o2.wires := fun hm => hq (List.mem_append_right _ (hF1.2.1.subset (List.mem_append_right _ (hF2.2.1.subset (List.mem_append_left _ hm)))))
    have hq_o3a : q ∉ o3a.wires := fun hm => hq (List.mem_append_right _ (hF1.2.1.subset (List.mem_append_right _ (hF2.2.1.subset (List.mem_append_right _ (hF3a.2.1.subset (List.mem_append_left _ hm)))))))
    have hq_o3b : q ∉ o3b.wires := fun hm => hq (List.mem_append_right _ (hF1.2.1.subset (List.mem_append_right _ (hF2.2.1.subset (List.mem_append_right _ (hF3a.2.1.subset (List.mem_append_right _ (hF3b.2.1.subset (List.mem_append_left _ hm)))))))))
    have hq_H : q ∉ H := fun hm => hq (List.mem_append_left _ (List.mem_append_right _ hm))
    have hq_Whi : q ∉ Whi := fun hm => hq (List.mem_append_left _ (List.mem_append_left _ hm))
    have hq_Wlo_sl : ∀ a b, q ∉ slice Wlo a b := fun a b hm => hq_Wlo (mem_of_mem_slice hm)
    have hq_H_sl : ∀ a b, q ∉ slice H a b := fun a b hm => hq_H (mem_of_mem_slice hm)
    rw [hF4.2.2.2.2.2.2.1 q (by simp [hq_Wlo, hq_p3b]),
        hF3b.2.2.2.2.1 q (by simp [hq_Wlo_sl 66 256, show q ≠ o3a.bHi from fun h => hq_o3a (by subst h; simp [F3aOut.wires]), hq_o3b]),
        hF3a.2.2.2.2.1 q (by simp [hq_Wlo_sl 0 66, hq_o3a]),
        hF2.2.2.2.2.1 q (by simp [hq_H_sl 224 256, hq_o2]),
        hF1.2.2.2.2.1 q (by simp [hq_Whi, hq_o1])]
  refine ⟨hWlo_len, hF4.1, hWlo_sub, hp4_sub, hWlo_p4_nd,
    by rw [hF4.2.2.2.1, hF3b.2.2.1, hF3a.2.2.1, hF2.2.2.1, hF1.2.2.1],
    hWlo_s4, hF4.2.2.2.2.2.1, hfr_all, ?_⟩
  -- Reverse continuation `FoldRevReadyOv`!
  intro pRev sR0 mR hpermR hzR0 hagr
  unfold toom4FoldRevOv
  dsimp (config := { etaStruct := .none }) only
  rcases hr4 : fusedBhiNormRev0T Wlo o3a.bHi normSt pRev with ⟨p4R, pR5⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hr3b : foldF3bRev0T Wlo o3a.bHi o3b pR5 with ⟨p3bR, pR9⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hr3a : foldF3aRev0T Wlo Q o3a pR9 with ⟨p3aR, pR19⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hr2 : foldF2RevOv H o1.b1 o1.b2 o1.b3 o1.b4 o1.b5 C.ov512 o2 pR19 with ⟨p2R, pR27⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hr1 : foldF1RevReord Whi H o1 pR27 with ⟨p1R, pR37⟩
  dsimp (config := { etaStruct := .none }) only
  obtain ⟨mR4, mR3b, mR3a, mR2, mR1, hrRunB⟩ := run_append5 p4R p3bR p3aR p2R p1R mR sR0
  rw [hrRunB]
  have hR0_all : ∀ q ∈ Whi ++ H ++ [C.ov512] ++ pool, sR0.basis q = s4.basis q := fun q hq => by
    by_cases hq4 : q ∈ pool4
    · rw [hzR0 q (hpermR.symm.subset hq4), hF4.2.2.2.2.2.1 q hq4]
    · exact hagr q hq hq4
  have hperm_3b_all : List.Perm (Whi ++ H ++ [C.ov512] ++ o1.wires ++ o2.wires ++ o3a.wires ++ o3b.wires ++ pool3b) (Whi ++ H ++ [C.ov512] ++ pool) := by
    have h1 : List.Perm (o1.wires ++ o2.wires ++ o3a.wires ++ o3b.wires ++ pool3b) pool := by
      have ha : List.Perm (o3b.wires ++ pool3b) pool3a := hF3b.2.1
      have hb : List.Perm (o3a.wires ++ (o3b.wires ++ pool3b)) pool2 := (ha.append_left o3a.wires).trans hF3a.2.1
      have hc : List.Perm (o2.wires ++ (o3a.wires ++ (o3b.wires ++ pool3b))) pool1 := (hb.append_left o2.wires).trans hF2.2.1
      have hd : List.Perm (o1.wires ++ (o2.wires ++ (o3a.wires ++ (o3b.wires ++ pool3b)))) pool := (hc.append_left o1.wires).trans hF1.2.1
      simpa only [List.append_assoc] using hd
    simpa only [List.append_assoc] using h1.append_left (Whi ++ H ++ [C.ov512])
  have hbHi_pool : o3a.bHi ∈ pool :=
    hF1.2.1.subset (List.mem_append_right _ (hF2.2.1.subset (List.mem_append_right _
      (hF3a.2.1.subset (List.mem_append_left _ (by simp [F3aOut.wires]))))))
  -- R4 (`fusedBhiNormRev0T` via `fusedBhiNormRev0T_runSub`)
  have hR4_fn : ∀ m4',
      let res := fusedBhiNormRev Wlo o3a.bHi normSt pRev
      let s' := run res.1 m4' sR0
      s'.phase = sR0.phase ∧
      List.Perm res.2 pool3b ∧
      AllZero res.2 s'.basis ∧
      regValue Wlo s'.basis = regValue Wlo s3b.basis ∧
      ∀ q, q ∉ Wlo ++ pool3b → s'.basis q = sR0.basis q := fun m4' =>
    hF4.2.2.2.2.2.2.2 pRev sR0 m4' hpermR hzR0
      (hR0_all _ (List.mem_append_right _ hbHi_pool))
      (fun q hq => hR0_all q (by
        rcases List.mem_append.mp (hWlo_sub q hq) with hm | hm
        · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm))
        · exact List.mem_append_right _ hm))
      (fun q hq _ => hR0_all q (List.mem_append_right _ (hperm_pool3b_sub q hq)))
  have hF4_pi := fusedBhiNormFwd_perm_inv Wlo o3a.bHi pool3b hWlo_len hF3b.1 hnd_f4
  rw [hf4] at hF4_pi; dsimp only at hF4_pi
  have hnd_r4 : (o3a.bHi :: (Wlo ++ fusedNormStWires normSt ++ pRev)).Nodup := by
    have hp : List.Perm (o3a.bHi :: (Wlo ++ fusedNormStWires normSt ++ pRev)) (o3a.bHi :: (Wlo ++ pool3b)) := by
      have h1 : List.Perm (fusedNormStWires normSt ++ pRev) pool3b := (hpermR.append_left _).trans hF4_pi.1
      simpa only [List.append_assoc] using (h1.append_left Wlo).cons o3a.bHi
    exact hp.nodup_iff.mpr hnd_f4
  obtain ⟨mR4_o, hmR4_o⟩ := fusedBhiNormRev0T_runSub Wlo o3a.bHi normSt pRev hWlo_len hnd_r4 hF4_pi.2 sR0
    (PhaseIndep.of_const fun m4' => (hR4_fn m4').1) (fun m4' => (hR4_fn m4').2.2.1) mR4
  have hpR5_eq : pR5 = (fusedBhiNormRev Wlo o3a.bHi normSt pRev).2 := by
    rw [← fusedBhiNormRev0T_snd Wlo o3a.bHi normSt pRev, hr4]
  have hp4R_eq : run p4R mR4 sR0 = run (fusedBhiNormRev Wlo o3a.bHi normSt pRev).1 mR4_o sR0 := by
    rw [← show (fusedBhiNormRev0T Wlo o3a.bHi normSt pRev).1 = p4R by rw [hr4]]; exact hmR4_o
  have hR4 := hR4_fn mR4_o; dsimp only at hR4
  rw [← hpR5_eq, ← hp4R_eq] at hR4
  set sR2 := run p4R mR4 sR0
  have hR2_s3b : ∀ q ∈ Whi ++ H ++ [C.ov512] ++ o1.wires ++ o2.wires ++ o3a.wires ++ o3b.wires, sR2.basis q = s3b.basis q := fun q hq => by
    by_cases hqW : q ∈ Wlo
    · exact (regValue_eq_iff Wlo sR2.basis s3b.basis).mp hR4.2.2.2.1 q hqW
    · have hq_not : q ∉ Wlo ++ pool3b := fun hm => by
        rcases List.mem_append.mp hm with hm | hm
        · exact hqW hm
        · exact not_mem_of_nodup_count_two hnd3b (fun w => by simp only [List.count_append]; clear * -; omega) hq hm
      rw [hR4.2.2.2.2 q hq_not, hR0_all q (hperm_3b_all.subset (List.mem_append_left _ hq)), hF4.2.2.2.2.2.2.1 q hq_not]
  -- R3b (`foldF3bRev0T` via `foldF3bRev0T_runSub`)
  have hR3b_fn : ∀ m3b',
      let res := foldF3bRev Wlo o3a.bHi o3b pR5
      let s' := run res.1 m3b' sR2
      s'.phase = sR2.phase ∧
      List.Perm res.2 pool3a ∧
      AllZero res.2 s'.basis ∧
      s'.basis o3a.bHi = false ∧
      (∀ q ∈ slice Wlo 66 256, s'.basis q = s3a.basis q) ∧
      ∀ q, q ∉ slice Wlo 66 256 ++ [o3a.bHi] ++ o3b.wires → s'.basis q = sR2.basis q := fun m3b' =>
    hF3b.2.2.2.2.2.2.2 pR5 sR2 m3b' hR4.2.1 hR4.2.2.1 (fun q hq => hR2_s3b q (by
      rcases List.mem_append.mp hq with hq | hq
      · rcases List.mem_append.mp hq with hq | hq
        · have hqW := mem_of_mem_slice hq
          simp only [Wlo, List.mem_cons] at hqW
          rcases hqW with rfl | rfl | rfl | hqW
          · simp [F1Out.wires]
          · simp [F1Out.wires]
          · simp [F1Out.wires]
          · simp [hqW]
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> simp [F3aOut.wires]
      · simp [hq]))
  have ho3b_cur_mem : o3b.curPropC ∈ o3a.u66 :: o3b.wires := by
    have hEq : o3b = (foldF3bFwd Wlo o3a.bHi o3a.u66 propBanks pool3a).2.1 := by rw [hf3b]
    rw [hEq]; unfold foldF3bFwd F3bOut.wires; dsimp only
    exact propKbcLoop_curPropC_mem Wlo propBanks 66 o3a.u66 o3a.bHi pool3a
  have hbK_ne : ∀ bk ∈ o3b.kPropBanks, bk.isKept = true → bk.bcout ≠ o3a.bHi := by
    have hEq : o3b = (foldF3bFwd Wlo o3a.bHi o3a.u66 propBanks pool3a).2.1 := by rw [hf3b]
    rw [hEq]; unfold foldF3bFwd; dsimp only
    exact propKbcLoop_kept_ne_bHi Wlo propBanks 66 o3a.u66 o3a.bHi pool3a (by omega)
      (not_mem_of_nodup_count_two hnd_f3b (a := [o3a.bHi]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp))
  have hnd3b_pR5 : (Whi ++ H ++ [C.ov512] ++ o1.wires ++ o2.wires ++ o3a.wires ++ o3b.wires ++ pR5).Nodup :=
    (hR4.2.1.append_left _).nodup_iff.mpr hnd3b
  have hcur_count : ∀ w, ([o3b.curPropC] : List Wire).count w ≤ ([o3a.u66] ++ o3b.wires).count w := fun w => by
    by_cases hw : w = o3b.curPropC
    · subst hw; simp only [count_cons_eq, List.count_nil, beq_self_eq_true, ↓reduceIte, Nat.zero_add]
      exact List.count_pos_iff.mpr (by simpa [List.singleton_append] using ho3b_cur_mem)
    · simp [count_cons_eq, Ne.symm hw]
  have hnd_r3b : (o3b.curPropC :: (slice Wlo o3b.propPos 256 ++ pR5 ++ [o3a.bHi])).Nodup :=
    nodup_of_count_le hnd3b_pR5 (fun w => by
      have h1 := count_slice_le Wlo o3b.propPos 256 w
      have h2 := hcur_count w
      have hWlo_c : Wlo.count w ≤ Whi.count w + o1.wires.count w := by
        simp only [Wlo, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega
      have h3a_c : ([o3a.u66] : List Wire).count w + ([o3a.bHi] : List Wire).count w ≤ o3a.wires.count w := by
        simp only [F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; omega
      simp only [List.count_append, count_cons_eq, List.count_nil] at h2 h3a_c ⊢; omega)
  have hbHi_not_Wlo : o3a.bHi ∉ Wlo :=
    not_mem_of_nodup_count_two hnd_f3b (a := [o3a.bHi]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp)
  have hbHi_not_pR5 : o3a.bHi ∉ pR5 := fun hm =>
    not_mem_of_nodup_count_two hnd_f3b (a := [o3a.bHi]) (fun w => by simp [List.count_append, count_cons_eq]; clear * -; omega) (by simp)
      (hF3b.2.1.subset (List.mem_append_right _ (hR4.2.1.subset hm)))
  obtain ⟨mR3b_o, hmR3b_o⟩ := foldF3bRev0T_runSub Wlo o3a.bHi o3b pR5 hWlo_len hnd_r3b hbHi_not_Wlo hbHi_not_pR5 hbK_ne sR2
    (fun m3b' => (hR3b_fn m3b').2.2.2.1) mR3b
  have hpR9_eq : pR9 = (foldF3bRev Wlo o3a.bHi o3b pR5).2 := by
    rw [← foldF3bRev0T_snd Wlo o3a.bHi o3b pR5 hWlo_len, hr3b]
  have hp3bR_eq : run p3bR mR3b sR2 = run (foldF3bRev Wlo o3a.bHi o3b pR5).1 mR3b_o sR2 := by
    rw [← show (foldF3bRev0T Wlo o3a.bHi o3b pR5).1 = p3bR by rw [hr3b]]; exact hmR3b_o
  have hR3b := hR3b_fn mR3b_o; dsimp only at hR3b
  rw [← hpR9_eq, ← hp3bR_eq] at hR3b
  set sR3 := run p3bR mR3b sR2
  have hR3_s3a : ∀ q ∈ slice Wlo 0 66 ++ Q ++ o3a.keptCore ++ [o3a.u66], sR3.basis q = s3a.basis q := fun q hq => by
    have hq_not_3b : q ∉ slice Wlo 66 256 ++ [o3a.bHi] ++ o3b.wires :=
      not_mem_of_nodup_count_two hnd3b (fun w => by
        have hsp : Wlo.count w = (slice Wlo 0 66).count w + (slice Wlo 66 256).count w := by
          have h1 := slice_append_split Wlo 0 66 256 (by decide) (by decide)
          have h2 : slice Wlo 0 256 = Wlo := by rw [slice_eq_drop Wlo 0 256 (by rw [hWlo_len]), List.drop_zero]
          rw [h2] at h1; rw [← List.count_append, ← h1]
        have hWlo_c : Wlo.count w ≤ Whi.count w + o1.wires.count w := by simp only [Wlo, F1Out.wires, List.count_append, count_cons_eq, List.count_nil]; omega
        have hQ_c : Q.count w ≤ H.count w + o2.wires.count w := by have h1 := count_slice_le H 224 256 w; simp only [Q, F2OutOv.wires, List.count_append, count_cons_eq, List.count_nil]; omega
        have h3a_c : o3a.keptCore.count w + ([o3a.u66] : List Wire).count w + ([o3a.bHi] : List Wire).count w = o3a.wires.count w := by
          simp only [F3aOut.keptCore, F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; omega
        simp only [List.count_append] at h3a_c ⊢; omega) hq
    have hq_in2 : q ∈ Whi ++ H ++ [C.ov512] ++ o1.wires ++ o2.wires ++ o3a.wires ++ o3b.wires := by
      rcases List.mem_append.mp hq with hq | hq
      · rcases List.mem_append.mp hq with hq | hq
        · rcases List.mem_append.mp hq with hq | hq
          · have hqW := mem_of_mem_slice hq; simp only [Wlo, List.mem_cons] at hqW
            rcases hqW with rfl | rfl | rfl | hqW
            · simp [F1Out.wires]
            · simp [F1Out.wires]
            · simp [F1Out.wires]
            · simp [hqW]
          · rcases List.mem_append.mp hq with hq | hq
            · simp [mem_of_mem_slice hq]
            · simp only [List.mem_singleton] at hq; subst hq; simp [F2OutOv.wires]
        · simp only [F3aOut.keptCore, List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp [F3aOut.wires]
      · simp only [List.mem_singleton] at hq; subst hq; simp [F3aOut.wires]
    rw [hR3b.2.2.2.2.2 q hq_not_3b, hR2_s3b q hq_in2, hF3b.2.2.2.2.1 q hq_not_3b]
  -- R3a (`foldF3aRev0T` via `foldF3aRev0T_runSub`)
  have hR3a_fn : ∀ m3a',
      let res := foldF3aRev Wlo Q o3a pR9
      let s' := run res.1 m3a' sR3
      s'.phase = sR3.phase ∧
      List.Perm res.2 pool2 ∧
      AllZero res.2 s'.basis ∧
      (∀ q ∈ slice Wlo 0 66, s'.basis q = s2.basis q) ∧
      ∀ q, q ∉ slice Wlo 0 66 ++ o3a.wires → s'.basis q = sR3.basis q := fun m3a' =>
    hF3a.2.2.2.2.2.2.2 pR9 sR3 m3a' hR3b.2.1 hR3b.2.2.1 hR3b.2.2.2.1 hR3_s3a
  have hnd3a_pR9 : (Whi ++ H ++ [C.ov512] ++ o1.wires ++ o2.wires ++ o3a.wires ++ pR9).Nodup :=
    (hR3b.2.1.append_left _).nodup_iff.mpr hnd3a
  have hnd_r3a : (Wlo ++ Q ++ o3a.wires ++ pR9).Nodup :=
    nodup_of_count_le hnd3a_pR9 (fun w => by
      have h1 := count_slice_le H 224 256 w
      simp only [Wlo, Q, F1Out.wires, F2OutOv.wires, List.count_append, count_cons_eq, List.count_nil]; omega)
  have hu66_mem_res : o3a.u66 ∈ (foldF3aRev Wlo Q o3a pR9).2 := by
    simp [foldF3aRev, release]
  obtain ⟨mR3a_o, hmR3a_o⟩ := foldF3aRev0T_runSub Wlo Q o3a pR9 hWlo_len
    (by rw [hR3b.2.1.length_eq]; have := hF3a.1; omega) hnd_r3a sR3
    (fun m3a' => (hR3a_fn m3a').2.2.1 o3a.u66 hu66_mem_res) mR3a
  have hpR19_eq : pR19 = (foldF3aRev Wlo Q o3a pR9).2 := by
    rw [← foldF3aRev0T_snd Wlo Q o3a pR9, hr3a]
  have hp3aR_eq : run p3aR mR3a sR3 = run (foldF3aRev Wlo Q o3a pR9).1 mR3a_o sR3 := by
    rw [← show (foldF3aRev0T Wlo Q o3a pR9).1 = p3aR by rw [hr3a]]; exact hmR3a_o
  have hR3a := hR3a_fn mR3a_o; dsimp only at hR3a
  rw [← hpR19_eq, ← hp3aR_eq] at hR3a
  set sR4 := run p3aR mR3a sR3
  have hR4_s2 : ∀ q ∈ Whi ++ H ++ [C.ov512] ++ o1.wires ++ o2.wires, sR4.basis q = s2.basis q := fun q hq => by
    by_cases hqW : q ∈ Wlo
    · by_cases hq66 : q ∈ slice Wlo 0 66
      · exact hR3a.2.2.2.1 q hq66
      · have hq_66_256 : q ∈ slice Wlo 66 256 := by
          have hfull : slice Wlo 0 256 = Wlo := by rw [slice_eq_drop Wlo 0 256 (by rw [hWlo_len]), List.drop_zero]
          rw [← hfull, slice_append_split Wlo 0 66 256 (by decide) (by decide)] at hqW
          rcases List.mem_append.mp hqW with hm | hm
          · exact False.elim (hq66 hm)
          · exact hm
        have hq_not_3a : q ∉ slice Wlo 0 66 ++ o3a.wires := fun hm => by
          rcases List.mem_append.mp hm with hm | hm
          · exact hq66 hm
          · exact not_mem_of_nodup_count_two hnd3a (fun w => by simp only [List.count_append]; clear * -; omega) hq hm
        rw [hR3a.2.2.2.2 q hq_not_3a, hR3b.2.2.2.2.1 q hq_66_256, hF3a.2.2.2.2.1 q hq_not_3a]
    · have hq_not_3a : q ∉ slice Wlo 0 66 ++ o3a.wires := fun hm => by
        rcases List.mem_append.mp hm with hm | hm
        · exact hqW (mem_of_mem_slice hm)
        · exact not_mem_of_nodup_count_two hnd3a (fun w => by simp only [List.count_append]; clear * -; omega) hq hm
      have hq_not_3b : q ∉ slice Wlo 66 256 ++ [o3a.bHi] ++ o3b.wires := fun hm => by
        rcases List.mem_append.mp hm with hm | hm
        · rcases List.mem_append.mp hm with hm | hm
          · exact hqW (mem_of_mem_slice hm)
          · exact not_mem_of_nodup_count_two hnd3a (fun w => by simp only [F3aOut.wires, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) hq hm
        · exact not_mem_of_nodup_count_two hnd3b (fun w => by simp only [List.count_append]; clear * -; omega) hq hm
      rw [hR3a.2.2.2.2 q hq_not_3a, hR3b.2.2.2.2.2 q hq_not_3b,
          hR2_s3b q (List.mem_append_left _ (List.mem_append_left _ hq)),
          hF3b.2.2.2.2.1 q hq_not_3b, hF3a.2.2.2.2.1 q hq_not_3a]
  -- R2
  have hR2 := hF2.2.2.2.2.2.2 pR19 sR4 mR2 hR3a.2.1 hR3a.2.2.1 (fun q hq => hR4_s2 q (by
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · simp [mem_of_mem_slice hq]
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [F1Out.wires]
    · simp [hq]))
  rw [hr2] at hR2; dsimp only at hR2
  set sR5 := run p2R mR2 sR4
  have hR5_s1 : ∀ q ∈ Whi ++ H ++ o1.wires, sR5.basis q = s1.basis q := fun q hq => by
    by_cases hq224 : q ∈ slice H 224 256
    · exact hR2.2.2.2.1 q hq224
    · have hq_in1 : q ∈ Whi ++ H ++ [C.ov512] ++ o1.wires := by
        rcases List.mem_append.mp hq with hq | hq
        · rcases List.mem_append.mp hq with hq | hq
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hq))
          · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hq))
        · exact List.mem_append_right _ hq
      have hq_in2 : q ∈ Whi ++ H ++ [C.ov512] ++ o1.wires ++ o2.wires := List.mem_append_left _ hq_in1
      have hq_not_f2 : q ∉ slice H 224 256 ++ o2.wires := fun hm => by
        rcases List.mem_append.mp hm with hm | hm
        · exact hq224 hm
        · exact not_mem_of_nodup_count_two hnd2 (fun w => by simp only [List.count_append]; clear * -; omega) hq_in1 hm
      rw [hR2.2.2.2.2 q hq_not_f2, hR4_s2 q hq_in2, hF2.2.2.2.2.1 q hq_not_f2]
  -- R1
  have hR1 := hF1.2.2.2.2.2.2.2.2.2 pR27 sR5 mR1 hR2.2.1 hR2.2.2.1 hR5_s1
  rw [hr1] at hR1; dsimp only at hR1
  set sR6 := run p1R mR1 sR5
  have hWhiH_rest : ∀ q ∈ Whi ++ H, sR6.basis q = s0.basis q := fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · exact (regValue_eq_iff Whi sR6.basis s0.basis).mp hR1.2.2.2.1 q hq
    · rw [hR1.2.2.2.2 q (not_mem_of_nodup_count_two hnd_f1 (fun w => by simp only [List.count_append]; clear * -; omega) hq),
          hR5_s1 q (by simp [hq]), hH_s1 q hq]
  refine ⟨by rw [hR1.1, hR2.1, hR3a.1, hR3b.1, hR4.1], hR1.2.1, hR1.2.2.1, hWhiH_rest, ?_⟩
  intro q hq
  have hq_Wlo : q ∉ Wlo := fun hm => hq (by
    rcases List.mem_append.mp (hWlo_sub q hm) with hm | hm
    · exact List.mem_append_left _ (List.mem_append_left _ hm)
    · exact List.mem_append_right _ hm)
  have hq_Whi : q ∉ Whi := fun hm => hq (List.mem_append_left _ (List.mem_append_left _ hm))
  have hq_H : q ∉ H := fun hm => hq (List.mem_append_left _ (List.mem_append_right _ hm))
  have hq_pool : q ∉ pool := fun hm => hq (List.mem_append_right _ hm)
  have hq_o2 : q ∉ o2.wires := fun hm => hq_pool (hF1.2.1.subset (List.mem_append_right _ (hF2.2.1.subset (List.mem_append_left _ hm))))
  have hq_o3a : q ∉ o3a.wires := fun hm => hq_pool (hF1.2.1.subset (List.mem_append_right _ (hF2.2.1.subset (List.mem_append_right _ (hF3a.2.1.subset (List.mem_append_left _ hm))))))
  have hq_bHi : q ≠ o3a.bHi := fun h => hq_o3a (by subst h; simp [F3aOut.wires])
  have hq_o3b : q ∉ o3b.wires := fun hm => hq_pool (hF1.2.1.subset (List.mem_append_right _ (hF2.2.1.subset (List.mem_append_right _ (hF3a.2.1.subset (List.mem_append_right _ (hF3b.2.1.subset (List.mem_append_left _ hm))))))))
  have hq_p3b : q ∉ pool3b := fun hm => hq_pool (hperm_pool3b_sub q hm)
  have hq_Wlo_sl : ∀ a b, q ∉ slice Wlo a b := fun a b hm => hq_Wlo (mem_of_mem_slice hm)
  have hq_H_sl : ∀ a b, q ∉ slice H a b := fun a b hm => hq_H (mem_of_mem_slice hm)
  rw [hR1.2.2.2.2 q (by simp [hq_Whi, hq_pool]),
      hR2.2.2.2.2 q (by simp [hq_H_sl 224 256, hq_o2]),
      hR3a.2.2.2.2 q (by simp [hq_Wlo_sl 0 66, hq_o3a]),
      hR3b.2.2.2.2.2 q (by simp [hq_Wlo_sl 66 256, hq_bHi, hq_o3b]),
      hR4.2.2.2.2 q (by simp [hq_Wlo, hq_p3b])]

attribute [local irreducible] toom4FoldFwdOv toom4FoldRevOv in
theorem fold_qprog_ov_roundtrip [Sem56Iface] (I : InterpRegs) (C : CascadeStateC)
    (out : List Wire) (G : Wire) (propBanks : Nat) (pool : Pool)
    (hout : out.length = 256)
    (hWhi : (slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
             slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64).length = 253)
    (hH : (slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
           slice I.c5Hi 0 63 ++ slice C.c6 0 128).length = 256)
    (hpb : propBanks ≤ 4) (hpoolLen : 74 ≤ pool.length)
    (hnd : (out ++ [G] ++
            (slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
             slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64) ++
            (slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
             slice I.c5Hi 0 63 ++ slice C.c6 0 128) ++ [C.ov512] ++ pool).Nodup)
    (s0 : State) (m : List Bool) (hpool : AllZero pool s0.basis)
    (hXlt : regValue out s0.basis < p)
    (hov : s0.basis C.ov512 = true →
      regValue (slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
        slice I.c5Hi 0 63 ++ slice C.c6 0 128) s0.basis < 2 ^ 193) :
    let Whi := slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
               slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64
    let H   := slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
               slice I.c5Hi 0 63 ++ slice C.c6 0 128
    let (pFoldF, fSt, p40) := toom4FoldFwdOv I C propBanks pool
    let (pQp, p41) := qprogTqCtrl0T G fSt.W_lo out p40
    let (pFoldR, p42) := toom4FoldRevOv fSt p41
    let sEnd := run (pFoldF ++ pQp ++ pFoldR) m s0
    sEnd.phase = s0.phase ∧
    List.Perm p42 pool ∧
    AllZero p42 sEnd.basis ∧
    regValue out sEnd.basis =
      p - 1 - ((regValue out s0.basis + p -
        (if s0.basis G then (1 + 8 * regValue Whi s0.basis + 2 ^ 256 * regValue H s0.basis +
          2 ^ 512 * (s0.basis C.ov512).toNat + secpC) % p else 0)) % p) ∧
    ∀ q, q ∉ out ++ pool → sEnd.basis q = s0.basis q := by
  set Whi := slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++
             slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64
  set H   := slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++
             slice I.c5Hi 0 63 ++ slice C.c6 0 128
  dsimp (config := { etaStruct := .none }) only
  rcases hfF : toom4FoldFwdOv I C propBanks pool with ⟨pFoldF, fSt, p40⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hfQ : qprogTqCtrl0T G fSt.W_lo out p40 with ⟨pQp, p41⟩
  dsimp (config := { etaStruct := .none }) only
  rcases hfR : toom4FoldRevOv fSt p41 with ⟨pFoldR, p42⟩
  dsimp (config := { etaStruct := .none }) only
  obtain ⟨m1, m2, m3, hrun3⟩ := run_append3 pFoldF pQp pFoldR m s0
  rw [hrun3]
  have hnd_fold : (Whi ++ H ++ [C.ov512] ++ pool).Nodup :=
    nodup_of_count_le hnd (fun w => by simp only [List.count_append]; clear * -; omega)
  have hFF := toom4FoldFwdOv_spec I C propBanks pool hWhi hH hpb hpoolLen hnd_fold s0 m1 hpool hov
  rw [hfF] at hFF; dsimp only at hFF
  obtain ⟨s1, hs1⟩ : ∃ z, run pFoldF m1 s0 = z := ⟨_, rfl⟩
  rw [hs1] at hFF ⊢
  have hnd_qp : (G :: (fSt.W_lo ++ out ++ p40)).Nodup := by
    have h1 : (fSt.W_lo ++ p40).Nodup := hFF.2.2.2.2.1
    have hsub : ∀ q ∈ fSt.W_lo ++ p40, q ∈ Whi ++ pool := fun q hq => by
      rcases List.mem_append.mp hq with hq | hq
      · exact hFF.2.2.1 q hq
      · exact List.mem_append_right _ (hFF.2.2.2.1 q hq)
    exact nodup_of_count_le hnd (fun w => by
      have hc := count_le_of_nodup_subset h1 hsub w
      simp only [List.count_append, count_cons_eq, List.count_nil] at hc ⊢; omega)
  have hout_s1 : ∀ q ∈ out, s1.basis q = s0.basis q := fun q hq =>
    hFF.2.2.2.2.2.2.2.2.1 q (not_mem_of_nodup_count_two hnd (fun w => by simp only [Whi, H, List.count_append]; clear * -; omega) hq)
  have hG_s1 : s1.basis G = s0.basis G :=
    hFF.2.2.2.2.2.2.2.2.1 G (not_mem_of_nodup_count_two hnd (fun w => by simp only [Whi, H, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega) (by simp : G ∈ [G]))
  have hWlt_s1 : regValue fSt.W_lo s1.basis < p := by
    rw [hFF.2.2.2.2.2.2.1]; exact Nat.mod_lt _ (by decide : 0 < p)
  have hOlt_s1 : regValue out s1.basis < p := by rw [regValue_congr out _ _ hout_s1]; exact hXlt
  have hQp := qprogTqCtrl0T_spec G fSt.W_lo out p40 hFF.1 hout (Nat.le_trans (by decide) hFF.2.1) hnd_qp s1 m2
    hFF.2.2.2.2.2.2.2.1 hWlt_s1 hOlt_s1
  rw [hfQ] at hQp; dsimp only at hQp
  obtain ⟨s2, hs2⟩ : ∃ z, run pQp m2 s1 = z := ⟨_, rfl⟩
  rw [hs2] at hQp ⊢
  have hR_agr : ∀ q ∈ Whi ++ H ++ [C.ov512] ++ pool, q ∉ p40 → s2.basis q = s1.basis q := fun q hq hqp40 =>
    hQp.2.2.2.2 q (fun hm => by
      rcases List.mem_append.mp hm with hm | hm
      · exact not_mem_of_nodup_count_two hnd (fun w => by simp only [List.count_append]; clear * -; omega) hm hq
      · exact hqp40 hm)
  have hFR := hFF.2.2.2.2.2.2.2.2.2 p41 s2 m3 hQp.1 hQp.2.2.2.1 hR_agr
  rw [hfR] at hFR; dsimp only at hFR
  obtain ⟨s3, hs3⟩ : ∃ z, run pFoldR m3 s2 = z := ⟨_, rfl⟩
  rw [hs3] at hFR ⊢
  have hout_s3 : regValue out s3.basis = regValue out s2.basis :=
    regValue_congr out s3.basis s2.basis (fun q hq =>
      hFR.2.2.2.2 q (not_mem_of_nodup_count_two hnd (fun w => by simp only [Whi, H, List.count_append]; clear * -; omega) hq))
  refine ⟨by rw [hFR.1, hQp.2.1, hFF.2.2.2.2.2.1], hFR.2.1, hFR.2.2.1, ?_, ?_⟩
  · rw [hout_s3, hQp.2.2.1, regValue_congr out _ _ hout_s1, hG_s1, hFF.2.2.2.2.2.2.1]
  · intro q hq
    by_cases hqWH : q ∈ Whi ++ H
    · exact hFR.2.2.2.1 q hqWH
    · have hq_out : q ∉ out := fun hm => hq (List.mem_append_left _ hm)
      have hq_pool : q ∉ pool := fun hm => hq (List.mem_append_right _ hm)
      have hq_p40 : q ∉ p40 := fun hm => hq_pool (hFF.2.2.2.1 q hm)
      have hq_WHP : q ∉ Whi ++ H ++ pool := fun hm => by
        rcases List.mem_append.mp hm with hm | hm
        · exact hqWH hm
        · exact hq_pool hm
      rw [hFR.2.2.2.2 q hq_WHP, hQp.2.2.2.2 q (by simp [hq_out, hq_p40]), hFF.2.2.2.2.2.2.2.2.1 q hq_WHP]

/-! ### 4E. Static Certificates for `toom4FoldFwdOv` and `toom4FoldRevOv` -/

def foldStateShapeOv (F : FoldStateOv) : FoldShape :=
  ⟨F.kf1.map (fun e => (e.pos, e.bsz)), F.kf2.map (fun e => (e.pos, e.bsz)),
   F.kf3.map (fun e => (e.pos, e.bsz)), F.kf4.map (fun e => (e.pos, e.bsz)),
   F.kf5.map (fun e => (e.pos, e.bsz)), F.propBanks,
   F.kPropBanks.map (fun b => (b.pos, b.bsz, b.isKept)), F.propPos,
   andChainStateShape F.normSt.stHi⟩

def toom4FoldFwdOvCnt (propBanks av : Nat) : Bool × Counts × FoldShape × Nat :=
  let (okf2, cf2, shf2, av2) := addKBCCnt 246 246 false true (av - 1)
  let (okf3, cf3, shf3, av4) := subKBCCnt 250 250 false true (av2 - 1)
  let (okf4, cf4, shf4, av6) := addKBCCnt 252 252 false true (av4 - 1)
  let (okf1, cf1, shf1, av8) := addKBCCnt 224 224 false true (av6 - 1)
  let (okf5, cf5, shf5, av11) := addKBCCnt 255 255 true true (av8 - 3 - 1)
  let (okSpB, cSpB, av12) := buildSPosV2Cnt av11
  let av15 := av12 - 1 + 33
  let av21 := av15 - 1
  let av27 := av21 - 7
  let (okP1, cP1, kPbSh, propPos, av34) := propKbcLoopCnt propBanks 66 av27
  let (okP2, cP2, av35) := foldProp2Cnt propPos av34
  let (okNorm, cNorm, shNorm, av44) := fusedBhiNormFwdCnt av35
  let ok :=
    decide (1 ≤ av) && okf2 && decide (1 ≤ av2) && okf3 && decide (1 ≤ av4) && okf4 &&
    decide (1 ≤ av6) && okf1 && decide (3 ≤ av8) && decide (1 ≤ av8 - 3) && okf5 &&
    okSpB && decide (10 ≤ av12) && decide (41 ≤ av21) && okP1 && okP2 && okNorm
  let cF1 := cf2.add cf3 |>.add cf4 |>.add cf1 |>.add ⟨0, 0, 2⟩ |>.add cf5
  let cF2 := cSpB.add (addGidneyCnt 10 10 true true) |>.add unbuildSPosV2Cnt
    |>.add (addGidneyCnt 0 22 true true) |>.add ⟨0, 0, 6⟩
  let cF3a := (addGidneyCnt 33 34 false true).add (addGidneyCnt 33 33 false true)
    |>.add (subGidneyCnt 33 33 false true) |>.add (addGidneyCnt 33 33 false true)
    |>.add (addGidneyCnt 33 33 false true) |>.add ⟨1, 0, 6⟩
    |>.add (addGidneyOptCnt v33Mask 33 false true) |>.add ⟨0, 1, 4⟩
  let cF3b := cP1.add cP2
  let cnt := cF1.add cF2 |>.add cF3a |>.add cF3b |>.add cNorm
  (ok, cnt, ⟨shf1, shf2, shf3, shf4, shf5, propBanks, kPbSh, propPos, shNorm⟩, av44)

def toom4FoldRevOvCnt (sh : FoldShape) (av : Nat) : Bool × Counts × Nat :=
  let (okNormR, cNormR, av5) := fusedBhiNormRev0TCnt sh.normSt av
  let (okPropR, cPropR, av9) := foldPropRev0TCnt sh.propPos sh.kPropBanks.reverse av5
  let av19 := av9 + 7
  let av23 := av19 + 1
  let (okSpB, cSpB, av24) := buildSPosV2Cnt av23
  let av27 := av24 + 1 + 33
  let (okf5R, cf5R, av28) := addKBCRevCout0TCnt 255 255 sh.kf5 true av27
  let (okf1R, cf1R, av30) := addKBCRevCout0TCnt 224 224 sh.kf1 false (3 + (av28 + 1))
  let (okf4R, cf4R, av32) := addKBCRevCout0TCnt 252 252 sh.kf4 false (av30 + 1)
  let (okf3R, cf3R, av34) := subKBCRevCout0TCnt 250 250 sh.kf3 false (av32 + 1)
  let (okf2R, cf2R, av36) := addKBCRevCout0TCnt 246 246 sh.kf2 false (av34 + 1)
  let ok :=
    okNormR && okPropR && decide (34 ≤ av9) && okSpB && decide (9 ≤ av24) &&
    okf5R && okf1R && okf4R && okf3R && okf2R
  let cF3aR := (⟨1, 0, 6⟩ : Counts).add (subGidneyOptCout0TCnt v33Mask 33 false) |>.add ⟨0, 1, 4⟩
    |>.add (subGidneyCout0TCnt 33 33 false) |>.add (subGidneyCout0TCnt 33 33 false)
    |>.add (addGidneyCout0TCnt 33 33 false) |>.add (subGidneyCout0TCnt 33 33 false)
    |>.add (subGidneyCout0TCnt 33 34 false)
  let cF2R := (⟨0, 0, 6⟩ : Counts).add (subGidneyCout0TCnt 0 22 true) |>.add cSpB
    |>.add (subGidneyCout0TCnt 10 10 true) |>.add unbuildSPosV2Cnt
  let cF1R := cf5R.add ⟨0, 0, 2⟩ |>.add cf1R |>.add cf4R |>.add cf3R |>.add cf2R
  let cnt := cNormR.add cPropR |>.add cF3aR |>.add cF2R |>.add cF1R
  (ok, cnt, av36 + 1)

def FoldInvOv (I : InterpRegs) (C : CascadeStateC) (F : FoldStateOv) : Prop :=
  F.W_hi253.length = 253 ∧
  F.H.length = 256 ∧
  F.W_lo = F.w0 :: F.w1_l :: F.w2_l :: F.W_hi253 ∧
  F.Q = slice F.H 224 256 ++ [F.q32] ∧
  F.ov512 = C.ov512 ∧
  (∀ w, F.W_hi253.count w + F.H.count w + [C.ov512].count w ≤
    (W4_Toom4_Square.interpRegsWires I ++ cascadeExtraWiresC C).count w) ∧
  AndChainInv (F.normSt.loGe :: slice F.W_lo 33 256) F.normSt.stHi ∧
  F.propPos ≤ 256 ∧
  PropBankRevInv [F.u66, F.bHi] F.kPropBanks.reverse ∧
  (∀ w, [F.curPropC].count w ≤ ([F.u66] ++ propBankWires F.kPropBanks).count w)

private theorem propKbcLoop_pos_le_ov (Wlo : List Wire) :
    ∀ (n pos : Nat) (c bHi : Wire) (p : Pool), pos ≤ 256 →
      (propKbcLoop n Wlo pos c bHi p).2.2.1 ≤ 256 := by
  intro n; induction n with
  | zero => intro pos _ _ _ hp; unfold propKbcLoop; exact hp
  | succ m ih =>
    intro pos c bHi p hp; unfold propKbcLoop; dsimp only
    split
    · exact Nat.le_refl _
    · exact ih _ _ _ _ (by omega)

private theorem f2OvCx_stat {U : List Wire} (H : List Wire) (ov512 q32 : Wire)
    (hH : H.length = 256) (hctx : CtxOK U (H ++ [ov512, q32])) :
    ProgStat U (f2OvCx H ov512 q32) ⟨0, 0, 6⟩ := by
  have hovU : ov512 ∈ U := hctx.mem_of_count_le (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
  have hqU : q32 ∈ U := hctx.mem_of_count_le (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
  have hov_ne_q : ov512 ≠ q32 := hctx.ne_of_count_le (fun w => by simp only [List.count_append, count_cons_eq, List.count_nil]; clear * -; omega)
  have hbit : ∀ k, k < 256 → (H.drop k).headD 0 ∈ U ∧ ov512 ≠ (H.drop k).headD 0 := fun k hk => by
    have hle := W4_Toom4_Square.count_drop_headD_le (l := H) (k := k) (by omega)
    exact ⟨hctx.mem_of_count_le (fun w => by have _o1 := hle w; simp only [List.count_append]; clear * - _o1; omega),
           hctx.ne_of_count_le (fun w => by have h1 := hle w; simp only [List.count_append, count_cons_eq, List.count_nil] at h1 ⊢; omega)⟩
  have c1 := ProgStat.CX hovU (hbit 228 (by decide)).1 (hbit 228 (by decide)).2
  have c2 := ProgStat.CX hovU (hbit 230 (by decide)).1 (hbit 230 (by decide)).2
  have c3 := ProgStat.CX hovU (hbit 231 (by decide)).1 (hbit 231 (by decide)).2
  have c4 := ProgStat.CX hovU (hbit 232 (by decide)).1 (hbit 232 (by decide)).2
  have c5 := ProgStat.CX hovU (hbit 233 (by decide)).1 (hbit 233 (by decide)).2
  have c6 := ProgStat.CX hovU hqU hov_ne_q
  exact (c1.append c2 |>.append c3 |>.append c4 |>.append c5 |>.append c6).of_eq rfl

private theorem foldProp2_stat_ov {U : List Wire} (Wlo : List Wire) (propPos : Nat)
    (hposLe : propPos ≤ 256) (curPropC bHi : Wire) (p34 : Pool)
    (hctx : CtxOK U (Wlo ++ [curPropC, bHi] ++ p34)) (hW : Wlo.length = 256)
    (hok : (foldProp2Cnt propPos p34.length).1 = true) :
    let r := if propPos < 256 then
        let (pd, p34a) := dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p34
        (notReg (slice Wlo propPos 256) ++ pd ++ notReg (slice Wlo propPos 256), p34a)
      else ([], p34)
    ProgStat U r.1 (foldProp2Cnt propPos p34.length).2.1 ∧
    r.2.length = (foldProp2Cnt propPos p34.length).2.2 ∧
    ∀ w, r.2.count w = p34.count w := by
  unfold foldProp2Cnt at hok ⊢
  by_cases hlt : propPos < 256
  · simp (config := { etaStruct := .none }) only [hlt, ↓reduceIte] at hok ⊢
    obtain ⟨_r, hs⟩ : ∃ z, dec1KbankCnt (256 - propPos) true p34.length = z := ⟨_, rfl⟩; rw [hs] at hok ⊢; rcases _r with ⟨okD, cD, avD⟩
    dsimp (config := { etaStruct := .none }) only at hok ⊢
    have hS : (slice Wlo propPos 256).length = 256 - propPos := slice_length_of_le Wlo propPos 256 (by omega)
    have hD := dec1Kbank_stat (slice Wlo propPos 256) curPropC (some bHi) p34
      (hctx.of_count_le fun w => by have hz1 := count_slice_le Wlo propPos 256 w; simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil]; omega)
      (by rw [hS, Option.isSome_some, hs]; exact hok)
    rcases he : dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p34 with ⟨pd, p34a⟩
    rw [he, hS, Option.isSome_some, hs] at hD; dsimp (config := { etaStruct := .none }) only at hD ⊢
    have hN := notReg_stat (slice Wlo propPos 256) (fun w hw => hctx.sub w (by simp [List.mem_of_mem_drop (List.mem_of_mem_take hw)]))
    rw [hS] at hN
    exact ⟨hN.append hD.1 |>.append hN, hD.2.1, hD.2.2⟩
  · simp only [hlt, ↓reduceIte]; exact ⟨ProgStat.nil U, trivial, fun _ => trivial⟩


set_option maxHeartbeats 4000000 in
set_option maxHeartbeats 4000000 in
theorem toom4FoldFwdOv_stat {U : List Wire} (I : InterpRegs) (C : CascadeStateC) (propBanks : Nat) (pool : Pool)
    (hctx : CtxOK U (W4_Toom4_Square.interpRegsWires I ++ cascadeExtraWiresC C ++ pool))
    (hI : OptSquareR34.InterpRegsLenR34 I) (hc6 : C.c6 = C.c6_0 :: C.c6_1 :: I.r6Hi)
    (hok : (toom4FoldFwdOvCnt propBanks pool.length).1 = true) :
    ProgStat U (toom4FoldFwdOv I C propBanks pool).1 (toom4FoldFwdOvCnt propBanks pool.length).2.1 ∧
    foldStateShapeOv (toom4FoldFwdOv I C propBanks pool).2.1 = (toom4FoldFwdOvCnt propBanks pool.length).2.2.1 ∧
    (toom4FoldFwdOv I C propBanks pool).2.2.length = (toom4FoldFwdOvCnt propBanks pool.length).2.2.2 ∧
    FoldInvOv I C (toom4FoldFwdOv I C propBanks pool).2.1 ∧
    ∀ w, (foldStateWiresOv (toom4FoldFwdOv I C propBanks pool).2.1).count w +
      (toom4FoldFwdOv I C propBanks pool).2.2.count w = pool.count w := by
  unfold toom4FoldFwdOvCnt at hok ⊢
  obtain ⟨_r, hsf2⟩ : ∃ z, addKBCCnt 246 246 false true (pool.length - 1) = z := ⟨_, rfl⟩; rw [hsf2] at hok ⊢; rcases _r with ⟨okf2, cf2, shf2, av2⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsf3⟩ : ∃ z, subKBCCnt 250 250 false true (av2 - 1) = z := ⟨_, rfl⟩; rw [hsf3] at hok ⊢; rcases _r with ⟨okf3, cf3, shf3, av4⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsf4⟩ : ∃ z, addKBCCnt 252 252 false true (av4 - 1) = z := ⟨_, rfl⟩; rw [hsf4] at hok ⊢; rcases _r with ⟨okf4, cf4, shf4, av6⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsf1⟩ : ∃ z, addKBCCnt 224 224 false true (av6 - 1) = z := ⟨_, rfl⟩; rw [hsf1] at hok ⊢; rcases _r with ⟨okf1, cf1, shf1, av8⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsf5⟩ : ∃ z, addKBCCnt 255 255 true true (av8 - 3 - 1) = z := ⟨_, rfl⟩; rw [hsf5] at hok ⊢; rcases _r with ⟨okf5, cf5, shf5, av11⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsSpB⟩ : ∃ z, buildSPosV2Cnt av11 = z := ⟨_, rfl⟩; rw [hsSpB] at hok ⊢; rcases _r with ⟨okSpB, cSpB, av12⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsP1⟩ : ∃ z, propKbcLoopCnt propBanks 66 (av12 - 1 + 33 - 1 - 7) = z := ⟨_, rfl⟩; rw [hsP1] at hok ⊢; rcases _r with ⟨okP1, cP1, kPbSh, propPosS, av34⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsP2⟩ : ∃ z, foldProp2Cnt propPosS av34 = z := ⟨_, rfl⟩; rw [hsP2] at hok ⊢; rcases _r with ⟨okP2, cP2, av35⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsNorm⟩ : ∃ z, fusedBhiNormFwdCnt av35 = z := ⟨_, rfl⟩; rw [hsNorm] at hok ⊢; rcases _r with ⟨okNorm, cNorm, shNorm, av44⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ok1, okf2⟩, ok3⟩, okf3⟩, ok5⟩, okf4⟩, ok7⟩, okf1⟩, ok9⟩, ok10⟩, okf5⟩, okSpB⟩, ok12⟩, ok21⟩, okP1⟩, okP2⟩, okNorm⟩ := hok
  generalize hav15 : av12 - 1 + 33 = av15 at hsP1 ok21
  obtain ⟨hr0_l, hc1_l, hc2_l, hc3_l, hc4_l, hc5_l, hr6_l⟩ := hI
  have hc6_l : C.c6.length = 128 := by rw [hc6]; simp [hr6_l]
  unfold toom4FoldFwdOv foldF1FwdReord foldF2FwdOv foldF3aFwd foldF3bFwd
  dsimp (config := { etaStruct := .none }) only
  set Whi := slice I.r0Hi 0 61 ++ [((I.r0Hi.drop 61).headD 0)] ++ slice I.c1Hi 0 63 ++ slice I.c2 0 64 ++ slice I.c3 0 64
  set H   := slice I.c4 0 64 ++ [((I.c4.drop 64).headD 0)] ++ slice I.c5Hi 0 63 ++ slice C.c6 0 128
  have hWhi_l : Whi.length = 253 := by
    dsimp only [Whi]; simp only [List.length_append, List.length_singleton]
    rw [slice_length_of_le I.r0Hi 0 61 (by omega), slice_length_of_le I.c1Hi 0 63 (by omega),
        slice_length_of_le I.c2 0 64 (by omega), slice_length_of_le I.c3 0 64 (by omega)]
  have hH_l : H.length = 256 := by
    dsimp only [H]; simp only [List.length_append, List.length_singleton]
    rw [slice_length_of_le I.c4 0 64 (by omega), slice_length_of_le I.c5Hi 0 63 (by omega),
        slice_length_of_le C.c6 0 128 (by omega)]
  have hWH_le : ∀ w, Whi.count w + H.count w + [C.ov512].count w ≤
      (W4_Toom4_Square.interpRegsWires I ++ cascadeExtraWiresC C).count w := fun w => by
    have hr0 := W4_Toom4_Square.count_drop_headD_split (l := I.r0Hi) (k := 61) (by omega) w
    have hc4 := W4_Toom4_Square.count_drop_headD_split (l := I.c4) (k := 64) (by omega) w
    have hs1 := count_slice_le I.c1Hi 0 63 w; have hs2 := count_slice_le I.c2 0 64 w
    have hs3 := count_slice_le I.c3 0 64 w; have hs5 := count_slice_le I.c5Hi 0 63 w
    have hs6 := count_slice_le C.c6 0 128 w
    have hc6c : C.c6.count w = [C.c6_0].count w + [C.c6_1].count w + I.r6Hi.count w := by
      rw [hc6]; simp only [count_cons_eq, List.count_nil]; omega
    have h0eq : slice I.r0Hi 0 61 = I.r0Hi.take 61 := by simp [slice]
    have h4eq : slice I.c4 0 64 = I.c4.take 64 := by simp [slice]
    dsimp only [Whi, H]; rw [h0eq, h4eq]
    simp only [W4_Toom4_Square.interpRegsWires, cascadeExtraWiresC, keptWires, List.count_append, count_cons_eq, List.count_nil] at *
    omega
  have hctxWH : CtxOK U (Whi ++ H ++ [C.ov512] ++ pool) :=
    hctx.of_count_le fun w => by have hz := hWH_le w; simp only [List.count_append] at *; omega
  clear_value Whi H
  -- Step F1 Reordered: pf2, pf3, pf4, pf1, X w0, pf5
  have ha := alloc1_spec pool (of_decide_eq_true ok1)
  rcases he : alloc1 pool with ⟨b2, p1⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  have hH2 : (slice H 0 246).length = 246 := slice_length_of_le H 0 246 (by omega)
  have hW2 : (slice Whi 7 253).length = 246 := slice_length_of_le Whi 7 253 (by omega)
  have hf2 := addKBC_stat (slice H 0 246) (slice Whi 7 253) none (some b2) p1
    (hctxWH.of_count_le fun w => by have _o1 := count_slice_le H 0 246 w; have _o2 := count_slice_le Whi 7 253 w; have _o3 := ha.2 w; simp only [optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, List.count_nil]; clear * - _o1 _o2 _o3; omega)
    (by rw [hH2, hW2, Option.isSome_none, Option.isSome_some, ha.1, hsf2]; exact okf2)
  rcases he : addKBC (slice H 0 246) (slice Whi 7 253) none (some b2) p1 with ⟨pf2, kf2, p2⟩
  rw [he, hH2, hW2, Option.isSome_none, Option.isSome_some, ha.1, hsf2] at hf2; dsimp (config := { etaStruct := .none }) only at hf2 ⊢; clear he
  have hp2_c : ∀ w, [b2].count w + (kf2.map BankEntry.kc).count w + p2.count w = pool.count w := fun w => by have _o1 := ha.2 w; have _o2 := hf2.2.2.2 w; clear * - _o1 _o2; omega
  obtain ⟨hPf2, hSf2, hp2_l, _⟩ := hf2; clear ha hH2 hW2 hsf2
  have ha := alloc1_spec p2 (by rw [hp2_l]; exact of_decide_eq_true ok3)
  rcases he : alloc1 p2 with ⟨b3, p3⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  have hH3 : (slice H 0 250).length = 250 := slice_length_of_le H 0 250 (by omega)
  have hW3 : (slice Whi 3 253).length = 250 := slice_length_of_le Whi 3 253 (by omega)
  have hf3 := subKBC_stat (slice H 0 250) (slice Whi 3 253) none (some b3) p3
    (hctxWH.of_count_le fun w => by have _o1 := count_slice_le H 0 250 w; have _o2 := count_slice_le Whi 3 253 w; have _o3 := hp2_c w; have _o4 := ha.2 w; simp only [optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, List.count_nil]; clear * - _o1 _o2 _o3 _o4; omega)
    (by rw [hH3, hW3, Option.isSome_none, Option.isSome_some, ha.1, hp2_l, hsf3]; exact okf3)
  rcases he : subKBC (slice H 0 250) (slice Whi 3 253) none (some b3) p3 with ⟨pf3, kf3, p4⟩
  rw [he, hH3, hW3, Option.isSome_none, Option.isSome_some, ha.1, hp2_l, hsf3] at hf3; dsimp (config := { etaStruct := .none }) only at hf3 ⊢; clear he
  have hp4_c : ∀ w, [b2].count w + [b3].count w + (kf2.map BankEntry.kc).count w + (kf3.map BankEntry.kc).count w + p4.count w = pool.count w := fun w => by have _o1 := hp2_c w; have _o2 := ha.2 w; have _o3 := hf3.2.2.2 w; clear * - _o1 _o2 _o3; omega
  obtain ⟨hPf3, hSf3, hp4_l, _⟩ := hf3; clear ha hH3 hW3 hp2_c hp2_l hsf3
  have ha := alloc1_spec p4 (by rw [hp4_l]; exact of_decide_eq_true ok5)
  rcases he : alloc1 p4 with ⟨b4, p5⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  have hH4 : (slice H 0 252).length = 252 := slice_length_of_le H 0 252 (by omega)
  have hW4 : (slice Whi 1 253).length = 252 := slice_length_of_le Whi 1 253 (by omega)
  have hf4 := addKBC_stat (slice H 0 252) (slice Whi 1 253) none (some b4) p5
    (hctxWH.of_count_le fun w => by have _o1 := count_slice_le H 0 252 w; have _o2 := count_slice_le Whi 1 253 w; have _o3 := hp4_c w; have _o4 := ha.2 w; simp only [optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, List.count_nil]; clear * - _o1 _o2 _o3 _o4; omega)
    (by rw [hH4, hW4, Option.isSome_none, Option.isSome_some, ha.1, hp4_l, hsf4]; exact okf4)
  rcases he : addKBC (slice H 0 252) (slice Whi 1 253) none (some b4) p5 with ⟨pf4, kf4, p6⟩
  rw [he, hH4, hW4, Option.isSome_none, Option.isSome_some, ha.1, hp4_l, hsf4] at hf4; dsimp (config := { etaStruct := .none }) only at hf4 ⊢; clear he
  have hp6_c : ∀ w, [b2].count w + [b3].count w + [b4].count w + (kf2.map BankEntry.kc).count w + (kf3.map BankEntry.kc).count w + (kf4.map BankEntry.kc).count w + p6.count w = pool.count w := fun w => by have _o1 := hp4_c w; have _o2 := ha.2 w; have _o3 := hf4.2.2.2 w; clear * - _o1 _o2 _o3; omega
  obtain ⟨hPf4, hSf4, hp6_l, _⟩ := hf4; clear ha hH4 hW4 hp4_c hp4_l hsf4
  have ha := alloc1_spec p6 (by rw [hp6_l]; exact of_decide_eq_true ok7)
  rcases he : alloc1 p6 with ⟨b1, p7⟩; rw [he] at ha; dsimp (config := { etaStruct := .none }) only at ha ⊢; clear he
  have hH1 : (slice H 0 224).length = 224 := slice_length_of_le H 0 224 (by omega)
  have hW1 : (slice Whi 29 253).length = 224 := slice_length_of_le Whi 29 253 (by omega)
  have hf1 := addKBC_stat (slice H 0 224) (slice Whi 29 253) none (some b1) p7
    (hctxWH.of_count_le fun w => by have _o1 := count_slice_le H 0 224 w; have _o2 := count_slice_le Whi 29 253 w; have _o3 := hp6_c w; have _o4 := ha.2 w; simp only [optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, List.count_nil]; clear * - _o1 _o2 _o3 _o4; omega)
    (by rw [hH1, hW1, Option.isSome_none, Option.isSome_some, ha.1, hp6_l, hsf1]; exact okf1)
  rcases he : addKBC (slice H 0 224) (slice Whi 29 253) none (some b1) p7 with ⟨pf1, kf1, p8⟩
  rw [he, hH1, hW1, Option.isSome_none, Option.isSome_some, ha.1, hp6_l, hsf1] at hf1; dsimp (config := { etaStruct := .none }) only at hf1 ⊢; clear he
  have hp8_c : ∀ w, [b1].count w + [b2].count w + [b3].count w + [b4].count w +
      (kf1.map BankEntry.kc).count w + (kf2.map BankEntry.kc).count w +
      (kf3.map BankEntry.kc).count w + (kf4.map BankEntry.kc).count w + p8.count w = pool.count w := fun w => by have _o1 := hp6_c w; have _o2 := ha.2 w; have _o3 := hf1.2.2.2 w; clear * - _o1 _o2 _o3; omega
  obtain ⟨hPf1, hSf1, hp8_l, _⟩ := hf1; clear ha hH1 hW1 hp6_c hp6_l hsf1
  have ha3 := alloc3_spec p8 (by rw [hp8_l]; exact of_decide_eq_true ok9)
  rcases he : alloc3 p8 with ⟨w0, w1l, w2l, p9⟩; rw [he] at ha3; dsimp (config := { etaStruct := .none }) only at ha3 ⊢; clear he
  have hh0_split : ∀ w, [H.headD 0].count w + (slice H 1 256).count w ≤ H.count w := fun w => by
    have hsp := W4_Toom4_Square.count_drop_headD_split (l := H) (k := 0) (by omega) w
    have htk := count_take_le (H.drop 1) 255 w
    simp only [List.take_zero, List.drop_zero, List.count_nil, Nat.zero_add] at hsp
    change [H.headD 0].count w + ((H.drop 1).take 255).count w ≤ H.count w
    omega
  have hw0U : w0 ∈ U := hctxWH.mem_of_count_le fun w => by have _o1 := hp8_c w; have _o2 := ha3.2 w; simp only [List.count_append]; clear * - _o1 _o2; omega
  have hh0U : H.headD 0 ∈ U := hctxWH.mem_of_count_le fun w => by have _o1 := hh0_split w; simp only [List.count_append]; clear * - _o1; omega
  have hh0_ne_w0 : H.headD 0 ≠ w0 := hctxWH.ne_of_count_le fun w => by
    have h1 := hh0_split w; have h2 := hp8_c w; have h3 := ha3.2 w
    simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h2 h3 ⊢; omega
  have hXw0 : ProgStat U [.X w0, .CX (H.headD 0) w0] ⟨0, 0, 2⟩ :=
    ((ProgStat.X hw0U).append (ProgStat.CX hh0U hw0U hh0_ne_w0)).of_eq rfl
  have ha5 := alloc1_spec p9 (by rw [ha3.1, hp8_l]; exact of_decide_eq_true ok10)
  rcases he : alloc1 p9 with ⟨b5, p10⟩; rw [he] at ha5; dsimp (config := { etaStruct := .none }) only at ha5 ⊢; clear he
  have hH5 : (slice H 1 256).length = 255 := slice_length_of_le H 1 256 (by omega)
  have hW5 : (w1l :: w2l :: Whi).length = 255 := by simp [hWhi_l]
  have hf5 := addKBC_stat (slice H 1 256) (w1l :: w2l :: Whi) (some (H.headD 0)) (some b5) p10
    (hctxWH.of_count_le fun w => by have h1 := hh0_split w; have h2 := hp8_c w; have h3 := ha3.2 w; have h4 := ha5.2 w; simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil] at h1 h2 h3 h4 ⊢; omega)
    (by rw [hH5, hW5, Option.isSome_some, Option.isSome_some, ha5.1, ha3.1, hp8_l, hsf5]; exact okf5)
  rcases he : addKBC (slice H 1 256) (w1l :: w2l :: Whi) (some (H.headD 0)) (some b5) p10 with ⟨pf5, kf5, p11⟩
  rw [he, hH5, hW5, Option.isSome_some, Option.isSome_some, ha5.1, ha3.1, hp8_l, hsf5] at hf5; dsimp (config := { etaStruct := .none }) only at hf5 ⊢; clear he
  set Wlo := w0 :: w1l :: w2l :: Whi
  have hWlo_eq : Wlo = w0 :: w1l :: w2l :: Whi := rfl
  have hWlo_l : Wlo.length = 256 := by simp [Wlo, hWhi_l]
  have hWlo_c : ∀ w, Wlo.count w = [w0].count w + [w1l].count w + [w2l].count w + Whi.count w := fun w => by simp only [Wlo, count_cons_eq, List.count_nil]; clear * -; omega
  clear_value Wlo
  let kwF := fun w => [w0].count w + [w1l].count w + [w2l].count w + [b1].count w + [b2].count w + [b3].count w + [b4].count w + [b5].count w +
    (kf1.map BankEntry.kc).count w + (kf2.map BankEntry.kc).count w + (kf3.map BankEntry.kc).count w + (kf4.map BankEntry.kc).count w + (kf5.map BankEntry.kc).count w
  have hp11_c : ∀ w, kwF w + p11.count w = pool.count w := fun w => by dsimp only [kwF]; have := hp8_c w; have := ha3.2 w; have := ha5.2 w; have := hf5.2.2.2 w; omega
  obtain ⟨hPf5, hSf5, hp11_l, _⟩ := hf5; clear ha3 ha5 hH5 hW5 hp8_c hp8_l hsf5 hh0_split hw0U hh0U hh0_ne_w0
  -- Step F2Ov
  have hSpB := buildSPosV2_stat H b1 b2 b3 b4 b5 p11
    (hctxWH.of_count_le fun w => by have := hp11_c w; dsimp only [kwF] at this; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega)
    hH_l (by rw [hp11_l, hsSpB]; exact okSpB)
  rcases he : buildSPosV2 H b1 b2 b3 b4 b5 p11 with ⟨pSpB, stSp, p12⟩
  rw [he, hp11_l, hsSpB] at hSpB; dsimp (config := { etaStruct := .none }) only at hSpB ⊢; clear he
  obtain ⟨hPSpB, hStU, hStV, hStW, hStSp, hp12_l, hp12_c0⟩ := hSpB; clear hsSpB
  have hav12_10 : 10 ≤ av12 := of_decide_eq_true ok12
  have ha13 := alloc1_spec p12 (by rw [hp12_l]; omega)
  rcases he : alloc1 p12 with ⟨kF2, p13⟩; rw [he] at ha13; dsimp (config := { etaStruct := .none }) only at ha13 ⊢; clear he
  have ha13a := alloc_spec 9 p13 (by rw [ha13.1, hp12_l]; omega)
  rcases he : alloc 9 p13 with ⟨cs9, p13a⟩; rw [he] at ha13a; dsimp (config := { etaStruct := .none }) only at ha13a ⊢; clear he
  have hH224 : (slice H 224 234).length = 10 := slice_length_of_le H 224 234 (by omega)
  have hspc : ∀ w, stSp.sp.count w ≤ (sPosV2StWires stSp).count w := fun w => by simp only [sPosV2StWires, List.count_append]; clear * -; omega
  have hAddLo := addGidney_stat stSp.sp (slice H 224 234) cs9 (some C.ov512) (some kF2)
    (hctxWH.of_count_le fun w => by
      have := hp11_c w; have := hp12_c0 w; have := ha13.2 w; have := ha13a.2.2 w; have := count_slice_le H 224 234 w; have := hspc w
      dsimp only [kwF] at *; simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil] at *; omega)
    (by rw [hH224, ha13a.1])
  rw [hStSp, hH224, Option.isSome_some] at hAddLo
  have hr14 := release_spec cs9 p13a
  obtain ⟨p14, he⟩ : ∃ z, release cs9 p13a = z := ⟨_, rfl⟩; rw [he] at hr14 ⊢; clear he
  have hp14_l : p14.length = av12 - 1 := by rw [hr14.1, ha13a.1, ha13a.2.1, ha13.1, hp12_l]; omega
  have hp14_c : ∀ w, [kF2].count w + p14.count w = p12.count w := fun w => by have _o1 := ha13.2 w; have _o2 := ha13a.2.2 w; have _o3 := hr14.2 w; clear * - _o1 _o2 _o3; omega
  clear ha13 ha13a hr14 hH224 hspc
  have hSpU := unbuildSPosV2_stat H b1 b2 b3 b4 b5 stSp p14
    (hctxWH.of_count_le fun w => by have := hp11_c w; have := hp12_c0 w; have := hp14_c w; dsimp only [kwF] at *; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega)
    hH_l hStU hStV hStW hStSp
  rcases he : unbuildSPosV2_0T H b1 b2 b3 b4 b5 stSp p14 with ⟨pSpU, p15⟩
  rw [he, hp14_l] at hSpU; dsimp (config := { etaStruct := .none }) only at hSpU ⊢; clear he
  obtain ⟨hPSpU, hp15_l, hp15_c0⟩ := hSpU; rw [hav15] at hp15_l
  have hp15_c : ∀ w, kwF w + [kF2].count w + p15.count w = pool.count w := fun w => by have _o1 := hp11_c w; have _o2 := hp12_c0 w; have _o3 := hp14_c w; have _o4 := hp15_c0 w; clear * - _o1 _o2 _o3 _o4; omega
  clear hp12_c0 hp14_c hp15_c0 hp12_l hp14_l hStU hStV hStW hStSp
  have hav21_41 : 41 ≤ av15 - 1 := of_decide_eq_true ok21
  have ha16 := alloc1_spec p15 (by rw [hp15_l]; omega)
  rcases he : alloc1 p15 with ⟨q32, p16⟩; rw [he] at ha16; dsimp (config := { etaStruct := .none }) only at ha16 ⊢; clear he
  have hp16_l : p16.length = av15 - 1 := by rw [ha16.1, hp15_l]
  have ha17 := alloc_spec 21 p16 (by rw [hp16_l]; omega)
  rcases he : alloc 21 p16 with ⟨cs21, p17⟩; rw [he] at ha17; dsimp (config := { etaStruct := .none }) only at ha17 ⊢; clear he
  have hH234 : (slice H 234 256).length = 22 := slice_length_of_le H 234 256 (by omega)
  have hQhi := addGidney_stat [] (slice H 234 256) cs21 (some kF2) (some q32)
    (hctxWH.of_count_le fun w => by have _o1 := hp15_c w; have _o2 := ha16.2 w; have _o3 := ha17.2.2 w; have _o4 := count_slice_le H 234 256 w; simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, List.count_nil, List.nil_append]; clear * - _o1 _o2 _o3 _o4; omega)
    (by rw [hH234, ha17.1])
  rw [List.length_nil, hH234, Option.isSome_some] at hQhi
  have hPOv := f2OvCx_stat H C.ov512 q32 hH_l (hctxWH.of_count_le fun w => by have h1 := hp15_c w; have h2 := ha16.2 w; simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h2 ⊢; omega)
  have hr21 := release_spec cs21 p17
  obtain ⟨p21, he⟩ : ∃ z, release cs21 p17 = z := ⟨_, rfl⟩; rw [he] at hr21 ⊢; clear he
  set Q := slice H 224 256 ++ [q32]
  have hQ_eq : Q = slice H 224 256 ++ [q32] := rfl
  have hQ_l : Q.length = 33 := by simp [Q, slice_length_of_le H 224 256 (by omega)]
  have hQ_c : ∀ w, Q.count w ≤ H.count w + [q32].count w := fun w => by have _o1 := count_slice_le H 224 256 w; simp only [Q, List.count_append]; clear * - _o1; omega
  clear_value Q
  have hp21_l : p21.length = av15 - 1 := by rw [hr21.1, ha17.1, ha17.2.1, hp16_l]; omega
  have hp21_c : ∀ w, kwF w + [kF2].count w + [q32].count w + p21.count w = pool.count w := fun w => by have _o1 := hp15_c w; have _o2 := ha16.2 w; have _o3 := ha17.2.2 w; have _o4 := hr21.2 w; clear * - _o1 _o2 _o3 _o4; omega
  clear ha16 ha17 hr21 hp15_c hp15_l hp16_l hH234
  -- Step F3a
  have ha23 := alloc5_spec p21 (by rw [hp21_l]; omega)
  rcases he : alloc5 p21 with ⟨u1, u2, u3, u4, u5, p23⟩; rw [he] at ha23; dsimp (config := { etaStruct := .none }) only at ha23 ⊢; clear he
  have ha24 := alloc2_spec p23 (by rw [ha23.1, hp21_l]; omega)
  rcases he : alloc2 p23 with ⟨bHi, u66, p24⟩; rw [he] at ha24; dsimp (config := { etaStruct := .none }) only at ha24 ⊢; clear he
  have hp24_l : p24.length = av15 - 1 - 7 := by rw [ha24.1, ha23.1, hp21_l]; omega
  have ha25 := alloc_spec 33 p24 (by rw [hp24_l]; omega)
  rcases he : alloc 33 p24 with ⟨cs33, p25⟩; rw [he] at ha25; dsimp (config := { etaStruct := .none }) only at ha25 ⊢; clear he
  have ha26 := alloc1_spec p25 (by rw [ha25.2.1, hp24_l]; omega)
  rcases he : alloc1 p25 with ⟨neg, p26⟩; rw [he] at ha26; dsimp (config := { etaStruct := .none }) only at ha26 ⊢; clear he
  have hp26_c : ∀ w, kwF w + [kF2].count w + [q32].count w + [u1].count w + [u2].count w + [u3].count w + [u4].count w + [u5].count w +
      [bHi].count w + [u66].count w + cs33.count w + [neg].count w + p26.count w = pool.count w := fun w => by
    have _o1 := hp21_c w; have _o2 := ha23.2 w; have _o3 := ha24.2 w; have _o4 := ha25.2.2 w; have _o5 := ha26.2 w; clear * - _o1 _o2 _o3 _o4 _o5; omega
  have hcs32_l : (cs33.take 32).length = 32 := by simp [ha25.1]
  have hS32_66 : (slice Wlo 32 66).length = 34 := slice_length_of_le Wlo 32 66 (by omega)
  have hS10_43 : (slice Wlo 10 43).length = 33 := slice_length_of_le Wlo 10 43 (by omega)
  have hS6_39  : (slice Wlo 6 39).length = 33 := slice_length_of_le Wlo 6 39 (by omega)
  have hS4_37  : (slice Wlo 4 37).length = 33 := slice_length_of_le Wlo 4 37 (by omega)
  have hS0_33  : (slice Wlo 0 33).length = 33 := slice_length_of_le Wlo 0 33 (by omega)
  have hS33_66 : (slice Wlo 33 66).length = 33 := slice_length_of_le Wlo 33 66 (by omega)
  have hPu1 := addGidney_stat Q (slice Wlo 32 66) cs33 none (some u1)
    (hctxWH.of_count_le fun w => by have := hp26_c w; have := hQ_c w; have := count_slice_le Wlo 32 66 w; have := hWlo_c w; dsimp only [kwF] at *; simp only [optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, List.count_nil]; omega)
    (by rw [hS32_66, ha25.1]); rw [hQ_l, hS32_66, Option.isSome_none, Option.isSome_some] at hPu1
  have hPu2 := addGidney_stat Q (slice Wlo 10 43) (cs33.take 32) none (some u2)
    (hctxWH.of_count_le fun w => by have := hp26_c w; have := hQ_c w; have := count_slice_le Wlo 10 43 w; have := hWlo_c w; have := count_take_le cs33 32 w; dsimp only [kwF] at *; simp only [optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, List.count_nil]; omega)
    (by rw [hS10_43, hcs32_l]); rw [hQ_l, hS10_43, Option.isSome_none, Option.isSome_some] at hPu2
  have hPu3 := subGidney_stat Q (slice Wlo 6 39) (cs33.take 32) none (some u3)
    (hctxWH.of_count_le fun w => by have := hp26_c w; have := hQ_c w; have := count_slice_le Wlo 6 39 w; have := hWlo_c w; have := count_take_le cs33 32 w; dsimp only [kwF] at *; simp only [optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, List.count_nil]; omega)
    (by rw [hS6_39, hcs32_l]); rw [hQ_l, hS6_39, Option.isSome_none, Option.isSome_some] at hPu3
  have hPu4 := addGidney_stat Q (slice Wlo 4 37) (cs33.take 32) none (some u4)
    (hctxWH.of_count_le fun w => by have := hp26_c w; have := hQ_c w; have := count_slice_le Wlo 4 37 w; have := hWlo_c w; have := count_take_le cs33 32 w; dsimp only [kwF] at *; simp only [optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, List.count_nil]; omega)
    (by rw [hS4_37, hcs32_l]); rw [hQ_l, hS4_37, Option.isSome_none, Option.isSome_some] at hPu4
  have hPu5 := addGidney_stat Q (slice Wlo 0 33) (cs33.take 32) none (some u5)
    (hctxWH.of_count_le fun w => by have := hp26_c w; have := hQ_c w; have := count_slice_le Wlo 0 33 w; have := hWlo_c w; have := count_take_le cs33 32 w; dsimp only [kwF] at *; simp only [optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, List.count_nil]; omega)
    (by rw [hS0_33, hcs32_l]); rw [hQ_l, hS0_33, Option.isSome_none, Option.isSome_some] at hPu5
  have hctxU : CtxOK U [u1, u2, u3, u4, u5, u66, neg] :=
    hctxWH.of_count_le fun w => by have _o1 := hp26_c w; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 ⊢; clear * - _o1; omega
  have hu1U := hctxU.sub u1 (by simp); have hu2U := hctxU.sub u2 (by simp); have hu3U := hctxU.sub u3 (by simp)
  have hu4U := hctxU.sub u4 (by simp); have hu5U := hctxU.sub u5 (by simp); have hu66U := hctxU.sub u66 (by simp); have hnegU := hctxU.sub neg (by simp)
  have h1_66 : u1 ≠ u66 := CtxOK.ne_of_count_le hctxU (fun w => by simp [count_cons_eq]; try omega)
  have h2_3  : u2 ≠ u3  := CtxOK.ne_of_count_le hctxU (fun w => by simp [count_cons_eq]; try omega)
  have h2_n  : u2 ≠ neg := CtxOK.ne_of_count_le hctxU (fun w => by simp [count_cons_eq]; try omega)
  have h3_n  : u3 ≠ neg := CtxOK.ne_of_count_le hctxU (fun w => by simp [count_cons_eq]; try omega)
  have hn_66 : neg ≠ u66 := CtxOK.ne_of_count_le hctxU (fun w => by simp [count_cons_eq]; try omega)
  have hPPre : ProgStat U [.CX u1 u66, .X u2, .CCX u2 u3 neg, .X u2, .CX neg u66, .CX u3 u2] ⟨1, 0, 6⟩ :=
    (ProgStat.CX hu1U hu66U h1_66 |>.append (ProgStat.X hu2U) |>.append (ProgStat.CCX hu2U hu3U hnegU h2_3 h2_n h3_n)
      |>.append (ProgStat.X hu2U) |>.append (ProgStat.CX hnegU hu66U hn_66) |>.append (ProgStat.CX hu3U hu2U h2_3.symm)).of_eq rfl
  have hAddV := addGidneyOpt_stat (v33OptWires u2 u3 u4 u5 neg) (slice Wlo 33 66) (cs33.take 32) none (some u66)
    (hctxWH.of_count_le fun w => by have := hp26_c w; have := count_slice_le Wlo 33 66 w; have := hWlo_c w; have := count_take_le cs33 32 w; dsimp only [kwF] at *; simp only [optL_none, W4_Toom4_Square.optL_none, optL_some, W4_Toom4_Square.optL_some, List.count_append, List.count_nil]; omega)
    (fun w hw => by have hm := v33OptWires_mem u2 u3 u4 u5 neg w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (fun w hw hmem => by
      have hm := v33OptWires_mem u2 u3 u4 u5 neg w hw
      have hndA : ([u2, u3, u4, u5, neg] ++ (slice Wlo 33 66 ++ cs33.take 32 ++ W4_Toom4_Square.optL none ++ W4_Toom4_Square.optL (some u66))).Nodup :=
        (hctxWH.of_count_le fun x => by have := hp26_c x; have := count_slice_le Wlo 33 66 x; have := hWlo_c x; have := count_take_le cs33 32 x; dsimp only [kwF] at *; simp only [W4_Toom4_Square.optL, List.count_append, count_cons_eq, List.count_nil] at *; omega).nodup
      exact (List.nodup_append.mp hndA).2.2 w hm w hmem rfl)
    (by rw [hS33_66, hcs32_l])
  rw [v33OptWires_mask, hS33_66, Option.isSome_none, Option.isSome_some] at hAddV
  have hPPost : ProgStat U [.CX u3 u2, .measureX neg [] [.Z u3, .CZ u2 u3]] ⟨0, 1, 4⟩ :=
    (ProgStat.CX hu3U hu2U h2_3.symm |>.append (ProgStat.measureX hnegU (by simp [correctionWires])
      (fun w hw => by simp [correctionWires] at hw; rcases hw with rfl | rfl | rfl <;> assumption)
      (by simp) (fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl; exact trivial; exact h2_3))).of_eq rfl
  have hr26a := release1_spec neg p26
  obtain ⟨p26a, he⟩ : ∃ z, release1 neg p26 = z := ⟨_, rfl⟩; rw [he] at hr26a ⊢; clear he
  have hr27 := release_spec cs33 p26a
  obtain ⟨p27, he⟩ : ∃ z, release cs33 p26a = z := ⟨_, rfl⟩; rw [he] at hr27 ⊢; clear he
  have hp27_l : p27.length = av15 - 1 - 7 := by rw [hr27.1, ha25.1, hr26a.1, ha26.1, ha25.2.1, hp24_l]; omega
  have hp27_c : ∀ w, kwF w + [kF2].count w + [q32].count w + [u1].count w + [u2].count w + [u3].count w + [u4].count w + [u5].count w +
      [bHi].count w + [u66].count w + p27.count w = pool.count w := fun w => by rw [hr27.2 w, hr26a.2 w, ← Nat.add_assoc, ← Nat.add_assoc]; exact hp26_c w
  clear ha23 ha24 ha25 ha26 hr26a hr27 hp21_c hp21_l hp24_l hp26_c hcs32_l hS32_66 hS10_43 hS6_39 hS4_37 hS0_33 hS33_66
    hctxU hu1U hu2U hu3U hu4U hu5U hu66U hnegU h1_66 h2_3 h2_n h3_n hn_66
  -- Step F3b
  have hP1 := propKbcLoop_stat propBanks Wlo 66 u66 bHi p27
    (hctxWH.of_count_le fun w => by have := hp27_c w; have := hWlo_c w; dsimp only [kwF] at *; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega)
    hWlo_l (by decide) (by rw [hp27_l, hsP1]; exact okP1)
  have hPosLe : (propKbcLoop propBanks Wlo 66 u66 bHi p27).2.2.1 ≤ 256 := propKbcLoop_pos_le_ov Wlo propBanks 66 u66 bHi p27 (by decide)
  rcases he : propKbcLoop propBanks Wlo 66 u66 bHi p27 with ⟨pProp1, kPropBanks, propPos, curPropC, p34⟩
  rw [he] at hPosLe; rw [he, hp27_l, hsP1] at hP1; dsimp (config := { etaStruct := .none }) only at hP1 hPosLe ⊢; clear he
  obtain ⟨hPP1, hSP1, hPosEq, hp34_l, hPbInv, hCurLe, hp34_c0⟩ := hP1; clear hsP1
  have hP2 := foldProp2_stat_ov Wlo propPos hPosLe curPropC bHi p34
    (hctxWH.of_count_le fun w => by have := hp27_c w; have := hp34_c0 w; have := hCurLe w; have := hWlo_c w; dsimp only [kwF] at *; simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega)
    hWlo_l (by rw [hPosEq, hp34_l, hsP2]; exact okP2)
  rcases he : (if propPos < 256 then let (pd, p34a) := dec1Kbank (slice Wlo propPos 256) curPropC (some bHi) p34; (notReg (slice Wlo propPos 256) ++ pd ++ notReg (slice Wlo propPos 256), p34a) else ([], p34)) with ⟨pProp2, p35⟩
  rw [he]; rw [he, hPosEq, hp34_l, hsP2] at hP2; dsimp (config := { etaStruct := .none }) only at hP2 ⊢; clear he
  obtain ⟨hPP2, hp35_l, hp35_c0⟩ := hP2; clear hsP2
  have hp35_c : ∀ w, kwF w + [kF2].count w + [q32].count w + [u1].count w + [u2].count w + [u3].count w + [u4].count w + [u5].count w +
      [bHi].count w + [u66].count w + (propBankWires kPropBanks).count w + p35.count w = pool.count w := fun w => by rw [hp35_c0 w, Nat.add_assoc, hp34_c0 w]; exact hp27_c w
  clear hp27_c hp27_l hp34_c0 hp34_l hp35_c0
  -- Step F4
  have hNorm := fusedBhiNormFwd_stat Wlo bHi p35
    (hctxWH.of_count_le fun w => by have := hp35_c w; have := hWlo_c w; dsimp only [kwF] at *; simp only [List.count_append]; omega)
    hWlo_l (by rw [hp35_l, hsNorm]; exact okNorm)
  rcases he : fusedBhiNormFwd Wlo bHi p35 with ⟨pNorm, normSt, p44⟩
  rw [he, hp35_l, hsNorm] at hNorm; dsimp (config := { etaStruct := .none }) only [FusedFwdPost] at hNorm ⊢; clear he
  obtain ⟨hPNorm, hSNorm, hp44_l, hNormInv, hp44_c0⟩ := hNorm; clear hsNorm
  have hPF1 := hPf2.append hPf3 |>.append hPf4 |>.append hPf1 |>.append hXw0 |>.append hPf5
  have hPF2 := hPSpB.append hAddLo |>.append hPSpU |>.append hQhi |>.append hPOv
  have hPF3a := hPu1.append hPu2 |>.append hPu3 |>.append hPu4 |>.append hPu5 |>.append hPPre |>.append hAddV |>.append hPPost
  have hPF3b := hPP1.append hPP2
  refine ⟨hPF1.append hPF2 |>.append hPF3a |>.append hPF3b |>.append hPNorm,
    by simp only [foldStateShapeOv, hSf1, hSf2, hSf3, hSf4, hSf5, hSP1, hPosEq, hSNorm],
    hp44_l,
    ⟨hWhi_l, hH_l, hWlo_eq, hQ_eq, rfl, hWH_le, hNormInv, hPosLe, hPbInv, hCurLe⟩,
    fun w => by
      have hcons2 : ∀ (x y : Wire) (l : List Wire), (x :: y :: l).count w = [x].count w + (y :: l).count w :=
        fun x y l => by simp only [count_cons_eq, List.count_nil]; omega
      simp only [foldStateWiresOv, List.count_append, hcons2, List.count_nil]
      have hz1 := hp35_c w; have hz2 := hp44_c0 w; dsimp only [kwF] at hz1
      clear * - hz1 hz2; omega⟩

set_option maxHeartbeats 2400000 in
set_option maxHeartbeats 2400000 in
theorem toom4FoldRevOv_stat {U : List Wire} (I : InterpRegs) (C : CascadeStateC) (F : FoldStateOv) (pool : Pool)
    (hctx : CtxOK U (W4_Toom4_Square.interpRegsWires I ++ cascadeExtraWiresC C ++ foldStateWiresOv F ++ pool))
    (hF : FoldInvOv I C F)
    (hok : (toom4FoldRevOvCnt (foldStateShapeOv F) pool.length).1 = true) :
    ProgStat U (toom4FoldRevOv F pool).1 (toom4FoldRevOvCnt (foldStateShapeOv F) pool.length).2.1 ∧
    (toom4FoldRevOv F pool).2.length = (toom4FoldRevOvCnt (foldStateShapeOv F) pool.length).2.2 ∧
    ∀ w, (toom4FoldRevOv F pool).2.count w = (foldStateWiresOv F).count w + pool.count w := by
  unfold toom4FoldRevOvCnt at hok ⊢
  dsimp (config := { etaStruct := .none }) only [foldStateShapeOv] at hok ⊢
  obtain ⟨_r, hsNormR⟩ : ∃ z, fusedBhiNormRev0TCnt (andChainStateShape F.normSt.stHi) pool.length = z := ⟨_, rfl⟩; rw [hsNormR] at hok ⊢; rcases _r with ⟨okNormR, cNormR, av5⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsPropR⟩ : ∃ z, foldPropRev0TCnt F.propPos (F.kPropBanks.map (fun b => (b.pos, b.bsz, b.isKept))).reverse av5 = z := ⟨_, rfl⟩; rw [hsPropR] at hok ⊢; rcases _r with ⟨okPropR, cPropR, av9⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsSpB⟩ : ∃ z, buildSPosV2Cnt (av9 + 7 + 1) = z := ⟨_, rfl⟩; rw [hsSpB] at hok ⊢; rcases _r with ⟨okSpB, cSpB, av24⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsf5R⟩ : ∃ z, addKBCRevCout0TCnt 255 255 (F.kf5.map fun e => (e.pos, e.bsz)) true (av24 + 1 + 33) = z := ⟨_, rfl⟩; rw [hsf5R] at hok ⊢; rcases _r with ⟨okf5R, cf5R, av28⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsf1R⟩ : ∃ z, addKBCRevCout0TCnt 224 224 (F.kf1.map fun e => (e.pos, e.bsz)) false (3 + (av28 + 1)) = z := ⟨_, rfl⟩; rw [hsf1R] at hok ⊢; rcases _r with ⟨okf1R, cf1R, av30⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsf4R⟩ : ∃ z, addKBCRevCout0TCnt 252 252 (F.kf4.map fun e => (e.pos, e.bsz)) false (av30 + 1) = z := ⟨_, rfl⟩; rw [hsf4R] at hok ⊢; rcases _r with ⟨okf4R, cf4R, av32⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsf3R⟩ : ∃ z, subKBCRevCout0TCnt 250 250 (F.kf3.map fun e => (e.pos, e.bsz)) false (av32 + 1) = z := ⟨_, rfl⟩; rw [hsf3R] at hok ⊢; rcases _r with ⟨okf3R, cf3R, av34⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsf2R⟩ : ∃ z, addKBCRevCout0TCnt 246 246 (F.kf2.map fun e => (e.pos, e.bsz)) false (av34 + 1) = z := ⟨_, rfl⟩; rw [hsf2R] at hok ⊢; rcases _r with ⟨okf2R, cf2R, av36⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨okNormR, okPropR⟩, ok9⟩, okSpB⟩, ok24⟩, okf5R⟩, okf1R⟩, okf4R⟩, okf3R⟩, okf2R⟩ := hok
  obtain ⟨hWhi_l, hH_l, hWlo_eq, hQ_eq, hov_eq, hWH_le, hNormInv, hPosLe, hPbRevInv, hCurLe⟩ := hF
  have hWlo_l : F.W_lo.length = 256 := by rw [hWlo_eq]; simp [hWhi_l]
  have hQ_l : F.Q.length = 33 := by rw [hQ_eq]; simp [slice_length_of_le F.H 224 256 (by omega)]
  have hWlo_c : ∀ w, F.W_lo.count w = [F.w0].count w + [F.w1_l].count w + [F.w2_l].count w + F.W_hi253.count w := fun w => by rw [hWlo_eq]; simp only [count_cons_eq, List.count_nil]; omega
  have hQ_c : ∀ w, F.Q.count w ≤ F.H.count w + [F.q32].count w := fun w => by rw [hQ_eq]; have := count_slice_le F.H 224 256 w; simp only [List.count_append]; omega
  have hctxBase : CtxOK U (F.W_hi253 ++ F.H ++ [F.ov512] ++ foldStateWiresOv F ++ pool) :=
    hctx.of_count_le fun w => by rw [hov_eq]; have := hWH_le w; simp only [List.count_append] at *; omega
  have hFW : ∀ w, (foldStateWiresOv F).count w =
      [F.w0].count w + [F.w1_l].count w + [F.w2_l].count w + [F.b1].count w + [F.b2].count w + [F.b3].count w + [F.b4].count w + [F.b5].count w +
      [F.kF2].count w + [F.q32].count w + [F.u1].count w + [F.u2].count w + [F.u3].count w + [F.u4].count w + [F.u5].count w + [F.bHi].count w + [F.u66].count w +
      (F.kf1.map BankEntry.kc).count w + (F.kf2.map BankEntry.kc).count w + (F.kf3.map BankEntry.kc).count w +
      (F.kf4.map BankEntry.kc).count w + (F.kf5.map BankEntry.kc).count w + (propBankWires F.kPropBanks).count w + (fusedNormStWires F.normSt).count w := fun w => by
    simp only [foldStateWiresOv, List.count_append, count_cons_eq, List.count_nil]; clear * -; omega
  unfold toom4FoldRevOv foldF3aRev0T foldF2RevOv foldF1RevReord
  dsimp (config := { etaStruct := .none }) only
  -- R4
  have hNormR := fusedBhiNormRev0T_stat F.W_lo F.bHi F.normSt pool
    (hctxBase.of_count_le fun w => by have _o1 := hWlo_c w; have _o2 := hFW w; simp only [List.count_append]; clear * - _o1 _o2; omega)
    hWlo_l hNormInv (by rw [hsNormR]; exact okNormR)
  rcases he : fusedBhiNormRev0T F.W_lo F.bHi F.normSt pool with ⟨pNormR, p5⟩
  rw [he, hsNormR] at hNormR; dsimp (config := { etaStruct := .none }) only at hNormR ⊢; clear he
  obtain ⟨hPNormR, hp5_l, hp5_c⟩ := hNormR; clear hsNormR
  -- R3b
  have hPropR := foldPropRev0T_stat F.W_lo F.bHi F.curPropC F.u66 F.propPos F.kPropBanks p5
    (hctxBase.of_count_le fun w => by have _o1 := hWlo_c w; have _o2 := hFW w; have _o3 := hp5_c w; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega)
    hWlo_l hPosLe hPbRevInv hCurLe (by rw [hp5_l, hsPropR]; exact okPropR)
  rcases he : foldF3bRev0T F.W_lo F.bHi ⟨F.kPropBanks, F.propPos, F.curPropC⟩ p5 with ⟨pPropR, p9⟩
  dsimp only at hPropR
  rw [he, hp5_l, hsPropR] at hPropR; dsimp (config := { etaStruct := .none }) only at hPropR ⊢; clear he
  obtain ⟨hPPropR, hp9_l, hp9_c0⟩ := hPropR; clear hsPropR
  have hp9_c : ∀ w, p9.count w = (propBankWires F.kPropBanks).count w + (fusedNormStWires F.normSt).count w + pool.count w := fun w => by have _o1 := hp9_c0 w; have _o2 := hp5_c w; clear * - _o1 _o2; omega
  clear hp5_l hp5_c hp9_c0
  -- R3a
  have hav9_34 : 34 ≤ av9 := of_decide_eq_true ok9
  have ha10 := alloc_spec 33 p9 (by rw [hp9_l]; omega)
  rcases he : alloc 33 p9 with ⟨cs33, p10⟩; rw [he] at ha10; dsimp (config := { etaStruct := .none }) only at ha10 ⊢; clear he
  have ha11 := alloc1_spec p10 (by rw [ha10.2.1, hp9_l]; omega)
  rcases he : alloc1 p10 with ⟨neg, p11⟩; rw [he] at ha11; dsimp (config := { etaStruct := .none }) only at ha11 ⊢; clear he
  have hp11_c : ∀ w, cs33.count w + [neg].count w + p11.count w = (propBankWires F.kPropBanks).count w + (fusedNormStWires F.normSt).count w + pool.count w := fun w => by have _o1 := hp9_c w; have _o2 := ha10.2.2 w; have _o3 := ha11.2 w; clear * - _o1 _o2 _o3; omega
  have hcs32_l : (cs33.take 32).length = 32 := by simp [ha10.1]
  have hS33_66 : (slice F.W_lo 33 66).length = 33 := slice_length_of_le F.W_lo 33 66 (by omega)
  have hS0_33  : (slice F.W_lo 0 33).length = 33 := slice_length_of_le F.W_lo 0 33 (by omega)
  have hS4_37  : (slice F.W_lo 4 37).length = 33 := slice_length_of_le F.W_lo 4 37 (by omega)
  have hS6_39  : (slice F.W_lo 6 39).length = 33 := slice_length_of_le F.W_lo 6 39 (by omega)
  have hS10_43 : (slice F.W_lo 10 43).length = 33 := slice_length_of_le F.W_lo 10 43 (by omega)
  have hS32_66 : (slice F.W_lo 32 66).length = 34 := slice_length_of_le F.W_lo 32 66 (by omega)
  have hctxU : CtxOK U [F.u1, F.u2, F.u3, F.u4, F.u5, F.u66, neg] :=
    hctxBase.of_count_le fun w => by have _o1 := hFW w; have _o2 := hp11_c w; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 ⊢; clear * - _o1 _o2; omega
  have hu1U := hctxU.sub F.u1 (by simp); have hu2U := hctxU.sub F.u2 (by simp); have hu3U := hctxU.sub F.u3 (by simp)
  have hu4U := hctxU.sub F.u4 (by simp); have hu5U := hctxU.sub F.u5 (by simp); have hu66U := hctxU.sub F.u66 (by simp); have hnegU := hctxU.sub neg (by simp)
  have h1_66 : F.u1 ≠ F.u66 := CtxOK.ne_of_count_le hctxU (fun w => by simp [count_cons_eq]; try omega)
  have h2_3  : F.u2 ≠ F.u3  := CtxOK.ne_of_count_le hctxU (fun w => by simp [count_cons_eq]; try omega)
  have h2_n  : F.u2 ≠ neg := CtxOK.ne_of_count_le hctxU (fun w => by simp [count_cons_eq]; try omega)
  have h3_n  : F.u3 ≠ neg := CtxOK.ne_of_count_le hctxU (fun w => by simp [count_cons_eq]; try omega)
  have hn_66 : neg ≠ F.u66 := CtxOK.ne_of_count_le hctxU (fun w => by simp [count_cons_eq]; try omega)
  have hPPreR : ProgStat U [.X F.u2, .CCX F.u2 F.u3 neg, .X F.u2, .CX F.u3 F.u2, .CX F.u1 F.u66, .CX neg F.u66] ⟨1, 0, 6⟩ :=
    (ProgStat.X hu2U |>.append (ProgStat.CCX hu2U hu3U hnegU h2_3 h2_n h3_n) |>.append (ProgStat.X hu2U)
      |>.append (ProgStat.CX hu3U hu2U h2_3.symm) |>.append (ProgStat.CX hu1U hu66U h1_66) |>.append (ProgStat.CX hnegU hu66U hn_66)).of_eq rfl
  have hSubV := subGidneyOptCout0T_stat (v33OptWires F.u2 F.u3 F.u4 F.u5 neg) (slice F.W_lo 33 66) (cs33.take 32) none F.u66
    (hctxBase.of_count_le fun w => by have h1 := hWlo_c w; have h2 := hFW w; have h3 := hp11_c w; have h4 := count_slice_le F.W_lo 33 66 w; have h5 := count_take_le cs33 32 w; simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, count_cons_eq, List.count_nil] at h1 h2 h3 h4 h5 ⊢; omega)
    (fun w hw => by have hm := v33OptWires_mem F.u2 F.u3 F.u4 F.u5 neg w hw; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl <;> assumption)
    (fun w hw hmem => by
      have hm := v33OptWires_mem F.u2 F.u3 F.u4 F.u5 neg w hw
      have hndA : ([F.u2, F.u3, F.u4, F.u5, neg] ++ (slice F.W_lo 33 66 ++ cs33.take 32 ++ W4_Toom4_Square.optL none ++ [F.u66])).Nodup :=
        (hctxBase.of_count_le fun x => by have := hWlo_c x; have := hFW x; have := hp11_c x; have := count_slice_le F.W_lo 33 66 x; have := count_take_le cs33 32 x; simp only [W4_Toom4_Square.optL, List.count_append, count_cons_eq, List.count_nil] at *; omega).nodup
      exact (List.nodup_append.mp hndA).2.2 w hm w hmem rfl)
    (by rw [hS33_66, hcs32_l])
  rw [v33OptWires_mask, hS33_66, Option.isSome_none] at hSubV
  have hPPostR : ProgStat U [.CX F.u3 F.u2, .measureX neg [] [.Z F.u3, .CZ F.u2 F.u3]] ⟨0, 1, 4⟩ :=
    (ProgStat.CX hu3U hu2U h2_3.symm |>.append (ProgStat.measureX hnegU (by simp [correctionWires])
      (fun w hw => by simp [correctionWires] at hw; rcases hw with rfl | rfl | rfl <;> assumption)
      (by simp) (fun c hc => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl | rfl; exact trivial; exact h2_3))).of_eq rfl
  have hPu5R := subGidneyCout0T_stat F.Q (slice F.W_lo 0 33) (cs33.take 32) none F.u5
    (hctxBase.of_count_le fun w => by have _o1 := hWlo_c w; have _o2 := hQ_c w; have _o3 := hFW w; have _o4 := hp11_c w; have _o5 := count_slice_le F.W_lo 0 33 w; have _o6 := count_take_le cs33 32 w; simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; clear * - _o1 _o2 _o3 _o4 _o5 _o6; omega)
    (by rw [hS0_33, hcs32_l]); rw [hQ_l, hS0_33, Option.isSome_none] at hPu5R
  have hPu4R := subGidneyCout0T_stat F.Q (slice F.W_lo 4 37) (cs33.take 32) none F.u4
    (hctxBase.of_count_le fun w => by have _o1 := hWlo_c w; have _o2 := hQ_c w; have _o3 := hFW w; have _o4 := hp11_c w; have _o5 := count_slice_le F.W_lo 4 37 w; have _o6 := count_take_le cs33 32 w; simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; clear * - _o1 _o2 _o3 _o4 _o5 _o6; omega)
    (by rw [hS4_37, hcs32_l]); rw [hQ_l, hS4_37, Option.isSome_none] at hPu4R
  have hPu3R := addGidneyCout0T_stat F.Q (slice F.W_lo 6 39) (cs33.take 32) none F.u3
    (hctxBase.of_count_le fun w => by have _o1 := hWlo_c w; have _o2 := hQ_c w; have _o3 := hFW w; have _o4 := hp11_c w; have _o5 := count_slice_le F.W_lo 6 39 w; have _o6 := count_take_le cs33 32 w; simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; clear * - _o1 _o2 _o3 _o4 _o5 _o6; omega)
    (by rw [hS6_39, hcs32_l]); rw [hQ_l, hS6_39, Option.isSome_none] at hPu3R
  have hPu2R := subGidneyCout0T_stat F.Q (slice F.W_lo 10 43) (cs33.take 32) none F.u2
    (hctxBase.of_count_le fun w => by have _o1 := hWlo_c w; have _o2 := hQ_c w; have _o3 := hFW w; have _o4 := hp11_c w; have _o5 := count_slice_le F.W_lo 10 43 w; have _o6 := count_take_le cs33 32 w; simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; clear * - _o1 _o2 _o3 _o4 _o5 _o6; omega)
    (by rw [hS10_43, hcs32_l]); rw [hQ_l, hS10_43, Option.isSome_none] at hPu2R
  have hPu1R := subGidneyCout0T_stat F.Q (slice F.W_lo 32 66) cs33 none F.u1
    (hctxBase.of_count_le fun w => by have _o1 := hWlo_c w; have _o2 := hQ_c w; have _o3 := hFW w; have _o4 := hp11_c w; have _o5 := count_slice_le F.W_lo 32 66 w; simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; clear * - _o1 _o2 _o3 _o4 _o5; omega)
    (by rw [hS32_66, ha10.1]); rw [hQ_l, hS32_66, Option.isSome_none] at hPu1R
  have hr11a := release1_spec neg p11
  obtain ⟨p11a, he⟩ : ∃ z, release1 neg p11 = z := ⟨_, rfl⟩; rw [he] at hr11a ⊢; clear he
  have hr11b := release_spec cs33 p11a
  obtain ⟨p11b, he⟩ : ∃ z, release cs33 p11a = z := ⟨_, rfl⟩; rw [he] at hr11b ⊢; clear he
  have hr19 := release_spec [F.u1, F.u2, F.u3, F.u4, F.u5, F.bHi, F.u66] p11b
  obtain ⟨p19, he⟩ : ∃ z, release [F.u1, F.u2, F.u3, F.u4, F.u5, F.bHi, F.u66] p11b = z := ⟨_, rfl⟩; rw [he] at hr19 ⊢; clear he
  have hp19_l : p19.length = av9 + 7 := by rw [hr19.1, hr11b.1, ha10.1, hr11a.1, ha11.1, ha10.2.1, hp9_l]; simp; omega
  have hp19_c : ∀ w, p19.count w = [F.u1].count w + [F.u2].count w + [F.u3].count w + [F.u4].count w + [F.u5].count w +
      [F.bHi].count w + [F.u66].count w + (propBankWires F.kPropBanks).count w + (fusedNormStWires F.normSt).count w + pool.count w := fun w => by
    have _o1 := hr19.2 w; have _o2 := hr11b.2 w; have _o3 := hr11a.2 w; have _o4 := hp11_c w; simp only [count_cons_eq, List.count_nil] at _o1 _o2 _o3 _o4 ⊢; clear * - _o1 _o2 _o3 _o4; omega
  clear ha10 ha11 hr11a hr11b hr19 hp9_l hp9_c hp11_c hcs32_l hS33_66 hS0_33 hS4_37 hS6_39 hS10_43 hS32_66
    hctxU hu1U hu2U hu3U hu4U hu5U hu66U hnegU h1_66 h2_3 h2_n h3_n hn_66
  -- R2Ov
  have hPOvR := f2OvCx_stat F.H F.ov512 F.q32 hH_l (hctxBase.of_count_le fun w => by have h1 := hFW w; simp only [List.count_append, count_cons_eq, List.count_nil] at h1 ⊢; omega)
  have ha22 := alloc_spec 21 p19 (by rw [hp19_l]; omega)
  rcases he : alloc 21 p19 with ⟨cs21, p22⟩; rw [he] at ha22; dsimp (config := { etaStruct := .none }) only at ha22 ⊢; clear he
  have hH234 : (slice F.H 234 256).length = 22 := slice_length_of_le F.H 234 256 (by omega)
  have hQhiR := subGidneyCout0T_stat [] (slice F.H 234 256) cs21 (some F.kF2) F.q32
    (hctxBase.of_count_le fun w => by have h1 := hFW w; have h2 := hp19_c w; have h3 := ha22.2.2 w; have h4 := count_slice_le F.H 234 256 w; simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil, List.nil_append] at h1 h2 h3 h4 ⊢; omega)
    (by rw [hH234, ha22.1])
  rw [List.length_nil, hH234, Option.isSome_some] at hQhiR
  have hr22a := release_spec cs21 p22
  obtain ⟨p22a, he⟩ : ∃ z, release cs21 p22 = z := ⟨_, rfl⟩; rw [he] at hr22a ⊢; clear he
  have hr23 := release1_spec F.q32 p22a
  obtain ⟨p23, he⟩ : ∃ z, release1 F.q32 p22a = z := ⟨_, rfl⟩; rw [he] at hr23 ⊢; clear he
  have hp23_l : p23.length = av9 + 7 + 1 := by rw [hr23.1, hr22a.1, ha22.1, ha22.2.1, hp19_l]; omega
  have hp23_c : ∀ w, p23.count w = [F.q32].count w + p19.count w := fun w => by have _o1 := hr23.2 w; have _o2 := hr22a.2 w; have _o3 := ha22.2.2 w; clear * - _o1 _o2 _o3; omega
  clear ha22 hr22a hr23 hH234
  have hSpB := buildSPosV2_stat F.H F.b1 F.b2 F.b3 F.b4 F.b5 p23
    (hctxBase.of_count_le fun w => by have _o1 := hFW w; have _o2 := hp19_c w; have _o3 := hp23_c w; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega)
    hH_l (by rw [hp23_l, hsSpB]; exact okSpB)
  rcases he : buildSPosV2 F.H F.b1 F.b2 F.b3 F.b4 F.b5 p23 with ⟨pSpB, stSp, p24⟩
  rw [he, hp23_l, hsSpB] at hSpB; dsimp (config := { etaStruct := .none }) only at hSpB ⊢; clear he
  obtain ⟨hPSpB, hStU, hStV, hStW, hStSp, hp24_l, hp24_c0⟩ := hSpB; clear hsSpB
  have hav24_9 : 9 ≤ av24 := of_decide_eq_true ok24
  have hH224 : (slice F.H 224 234).length = 10 := slice_length_of_le F.H 224 234 (by omega)
  have hspc : ∀ w, stSp.sp.count w ≤ (sPosV2StWires stSp).count w := fun w => by simp only [sPosV2StWires, List.count_append]; clear * -; omega
  have ha25 := alloc_spec 9 p24 (by rw [hp24_l]; omega)
  rcases he : alloc 9 p24 with ⟨cs9, p25⟩; rw [he] at ha25; dsimp (config := { etaStruct := .none }) only at ha25 ⊢; clear he
  have hSubLo := subGidneyCout0T_stat stSp.sp (slice F.H 224 234) cs9 (some F.ov512) F.kF2
    (hctxBase.of_count_le fun w => by have _o1 := hFW w; have _o2 := hp19_c w; have _o3 := hp23_c w; have _o4 := hp24_c0 w; have _o5 := ha25.2.2 w; have _o6 := count_slice_le F.H 224 234 w; have _o7 := hspc w; simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 _o4 _o5 _o6 _o7 ⊢; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7; omega)
    (by rw [hH224, ha25.1])
  rw [hStSp, hH224, Option.isSome_some] at hSubLo
  have hr25a := release_spec cs9 p25
  obtain ⟨p25a, he⟩ : ∃ z, release cs9 p25 = z := ⟨_, rfl⟩; rw [he] at hr25a ⊢; clear he
  have hr26 := release1_spec F.kF2 p25a
  obtain ⟨p26, he⟩ : ∃ z, release1 F.kF2 p25a = z := ⟨_, rfl⟩; rw [he] at hr26 ⊢; clear he
  have hp26_l : p26.length = av24 + 1 := by rw [hr26.1, hr25a.1, ha25.1, ha25.2.1, hp24_l]; omega
  have hp26_c : ∀ w, p26.count w = [F.kF2].count w + p24.count w := fun w => by have _o1 := hr26.2 w; have _o2 := hr25a.2 w; have _o3 := ha25.2.2 w; clear * - _o1 _o2 _o3; omega
  clear ha25 hr25a hr26 hH224 hspc
  have hSpU := unbuildSPosV2_stat F.H F.b1 F.b2 F.b3 F.b4 F.b5 stSp p26
    (hctxBase.of_count_le fun w => by have _o1 := hFW w; have _o2 := hp19_c w; have _o3 := hp23_c w; have _o4 := hp24_c0 w; have _o5 := hp26_c w; simp only [List.count_append, count_cons_eq, List.count_nil] at _o1 _o2 _o3 _o4 _o5 ⊢; clear * - _o1 _o2 _o3 _o4 _o5; omega)
    hH_l hStU hStV hStW hStSp
  rcases he : unbuildSPosV2_0T F.H F.b1 F.b2 F.b3 F.b4 F.b5 stSp p26 with ⟨pSpU, p27⟩
  rw [he, hp26_l] at hSpU; dsimp (config := { etaStruct := .none }) only at hSpU ⊢; clear he
  obtain ⟨hPSpU, hp27_l, hp27_c0⟩ := hSpU
  have hp27_c : ∀ w, p27.count w = [F.kF2].count w + [F.q32].count w + p19.count w := fun w => by have _o1 := hp27_c0 w; have _o2 := hp26_c w; have _o3 := hp24_c0 w; have _o4 := hp23_c w; clear * - _o1 _o2 _o3 _o4; omega
  clear hp23_l hp23_c hp24_l hp24_c0 hp26_l hp26_c hp27_c0 hStU hStV hStW hStSp
  -- R1 Reordered: pf5R, [CX h0 w0, X w0], pf1R, pf4R, pf3R, pf2R
  have hh0_split : ∀ w, [F.H.headD 0].count w + (slice F.H 1 256).count w ≤ F.H.count w := fun w => by
    have hsp := W4_Toom4_Square.count_drop_headD_split (l := F.H) (k := 0) (by omega) w
    have htk := count_take_le (F.H.drop 1) 255 w
    simp only [List.take_zero, List.drop_zero, List.count_nil, Nat.zero_add] at hsp
    change [F.H.headD 0].count w + ((F.H.drop 1).take 255).count w ≤ F.H.count w
    omega
  have hH5 : (slice F.H 1 256).length = 255 := slice_length_of_le F.H 1 256 (by omega)
  have hW5 : (F.w1_l :: F.w2_l :: F.W_hi253).length = 255 := by simp [hWhi_l]
  have hf5R := addKBCRevCout0T_stat (slice F.H 1 256) (F.w1_l :: F.w2_l :: F.W_hi253) F.kf5 (some (F.H.headD 0)) F.b5 p27
    (hctxBase.of_count_le fun w => by have h1 := hh0_split w; have h2 := hFW w; have h3 := hp27_c w; have h4 := hp19_c w; simp only [optL_some, W4_Toom4_Square.optL_some, List.count_append, count_cons_eq, List.count_nil] at h1 h2 h3 h4 ⊢; omega)
    (by rw [hH5, hW5, Option.isSome_some, hp27_l, hsf5R]; exact okf5R)
  rcases he : addKBCRevCout0T (slice F.H 1 256) (F.w1_l :: F.w2_l :: F.W_hi253) F.kf5 (some (F.H.headD 0)) F.b5 p27 with ⟨pf5R, p28⟩
  rw [he, hH5, hW5, Option.isSome_some, hp27_l, hsf5R] at hf5R; dsimp (config := { etaStruct := .none }) only at hf5R ⊢; clear he
  obtain ⟨hPf5R, hp28_l, hp28_c0⟩ := hf5R; clear hH5 hW5 hsf5R
  have hw0U : F.w0 ∈ U := hctxBase.mem_of_count_le fun w => by have _o1 := hFW w; simp only [List.count_append]; clear * - _o1; omega
  have hh0U : F.H.headD 0 ∈ U := hctxBase.mem_of_count_le fun w => by have _o1 := hh0_split w; simp only [List.count_append]; clear * - _o1; omega
  have hh0_ne_w0 : F.H.headD 0 ≠ F.w0 := hctxBase.ne_of_count_le fun w => by
    have h1 := hh0_split w; have h2 := hFW w; simp only [List.count_append, count_cons_eq, List.count_nil] at h1 h2 ⊢; omega
  have hXw0 : ProgStat U [.CX (F.H.headD 0) F.w0, .X F.w0] ⟨0, 0, 2⟩ :=
    ((ProgStat.CX hh0U hw0U hh0_ne_w0).append (ProgStat.X hw0U)).of_eq rfl
  clear hh0_split hw0U hh0U hh0_ne_w0
  have hr28a := release1_spec F.b5 p28
  obtain ⟨p28a, he⟩ : ∃ z, release1 F.b5 p28 = z := ⟨_, rfl⟩; rw [he] at hr28a ⊢; clear he
  have hr29 := release_spec [F.w0, F.w1_l, F.w2_l] p28a
  obtain ⟨p29, he⟩ : ∃ z, release [F.w0, F.w1_l, F.w2_l] p28a = z := ⟨_, rfl⟩; rw [he] at hr29 ⊢; clear he
  have hp29_l : p29.length = 3 + (av28 + 1) := by rw [hr29.1, hr28a.1, hp28_l]; rfl
  have hp29_c : ∀ w, p29.count w = [F.w0].count w + [F.w1_l].count w + [F.w2_l].count w + [F.b5].count w + (F.kf5.map BankEntry.kc).count w + p27.count w := fun w => by
    have _o1 := hr29.2 w; have _o2 := hr28a.2 w; have _o3 := hp28_c0 w; simp only [count_cons_eq, List.count_nil] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega
  clear hr28a hr29 hp28_l hp28_c0
  have hH1 : (slice F.H 0 224).length = 224 := slice_length_of_le F.H 0 224 (by omega)
  have hW1 : (slice F.W_hi253 29 253).length = 224 := slice_length_of_le F.W_hi253 29 253 (by omega)
  have hf1R := addKBCRevCout0T_stat (slice F.H 0 224) (slice F.W_hi253 29 253) F.kf1 none F.b1 p29
    (hctxBase.of_count_le fun w => by have _o1 := hFW w; have _o2 := hp29_c w; have _o3 := hp27_c w; have _o4 := hp19_c w; have _o5 := count_slice_le F.H 0 224 w; have _o6 := count_slice_le F.W_hi253 29 253 w; simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; clear * - _o1 _o2 _o3 _o4 _o5 _o6; omega)
    (by rw [hH1, hW1, Option.isSome_none, hp29_l, hsf1R]; exact okf1R)
  rcases he : addKBCRevCout0T (slice F.H 0 224) (slice F.W_hi253 29 253) F.kf1 none F.b1 p29 with ⟨pf1R, p30⟩
  rw [he, hH1, hW1, Option.isSome_none, hp29_l, hsf1R] at hf1R; dsimp (config := { etaStruct := .none }) only at hf1R ⊢; clear he
  obtain ⟨hPf1R, hp30_l, hp30_c0⟩ := hf1R; clear hH1 hW1 hsf1R
  have hr31 := release1_spec F.b1 p30
  obtain ⟨p31, he⟩ : ∃ z, release1 F.b1 p30 = z := ⟨_, rfl⟩; rw [he] at hr31 ⊢; clear he
  have hp31_l : p31.length = av30 + 1 := by rw [hr31.1, hp30_l]
  have hp31_c : ∀ w, p31.count w = [F.b1].count w + (F.kf1.map BankEntry.kc).count w + p29.count w := fun w => by have _o1 := hr31.2 w; have _o2 := hp30_c0 w; clear * - _o1 _o2; omega
  clear hr31 hp30_l hp30_c0
  have hH4 : (slice F.H 0 252).length = 252 := slice_length_of_le F.H 0 252 (by omega)
  have hW4 : (slice F.W_hi253 1 253).length = 252 := slice_length_of_le F.W_hi253 1 253 (by omega)
  have hf4R := addKBCRevCout0T_stat (slice F.H 0 252) (slice F.W_hi253 1 253) F.kf4 none F.b4 p31
    (hctxBase.of_count_le fun w => by have _o1 := hFW w; have _o2 := hp31_c w; have _o3 := hp29_c w; have _o4 := hp27_c w; have _o5 := hp19_c w; have _o6 := count_slice_le F.H 0 252 w; have _o7 := count_slice_le F.W_hi253 1 253 w; simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7; omega)
    (by rw [hH4, hW4, Option.isSome_none, hp31_l, hsf4R]; exact okf4R)
  rcases he : addKBCRevCout0T (slice F.H 0 252) (slice F.W_hi253 1 253) F.kf4 none F.b4 p31 with ⟨pf4R, p32⟩
  rw [he, hH4, hW4, Option.isSome_none, hp31_l, hsf4R] at hf4R; dsimp (config := { etaStruct := .none }) only at hf4R ⊢; clear he
  obtain ⟨hPf4R, hp32_l, hp32_c0⟩ := hf4R; clear hH4 hW4 hsf4R
  have hr33 := release1_spec F.b4 p32
  obtain ⟨p33, he⟩ : ∃ z, release1 F.b4 p32 = z := ⟨_, rfl⟩; rw [he] at hr33 ⊢; clear he
  have hp33_l : p33.length = av32 + 1 := by rw [hr33.1, hp32_l]
  have hp33_c : ∀ w, p33.count w = [F.b4].count w + (F.kf4.map BankEntry.kc).count w + p31.count w := fun w => by have _o1 := hr33.2 w; have _o2 := hp32_c0 w; clear * - _o1 _o2; omega
  clear hr33 hp32_l hp32_c0
  have hH3 : (slice F.H 0 250).length = 250 := slice_length_of_le F.H 0 250 (by omega)
  have hW3 : (slice F.W_hi253 3 253).length = 250 := slice_length_of_le F.W_hi253 3 253 (by omega)
  have hf3R := subKBCRevCout0T_stat (slice F.H 0 250) (slice F.W_hi253 3 253) F.kf3 none F.b3 p33
    (hctxBase.of_count_le fun w => by have _o1 := hFW w; have _o2 := hp33_c w; have _o3 := hp31_c w; have _o4 := hp29_c w; have _o5 := hp27_c w; have _o6 := hp19_c w; have _o7 := count_slice_le F.H 0 250 w; have _o8 := count_slice_le F.W_hi253 3 253 w; simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8; omega)
    (by rw [hH3, hW3, Option.isSome_none, hp33_l, hsf3R]; exact okf3R)
  rcases he : subKBCRevCout0T (slice F.H 0 250) (slice F.W_hi253 3 253) F.kf3 none F.b3 p33 with ⟨pf3R, p34⟩
  rw [he, hH3, hW3, Option.isSome_none, hp33_l, hsf3R] at hf3R; dsimp (config := { etaStruct := .none }) only at hf3R ⊢; clear he
  obtain ⟨hPf3R, hp34_l, hp34_c0⟩ := hf3R; clear hH3 hW3 hsf3R
  have hr35 := release1_spec F.b3 p34
  obtain ⟨p35, he⟩ : ∃ z, release1 F.b3 p34 = z := ⟨_, rfl⟩; rw [he] at hr35 ⊢; clear he
  have hp35_l : p35.length = av34 + 1 := by rw [hr35.1, hp34_l]
  have hp35_c : ∀ w, p35.count w = [F.b3].count w + (F.kf3.map BankEntry.kc).count w + p33.count w := fun w => by have _o1 := hr35.2 w; have _o2 := hp34_c0 w; clear * - _o1 _o2; omega
  clear hr35 hp34_l hp34_c0
  have hH2 : (slice F.H 0 246).length = 246 := slice_length_of_le F.H 0 246 (by omega)
  have hW2 : (slice F.W_hi253 7 253).length = 246 := slice_length_of_le F.W_hi253 7 253 (by omega)
  have hf2R := addKBCRevCout0T_stat (slice F.H 0 246) (slice F.W_hi253 7 253) F.kf2 none F.b2 p35
    (hctxBase.of_count_le fun w => by have _o1 := hFW w; have _o2 := hp35_c w; have _o3 := hp33_c w; have _o4 := hp31_c w; have _o5 := hp29_c w; have _o6 := hp27_c w; have _o7 := hp19_c w; have _o8 := count_slice_le F.H 0 246 w; have _o9 := count_slice_le F.W_hi253 7 253 w; simp only [optL_none, W4_Toom4_Square.optL_none, List.count_append, List.count_nil]; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7 _o8 _o9; omega)
    (by rw [hH2, hW2, Option.isSome_none, hp35_l, hsf2R]; exact okf2R)
  rcases he : addKBCRevCout0T (slice F.H 0 246) (slice F.W_hi253 7 253) F.kf2 none F.b2 p35 with ⟨pf2R, p36⟩
  rw [he, hH2, hW2, Option.isSome_none, hp35_l, hsf2R] at hf2R; dsimp (config := { etaStruct := .none }) only at hf2R ⊢; clear he
  obtain ⟨hPf2R, hp36_l, hp36_c0⟩ := hf2R; clear hH2 hW2 hsf2R
  have hr37 := release1_spec F.b2 p36
  have hPF3aR := hPPreR.append hSubV |>.append hPPostR |>.append hPu5R |>.append hPu4R |>.append hPu3R |>.append hPu2R |>.append hPu1R
  have hPF2R := hPOvR.append hQhiR |>.append hPSpB |>.append hSubLo |>.append hPSpU
  have hPF1R := hPf5R.append hXw0 |>.append hPf1R |>.append hPf4R |>.append hPf3R |>.append hPf2R
  refine ⟨hPNormR.append hPPropR |>.append hPF3aR |>.append hPF2R |>.append hPF1R,
    by rw [hr37.1, hp36_l], fun w => ?_⟩
  have h1 := hr37.2 w; have h2 := hp36_c0 w; have h3 := hp35_c w; have h4 := hp33_c w
  have h5 := hp31_c w; have h6 := hp29_c w; have h7 := hp27_c w; have h8 := hp19_c w; have h9 := hFW w
  clear * - h1 h2 h3 h4 h5 h6 h7 h8 h9; omega

end ECDSAAdd.Entrant.OptSquareCFull
end Consolidated_OptSquareCFull_FoldOv


-- ===== Section 5: `CoreCFull` + `squareCFull` (End-to-End `SqOddContract.SquareOddNC` & Static Bounds) =====
section Consolidated_OptSquareCFull_Core

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ECDSAAdd.Entrant.OptSquareCFull

open ECDSAAdd ECDSAAdd.Secp256k1 ECDSAAdd.Arithmetic
open ControlledPointLayout CompressedPointDialog
open StairSiteAvoidance W4_Toom4_Sem W4_Toom4_Arith7
open W4_Toom4_Square hiding count_cons_eq count_drop_headD_split count_drop_le count_headD_add_tail count_slice_le count_take_le count_take_add_drop optL optL_none optL_some slice_length_of_le v33OptWires_mem
open W4_Toom4_Sem7a hiding interpRegsWires

/-- Exact multiplicative inverse of `2^193` modulo `p` (secp256k1 prime). -/
def inv2_193_nat : Nat :=
  93238958547826274438489998955032771242566913391421241516302428184510361017228

theorem inv2_193_mul : (inv2_193_nat * 2 ^ 193) % p = 1 := by decide

/-- Constant `V = -(k + K + foldDelta) / 2^193 mod p` folded directly into the Toom-4 carry cascade. -/
def vOf (k : Fp) : Nat :=
  ((-(k + (ControlLoan1589BFFold.K : Fp) + (W4_Toom4_Square.foldDelta : Fp))).val * inv2_193_nat) % p

theorem vOf_lt (k : Fp) : vOf k < 2 ^ 256 :=
  Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < p)) (by decide : p < 2 ^ 256)

theorem vOf_mod_p (k : Fp) :
    ((2 ^ 193 * vOf k : Nat) : Fp) =
      -(k + (ControlLoan1589BFFold.K : Fp) + (W4_Toom4_Square.foldDelta : Fp)) := by
  have hcast : ((vOf k : Nat) : Fp) =
      (-(k + (ControlLoan1589BFFold.K : Fp) + (W4_Toom4_Square.foldDelta : Fp))) * (inv2_193_nat : Fp) := by
    unfold vOf
    rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
  have h1 : ((2 ^ 193 : Nat) : Fp) * (inv2_193_nat : Fp) = 1 := by
    have h : ((inv2_193_nat * 2 ^ 193 : Nat) : Fp) = ((1 : Nat) : Fp) := by
      rw [← ZMod.natCast_mod, inv2_193_mul]
    push_cast at h
    simpa [mul_comm] using h
  rw [Nat.cast_mul, hcast]
  calc ((2 ^ 193 : Nat) : Fp) * (-(k + (ControlLoan1589BFFold.K : Fp) + (W4_Toom4_Square.foldDelta : Fp)) * (inv2_193_nat : Fp))
      = (-(k + (ControlLoan1589BFFold.K : Fp) + (W4_Toom4_Square.foldDelta : Fp))) * (((2 ^ 193 : Nat) : Fp) * (inv2_193_nat : Fp)) := by ring
    _ = -(k + (ControlLoan1589BFFold.K : Fp) + (W4_Toom4_Square.foldDelta : Fp)) := by rw [h1, mul_one]

def toom4BackTupleCFullOf (V : Nat) (out M : List Wire) (G : Wire) (pool : Pool) : LeafRegs × Pool :=
  let y3_0 := (M.drop 191).headD 0
  let (_, _, leafRegs, p37) := toom4LeavesMake M pool
  let (_, iRegs, iKept, p38) := OptSquareR34.toom4InterpFwdR34 y3_0 leafRegs p37
  let (_, cSt, p39) := toom4CascadeFwdC V y3_0 iRegs p38
  let (_, fSt, p40) := toom4FoldFwdOv iRegs cSt 4 p39
  let (_, p41) := qprogTqCtrl0T G fSt.W_lo out p40
  let (_, p42) := toom4FoldRevOv fSt p41
  let (_, p43) := toom4CascadeRevC V y3_0 iRegs cSt p42
  let (_, leafRegsBack, p44) := OptSquareR34.toom4InterpRevR34 y3_0 iRegs iKept p43
  (leafRegsBack, p44)

def toom4MidCFullOf (V : Nat) (out M : List Wire) (G : Wire) (pool : Pool) : Program :=
  let y3_0 := (M.drop 191).headD 0
  let (_, _, leafRegs, p37) := toom4LeavesMake M pool
  let (pIF, iRegs, iKept, p38) := OptSquareR34.toom4InterpFwdR34 y3_0 leafRegs p37
  let (pCF, cSt, p39) := toom4CascadeFwdC V y3_0 iRegs p38
  let (pFF, fSt, p40) := toom4FoldFwdOv iRegs cSt 4 p39
  let (pQP, p41) := qprogTqCtrl0T G fSt.W_lo out p40
  let (pFR, p42) := toom4FoldRevOv fSt p41
  let (pCR, p43) := toom4CascadeRevC V y3_0 iRegs cSt p42
  let (pIR, _, _) := OptSquareR34.toom4InterpRevR34 y3_0 iRegs iKept p43
  pIF ++ pCF ++ pFF ++ pQP ++ pFR ++ pCR ++ pIR

def coreO24_CFullOf (V : Nat) (out M : List Wire) (G : Wire) (pool : Pool) : Program :=
  OptSquareR34.toom4LeavesMakeR34 M (toom4LeavesMake M pool).2.2.1 (toom4LeavesMake M pool).2.2.2 ++
  toom4MidCFullOf V out M G pool ++
  OptSquareR34.toom4LeavesClearR34 M
    (toom4BackTupleCFullOf V out M G pool).1
    (toom4BackTupleCFullOf V out M G pool).2

def coreO24_CFull (V : Nat) : Program :=
  coreO24_CFullOf V toom4Out toom4M toom4G cleanPool1005

private theorem interpFwdR34_ok_85 : (OptSquareR34.toom4InterpFwdR34Cnt 85).1 = true := by decide
private theorem interpFwdR34_av_85 : (OptSquareR34.toom4InterpFwdR34Cnt 85).2.2.2 = 86 := by decide

attribute [local irreducible] toom4LeavesMake
  OptSquareR34.toom4InterpFwdR34 toom4CascadeFwdC toom4FoldFwdOv qprogTqCtrl0T
  toom4FoldRevOv toom4CascadeRevC OptSquareR34.toom4InterpRevR34
  OptSquareR34.toom4LeavesMakeR34 OptSquareR34.toom4LeavesClearR34 in
private theorem coreO24_CFullOf_spec (V : Nat) (hV : V < 2 ^ 256)
    (out M : List Wire) (G : Wire) (pool : Pool) (U : List Wire)
    (hctx : CtxOK U (out ++ M ++ [G] ++ pool))
    (hnd : (out ++ M ++ [G] ++ pool).Nodup)
    (hout : out.length = 256) (hM : M.length = 255) (hpoolLen : pool.length = 1005) :
    ∀ (X Mval : Nat) (Bc : Bool) (_hX : X < p) (_hM : Mval < 2 ^ 255)
      (s0 : State) (m : List Bool),
      s0.basis G = Bc →
      regValue out s0.basis = X →
      regValue M s0.basis = Mval →
      (∀ q ∈ pool, s0.basis q = false) →
      (run (coreO24_CFullOf V out M G pool) m s0).phase = s0.phase ∧
      regValue out (run (coreO24_CFullOf V out M G pool) m s0).basis =
        p - 1 - ((X + p - (if Bc then ((2 * Mval + 1) * (2 * Mval + 1) + 2 ^ 193 * V + foldDelta) % p else 0)) % p) ∧
      ∀ q, q ∉ out → (run (coreO24_CFullOf V out M G pool) m s0).basis q = s0.basis q := by
  intro X Mval Bc hX _hM s0 m hG hOut hMval hPool0
  set y3_0 := (M.drop 191).headD 0
  obtain ⟨leavesMakeFull, mkProgs, leafRegs, p37, hMk⟩ : ∃ a b c d, toom4LeavesMake M pool = (a, b, c, d) := by
    rcases toom4LeavesMake M pool with ⟨a, b, c, d⟩; exact ⟨a, b, c, d, rfl⟩
  obtain ⟨pInterpF, iRegs, iKept, p38, hIF⟩ : ∃ a b c d, OptSquareR34.toom4InterpFwdR34 y3_0 leafRegs p37 = (a, b, c, d) := by
    rcases OptSquareR34.toom4InterpFwdR34 y3_0 leafRegs p37 with ⟨a, b, c, d⟩; exact ⟨a, b, c, d, rfl⟩
  obtain ⟨pCascF, cSt, p39, hCF⟩ : ∃ a b c, toom4CascadeFwdC V y3_0 iRegs p38 = (a, b, c) := by
    rcases toom4CascadeFwdC V y3_0 iRegs p38 with ⟨a, b, c⟩; exact ⟨a, b, c, rfl⟩
  obtain ⟨pFoldF, fSt, p40, hFF⟩ : ∃ a b c, toom4FoldFwdOv iRegs cSt 4 p39 = (a, b, c) := by
    rcases toom4FoldFwdOv iRegs cSt 4 p39 with ⟨a, b, c⟩; exact ⟨a, b, c, rfl⟩
  obtain ⟨pQp, p41, hQp⟩ : ∃ a b, qprogTqCtrl0T G fSt.W_lo out p40 = (a, b) := by
    rcases qprogTqCtrl0T G fSt.W_lo out p40 with ⟨a, b⟩; exact ⟨a, b, rfl⟩
  obtain ⟨pFoldR, p42, hFR⟩ : ∃ a b, toom4FoldRevOv fSt p41 = (a, b) := by
    rcases toom4FoldRevOv fSt p41 with ⟨a, b⟩; exact ⟨a, b, rfl⟩
  obtain ⟨pCascR, p43, hCR⟩ : ∃ a b, toom4CascadeRevC V y3_0 iRegs cSt p42 = (a, b) := by
    rcases toom4CascadeRevC V y3_0 iRegs cSt p42 with ⟨a, b⟩; exact ⟨a, b, rfl⟩
  obtain ⟨pInterpR, leafRegsBack, p44, hIR⟩ : ∃ a b c, OptSquareR34.toom4InterpRevR34 y3_0 iRegs iKept p43 = (a, b, c) := by
    rcases OptSquareR34.toom4InterpRevR34 y3_0 iRegs iKept p43 with ⟨a, b, c⟩; exact ⟨a, b, c, rfl⟩
  have hCoreEq : coreO24_CFullOf V out M G pool =
      OptSquareR34.toom4LeavesMakeR34 M leafRegs p37 ++
      (pInterpF ++ pCascF ++ (pFoldF ++ pQp ++ pFoldR) ++ pCascR ++ pInterpR) ++
      OptSquareR34.toom4LeavesClearR34 M leafRegsBack p44 := by
    unfold coreO24_CFullOf toom4MidCFullOf toom4BackTupleCFullOf
    dsimp only; rw [hMk]; dsimp only; rw [hIF]; dsimp only; rw [hCF]; dsimp only
    rw [hFF]; dsimp only; rw [hQp]; dsimp only; rw [hFR]; dsimp only; rw [hCR]; dsimp only; rw [hIR]
    simp only [List.append_assoc]
  -- Extract layout facts from dummy zero state
  let sZ : State := ⟨false, fun _ => false⟩
  have hMkZ := W4_Toom4_Sem7a.toom4LeavesMake_spec M pool
    (OptSquareR34.nodup_of_count_le_local hnd (fun w => by simp only [List.count_append]; clear * -; omega))
    hM (by omega) sZ [] (fun _ _ => rfl)
  rw [hMk] at hMkZ; dsimp only at hMkZ
  obtain ⟨hL_len, hp37_l, hPerm1, _, _, _, _⟩ := hMkZ
  have hy3_cnt : ∀ w, ([y3_0] : List Wire).count w ≤ M.count w :=
    (W4_Toom4_Sem7a.headD_drop_191_spec M hM sZ.basis).1
  have hp37_85 : p37.length = 85 := by rw [hp37_l, hpoolLen]
  -- Exact `p38.length = 86` via `toom4InterpFwdR34_stat`
  have hp38_86 : p38.length = 86 := by
    have hIFst := OptSquareR34.toom4InterpFwdR34_stat y3_0 leafRegs p37
      (hctx.of_count_le fun w => by
        have _o1 := hy3_cnt w; have _o2 := hPerm1.count_eq (a := w)
        ; simp only [W4_Toom4_Sem7a.leafRegsWires, W4_Toom4_Square.leafRegsWires, List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)
      hL_len (by rw [hp37_85]; exact interpFwdR34_ok_85)
    rw [hIF, hp37_85] at hIFst
    exact hIFst.2.2.2.1.trans interpFwdR34_av_85
  -- Run decomposition
  rw [hCoreEq]
  obtain ⟨mMk, mMid, mCl, hrun3⟩ := W4_Toom4_Sem.run_append3
    (OptSquareR34.toom4LeavesMakeR34 M leafRegs p37)
    (pInterpF ++ pCascF ++ (pFoldF ++ pQp ++ pFoldR) ++ pCascR ++ pInterpR)
    (OptSquareR34.toom4LeavesClearR34 M leafRegsBack p44) m s0
  rw [hrun3]; clear hrun3
  -- Stage 1: LeavesMakeR34
  set mVal := regValue M s0.basis
  have hmVal_lt : mVal < 2 ^ 255 := by rw [← hM]; exact regValue_lt M s0.basis
  obtain ⟨hy0r_lt, _, hy1_lt, hy2_lt, hy3_lt, hdecomp⟩ := W4_Toom4_Arith7.odd_limb_decomp mVal hmVal_lt
  have hy3_0_s0 : (s0.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 :=
    (W4_Toom4_Sem7a.headD_drop_191_spec M hM s0.basis).2
  have hMkOpt := OptSquareR34.toom4LeavesMakeR34_spec M leafRegs p37
    (OptSquareR34.nodup_of_count_le_local hnd (fun w => by have _o1 := hPerm1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega))
    hM hL_len (by omega) s0 mMk
    (OptSquareR34.allZero_sub_r34 (fun w => by have _o1 := hPerm1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hPool0)
    (OptSquareR34.allZero_sub_r34 (fun w => by have _o1 := hPerm1.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hPool0)
  generalize run (OptSquareR34.toom4LeavesMakeR34 M leafRegs p37) mMk s0 = s1 at *
  obtain ⟨hs1_ph, hs1_Lv, hs1_p37_0, hs1_fr_lp⟩ := hMkOpt
  have hs1_fr : ∀ q, q ∉ pool → s1.basis q = s0.basis q := fun q hq => hs1_fr_lp q (fun hm => hq (hPerm1.subset hm))
  have hs1_y3_0 : (s1.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hs1_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have h1 := hy3_cnt w; simp only [List.count_append] at h1 ⊢; omega) (by simp : y3_0 ∈ [y3_0])), hy3_0_s0]
  -- Middle stage splits
  obtain ⟨mPreIR, mIR, hrIR⟩ := run_append2 (pInterpF ++ pCascF ++ (pFoldF ++ pQp ++ pFoldR) ++ pCascR) pInterpR mMid s1
  obtain ⟨mPreCR, mCR, hrCR⟩ := run_append2 (pInterpF ++ pCascF ++ (pFoldF ++ pQp ++ pFoldR)) pCascR mPreIR s1
  obtain ⟨mPreF, mFold, hrF⟩ := run_append2 (pInterpF ++ pCascF) (pFoldF ++ pQp ++ pFoldR) mPreCR s1
  obtain ⟨mIF, mCF, hrIF⟩ := run_append2 pInterpF pCascF mPreF s1
  rw [hrIR, hrCR, hrF, hrIF]
  -- Stage 2: InterpFwdR34
  have hIFS := OptSquareR34.toom4InterpFwdR34_spec y3_0 leafRegs p37
    (OptSquareR34.nodup_of_count_le_local hnd (fun w => by have _o1 := hy3_cnt w; have _o2 := hPerm1.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega))
    hL_len (by omega)
    (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal)
    hy0r_lt hy1_lt hy2_lt hy3_lt s1 mIF hs1_y3_0 hs1_Lv hs1_p37_0
  rw [hIF] at hIFS; dsimp only at hIFS
  generalize run pInterpF mIF s1 = s2 at *
  obtain ⟨hI_len, _, hPerm2, hs2_ph, hs2_Iv, hs2_p38_0, ⟨avI, havI_rel, hLayI, hs2_KbI⟩, hs2_fr⟩ := hIFS
  have hs2_y3_0 : (s2.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hs2_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _o1 := hy3_cnt w; have _o2 := hPerm1.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) (by simp : y3_0 ∈ [y3_0])), hs1_y3_0]
  -- Stage 3: CascadeFwdC
  have hCFS := toom4CascadeFwdC_spec V y3_0 iRegs p38
    (OptSquareR34.nodup_of_count_le_local hnd (fun w => by have _o1 := hy3_cnt w; have _o2 := hPerm1.count_eq (a := w); have _o3 := hPerm2.count_eq (a := w); simp only [List.count_append] at _o1 _o2 _o3 ⊢; clear * - _o1 _o2 _o3; omega))
    hI_len (by omega) hV
    (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal)
    hy0r_lt hy1_lt hy2_lt hy3_lt s2 mCF hs2_y3_0 hs2_Iv hs2_p38_0
  rw [hCF] at hCFS; dsimp only at hCFS
  generalize run pCascF mCF s2 = s3 at *
  obtain ⟨hc6_eq, hp39_ge, hPerm3, hs3_ph, hs3_Cv, hs3_p39_0, ⟨avC, havC_rel, hLayC, hs3_KbC⟩, hs3_fr⟩ := hCFS
  have hPermPool_i : List.Perm (W4_Toom4_Sem7a.interpRegsWires iRegs ++ OptSquareR34.interpKeptWiresR34 iKept ++ p38) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by have _o1 := hPerm1.count_eq (a := w); have _o2 := hPerm2.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)
  have hPermPool : List.Perm (W4_Toom4_Sem7a.interpRegsWires iRegs ++ OptSquareR34.interpKeptWiresR34 iKept ++
      cascadeExtraWiresC cSt ++ p39) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by have _o1 := hPermPool_i.count_eq (a := w); have _o2 := hPerm3.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)
  have hs3_fr0 : ∀ q, q ∉ pool → s3.basis q = s0.basis q := fun q hq => by
    rw [hs3_fr q (fun hm => hq (hPermPool_i.subset (by
          rcases List.mem_append.mp hm with h1 | h2
          · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h1)))
          · exact List.mem_append.mpr (Or.inr h2)))),
        hs2_fr q (fun hm => hq (hPerm1.subset hm)),
        hs1_fr q hq]
  have hs3_KbI : OptSquareR34.InterpKeptBitsR34 (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) iKept s3.basis :=
    hs2_KbI.congr (fun w hw => hs3_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hPermPool_i.count_eq (a := u); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hw))
  have hs3_y3_0 : (s3.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hs3_fr0 y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have h1 := hy3_cnt w; simp only [List.count_append] at h1 ⊢; omega) (by simp : y3_0 ∈ [y3_0])), hy3_0_s0]
  have hWhiH_s3 := whi_h_spec_C V iRegs cSt hI_len hc6_eq
    (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal)
    hV hy0r_lt hy1_lt hy2_lt hy3_lt s3.basis hs3_Cv
  have hnd_fold : (out ++ [G] ++
      (slice iRegs.r0Hi 0 61 ++ [((iRegs.r0Hi.drop 61).headD 0)] ++ slice iRegs.c1Hi 0 63 ++ slice iRegs.c2 0 64 ++ slice iRegs.c3 0 64) ++
      (slice iRegs.c4 0 64 ++ [((iRegs.c4.drop 64).headD 0)] ++ slice iRegs.c5Hi 0 63 ++ slice cSt.c6 0 128) ++ [cSt.ov512] ++ p39).Nodup :=
    OptSquareR34.nodup_of_count_le_local hnd (fun w => by
      have hCw : ([cSt.c6_0, cSt.c6_1] : List Wire).count w + [cSt.ov512].count w ≤ (cascadeExtraWiresC cSt).count w := by
        simp only [cascadeExtraWiresC, List.count_append, count_cons_eq, List.count_nil]; omega
      have hW := hWhiH_s3.2.2.1 w; have hP := hPermPool.count_eq (a := w)
      simp only [List.count_append, count_cons_eq, List.count_nil] at *; omega)
  have hsq_eq : 1 + 8 * regValue (slice iRegs.r0Hi 0 61 ++ [((iRegs.r0Hi.drop 61).headD 0)] ++
      slice iRegs.c1Hi 0 63 ++ slice iRegs.c2 0 64 ++ slice iRegs.c3 0 64) s3.basis +
      2 ^ 256 * regValue (slice iRegs.c4 0 64 ++ [((iRegs.c4.drop 64).headD 0)] ++
      slice iRegs.c5Hi 0 63 ++ slice cSt.c6 0 128) s3.basis +
      2 ^ 512 * (s3.basis cSt.ov512).toNat = (2 * mVal + 1) * (2 * mVal + 1) + 2 ^ 193 * V := by
    rw [hWhiH_s3.2.2.2.1]; unfold W4_Toom4_Sem7a.y0rOf W4_Toom4_Sem7a.y1Of W4_Toom4_Sem7a.y2Of W4_Toom4_Sem7a.y3Of
    have hm_eq : 2 * (mVal % 2 ^ 63 + 2 ^ 63 * (mVal / 2 ^ 63 % 2 ^ 64) +
        2 ^ 127 * (mVal / 2 ^ 127 % 2 ^ 64) + 2 ^ 191 * (mVal / 2 ^ 191)) + 1 = 2 * mVal + 1 := by
      clear * - hdecomp; omega
    rw [hm_eq]
  -- Stages 4–6: FoldFwdOv ++ QprogTq ++ FoldRevOv
  have hout_disj : ∀ q ∈ out, q ∉ pool := fun q hq =>
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by simp only [List.count_append]; clear * -; omega) hq
  have hout_s3 : ∀ q ∈ out, s3.basis q = s0.basis q := fun q hq => hs3_fr0 q (hout_disj q hq)
  have hG_not_pool : G ∉ pool :=
    W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by simp only [List.count_append]; clear * -; omega) (by simp : G ∈ [G])
  have hG_s3 : s3.basis G = s0.basis G := hs3_fr0 G hG_not_pool
  have hXlt_s3 : regValue out s3.basis < p := by rw [regValue_congr out _ _ hout_s3, hOut]; exact hX
  have hMid := fold_qprog_ov_roundtrip iRegs cSt out G 4 p39
    hout hWhiH_s3.1 hWhiH_s3.2.1 (by decide) (by omega) hnd_fold s3 mFold hs3_p39_0 hXlt_s3 hWhiH_s3.2.2.2.2
  dsimp only at hMid
  rw [hFF] at hMid; dsimp only at hMid
  rw [hQp] at hMid; dsimp only at hMid
  rw [hFR] at hMid; dsimp only at hMid
  generalize run (pFoldF ++ pQp ++ pFoldR) mFold s3 = s5 at *
  obtain ⟨hs5_ph, hPerm42, hp42_0, hs5_out, hfr53⟩ := hMid
  -- Stage 7: CascadeRevC
  have hPermPool42 : List.Perm (W4_Toom4_Sem7a.interpRegsWires iRegs ++ OptSquareR34.interpKeptWiresR34 iKept ++
      cascadeExtraWiresC cSt ++ p42) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by have _o1 := hPermPool.count_eq (a := w); have _o2 := hPerm42.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)
  have hs5_y3_0 : (s5.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hfr53 y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun w => by have _o1 := hy3_cnt w; have _o2 := hPermPool.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) (by simp : y3_0 ∈ [y3_0])), hs3_y3_0]
  have hs5_M : regValue M s5.basis = mVal :=
    regValue_congr M _ _ (fun w hw =>
      (hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have _o1 := hPermPool.count_eq (a := u); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hw)).trans
      (hs3_fr0 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by simp only [List.count_append]; clear * -; omega) hw)))
  have hs5_Cv : CascadeValuesC V (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) iRegs cSt s5.basis := by
    have hI53 : ∀ w ∈ W4_Toom4_Sem7a.interpRegsWires iRegs, s5.basis w = s3.basis w := fun w hw =>
      hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have _o1 := hPermPool.count_eq (a := u); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hw)
    have hCE53 : ∀ w ∈ cascadeExtraWiresC cSt, s5.basis w = s3.basis w := fun w hw =>
      hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have _o1 := hPermPool.count_eq (a := u); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hw)
    have hC53 : ∀ w ∈ cSt.c6, s5.basis w = s3.basis w := fun w hw => by
      rw [hc6_eq] at hw; simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | hw
      · exact hCE53 _ (by simp [cascadeExtraWiresC])
      · exact hCE53 _ (by simp [cascadeExtraWiresC])
      · exact hI53 _ (by simp [W4_Toom4_Sem7a.interpRegsWires, hw])
    exact ⟨
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.2.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.2.2.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.2.2.2.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.2.2.2.2.1,
      (regValue_congr _ _ _ (fun w hw => hI53 w (by simp [W4_Toom4_Sem7a.interpRegsWires, hw]))).trans hs3_Cv.2.2.2.2.2.1,
      (regValue_congr _ _ _ hC53).trans hs3_Cv.2.2.2.2.2.2.1,
      (hCE53 cSt.ov512 (by simp [cascadeExtraWiresC])).trans hs3_Cv.2.2.2.2.2.2.2⟩
  have hs5_KbC : CascadeKeptBitsC V (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) cSt s5.basis :=
    hs3_KbC.congr (fun w hw => hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hPermPool.count_eq (a := u); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hw))
  have hs5_KbI : OptSquareR34.InterpKeptBitsR34 (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) iKept s5.basis :=
    hs3_KbI.congr (fun w hw => hfr53 w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hPermPool.count_eq (a := u); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hw))
  have hCRS := toom4CascadeRevC_spec V y3_0 iRegs cSt p42
    (OptSquareR34.nodup_of_count_le_local hnd (fun w => by have _o1 := hy3_cnt w; have _o2 := hPermPool42.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega))
    hI_len hc6_eq hV avC (by rw [hPerm42.length_eq]; exact havC_rel) hLayC
    (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal)
    hy0r_lt hy1_lt hy2_lt hy3_lt s5 mCR hs5_y3_0 hs5_Cv hs5_KbC hp42_0
  rw [hCR] at hCRS; dsimp only at hCRS
  generalize run pCascR mCR s5 = s6 at *
  obtain ⟨hPerm43, hs6_ph, hs6_Iv, hs6_p43_0, hs6_fr⟩ := hCRS
  have hp43_len_eq : p43.length = p38.length := by
    have h1 := hPerm43.length_eq; have h2 := hPerm42.length_eq; have h3 := hPerm3.length_eq
    simp only [List.length_append] at h1 h3; omega
  have hPermPool43 : List.Perm (W4_Toom4_Sem7a.interpRegsWires iRegs ++ OptSquareR34.interpKeptWiresR34 iKept ++ p43) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by have _o1 := hPermPool42.count_eq (a := w); have _o2 := hPerm43.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)
  have hs6_y3_0 : (s6.basis y3_0).toNat = W4_Toom4_Sem7a.y3Of mVal % 2 := by
    rw [hs6_fr y3_0 (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have _o1 := hy3_cnt u; have _o2 := hPermPool42.count_eq (a := u); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega) (by simp : y3_0 ∈ [y3_0])), hs5_y3_0]
  have hs6_KbI : OptSquareR34.InterpKeptBitsR34 (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal)
      (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal) iKept s6.basis :=
    hs5_KbI.congr (fun w hw => hs6_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by
      have _o1 := hPermPool42.count_eq (a := u); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hw))
  -- Stage 8: InterpRevR34
  have hIRS := OptSquareR34.toom4InterpRevR34_spec y3_0 iRegs iKept p43
    (OptSquareR34.nodup_of_count_le_local hnd (fun w => by have _o1 := hy3_cnt w; have _o2 := hPermPool43.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega))
    hI_len avI (by rw [hp43_len_eq]; exact havI_rel) hLayI
    (W4_Toom4_Sem7a.y0rOf mVal) (W4_Toom4_Sem7a.y1Of mVal) (W4_Toom4_Sem7a.y2Of mVal) (W4_Toom4_Sem7a.y3Of mVal)
    hy0r_lt hy1_lt hy2_lt hy3_lt s6 mIR hs6_y3_0 hs6_Iv hs6_KbI hs6_p43_0
  rw [hIR] at hIRS; dsimp only at hIRS
  generalize run pInterpR mIR s6 = s7 at *
  obtain ⟨hLb_len, hPerm44, hs7_ph, hs7_Lv, hs7_p44_0, hs7_fr⟩ := hIRS
  have hPermPool44 : List.Perm (W4_Toom4_Sem7a.leafRegsWires leafRegsBack ++ p44) pool :=
    W4_Toom4_Sem7a.perm_of_count_eq (fun w => by have _o1 := hPerm44.count_eq (a := w); have _o2 := hPermPool43.count_eq (a := w); simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega)
  have hp44_ge : 85 ≤ p44.length := by
    have hlen := hPermPool44.length_eq
    have hLw_len : (W4_Toom4_Sem7a.leafRegsWires leafRegsBack).length = 920 := by
      obtain ⟨a0, a1, a2, a3, a4, a5, a6⟩ := hLb_len
      simp only [W4_Toom4_Sem7a.leafRegsWires, List.length_append, a0, a1, a2, a3, a4, a5, a6]
    rw [List.length_append, hLw_len, hpoolLen] at hlen; omega
  have hs7_M : regValue M s7.basis = mVal :=
    (regValue_congr M _ _ (fun w hw =>
      (hs7_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have _o1 := hPermPool43.count_eq (a := u); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hw)).trans
      (hs6_fr w (W4_Toom4_Sem7a.not_mem_of_nodup_add_count hnd (fun u => by have _o1 := hPermPool42.count_eq (a := u); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hw)))).trans hs5_M
  -- Stage 9: LeavesClearR34
  have hLCOpt := OptSquareR34.toom4LeavesClearR34_spec M leafRegsBack p44
    (OptSquareR34.nodup_of_count_le_local hnd (fun w => by have _o1 := hPermPool44.count_eq (a := w); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega))
    hM hLb_len hp44_ge s7 mCl (by rw [hs7_M]; exact hs7_Lv) hs7_p44_0
  generalize run (OptSquareR34.toom4LeavesClearR34 M leafRegsBack p44) mCl s7 = s8 at *
  obtain ⟨hs8_ph, hs8_lp0, hs8_fr⟩ := hLCOpt
  have hs8_pool0 : AllZero pool s8.basis := fun w hw => hs8_lp0 w (hPermPool44.symm.subset hw)
  have hs8_fr5 : ∀ q, q ∉ pool → s8.basis q = s5.basis q := fun q hq => by
    rw [hs8_fr q (fun hm => hq (hPermPool44.subset hm)),
        hs7_fr q (fun hm => hq (OptSquareR34.count_mem_of_le (fun u => by have _o1 := hPermPool43.count_eq (a := u); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hm)),
        hs6_fr q (fun hm => hq (OptSquareR34.count_mem_of_le (fun u => by have _o1 := hPermPool42.count_eq (a := u); simp only [List.count_append] at _o1 ⊢; clear * - _o1; omega) hm))]
  have hout_s8 : regValue out s8.basis = regValue out s5.basis :=
    regValue_congr out _ _ (fun q hq => hs8_fr5 q (hout_disj q hq))
  refine ⟨by rw [hs8_ph, hs7_ph, hs6_ph, hs5_ph, hs3_ph, hs2_ph, hs1_ph], ?_, ?_⟩
  · rw [hout_s8, hs5_out, regValue_congr out _ _ hout_s3, hG_s3, hsq_eq, hG, hOut, hMval]
  · intro q hq
    by_cases hqp : q ∈ pool
    · rw [hs8_pool0 q hqp, hPool0 q hqp]
    · have hs5_s3 : s5.basis q = s3.basis q := by
        by_cases hq39 : q ∈ p39
        · rw [hp42_0 q (hPerm42.symm.subset hq39), hs3_p39_0 q hq39]
        · exact hfr53 q (by simp [hq, hq39])
      rw [hs8_fr5 q hqp, hs5_s3, hs3_fr0 q hqp]

attribute [local irreducible] coreO24_CFullOf toom4Out toom4M cleanPool1005 toom4U in
private theorem coreO24_CFull_eq (V : Nat) :
    coreO24_CFull V = coreO24_CFullOf V toom4Out toom4M toom4G cleanPool1005 := rfl

attribute [local irreducible] coreO24_CFull coreO24_CFullOf toom4Out toom4M cleanPool1005 toom4U ECDSAAdd.run in
theorem coreO24_CFull_spec (V : Nat) (hV : V < 2 ^ 256) :
    ∀ (X Mval : Nat) (Bc : Bool) (_hX : X < p) (_hM : Mval < 2 ^ 255)
      (s0 : State) (m : List Bool),
      s0.basis toom4G = Bc →
      regValue toom4Out s0.basis = X →
      regValue toom4M s0.basis = Mval →
      (∀ q ∈ cleanPool1005, s0.basis q = false) →
      (run (coreO24_CFull V) m s0).phase = s0.phase ∧
      regValue toom4Out (run (coreO24_CFull V) m s0).basis =
        p - 1 - ((X + p - (if Bc then ((2 * Mval + 1) * (2 * Mval + 1) + 2 ^ 193 * V + foldDelta) % p else 0)) % p) ∧
      ∀ q, q ∉ toom4Out → (run (coreO24_CFull V) m s0).basis q = s0.basis q := by
  rw [coreO24_CFull_eq V]
  exact coreO24_CFullOf_spec V hV toom4Out toom4M toom4G cleanPool1005 toom4U
    toom4U_ctxOK toom4AllWires_nodup toom4Out_length toom4M_length cleanPool1005_length

/-! ### Static Certificate for `coreO24_CFull V` (uniform across all `V : Nat`) -/

def buildToom4MidCntCFull (av1 : Nat) : Bool × W4_Toom4_Square.Counts × Nat :=
  let (okIF, cIF, shIF, av2) := OptSquareR34.toom4InterpFwdR34Cnt av1
  let (okCF, cCF, shCF, av3) := toom4CascadeFwdCCnt av2
  let (okFF, cFF, shFF, av4) := toom4FoldFwdOvCnt 4 av3
  let (okQp, cQp, _) := qprogTqCtrl0TCnt av4
  let (okFR, cFR, av6) := toom4FoldRevOvCnt shFF av4
  let (okCR, cCR, av7) := toom4CascadeRevCCnt shCF av6
  let (okIR, cIR, av8) := OptSquareR34.toom4InterpRevR34Cnt shIF av7
  let ok := okIF && okCF && okFF && okQp && okFR && okCR && okIR
  let cnt := (((((cIF.add cCF).add cFF).add cQp).add cFR).add cCR).add cIR
  (ok, cnt, av8)

theorem buildToom4MidCFull_stat {U : List Wire} (V : Nat) (out M : List Wire) (G : Wire) (pool : Pool)
    (av1 : Nat) (hctx : CtxOK U (out ++ M ++ [G] ++ pool))
    (hOut : out.length = 256) (hM : M.length = 255)
    (hL_len : W4_Toom4_Square.LeafRegsLen (toom4LeavesMake M pool).2.2.1)
    (hp37_l : (toom4LeavesMake M pool).2.2.2.length = av1)
    (hPerm1_cnt : ∀ w, (W4_Toom4_Square.leafRegsWires (toom4LeavesMake M pool).2.2.1).count w +
      (toom4LeavesMake M pool).2.2.2.count w = pool.count w)
    (hok : (buildToom4MidCntCFull av1).1 = true) :
    ProgStatLe U (toom4MidCFullOf V out M G pool) (buildToom4MidCntCFull av1).2.1 ∧
    W4_Toom4_Square.LeafRegsLen (toom4BackTupleCFullOf V out M G pool).1 ∧
    (toom4BackTupleCFullOf V out M G pool).2.length = (buildToom4MidCntCFull av1).2.2 ∧
    ∀ w, (W4_Toom4_Square.leafRegsWires (toom4BackTupleCFullOf V out M G pool).1).count w +
      (toom4BackTupleCFullOf V out M G pool).2.count w = pool.count w := by
  unfold buildToom4MidCntCFull at hok ⊢
  obtain ⟨_r, hsIF⟩ : ∃ z, OptSquareR34.toom4InterpFwdR34Cnt av1 = z := ⟨_, rfl⟩; rw [hsIF] at hok ⊢; rcases _r with ⟨okIF, cIF, shIF, av2⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsCF⟩ : ∃ z, toom4CascadeFwdCCnt av2 = z := ⟨_, rfl⟩; rw [hsCF] at hok ⊢; rcases _r with ⟨okCF, cCF, shCF, av3⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsFF⟩ : ∃ z, toom4FoldFwdOvCnt 4 av3 = z := ⟨_, rfl⟩; rw [hsFF] at hok ⊢; rcases _r with ⟨okFF, cFF, shFF, av4⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsQp⟩ : ∃ z, qprogTqCtrl0TCnt av4 = z := ⟨_, rfl⟩; rw [hsQp] at hok ⊢; rcases _r with ⟨okQp, cQp, av5⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsFR⟩ : ∃ z, toom4FoldRevOvCnt shFF av4 = z := ⟨_, rfl⟩; rw [hsFR] at hok ⊢; rcases _r with ⟨okFR, cFR, av6⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsCR⟩ : ∃ z, toom4CascadeRevCCnt shCF av6 = z := ⟨_, rfl⟩; rw [hsCR] at hok ⊢; rcases _r with ⟨okCR, cCR, av7⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  obtain ⟨_r, hsIR⟩ : ∃ z, OptSquareR34.toom4InterpRevR34Cnt shIF av7 = z := ⟨_, rfl⟩; rw [hsIR] at hok ⊢; rcases _r with ⟨okIR, cIR, av8⟩; dsimp (config := { etaStruct := .none }) only at hok ⊢
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨⟨okIF, okCF⟩, okFF⟩, okQp⟩, okFR⟩, okCR⟩, okIR⟩ := hok
  unfold toom4MidCFullOf toom4BackTupleCFullOf; dsimp (config := { etaStruct := .none }) only
  set y3_0 := (M.drop 191).headD 0
  have hy3_le : ∀ w, [y3_0].count w ≤ M.count w := fun w => W4_Toom4_Square.count_drop_headD_le (l := M) (k := 191) (by omega) w
  rcases he : toom4LeavesMake M pool with ⟨_, _, leafRegs, p37⟩
  rw [he] at hL_len hp37_l hPerm1_cnt; dsimp (config := { etaStruct := .none }) only at hL_len hp37_l hPerm1_cnt ⊢; clear he
  -- InterpFwdR34
  have hIF := OptSquareR34.toom4InterpFwdR34_stat y3_0 leafRegs p37
    (hctx.of_count_le fun w => by have _o1 := hy3_le w; have _o2 := hPerm1_cnt w; simp only [List.count_append]; clear * - _o1 _o2; omega)
    hL_len (by rw [hp37_l, hsIF]; exact okIF)
  rcases he : OptSquareR34.toom4InterpFwdR34 y3_0 leafRegs p37 with ⟨pIF, iRegs, iKept, p38⟩
  rw [he, hp37_l, hsIF] at hIF; dsimp (config := { etaStruct := .none }) only at hIF ⊢; clear he
  -- CascadeFwdC
  have hCF := toom4CascadeFwdC_stat V y3_0 iRegs p38
    (hctx.of_count_le fun w => by have _o1 := hy3_le w; have _o2 := hPerm1_cnt w; have _o3 := hIF.2.2.2.2 w; simp only [List.count_append]; clear * - _o1 _o2 _o3; omega)
    hIF.2.1 (by rw [hIF.2.2.2.1, hsCF]; exact okCF)
  rcases he : toom4CascadeFwdC V y3_0 iRegs p38 with ⟨pCF, cSt, p39⟩
  rw [he, hIF.2.2.2.1, hsCF] at hCF; dsimp (config := { etaStruct := .none }) only at hCF ⊢; clear he
  -- FoldFwdOv
  have hFF := toom4FoldFwdOv_stat iRegs cSt 4 p39
    (hctx.of_count_le fun w => by have _o1 := hPerm1_cnt w; have _o2 := hIF.2.2.2.2 w; have _o3 := hCF.2.2.2.2 w; simp only [List.count_append]; clear * - _o1 _o2 _o3; omega)
    hIF.2.1 hCF.2.2.2.1 (by rw [hCF.2.2.1, hsFF]; exact okFF)
  rcases he : toom4FoldFwdOv iRegs cSt 4 p39 with ⟨pFF, fSt, p40⟩
  rw [he, hCF.2.2.1, hsFF] at hFF; dsimp (config := { etaStruct := .none }) only at hFF ⊢; clear he
  -- qprogTqCtrl0T
  have hWlo_l : fSt.W_lo.length = 256 := by rw [hFF.2.2.2.1.2.2.1]; simp [hFF.2.2.2.1.1]
  have hQp := qprogTqCtrl0T_stat G fSt.W_lo out p40
    (hctx.of_count_le fun w => by
      have := hPerm1_cnt w; have := hIF.2.2.2.2 w; have := hCF.2.2.2.2 w; have := hFF.2.2.2.2 w
      have hW_le : fSt.W_lo.count w ≤ (W4_Toom4_Square.interpRegsWires iRegs).count w + (cascadeExtraWiresC cSt).count w + (foldStateWiresOv fSt).count w := by
        rw [hFF.2.2.2.1.2.2.1]
        have := hFF.2.2.2.1.2.2.2.2.2.1 w
        simp only [List.count_append, count_cons_eq, List.count_nil, foldStateWiresOv] at *; omega
      simp only [List.count_append, count_cons_eq, List.count_nil]; omega)
    hWlo_l hOut (by rw [hFF.2.2.1, hsQp]; exact okQp)
  rcases he : qprogTqCtrl0T G fSt.W_lo out p40 with ⟨pQp, p41⟩
  rw [he, hFF.2.2.1, hsQp] at hQp; dsimp (config := { etaStruct := .none }) only at hQp ⊢; clear he
  -- FoldRevOv
  have hFR := toom4FoldRevOv_stat iRegs cSt fSt p41
    (hctx.of_count_le fun w => by have _o1 := hPerm1_cnt w; have _o2 := hIF.2.2.2.2 w; have _o3 := hCF.2.2.2.2 w; have _o4 := hFF.2.2.2.2 w; have _o5 := hQp.2.2 w; simp only [List.count_append]; clear * - _o1 _o2 _o3 _o4 _o5; omega)
    hFF.2.2.2.1 (by rw [hFF.2.1, hQp.2.1, hsFR]; exact okFR)
  rcases he : toom4FoldRevOv fSt p41 with ⟨pFR, p42⟩
  rw [he, hFF.2.1, hQp.2.1, hsFR] at hFR; dsimp (config := { etaStruct := .none }) only at hFR ⊢; clear he
  -- CascadeRevC
  have hCR := toom4CascadeRevC_stat V y3_0 iRegs cSt p42
    (hctx.of_count_le fun w => by have _o1 := hy3_le w; have _o2 := hPerm1_cnt w; have _o3 := hIF.2.2.2.2 w; have _o4 := hCF.2.2.2.2 w; have _o5 := hFF.2.2.2.2 w; have _o6 := hQp.2.2 w; have _o7 := hFR.2.2 w; simp only [List.count_append]; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7; omega)
    hIF.2.1 hCF.2.2.2.1 (by rw [hCF.2.1, hFR.2.1, hsCR]; exact okCR)
  rcases he : toom4CascadeRevC V y3_0 iRegs cSt p42 with ⟨pCR, p43⟩
  rw [he, hCF.2.1, hFR.2.1, hsCR] at hCR; dsimp (config := { etaStruct := .none }) only at hCR ⊢; clear he
  have hC43_cnt : ∀ w, (W4_Toom4_Square.interpRegsWires iRegs).count w + (OptSquareR34.interpKeptWiresR34 iKept).count w + p43.count w = pool.count w := fun w => by
    have _o1 := hPerm1_cnt w; have _o2 := hIF.2.2.2.2 w; have _o3 := hCF.2.2.2.2 w; have _o4 := hFF.2.2.2.2 w
    have _o5 := hQp.2.2 w; have _o6 := hFR.2.2 w; have _o7 := hCR.2.2 w; clear * - _o1 _o2 _o3 _o4 _o5 _o6 _o7; omega
  -- InterpRevR34
  have hIR := OptSquareR34.toom4InterpRevR34_stat y3_0 iRegs iKept p43
    (hctx.of_count_le fun w => by have _o1 := hy3_le w; have _o2 := hC43_cnt w; simp only [List.count_append]; clear * - _o1 _o2; omega)
    hIF.2.1 (by rw [hIF.2.2.1, hCR.2.1, hsIR]; exact okIR)
  rcases he : OptSquareR34.toom4InterpRevR34 y3_0 iRegs iKept p43 with ⟨pIR, leafRegsBack, p44⟩
  rw [he, hIF.2.2.1, hCR.2.1, hsIR] at hIR; dsimp (config := { etaStruct := .none }) only at hIR ⊢; clear he
  refine ⟨(((((hIF.1.toLe.append hCF.1).append hFF.1.toLe).append hQp.1.toLe).append hFR.1.toLe).append hCR.1).append hIR.1.toLe,
    hIR.2.1, hIR.2.2.1, fun w => by have _o1 := hIR.2.2.2 w; have _o2 := hC43_cnt w; simp only [List.count_append] at _o1 _o2 ⊢; clear * - _o1 _o2; omega⟩

theorem coreCFull_mid_ok : (buildToom4MidCntCFull 85).1 = true := by decide
theorem coreCFull_mid_av : (buildToom4MidCntCFull 85).2.2 = 85 := by decide

theorem coreCFull_tc_val :
    (OptSquareR34.toom4LeavesMakeR34Cnt 85).tc + (buildToom4MidCntCFull 85).2.1.tc +
    (OptSquareR34.toom4LeavesClearR34Cnt 85).tc = 42110 := by decide

theorem coreCFull_mc_val :
    (OptSquareR34.toom4LeavesMakeR34Cnt 85).mc + (buildToom4MidCntCFull 85).2.1.mc +
    (OptSquareR34.toom4LeavesClearR34Cnt 85).mc = 41997 := by decide

theorem coreCFull_sl_le :
    (OptSquareR34.toom4LeavesMakeR34Cnt 85).sl + (buildToom4MidCntCFull 85).2.1.sl +
    (OptSquareR34.toom4LeavesClearR34Cnt 85).sl ≤ 645000 := by decide

attribute [local irreducible] toom4Out toom4M cleanPool1005 toom4LeavesMake
  OptSquareR34.toom4InterpFwdR34 toom4CascadeFwdC toom4FoldFwdOv qprogTqCtrl0T
  toom4FoldRevOv toom4CascadeRevC OptSquareR34.toom4InterpRevR34
  OptSquareR34.toom4LeavesMakeR34 OptSquareR34.toom4LeavesClearR34
  toom4BackTupleCFullOf toom4MidCFullOf toom4U in
theorem coreO24_CFull_static (V : Nat) :
    (∀ w ∈ wires (coreO24_CFull V), w ∈ toom4U) ∧
    GatePhysical (coreO24_CFull V) ∧
    toffoliCount (coreO24_CFull V) = 42110 ∧
    measurementCount (coreO24_CFull V) = 41997 ∧
    Challenge.gateSlots (coreO24_CFull V) ≤ 645000 := by
  have hMkZ := W4_Toom4_Sem7a.toom4LeavesMake_spec toom4M cleanPool1005
    (OptSquareR34.nodup_of_count_le_local toom4AllWires_nodup (fun w => by simp only [toom4AllWires, List.count_append]; clear * -; omega))
    toom4M_length (by rw [cleanPool1005_length]; decide) ⟨false, fun _ => false⟩ [] (fun _ _ => rfl)
  obtain ⟨hL_len, hp37_l, hPerm1, _, _, _, _⟩ := hMkZ
  have hPerm1_cnt : ∀ w, (W4_Toom4_Square.leafRegsWires (toom4LeavesMake toom4M cleanPool1005).2.2.1).count w +
      (toom4LeavesMake toom4M cleanPool1005).2.2.2.count w =
      cleanPool1005.count w := fun w => by
    have _o1 := hPerm1.count_eq (a := w)
    ; simp only [W4_Toom4_Sem7a.leafRegsWires, W4_Toom4_Square.leafRegsWires, List.count_append] at _o1 ⊢; clear * - _o1; omega
  have hctx_mk : CtxOK toom4U (toom4M ++ W4_Toom4_Square.leafRegsWires (toom4LeavesMake toom4M cleanPool1005).2.2.1 ++
      (toom4LeavesMake toom4M cleanPool1005).2.2.2) :=
    toom4U_ctxOK.of_count_le (fun w => by have _o1 := hPerm1_cnt w; simp only [List.count_append]; clear * - _o1; omega)
  have hp37_85 : (toom4LeavesMake toom4M cleanPool1005).2.2.2.length = 85 := by
    rw [hp37_l, cleanPool1005_length]
  have hMkStat := OptSquareR34.toom4LeavesMakeR34_stat toom4M
    (toom4LeavesMake toom4M cleanPool1005).2.2.1 (toom4LeavesMake toom4M cleanPool1005).2.2.2
    hctx_mk toom4M_length hL_len (by omega)
  rw [hp37_85] at hMkStat
  have hMidStat := buildToom4MidCFull_stat V toom4Out toom4M toom4G cleanPool1005 85
    toom4U_ctxOK toom4Out_length toom4M_length hL_len hp37_85 hPerm1_cnt coreCFull_mid_ok
  have hCl_p44 : (toom4BackTupleCFullOf V toom4Out toom4M toom4G cleanPool1005).2.length = 85 :=
    hMidStat.2.2.1.trans coreCFull_mid_av
  have hctx_cl : CtxOK toom4U (toom4M ++ W4_Toom4_Square.leafRegsWires (toom4BackTupleCFullOf V toom4Out toom4M toom4G cleanPool1005).1 ++
      (toom4BackTupleCFullOf V toom4Out toom4M toom4G cleanPool1005).2) :=
    toom4U_ctxOK.of_count_le (fun w => by have _o1 := hMidStat.2.2.2 w; simp only [List.count_append]; clear * - _o1; omega)
  have hClStat := OptSquareR34.toom4LeavesClearR34_stat toom4M
    (toom4BackTupleCFullOf V toom4Out toom4M toom4G cleanPool1005).1
    (toom4BackTupleCFullOf V toom4Out toom4M toom4G cleanPool1005).2 hctx_cl toom4M_length hMidStat.2.1 (by omega)
  rw [hCl_p44] at hClStat
  have hValidToGP : ∀ {p : Program}, (∀ i ∈ p, Challenge.instructionValid i) → GatePhysical p := by
    intro p hp i hi; have h := hp i hi
    cases i with | X _ | measureX _ _ _ => exact trivial | CX _ _ => exact h | CCX _ _ _ => exact ⟨h.2.1, h.2.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    simp only [coreO24_CFull, coreO24_CFullOf, wires_append, Finset.mem_union] at hw
    rcases hw with (h1 | h2) | h3
    · exact hMkStat.sub w h1
    · exact hMidStat.1.sub w h2
    · exact hClStat.sub w h3
  · rw [coreO24_CFull, coreO24_CFullOf, gatePhysical_append, gatePhysical_append]
    exact ⟨⟨hValidToGP hMkStat.phys, hValidToGP hMidStat.1.phys⟩, hValidToGP hClStat.phys⟩
  · simp only [coreO24_CFull, coreO24_CFullOf, toffoliCount_append, hMkStat.tc, hMidStat.1.tc, hClStat.tc]
    exact coreCFull_tc_val
  · simp only [coreO24_CFull, coreO24_CFullOf, measurementCount_append, hMkStat.mc, hMidStat.1.mc, hClStat.mc]
    exact coreCFull_mc_val
  · simp only [coreO24_CFull, coreO24_CFullOf, Challenge.gateSlots_append]
    have h1 := hMkStat.sl; have h2 := hMidStat.1.sl; have h3 := hClStat.sl; have h4 := coreCFull_sl_le
    omega

/-! ### Top-Level `squareCFull` (`42,619 T`, `42,510 M`, `≤ 660,000 sl`, `creditT = 5,886`) -/

def squareCFull (k : Fp) : Program :=
  SquareOdd.fanY ++
    renameProgram SquareOdd.rotY (coreO24_CFull (vOf k)) ++
    SquareOdd.fanY ++
    routed0

private theorem regValue_map_cf (f : Wire → Wire) (r : List Wire) (b : BasisState) :
    regValue (r.map f) b = regValue r (fun q => b (f q)) := by
  induction r with
  | nil => rfl
  | cons w ws ih =>
    change (if b (f w) then 1 else 0) + 2 * regValue (ws.map f) b =
      (if b (f w) then 1 else 0) + 2 * regValue ws (fun q => b (f q))
    rw [ih]

private theorem fanY_slots_cf : Challenge.gateSlots SquareOdd.fanY = 255 := by
  show Challenge.gateSlots ((List.range' 258 255).map (fun q => Instr.CX 513 q)) = 255
  have h : ∀ l : List Wire, Challenge.gateSlots (l.map (fun q => Instr.CX 513 q)) = l.length := by
    intro l; induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.map_cons, List.length_cons]
      rw [show (Instr.CX 513 a :: l.map (fun q => Instr.CX 513 q)) = [Instr.CX 513 a] ++ l.map (fun q => Instr.CX 513 q) from rfl,
          Challenge.gateSlots_append, ih]
      simp only [Challenge.gateSlots, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Challenge.instructionSlots]
      omega
  rw [h, List.length_range']

private theorem toom4Out_eq_x_cf : toom4Out = Baselines.layout.point.x := by
  rw [toom4Out, SquareOdd.x_eq]

private theorem toom4G_eq_G0_cf : toom4G = Baselines.layout.core.generic := rfl

private theorem squareCFull_eq (k : Fp) :
    squareCFull k = (SquareOdd.fanY ++ renameProgram SquareOdd.rotY (coreO24_CFull (vOf k)) ++ SquareOdd.fanY) ++ routed0 := rfl

private theorem toom4M_map_rotY_cf : toom4M.map SquareOdd.rotY = List.range' 258 255 := by
  apply List.ext_getElem
  · simp [toom4M]
  · intro i h1 h2
    simp only [toom4M, List.getElem_map, List.getElem_range', Nat.one_mul]
    rw [SquareOdd.rotY_apply, SquareOdd.rotF_mid (259 + i) (by omega) (by simp [toom4M] at h1; omega)]
    dsimp only [Wire]
    omega

attribute [local irreducible] ECDSAAdd.run ECDSAAdd.wires ECDSAAdd.toffoliCount ECDSAAdd.measurementCount
  Challenge.gateSlots GatePhysical SquareOdd.fanY StairEntryRehost.routed routed0 coreO24_CFull
  SquareCarryLoan719BF.place SquareCarryLoan719BF.program Stair44Square.program
  fastConstAdd E1QubitPlacement.tickF Baselines.layout in
private theorem squareCFull_oddNC_gen (coreP : Program) (k k0 : Fp) (hk0 : k0 = 0)
    (hCore : ∀ (X Mval : Nat) (Bc : Bool) (_hX : X < p) (_hM : Mval < 2 ^ 255)
      (s0 : State) (m : List Bool),
      s0.basis toom4G = Bc →
      regValue toom4Out s0.basis = X →
      regValue toom4M s0.basis = Mval →
      (∀ q ∈ cleanPool1005, s0.basis q = false) →
      (run coreP m s0).phase = s0.phase ∧
      regValue toom4Out (run coreP m s0).basis =
        p - 1 - ((X + p - (if Bc then ((2 * Mval + 1) * (2 * Mval + 1) + 2 ^ 193 * vOf k + foldDelta) % p else 0)) % p) ∧
      ∀ q, q ∉ toom4Out → (run coreP m s0).basis q = s0.basis q) :
    SqOddContract.SquareOddNC
      (SquareOdd.fanY ++ renameProgram SquareOdd.rotY coreP ++ SquareOdd.fanY ++ routed0) k := by
  intro X Y G origin s t m v hph hag hy
  let L0 := Baselines.layout
  have hw0 : L0.Widths := Baselines.layout_widths
  have hn0 : L0.wires.Nodup := Baselines.layout_nodup
  let K : Fp := SquareCarryLoan719BF.K
  have hkK : (ControlLoan1589BFFold.K : Fp) = K := rfl
  let T := StairEntryRehost.routed k0
  let n := measurementCount coreP
  have hn : measurementCount (SquareOdd.fanY ++ renameProgram SquareOdd.rotY coreP ++ SquareOdd.fanY) = n := by
    rw [measurementCount_append, measurementCount_append, SquareOdd.fanY_counts.2,
      (renameProgram_counts SquareOdd.rotY coreP).2, Nat.zero_add, Nat.add_zero]
  let mt := m.take n
  let mr := m.drop n
  let t1 := run SquareOdd.fanY [] t
  have ht1 : run SquareOdd.fanY [] t = t1 := rfl
  have hrun_mid : run (SquareOdd.fanY ++ renameProgram SquareOdd.rotY coreP ++ SquareOdd.fanY) mt t =
      run SquareOdd.fanY [] (pullState SquareOdd.rotY.symm (run coreP mt (pullState SquareOdd.rotY t1))) := by
    have hm1 : mt.take 0 = [] := List.take_zero
    have hm2 : mt.take n = mt := List.take_of_length_le (List.length_take_le n m)
    have hm3 : mt.drop n = [] := List.drop_eq_nil_of_le (List.length_take_le n m)
    have hren : run (renameProgram SquareOdd.rotY coreP) mt t1 =
        pullState SquareOdd.rotY.symm (run coreP mt (pullState SquareOdd.rotY t1)) := by
      have h1 := run_rename SquareOdd.rotY SquareOdd.rotY.injective coreP mt t1
      have hinv : ∀ u : State, pullState SquareOdd.rotY.symm (pullState SquareOdd.rotY u) = u := by
        intro u; apply state_ext
        · rfl
        · funext q; simp [pullState, Equiv.apply_symm_apply]
      rw [← h1, hinv]
    rw [List.append_assoc, run_append, SquareOdd.fanY_counts.2, hm1, List.drop_zero,
      run_append, (renameProgram_counts SquareOdd.rotY coreP).2, hm2, hm3, ht1, hren]
  have hrun_split : run (SquareOdd.fanY ++ renameProgram SquareOdd.rotY coreP ++ SquareOdd.fanY ++ routed0) m t =
      run routed0 mr (run SquareOdd.fanY [] (pullState SquareOdd.rotY.symm (run coreP mt (pullState SquareOdd.rotY t1)))) := by
    rw [run_append, hn, hrun_mid]
  let w0 := pullState SquareOdd.rotY t1
  have hW : pullState SquareOdd.rotY t1 = w0 := rfl
  have w0_ph : w0.phase = s.phase := by rw [← hW, SquareOdd.pullState_phase, ← ht1, SquareOdd.fanY_phase, hph]
  have w0_off : ∀ q, q ∉ L0.point.y → w0.basis q = s.basis q := fun q hq => by
    rw [← hW, SquareOdd.pullState_basis, (SquareOdd.rot_off q hq).1, ← ht1, SquareOdd.fanY_off _ _ _ hq, hag q hq]
  have w0_g : w0.basis toom4G = G := by rw [toom4G_eq_G0_cf, w0_off _ SquareOdd.G0_off_y, v.generic]
  have w0_x : regValue toom4Out w0.basis = X.val := by
    rw [toom4Out_eq_x_cf]
    exact (regValue_congr _ _ _ (fun q hq => w0_off q (SquareOdd.x_not_y q hq))).trans v.x
  have w0_pool0 : ∀ q ∈ cleanPool1005, w0.basis q = false := fun q hq => by
    have hdp := W4_Toom4_Square.cleanPool1005_sub_dialogPool hq
    rw [w0_off q (SquareOdd.pool_off q hdp).2]
    exact (regValue_zero L0.dialogPool s.basis).mp v.clean q hdp
  let Mval := regValue toom4M w0.basis
  have hM_lt : Mval < 2 ^ 255 := by simpa [Mval, toom4M_length] using regValue_lt toom4M w0.basis
  have hM_eq : Mval = regValue (List.range' 258 255) t1.basis := by
    dsimp only [Mval, w0]
    have hmap := regValue_map_cf SquareOdd.rotY toom4M t1.basis
    rw [toom4M_map_rotY_cf] at hmap; exact hmap.symm
  -- Invoke `coreO24_CFull_spec`
  have fN := hCore X.val Mval G X.isLt hM_lt w0 mt w0_g w0_x rfl w0_pool0
  have phN := fN.1; have valN := fN.2.1
  have oN : ∀ q, q ∉ L0.point.x → (run coreP mt w0).basis q = w0.basis q := fun q hq => by
    rw [← toom4Out_eq_x_cf] at hq; exact fN.2.2 q hq
  rw [toom4Out_eq_x_cf] at valN
  generalize hcN : run coreP mt w0 = cN at valN oN phN
  have hOddSq : ((2 * Mval + 1) * (2 * Mval + 1)) % p = (Y.val * Y.val) % p := by
    have hfan := SquareOdd.fan_value [] t; rw [ht1, hy] at hfan; rw [hM_eq, hfan]
    have hcomm : 2 * (if 2 ^ 255 ≤ EntryFuseOdd.oddWord (Y / 2) then
        2 ^ 256 - 1 - EntryFuseOdd.oddWord (Y / 2) else EntryFuseOdd.oddWord (Y / 2)) + 1 =
        1 + 2 * (if 2 ^ 255 ≤ EntryFuseOdd.oddWord (Y / 2) then
        2 ^ 256 - 1 - EntryFuseOdd.oddWord (Y / 2) else EntryFuseOdd.oddWord (Y / 2)) := by omega
    rw [hcomm, ← pow_two, ← pow_two]; exact SqOddContract.oddWord_square Y
  have uY : ∀ q, q ∈ L0.point.y → (pullState SquareOdd.rotY.symm cN).basis q = t1.basis q := fun q hq => by
    have hr := SquareOdd.rot_y q hq
    rw [SquareOdd.pullState_basis, oN _ (fun hx => SquareOdd.x_not_y _ hx hr), ← hW, SquareOdd.pullState_basis, Equiv.apply_symm_apply]
  have zC : ∀ q, q ∈ L0.point.y → (run SquareOdd.fanY [] (pullState SquareOdd.rotY.symm cN)).basis q = t.basis q := fun q hq => by
    have h513 : (513 : Wire) ∈ L0.point.y := by rw [SquareOdd.y_eq, List.mem_range'_1]; omega
    have e : (run SquareOdd.fanY [] (pullState SquareOdd.rotY.symm cN)).basis q = (run SquareOdd.fanY [] t1).basis q := by
      rw [SquareOdd.fanY_basis, SquareOdd.fanY_basis, uY q hq, uY 513 h513]
    rw [e, ← ht1, SquareOdd.fanY_twice]
  have zOff : ∀ q, q ∉ L0.point.x → q ∉ L0.point.y →
      (run SquareOdd.fanY [] (pullState SquareOdd.rotY.symm cN)).basis q = s.basis q := fun q hx hy' => by
    rw [SquareOdd.fanY_off _ _ _ hy', SquareOdd.pullState_basis, (SquareOdd.rot_off q hy').2, oN q hx, w0_off q hy']
  have zPh : (run SquareOdd.fanY [] (pullState SquareOdd.rotY.symm cN)).phase = s.phase := by
    rw [SquareOdd.fanY_phase, SquareOdd.pullState_phase, phN, w0_ph]
  have zX : regValue L0.point.x (run SquareOdd.fanY [] (pullState SquareOdd.rotY.symm cN)).basis =
      regValue L0.point.x cN.basis := by
    apply Arithmetic.regValue_congr; intro q hq
    rw [SquareOdd.fanY_off _ _ _ (SquareOdd.x_not_y q hq), SquareOdd.pullState_basis, (SquareOdd.rot_off q (SquareOdd.x_not_y q hq)).2]
  generalize hz : run SquareOdd.fanY [] (pullState SquareOdd.rotY.symm cN) = z at zC zOff zPh zX
  rw [hcN, hz] at hrun_split
  -- Key field identity: `(2*Mval+1)^2 + 2^193 * vOf k + foldDelta ≡ Y^2 - (k + K) (mod p)`!
  let V0 : Fp := X - (if G then Y * Y - (k + K) else 0)
  let R0 : Nat := p - 1 - V0.val
  have ppos : 0 < p := by norm_num [p]
  have hR0_lt : R0 < p := by dsimp only [R0]; omega
  have hV0_val : (X.val + p - (if G then ((2 * Mval + 1) * (2 * Mval + 1) + 2 ^ 193 * vOf k + foldDelta) % p else 0)) % p = V0.val := by
    dsimp only [V0]
    cases G
    · simp only [Bool.false_eq_true, if_false, Nat.sub_zero, sub_zero]
      rw [Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod]; exact Nat.mod_eq_of_lt X.val_lt
    · simp only [if_true]
      have hSqCast : (((2 * Mval + 1) * (2 * Mval + 1) + 2 ^ 193 * vOf k + foldDelta : Nat) : Fp) = Y * Y - (k + K) := by
        have hYsq : (((2 * Mval + 1) * (2 * Mval + 1) : Nat) : Fp) = Y * Y := by
          rw [← ZMod.natCast_mod, hOddSq, ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
        rw [Nat.cast_add, Nat.cast_add, hYsq, vOf_mod_p k, hkK]
        ring
      have hSqD : ((2 * Mval + 1) * (2 * Mval + 1) + 2 ^ 193 * vOf k + foldDelta) % p = (Y * Y - (k + K)).val := by
        rw [← hSqCast, ZMod.val_natCast]
      rw [hSqD]
      have hle : (Y * Y - (k + K)).val ≤ X.val + p := by have := (Y * Y - (k + K)).val_lt; omega
      have hcast : (((X.val + p - (Y * Y - (k + K)).val) % p : Nat) : Fp) = X - (Y * Y - (k + K)) := by
        rw [ZMod.natCast_mod, Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, CharP.cast_eq_zero, add_zero]
      have hlt : (X.val + p - (Y * Y - (k + K)).val) % p < p := Nat.mod_lt _ ppos
      rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hzX : regValue L0.point.x z.basis = R0 := by rw [zX, valN, hV0_val]
  have hzClean : regValue L0.dialogPool z.basis = 0 :=
    (regValue_congr _ _ _ (fun q hq => zOff q (SquareOdd.pool_off q hq).1 (SquareOdd.pool_off q hq).2)).trans v.clean
  -- Replace `routed0` with `StairEntryRehost.routed k0` (k0 = 0, free variable prevents kernel reduction!)
  have hT0 : run routed0 mr z = run T mr z := by
    dsimp only [T]; rw [hk0]; exact routed0_run z mr mr R0 hzX hR0_lt hzClean
  have hrun_full : run (SquareOdd.fanY ++ renameProgram SquareOdd.rotY coreP ++ SquareOdd.fanY ++ routed0) m t = run T mr z := hrun_split.trans hT0
  let zS : State := ⟨z.phase, fun q => if q ∈ L0.point.y then s.basis q else z.basis q⟩
  have hTy := SqOddContract.routed_avoids_y k0
  have loc := pool_run_agrees T (wires T) (Finset.Subset.refl _) mr z zS rfl
    (fun w hw => by dsimp only [zS, L0]; split_ifs with h; exact absurd h (hTy w hw); rfl)
  have hzS_X : regValue L0.point.x zS.basis = R0 :=
    (Arithmetic.regValue_congr _ _ _ (fun q hq => by dsimp only [zS, L0]; split_ifs with h; exact absurd h (SquareOdd.x_not_y q hq); rfl)).trans hzX
  have hzS_clean : regValue L0.dialogPool zS.basis = 0 :=
    (Arithmetic.regValue_congr _ _ _ (fun q hq => by dsimp only [zS, L0]; split_ifs with h; exact absurd h (SquareOdd.pool_off q hq).2; rfl)).trans hzClean
  have hzS_G : zS.basis L0.core.generic = G := by
    have hg0 : zS.basis L0.core.generic = s.basis L0.core.generic := by
      have hgn : zS.basis L0.core.generic = z.basis L0.core.generic := by dsimp only [zS, L0]; split_ifs with h; exact absurd h SquareOdd.G0_off_y; rfl
      rw [hgn]
      exact zOff _ ((E1QubitPlacement.lay L0 hw0 hn0 _).2.2 rfl).1 SquareOdd.G0_off_y
    exact hg0.trans v.generic
  have hRehost := StairEntryRehost.fullRun k0 zS mr R0 hzS_X hR0_lt hzS_clean
  have prior := SquareCarryLoan719BF.step L0 hw0 hn0 X Y G origin s [] v
  generalize hr : run (SquareCarryLoan719BF.program L0) [] s = r at prior
  let Z : Fp := X - (if G then Y * Y else 0) + (if G then K else 0)
  have hZV : Z + (if G then k else 0) = V0 := by
    dsimp only [Z, V0]; cases G <;> (simp only [Bool.false_eq_true, if_false, if_true, add_zero]; try ring)
  have rd := fastConstAdd_correct L0 hw0 hn0 L0.point.x (Or.inl rfl) k Z.val G Z.isLt r []
    prior.2.generic prior.2.x prior.2.clean
  generalize hr0 : run (fastConstAdd L0 L0.point.x k) [] r = r0 at rd
  have hr0_val : (Z.val + (if G then k.val else 0)) % p = V0.val := by
    rw [← hZV]
    cases G
    · simpa only [Bool.false_eq_true, if_false, add_zero] using Nat.mod_eq_of_lt Z.isLt
    · simpa only [if_true] using (ZMod.val_add Z k).symm
  have invR0 : V0.val = p - 1 - R0 := (Nat.sub_sub_self (Nat.le_sub_one_of_lt V0.isLt)).symm
  have hr0_X : regValue L0.point.x r0.basis = p - 1 - R0 := rd.2.1.trans (hr0_val.trans invR0)
  have hr0_ph : r0.phase = zS.phase := rd.1.trans (prior.1.trans zPh.symm)
  have hr0_out : ∀ q, q ∉ L0.point.x → r0.basis q = zS.basis q := fun q hq => by
    have r_s : r.basis q = s.basis q := by
      by_cases hyq : q ∈ L0.point.y
      · exact (regValue_eq_iff _ _ _).mp (prior.2.y.trans v.y.symm) q hyq
      · have away : q ∉ L0.point.x ++ L0.point.y := by simp only [List.mem_append, not_or]; exact ⟨hq, hyq⟩
        exact (prior.2.rest q away).trans (v.rest q away).symm
    have zS_s : zS.basis q = s.basis q := by
      dsimp only [zS]
      split_ifs with hyq
      · rfl
      · exact zOff q hq hyq
    exact (rd.2.2 q hq).trans (r_s.trans zS_s.symm)
  have hEntryR := E1ReflectedPlacement.entryR_eq L0 hw0 hn0 k0 zS r0 R0 hR0_lt G
    hzS_X hzS_G hzS_clean hr0_ph hr0_X hr0_out mr []
  have ct0 := fastConstAdd_counts L0 hw0 L0.point.x (Or.inl rfl) k0
  have ctk := fastConstAdd_counts L0 hw0 L0.point.x (Or.inl rfl) k
  have hTail : run (fastConstAdd L0 L0.point.x k0 ++ E1QubitPlacement.tickF L0) [] r0 =
      run (fastConstAdd L0 L0.point.x k ++ E1QubitPlacement.tickF L0) [] r := by
    simp only [run_append, ct0.2, ctk.2, List.take_nil, List.drop_nil]
    rw [← hr0, hk0, ← sub_self k, A161Const.compose L0 hw0 hn0 k k Z.val G Z.isLt r [] [] prior.2.generic prior.2.x prior.2.clean]
  have hStock := Stair44Square.fullRun k X Y G origin s m [] v
  have hProgSplit : run (SquareCarryLoan719BF.program L0 ++ fastConstAdd L0 L0.point.x k ++ E1QubitPlacement.tickF L0) [] s =
      run (fastConstAdd L0 L0.point.x k ++ E1QubitPlacement.tickF L0) [] r := by
    rw [List.append_assoc, run_append, List.take_nil, List.drop_nil, hr]
  have hzS_eq_stock : run T mr zS = run (Stair44Square.program k) m s := by
    dsimp only [T]; rw [hRehost, hEntryR, hTail, ← hProgSplit, ← hStock]
  rw [hrun_full]
  refine ⟨loc.1.trans (congrArg State.phase hzS_eq_stock), ?_, ?_⟩
  · rw [Arithmetic.regValue_congr L0.point.y _ t.basis (fun q hq => by
      rw [run_preserves_outside _ _ _ _ (fun hw => hTy q hw hq)]; exact zC q hq)]
    exact hy
  · intro q hq
    have hq_zS : (run T mr z).basis q = (run T mr zS).basis q := by
      by_cases hw : q ∈ wires T
      · exact loc.2 q hw
      · rw [run_preserves_outside _ _ _ _ hw, run_preserves_outside _ _ _ _ hw]
        dsimp only [zS, L0]; split_ifs; rfl
    exact hq_zS.trans (congrArg (fun st : State => st.basis q) hzS_eq_stock)

attribute [local irreducible] coreO24_CFull routed0 in
theorem squareCFull_oddNC (k : Fp) : SqOddContract.SquareOddNC (squareCFull k) k := by
  rw [squareCFull_eq k]
  exact squareCFull_oddNC_gen (coreO24_CFull (vOf k)) k 0 rfl (coreO24_CFull_spec (vOf k) (vOf_lt k))

attribute [local irreducible] coreO24_CFull routed0 in
theorem squareCFull_counts (k : Fp) :
    toffoliCount (squareCFull k) = 42619 ∧
    measurementCount (squareCFull k) ≤ 42510 ∧
    Challenge.gateSlots (squareCFull k) ≤ 660000 := by
  obtain ⟨_, _, hT, hM, hS⟩ := coreO24_CFull_static (vOf k)
  obtain ⟨hrT, hrM, hrS⟩ := routed0_counts
  have hrot := renameProgram_counts SquareOdd.rotY (coreO24_CFull (vOf k))
  have hrs := Baselines.rename_gateSlots SquareOdd.rotY (coreO24_CFull (vOf k))
  have hfan := SquareOdd.fanY_counts
  have hfs := fanY_slots_cf
  rw [squareCFull]
  simp only [toffoliCount_append, measurementCount_append, Challenge.gateSlots_append]
  exact ⟨by omega, by omega, by omega⟩

attribute [local irreducible] coreO24_CFull routed0 in
theorem squareCFull_physical (k : Fp) : GatePhysical (squareCFull k) := by
  rw [squareCFull, gatePhysical_append, gatePhysical_append, gatePhysical_append]
  exact ⟨⟨⟨SquareOdd.fanY_physical,
    gatePhysical_rename _ SquareOdd.rotY.injective _ (coreO24_CFull_static (vOf k)).2.1⟩,
    SquareOdd.fanY_physical⟩, routed0_physical⟩

private theorem hyGood_cf : ∀ q ∈ StairSquareContract.L0.point.y,
    W4_Q1518_SquareB.good1518B (StairPlaceFast.ugB q) = true := by
  have hsw : ∀ {a b q : Nat}, q ≠ a → q ≠ b → StairPlaceFast.swB a b q = q := fun h1 h2 => by
    simp only [StairPlaceFast.swB, cond_eq_ite, Nat.beq_eq, if_neg h1, if_neg h2]
  intro q hq
  rw [SquareOdd.y_eq, List.mem_range'_1] at hq
  dsimp only [Wire] at q hq ⊢
  have hug : StairPlaceFast.ugB q = q := by
    unfold StairPlaceFast.ugB StairPlaceFast.rhoB
    rw [hsw (show q ≠ 1 by omega) (show q ≠ 5515 by omega),
      hsw (show q ≠ 4799 by omega) (show q ≠ 4832 by omega),
      hsw (show q ≠ 4113 by omega) (show q ≠ 9814 by omega),
      hsw (show q ≠ 4112 by omega) (show q ≠ 4799 by omega),
      hsw (show q ≠ 9815 by omega) (show q ≠ 5655 by omega),
      hsw (show q ≠ 9815 by omega) (show q ≠ 0 by omega),
      hsw (show q ≠ 4799 by omega) (show q ≠ 4832 by omega)]
  rw [hug]
  simp only [W4_Q1518_SquareB.good1518B, StairPhysicalLayout.arenaB, W4_Q1518_SquareB.oldB,
    StairPhysicalLayout.newB, W4_Q1518_SquareB.omit24B,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne]
  omega

private theorem toom4U_good_cf : ∀ y ∈ toom4U,
    W4_Q1518_SquareB.good1518B (StairPlaceFast.ugB (SquareOdd.rotF y)) = true := by
  have hsw : ∀ {a b q : Nat}, q ≠ a → q ≠ b → StairPlaceFast.swB a b q = q := fun h1 h2 => by
    simp only [StairPlaceFast.swB, cond_eq_ite, Nat.beq_eq, if_neg h1, if_neg h2]
  have hug_fix : ∀ q : Nat, q ≠ 0 → q ≠ 1 → q ≠ 4112 → q ≠ 4113 → q ≠ 4799 → q ≠ 4832 →
      q ≠ 5515 → q ≠ 5655 → q ≠ 9814 → q ≠ 9815 → StairPlaceFast.ugB q = q := by
    intro q h0 h1 h4112 h4113 h4799 h4832 h5515 h5655 h9814 h9815
    unfold StairPlaceFast.ugB StairPlaceFast.rhoB
    rw [hsw h1 h5515, hsw h4799 h4832, hsw h4113 h9814, hsw h4112 h4799,
        hsw h9815 h5655, hsw h9815 h0, hsw h4799 h4832]
  have hgood_fixed : ∀ q : Nat,
      ((2 ≤ q ∧ q < 514) ∨ (4115 ≤ q ∧ q < 4630) ∨ (4886 ≤ q ∧ q < 4964) ∨
       (5022 ≤ q ∧ q < 5144) ∨ (5402 ≤ q ∧ q < 5515) ∨ (5516 ≤ q ∧ q < 5655) ∨
       (4965 ≤ q ∧ q ≤ 5020 ∧ (q - 4964) % 5 ≠ 0 ∧ (q - 4964) % 5 ≠ 2)) →
      W4_Q1518_SquareB.good1518B (StairPlaceFast.ugB q) = true := by
    intro q hq
    rw [hug_fix q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)]
    simp only [W4_Q1518_SquareB.good1518B, StairPhysicalLayout.arenaB, W4_Q1518_SquareB.oldB,
      StairPhysicalLayout.newB, W4_Q1518_SquareB.omit24B,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
      Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, beq_eq_false_iff_ne]
    omega
  intro y hy
  simp only [toom4U, toom4Out, toom4M, toom4G, cleanPool1005, cleanPool1002Mid,
    List.mem_append, List.mem_cons, List.mem_range'_1, List.mem_flatMap, List.mem_range,
    List.not_mem_nil, or_false] at hy
  dsimp only [Wire] at y hy ⊢
  rcases hy with (((hy | hy) | rfl) | ((((((hy | (rfl | hy)) | (⟨j, hj, hy⟩ | rfl)) | hy) | rfl) | hy) | hy))
  · rw [SquareOdd.rotF_fix y (Or.inl (by omega))]; exact hgood_fixed y (by omega)
  · rw [SquareOdd.rotF_mid y (by omega) (by omega)]; exact hgood_fixed (y - 1) (by omega)
  · decide
  · rw [SquareOdd.rotF_fix y (Or.inr (by omega))]; exact hgood_fixed y (by omega)
  · decide
  · rw [SquareOdd.rotF_fix y (Or.inr (by omega))]; exact hgood_fixed y (by omega)
  · rcases hy with rfl | rfl | rfl <;>
      (rw [SquareOdd.rotF_fix _ (Or.inr (by omega))]; exact hgood_fixed _ (by omega))
  · decide
  · rw [SquareOdd.rotF_fix y (Or.inr (by omega))]; exact hgood_fixed y (by omega)
  · decide
  · by_cases h5515 : y = 5515
    · subst h5515; decide
    · rw [SquareOdd.rotF_fix y (Or.inr (by omega))]; exact hgood_fixed y (by omega)
  · by_cases h5655 : y = 5655
    · subst h5655; decide
    · rw [SquareOdd.rotF_fix y (Or.inr (by omega))]; exact hgood_fixed y (by omega)

attribute [local irreducible] coreO24_CFull routed0 in
theorem squareCFull_pieceOK (k : Fp) :
    PieceOK W4_Q1518_SquareB.holes68 UG (squareCFull k) := by
  have hFanOK : PieceOK W4_Q1518_SquareB.holes68 UG SquareOdd.fanY :=
    W4_Q1518_SquareB.pieceOK_of_good1518 (fun x hx => by
      rw [show UG x = StairPlaceFast.ugB x from StairPlaceFast.ug_eqB x]; exact hyGood_cf x (SquareOdd.wires_fanY x hx))
  have hCore : PieceOK W4_Q1518_SquareB.holes68 UG
      (renameProgram SquareOdd.rotY (coreO24_CFull (vOf k))) := by
    apply W4_Q1518_SquareB.pieceOK_of_good1518
    intro x hx
    rw [renameProgram_support, Finset.mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hyU : y ∈ toom4U := (coreO24_CFull_static (vOf k)).1 y hy
    rw [show UG (SquareOdd.rotY y) = StairPlaceFast.ugB (SquareOdd.rotY y) from StairPlaceFast.ug_eqB _, SquareOdd.rotY_apply]
    exact toom4U_good_cf y hyU
  rw [squareCFull]
  exact ((hFanOK.append hCore).append hFanOK).append routed0_pieceOK

end ECDSAAdd.Entrant.OptSquareCFull
end Consolidated_OptSquareCFull_Core
